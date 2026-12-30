//! Finite control trajectories evaluated on an exact frame clock.
//!
//! A checked trajectory owns sparse knots; render requests select nonempty
//! subspans. Sampling uses absolute integer positions, so request boundaries
//! never restart a ramp or change its samples.

use helena::{FramePosition, FrameSpan, FrameSpanError, Frames, Tensor};

/// Interpolation between consecutive declared control knots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ControlInterpolation {
    /// Hold a knot's coordinates until the next knot's exact frame.
    Hold,
    /// Linearly interpolate using integer offsets within each knot segment.
    Linear,
}

/// One sparse trajectory input. The trajectory constructor validates its data.
#[derive(Clone, Debug, PartialEq)]
pub struct ControlKnot {
    position: FramePosition,
    coordinates: Box<[f32]>,
}

impl ControlKnot {
    /// Describe coordinates at an absolute frame position without retaining
    /// spare capacity from the caller's vector.
    pub fn new(position: FramePosition, coordinates: impl Into<Vec<f32>>) -> Self {
        Self {
            position,
            coordinates: coordinates.into().into_boxed_slice(),
        }
    }

    /// Absolute frame at which these coordinates apply exactly.
    pub fn position(&self) -> FramePosition {
        self.position
    }

    /// Coordinates, ordered as the receiving control surface's axes.
    pub fn coordinates(&self) -> &[f32] {
        &self.coordinates
    }
}

/// The counted resource that failed trajectory admission or rendering.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ControlTrajectoryResource {
    /// Number of retained knots.
    Knots,
    /// Number of retained coordinate scalars.
    StoredScalars,
    /// Frames in one render request, including zero-width control frames.
    RenderFrames,
    /// Coordinate scalars in one rendered tensor.
    RenderedScalars,
}

impl std::fmt::Display for ControlTrajectoryResource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Knots => "knots",
            Self::StoredScalars => "stored control scalars",
            Self::RenderFrames => "rendered control frames",
            Self::RenderedScalars => "rendered control scalars",
        })
    }
}

/// Caller-selected, validated per-trajectory and per-render resource ceilings.
///
/// Scalar ceilings may be zero, permitting a surface with no exposed axes.
/// Knot and render-frame ceilings must be positive. Allocation ceilings must
/// fit host vector arithmetic; allocation availability is not promised.
/// Stored ceilings bound retained knot and coordinate payloads, excluding
/// allocator overhead and incoming allocation or normalization peaks.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ControlTrajectoryLimits {
    max_knots: usize,
    max_stored_scalars: usize,
    max_render_frames: Frames,
    max_rendered_scalars: usize,
}

impl ControlTrajectoryLimits {
    /// Validate explicit storage and render ceilings without allocating.
    pub fn new(
        max_knots: usize,
        max_stored_scalars: usize,
        max_render_frames: Frames,
        max_rendered_scalars: usize,
    ) -> Result<Self, ControlTrajectoryError> {
        if max_knots == 0 {
            return Err(ControlTrajectoryError::InvalidLimit {
                resource: ControlTrajectoryResource::Knots,
            });
        }
        if max_render_frames.get() == 0 || usize::try_from(max_render_frames.get()).is_err() {
            return Err(ControlTrajectoryError::InvalidLimit {
                resource: ControlTrajectoryResource::RenderFrames,
            });
        }
        validate_allocation_limit::<ControlKnot>(max_knots, ControlTrajectoryResource::Knots)?;
        validate_allocation_limit::<f32>(
            max_stored_scalars,
            ControlTrajectoryResource::StoredScalars,
        )?;
        validate_allocation_limit::<f32>(
            max_rendered_scalars,
            ControlTrajectoryResource::RenderedScalars,
        )?;
        Ok(Self {
            max_knots,
            max_stored_scalars,
            max_render_frames,
            max_rendered_scalars,
        })
    }

    /// Maximum retained knot count.
    pub fn max_knots(&self) -> usize {
        self.max_knots
    }

    /// Maximum retained coordinate scalar count.
    pub fn max_stored_scalars(&self) -> usize {
        self.max_stored_scalars
    }

    /// Maximum frame count of one render request.
    pub fn max_render_frames(&self) -> Frames {
        self.max_render_frames
    }

    /// Maximum coordinate scalar count of one rendered tensor.
    pub fn max_rendered_scalars(&self) -> usize {
        self.max_rendered_scalars
    }
}

/// An immutable control plan with checked extent, knots, and resource bounds.
///
/// The first knot is exactly at the span's start. Knots are strictly ordered
/// inside its half-open extent and each has exactly `control_dim` finite values.
/// Both interpolation modes hold the final knot through the span's end.
#[derive(Debug)]
pub struct ControlTrajectory {
    span: FrameSpan,
    control_dim: usize,
    interpolation: ControlInterpolation,
    knots: Box<[ControlKnot]>,
    limits: ControlTrajectoryLimits,
}

impl ControlTrajectory {
    /// Check and own a sparse trajectory, discarding the input's spare knot capacity.
    /// Normalizing storage can reallocate after validation.
    pub fn new(
        span: FrameSpan,
        control_dim: usize,
        interpolation: ControlInterpolation,
        knots: Vec<ControlKnot>,
        limits: ControlTrajectoryLimits,
    ) -> Result<Self, ControlTrajectoryError> {
        require_limit(
            ControlTrajectoryResource::Knots,
            knots.len() as u64,
            limits.max_knots as u64,
        )?;
        let scalar_count = knots.len().checked_mul(control_dim).ok_or(
            ControlTrajectoryError::ResourceOverflow {
                resource: ControlTrajectoryResource::StoredScalars,
            },
        )?;
        require_limit(
            ControlTrajectoryResource::StoredScalars,
            scalar_count as u64,
            limits.max_stored_scalars as u64,
        )?;
        let first = knots.first().ok_or(ControlTrajectoryError::MissingKnots)?;
        if first.position != span.start() {
            return Err(ControlTrajectoryError::FirstKnot {
                expected: span.start(),
                actual: first.position,
            });
        }
        for (index, knot) in knots.iter().enumerate() {
            if knot.position.get() < span.start().get() || knot.position.get() >= span.end().get() {
                return Err(ControlTrajectoryError::KnotOutsideSpan {
                    index,
                    position: knot.position,
                    start: span.start(),
                    end: span.end(),
                });
            }
            if index > 0 && knot.position.get() <= knots[index - 1].position.get() {
                return Err(ControlTrajectoryError::UnorderedKnot {
                    index,
                    previous: knots[index - 1].position,
                    actual: knot.position,
                });
            }
            if knot.coordinates.len() != control_dim {
                return Err(ControlTrajectoryError::KnotWidth {
                    index,
                    expected: control_dim,
                    actual: knot.coordinates.len(),
                });
            }
            for (coordinate, value) in knot.coordinates.iter().enumerate() {
                if !value.is_finite() {
                    return Err(ControlTrajectoryError::NonFiniteKnot { index, coordinate });
                }
            }
        }
        Ok(Self {
            span,
            control_dim,
            interpolation,
            knots: knots.into_boxed_slice(),
            limits,
        })
    }

    /// The trajectory's exact clock and nonempty frame extent.
    pub fn span(&self) -> FrameSpan {
        self.span
    }

    /// Coordinates per frame; zero is valid for a surface with no exposed axes.
    pub fn control_dim(&self) -> usize {
        self.control_dim
    }

    /// The fixed interpolation rule.
    pub fn interpolation(&self) -> ControlInterpolation {
        self.interpolation
    }

    /// Validated sparse knots, in strict position order.
    pub fn knots(&self) -> &[ControlKnot] {
        &self.knots
    }

    /// Resource ceilings retained by this plan.
    pub fn limits(&self) -> ControlTrajectoryLimits {
        self.limits
    }

    /// Render a nonempty subspan as `[frames, control_dim]` control coordinates.
    ///
    /// Bounds and shape arithmetic are checked before allocation. At a knot's
    /// exact position its stored bits are copied, including signed zero. Linear
    /// samples use `a + (b - a) * (offset / segment_length)` in fixed-order `f64`
    /// arithmetic, followed by checked `f32` conversion. Only declared knots
    /// determine interpolation; a request's end does not create an endpoint.
    pub fn render(
        &self,
        start: FramePosition,
        frames: Frames,
    ) -> Result<Tensor, ControlTrajectoryError> {
        let request = FrameSpan::new(self.span.time_base(), start, frames)?;
        if request.start().get() < self.span.start().get()
            || request.end().get() > self.span.end().get()
        {
            return Err(ControlTrajectoryError::RenderOutsideSpan {
                start: request.start(),
                end: request.end(),
                expected_start: self.span.start(),
                expected_end: self.span.end(),
            });
        }
        require_limit(
            ControlTrajectoryResource::RenderFrames,
            frames.get(),
            self.limits.max_render_frames.get(),
        )?;
        let rows = usize::try_from(frames.get()).map_err(|_| {
            ControlTrajectoryError::ResourceOverflow {
                resource: ControlTrajectoryResource::RenderFrames,
            }
        })?;
        let len =
            rows.checked_mul(self.control_dim)
                .ok_or(ControlTrajectoryError::ResourceOverflow {
                    resource: ControlTrajectoryResource::RenderedScalars,
                })?;
        require_limit(
            ControlTrajectoryResource::RenderedScalars,
            len as u64,
            self.limits.max_rendered_scalars as u64,
        )?;
        let mut values = Vec::with_capacity(len);
        if self.control_dim > 0 {
            // Containment plus the origin knot guarantees an existing predecessor.
            let mut index = self
                .knots
                .partition_point(|knot| knot.position.get() <= start.get())
                - 1;
            for offset in 0..rows {
                // The checked request proves every position is below its end.
                let position = FramePosition::new(start.get() + offset as u64);
                while index + 1 < self.knots.len()
                    && self.knots[index + 1].position.get() <= position.get()
                {
                    index += 1;
                }
                self.append_frame(position, index, &mut values)?;
            }
        }
        Tensor::new([rows, self.control_dim], values).map_err(ControlTrajectoryError::Tensor)
    }

    fn append_frame(
        &self,
        position: FramePosition,
        index: usize,
        values: &mut Vec<f32>,
    ) -> Result<(), ControlTrajectoryError> {
        let knot = &self.knots[index];
        if self.interpolation == ControlInterpolation::Hold
            || knot.position == position
            || index + 1 == self.knots.len()
        {
            values.extend_from_slice(&knot.coordinates);
            return Ok(());
        }
        let next = &self.knots[index + 1];
        let offset = position.get() - knot.position.get();
        let segment_length = next.position.get() - knot.position.get();
        let fraction = offset as f64 / segment_length as f64;
        for (coordinate, (&a, &b)) in knot
            .coordinates
            .iter()
            .zip(next.coordinates.iter())
            .enumerate()
        {
            let a = f64::from(a);
            let value = a + (f64::from(b) - a) * fraction;
            if !value.is_finite() || value < f64::from(f32::MIN) || value > f64::from(f32::MAX) {
                return Err(ControlTrajectoryError::NonFiniteInterpolation {
                    position,
                    coordinate,
                });
            }
            values.push(value as f32);
        }
        Ok(())
    }
}

fn validate_allocation_limit<T>(
    maximum: usize,
    resource: ControlTrajectoryResource,
) -> Result<(), ControlTrajectoryError> {
    if maximum
        .checked_mul(std::mem::size_of::<T>())
        .is_none_or(|bytes| bytes > isize::MAX as usize)
    {
        return Err(ControlTrajectoryError::InvalidLimit { resource });
    }
    Ok(())
}

fn require_limit(
    resource: ControlTrajectoryResource,
    actual: u64,
    maximum: u64,
) -> Result<(), ControlTrajectoryError> {
    if actual > maximum {
        return Err(ControlTrajectoryError::ResourceLimit {
            resource,
            actual,
            maximum,
        });
    }
    Ok(())
}

/// A typed trajectory construction or rendering rejection.
#[derive(Debug, thiserror::Error)]
pub enum ControlTrajectoryError {
    /// A ceiling is zero where positivity is required or cannot fit host storage.
    #[error("invalid {resource} limit")]
    InvalidLimit {
        /// Resource whose ceiling is invalid.
        resource: ControlTrajectoryResource,
    },
    /// A checked count overflowed its integer representation.
    #[error("{resource} count overflows")]
    ResourceOverflow {
        /// Resource whose count overflowed.
        resource: ControlTrajectoryResource,
    },
    /// A counted resource exceeds its explicit ceiling.
    #[error("{resource} count {actual} exceeds limit {maximum}")]
    ResourceLimit {
        /// Resource being counted.
        resource: ControlTrajectoryResource,
        /// Requested or retained count.
        actual: u64,
        /// Caller-selected ceiling.
        maximum: u64,
    },
    /// At least one sparse knot is required.
    #[error("a control trajectory needs at least one knot")]
    MissingKnots,
    /// The initial knot does not define the trajectory's origin.
    #[error("first control knot is at {actual:?}, expected origin {expected:?}")]
    FirstKnot {
        /// Trajectory origin.
        expected: FramePosition,
        /// Supplied first position.
        actual: FramePosition,
    },
    /// A knot is outside the declared half-open frame extent.
    #[error("control knot {index} at {position:?} is outside {start:?}..{end:?}")]
    KnotOutsideSpan {
        /// Index in the supplied knot sequence.
        index: usize,
        /// Invalid knot position.
        position: FramePosition,
        /// Inclusive trajectory origin.
        start: FramePosition,
        /// Exclusive trajectory end.
        end: FramePosition,
    },
    /// Consecutive knot positions are equal or decreasing.
    #[error("control knot {index} at {actual:?} must follow {previous:?}")]
    UnorderedKnot {
        /// Index of the offending knot.
        index: usize,
        /// Position of its predecessor.
        previous: FramePosition,
        /// Supplied position.
        actual: FramePosition,
    },
    /// A knot has the wrong number of control coordinates.
    #[error("control knot {index} has width {actual}, expected {expected}")]
    KnotWidth {
        /// Index of the offending knot.
        index: usize,
        /// Declared control width.
        expected: usize,
        /// Supplied coordinate count.
        actual: usize,
    },
    /// A supplied coordinate is NaN or infinite.
    #[error("control knot {index} coordinate {coordinate} must be finite")]
    NonFiniteKnot {
        /// Index of the offending knot.
        index: usize,
        /// Coordinate within that knot.
        coordinate: usize,
    },
    /// A request has an empty or overflowing frame extent.
    #[error(transparent)]
    FrameSpan(#[from] FrameSpanError),
    /// A render request is not contained in the checked trajectory.
    #[error("render range {start:?}..{end:?} is outside {expected_start:?}..{expected_end:?}")]
    RenderOutsideSpan {
        /// Requested inclusive start.
        start: FramePosition,
        /// Requested exclusive end.
        end: FramePosition,
        /// Inclusive trajectory origin.
        expected_start: FramePosition,
        /// Exclusive trajectory end.
        expected_end: FramePosition,
    },
    /// Interpolation could not produce a finite representable `f32` coordinate.
    #[error("interpolated coordinate {coordinate} at {position:?} is not finite f32")]
    NonFiniteInterpolation {
        /// Sample's absolute frame position.
        position: FramePosition,
        /// Coordinate within the rendered frame.
        coordinate: usize,
    },
    /// Tensor construction rejected a rendered shape or payload.
    #[error("rendered control tensor: {0}")]
    Tensor(#[source] helena::Error),
}

#[cfg(test)]
mod tests;
