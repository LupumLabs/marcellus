//! Direct latent-control primitives for the causal VAE control surface.
//!
//! `SYNTH-7` measures a train-wide active subspace; this module consumes that
//! subspace without mutating the trained VAE. A [`LatentControlSurface`] projects
//! low-rank control coordinates into full continuous audio latents, and a
//! [`LatentWavetable`] provides cyclic, linearly-interpolated control paths for
//! Ravetable-style scanning.
//!
//! Projection emits a [`FrameSeq`], the continuous latent payload, rather than
//! a clocked [`Latent`](helena::Latent): the control surface is a pure
//! latent-space construction and does not know the codec's clock. A caller binds
//! the emitted payload to the decoder's [`TimeBase`](helena::TimeBase) via
//! `Latent::new(seq, codec.time_base())` before decoding.
//!
//! [`ControlTrajectory`] schedules bounded controls on an exact clock.
//! [`ControlRuntime`] retains the control cursor with the continuing decoder.
//! [`ControlRuntime::new_guarded`] lets a completed PCM window select a
//! trigger-relative edit in that same decoder.
//! [`measure_control_response`] observes declared PCM windows through one run
//! and reports signed descriptor changes with their actual source association.

use helena::{Error, FrameSeq, Result, Tensor};

mod guard;
mod observation;
mod runtime;
mod trajectory;

pub use guard::{ControlCue, ControlCueError, ControlCueSpec, ControlCueStatus};
pub use observation::{
    ControlObservationError, ControlObservationLimits, ControlObservationReport,
    ControlObservationResource, ControlObservationSpec, ControlObservationStage, DescriptorChange,
    ObservationWindow, PcmPosition, SignedDescriptorResponse, WindowObservation,
    measure_control_response,
};
pub use runtime::{
    ControlPushOutcome, ControlPushRefusal, ControlRuntime, ControlRuntimeError,
    ControlRuntimeLimits, ControlRuntimeResource, GuardedControlError,
};
pub use trajectory::{
    ControlInterpolation, ControlKnot, ControlTrajectory, ControlTrajectoryError,
    ControlTrajectoryLimits, ControlTrajectoryResource,
};

/// Full-latent projection basis for direct VAE control.
///
/// Coordinates are shaped `[frames, control_dim]`. Projection emits a continuous
/// [`FrameSeq`] shaped `[frames, latent_dim]`:
///
/// ```text
/// z = mean + sum_i control[i] * axis_gain[i] * axis[i]
/// ```
#[derive(Clone, Debug, PartialEq)]
pub struct LatentControlSurface {
    mean: Vec<f32>,
    axes: Vec<Vec<f32>>,
    axis_gains: Vec<f32>,
}

impl LatentControlSurface {
    /// Build a surface with unit gains for every axis.
    pub fn new(mean: impl Into<Vec<f32>>, axes: impl Into<Vec<Vec<f32>>>) -> Result<Self> {
        let axes = axes.into();
        let axis_gains = vec![1.0; axes.len()];
        Self::with_axis_gains(mean, axes, axis_gains)
    }

    /// Build a surface with caller-supplied positive gains.
    pub fn with_axis_gains(
        mean: impl Into<Vec<f32>>,
        axes: impl Into<Vec<Vec<f32>>>,
        axis_gains: impl Into<Vec<f32>>,
    ) -> Result<Self> {
        let mean = mean.into();
        let axes = axes.into();
        let axis_gains = axis_gains.into();
        validate_surface(&mean, &axes, &axis_gains)?;
        Ok(Self {
            mean,
            axes,
            axis_gains,
        })
    }

    /// Build from `ActiveRankReport` accessors without creating an `infer -> train`
    /// dependency.
    ///
    /// `singular_values` should be the report's full ordered singular spectrum. The
    /// first `components.len()` values become per-axis empirical standard-deviation
    /// gains, so one control unit means one observed standard deviation along that
    /// principal axis.
    pub fn from_active_rank_parts(
        mean: &[f64],
        components: &[Vec<f64>],
        singular_values: &[f64],
        observation_count: usize,
    ) -> Result<Self> {
        if observation_count < 2 {
            return Err(Error::validation(
                "active-rank control surface needs at least two observations",
            ));
        }
        if singular_values.len() < components.len() {
            return Err(Error::validation(format!(
                "active-rank control surface has {} component(s) but only {} singular value(s)",
                components.len(),
                singular_values.len()
            )));
        }

        let mean = convert_f64_slice(mean, "active-rank mean")?;
        let mut axes = Vec::with_capacity(components.len());
        for (axis, component) in components.iter().enumerate() {
            axes.push(convert_f64_slice(
                component,
                format!("active-rank component {axis}").as_str(),
            )?);
        }

        let gain_scale = ((observation_count - 1) as f64).sqrt();
        let mut axis_gains = Vec::with_capacity(components.len());
        for (axis, singular) in singular_values.iter().take(components.len()).enumerate() {
            if !singular.is_finite() || *singular < 0.0 {
                return Err(Error::validation(format!(
                    "active-rank singular value {axis} must be finite and non-negative"
                )));
            }
            axis_gains.push(f64_to_f32(
                *singular / gain_scale,
                format!("active-rank axis gain {axis}").as_str(),
            )?);
        }

        Self::with_axis_gains(mean, axes, axis_gains)
    }

    /// Width of the full latent emitted by this surface.
    pub fn latent_dim(&self) -> usize {
        self.mean.len()
    }

    /// Number of exposed control coordinates.
    pub fn control_dim(&self) -> usize {
        self.axes.len()
    }

    /// Full-latent origin.
    pub fn mean(&self) -> &[f32] {
        &self.mean
    }

    /// Full-latent axes, one row per control coordinate.
    pub fn axes(&self) -> &[Vec<f32>] {
        &self.axes
    }

    /// Positive multiplier applied to each control coordinate before projection.
    pub fn axis_gains(&self) -> &[f32] {
        &self.axis_gains
    }

    /// Project one control frame into one full-latent frame.
    pub fn project_frame(&self, coordinates: &[f32]) -> Result<Vec<f32>> {
        if coordinates.len() != self.control_dim() {
            return Err(Error::validation(format!(
                "control frame has {} coordinate(s), expected {}",
                coordinates.len(),
                self.control_dim()
            )));
        }
        for (axis, value) in coordinates.iter().enumerate() {
            if !value.is_finite() {
                return Err(Error::validation(format!(
                    "control coordinate {axis} must be finite"
                )));
            }
        }

        let mut latent = Vec::with_capacity(self.latent_dim());
        for dim in 0..self.latent_dim() {
            let mut value = self.mean[dim] as f64;
            for (axis, coordinate) in coordinates.iter().enumerate() {
                value +=
                    *coordinate as f64 * self.axis_gains[axis] as f64 * self.axes[axis][dim] as f64;
            }
            latent.push(f64_to_f32(
                value,
                format!("projected latent coordinate {dim}").as_str(),
            )?);
        }
        Ok(latent)
    }

    /// Project a control path shaped `[frames, control_dim]` into a continuous
    /// latent payload shaped `[frames, latent_dim]`.
    ///
    /// The result is a clock-agnostic [`FrameSeq`]; bind it to a decoder's clock
    /// with `Latent::new(seq, codec.time_base())` to decode.
    pub fn project_path(&self, controls: &Tensor) -> Result<FrameSeq> {
        let (frames, control_dim) = matrix_shape(controls.shape(), "control path")?;
        if frames == 0 {
            return Err(Error::validation(
                "control path needs at least one frame before projection",
            ));
        }
        if control_dim != self.control_dim() {
            return Err(Error::validation(format!(
                "control path has width {control_dim}, expected {}",
                self.control_dim()
            )));
        }

        let len = checked_matrix_len(frames, self.latent_dim(), "projected latent")?;
        let mut data = Vec::with_capacity(len);
        if self.control_dim() == 0 {
            for _ in 0..frames {
                data.extend_from_slice(&self.mean);
            }
        } else {
            for frame in controls.data().chunks_exact(self.control_dim()) {
                data.extend(self.project_frame(frame)?);
            }
        }
        FrameSeq::new(frames, self.latent_dim(), data)
    }
}

/// Cyclic table of active-subspace control points.
#[derive(Clone, Debug, PartialEq)]
pub struct LatentWavetable {
    points: usize,
    control_dim: usize,
    values: Vec<f32>,
}

impl LatentWavetable {
    /// Build a wavetable from a `[points, control_dim]` tensor.
    ///
    /// Points are scanned cyclically: phase `0.0` starts at the first point, `1.0`
    /// wraps back to the first point, and intermediate phases linearly interpolate
    /// between adjacent points.
    pub fn new(control_points: Tensor) -> Result<Self> {
        let (points, control_dim) = matrix_shape(control_points.shape(), "latent wavetable")?;
        if points == 0 {
            return Err(Error::validation(
                "latent wavetable needs at least one control point",
            ));
        }
        for (index, value) in control_points.data().iter().enumerate() {
            if !value.is_finite() {
                return Err(Error::validation(format!(
                    "latent wavetable control value {index} must be finite"
                )));
            }
        }
        Ok(Self {
            points,
            control_dim,
            values: control_points.data().to_vec(),
        })
    }

    /// Number of points in the cyclic table.
    pub fn points(&self) -> usize {
        self.points
    }

    /// Width of each table point.
    pub fn control_dim(&self) -> usize {
        self.control_dim
    }

    /// Scan this table into a `[frames, control_dim]` control path.
    pub fn scan_controls(&self, phases: &[f32]) -> Result<Tensor> {
        if phases.is_empty() {
            return Err(Error::validation(
                "latent wavetable scan needs at least one phase",
            ));
        }
        let len = checked_matrix_len(phases.len(), self.control_dim, "wavetable scan")?;
        let mut data = Vec::with_capacity(len);
        for (frame, phase) in phases.iter().enumerate() {
            if !phase.is_finite() {
                return Err(Error::validation(format!(
                    "latent wavetable phase {frame} must be finite"
                )));
            }
            self.scan_phase(*phase, &mut data)?;
        }
        Tensor::new([phases.len(), self.control_dim], data)
    }

    /// Scan this table and project the result through `surface`.
    pub fn scan_latents(&self, surface: &LatentControlSurface, phases: &[f32]) -> Result<FrameSeq> {
        if self.control_dim != surface.control_dim() {
            return Err(Error::validation(format!(
                "latent wavetable has width {}, but the surface expects {}",
                self.control_dim,
                surface.control_dim()
            )));
        }
        let controls = self.scan_controls(phases)?;
        surface.project_path(&controls)
    }

    fn scan_phase(&self, phase: f32, out: &mut Vec<f32>) -> Result<()> {
        if self.control_dim == 0 {
            return Ok(());
        }
        if self.points == 1 {
            out.extend_from_slice(&self.values[..self.control_dim]);
            return Ok(());
        }

        let scaled = phase.rem_euclid(1.0) as f64 * self.points as f64;
        let lo = (scaled.floor() as usize).min(self.points - 1);
        let hi = (lo + 1) % self.points;
        let frac = scaled - lo as f64;
        let lo_offset = lo * self.control_dim;
        let hi_offset = hi * self.control_dim;

        for dim in 0..self.control_dim {
            let a = self.values[lo_offset + dim] as f64;
            let b = self.values[hi_offset + dim] as f64;
            out.push(f64_to_f32(
                a + (b - a) * frac,
                format!("latent wavetable coordinate {dim}").as_str(),
            )?);
        }
        Ok(())
    }
}

fn validate_surface(mean: &[f32], axes: &[Vec<f32>], axis_gains: &[f32]) -> Result<()> {
    if mean.is_empty() {
        return Err(Error::validation(
            "latent control surface needs a non-empty mean vector",
        ));
    }
    for (dim, value) in mean.iter().enumerate() {
        if !value.is_finite() {
            return Err(Error::validation(format!(
                "latent control surface mean coordinate {dim} must be finite"
            )));
        }
    }
    if axes.len() != axis_gains.len() {
        return Err(Error::validation(format!(
            "latent control surface has {} axes but {} gains",
            axes.len(),
            axis_gains.len()
        )));
    }
    for (axis, (component, gain)) in axes.iter().zip(axis_gains).enumerate() {
        if component.len() != mean.len() {
            return Err(Error::validation(format!(
                "latent control surface axis {axis} has width {}, expected {}",
                component.len(),
                mean.len()
            )));
        }
        if !gain.is_finite() || *gain <= 0.0 {
            return Err(Error::validation(format!(
                "latent control surface axis gain {axis} must be finite and positive"
            )));
        }
        let mut squared_norm = 0.0f64;
        for (dim, value) in component.iter().enumerate() {
            if !value.is_finite() {
                return Err(Error::validation(format!(
                    "latent control surface axis {axis} coordinate {dim} must be finite"
                )));
            }
            squared_norm += (*value as f64) * (*value as f64);
        }
        if squared_norm == 0.0 {
            return Err(Error::validation(format!(
                "latent control surface axis {axis} must be non-zero"
            )));
        }
    }
    Ok(())
}

fn matrix_shape(shape: &[usize], label: &str) -> Result<(usize, usize)> {
    match shape {
        [rows, cols] => Ok((*rows, *cols)),
        _ => Err(Error::validation(format!(
            "{label} must have shape [frames, dim], got {shape:?}"
        ))),
    }
}

fn checked_matrix_len(rows: usize, cols: usize, label: &str) -> Result<usize> {
    rows.checked_mul(cols)
        .ok_or_else(|| Error::validation(format!("{label} shape [{rows}, {cols}] overflows usize")))
}

fn convert_f64_slice(values: &[f64], label: &str) -> Result<Vec<f32>> {
    values
        .iter()
        .enumerate()
        .map(|(idx, value)| f64_to_f32(*value, format!("{label} coordinate {idx}").as_str()))
        .collect()
}

fn f64_to_f32(value: f64, label: &str) -> Result<f32> {
    if !value.is_finite() || value < f32::MIN as f64 || value > f32::MAX as f64 {
        return Err(Error::validation(format!(
            "{label} must be finite and representable as f32"
        )));
    }
    Ok(value as f32)
}

#[cfg(test)]
mod tests;
