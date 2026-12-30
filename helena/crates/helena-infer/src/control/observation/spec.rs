use std::num::NonZeroUsize;

use helena::{Samples, TimeBase};

use super::{
    ControlObservationError, ControlObservationResource, ObservationWindow,
    SignedDescriptorResponse, WindowObservation,
};

/// Explicit ceilings for this harness's stored metadata, PCM, and descriptor payloads.
///
/// PCM storage is one window of interleaved scalars. Descriptor storage includes
/// all observations and signed response vectors. Runtime limits separately bound
/// decoder work and buffers. Descriptor-internal allocation/work, allocator
/// overhead, and caller-owned request allocation peaks are outside this policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ControlObservationLimits {
    max_windows: usize,
    max_window_pcm_scalars: usize,
    max_retained_descriptor_scalars: usize,
}

impl ControlObservationLimits {
    /// Validate host allocation arithmetic without allocating.
    pub fn new(
        max_windows: usize,
        max_window_pcm_scalars: usize,
        max_retained_descriptor_scalars: usize,
    ) -> Result<Self, ControlObservationError> {
        if max_windows == 0 {
            return Err(ControlObservationError::InvalidLimit {
                resource: ControlObservationResource::Windows,
            });
        }
        allocation_limit::<ObservationWindow>(max_windows, ControlObservationResource::Windows)?;
        allocation_limit::<WindowObservation>(max_windows, ControlObservationResource::Windows)?;
        allocation_limit::<SignedDescriptorResponse>(
            max_windows,
            ControlObservationResource::Windows,
        )?;
        allocation_limit::<f32>(
            max_window_pcm_scalars,
            ControlObservationResource::WindowPcmScalars,
        )?;
        allocation_limit::<f64>(
            max_retained_descriptor_scalars,
            ControlObservationResource::DescriptorScalars,
        )?;
        Ok(Self {
            max_windows,
            max_window_pcm_scalars,
            max_retained_descriptor_scalars,
        })
    }

    /// Maximum baseline-plus-response window count.
    pub const fn max_windows(self) -> usize {
        self.max_windows
    }

    /// Maximum interleaved scalar count in the current PCM window.
    pub const fn max_window_pcm_scalars(self) -> usize {
        self.max_window_pcm_scalars
    }

    /// Maximum scalar count across retained descriptors and signed deltas.
    pub const fn max_retained_descriptor_scalars(self) -> usize {
        self.max_retained_descriptor_scalars
    }
}

/// A bounded schedule of complete windows with one preceding baseline.
///
/// Absolute starts encode the caller's alignment and warm-up choice; the harness
/// supplies neither a warm-up duration nor acoustic acceptance thresholds.
#[derive(Debug)]
pub struct ControlObservationSpec {
    source_clock: TimeBase,
    windows: Box<[ObservationWindow]>,
    descriptor_dim: NonZeroUsize,
    minimum_window_samples: Samples,
    limits: ControlObservationLimits,
}

impl ControlObservationSpec {
    /// Check one baseline and at least one later, nonoverlapping response window.
    /// Retained request storage discards the caller's excess vector capacity.
    pub fn new(
        source_clock: TimeBase,
        baseline: ObservationWindow,
        response_windows: Vec<ObservationWindow>,
        descriptor_dim: NonZeroUsize,
        minimum_window_samples: Samples,
        limits: ControlObservationLimits,
    ) -> Result<Self, ControlObservationError> {
        if response_windows.is_empty() {
            return Err(ControlObservationError::MissingResponseWindows);
        }
        if minimum_window_samples.get() == 0 {
            return Err(ControlObservationError::InvalidMinimumDuration);
        }
        let count = response_windows.len().checked_add(1).ok_or(
            ControlObservationError::ResourceOverflow {
                resource: ControlObservationResource::Windows,
            },
        )?;
        require_limit(
            ControlObservationResource::Windows,
            count,
            limits.max_windows,
        )?;
        let descriptor_scalars = count
            .checked_mul(descriptor_dim.get())
            .and_then(|observations| {
                response_windows
                    .len()
                    .checked_mul(descriptor_dim.get())
                    .and_then(|responses| observations.checked_add(responses))
            })
            .ok_or(ControlObservationError::ResourceOverflow {
                resource: ControlObservationResource::DescriptorScalars,
            })?;
        require_limit(
            ControlObservationResource::DescriptorScalars,
            descriptor_scalars,
            limits.max_retained_descriptor_scalars,
        )?;
        let mut previous_end = None;
        for (index, window) in std::iter::once(&baseline)
            .chain(&response_windows)
            .enumerate()
        {
            if window.rate() != source_clock.sample_rate() {
                return Err(ControlObservationError::WindowRate {
                    index,
                    expected: source_clock.sample_rate(),
                    actual: window.rate(),
                });
            }
            if window.frames().get() < minimum_window_samples.get() {
                return Err(ControlObservationError::InsufficientDuration {
                    index,
                    frames: window.frames(),
                    minimum: minimum_window_samples,
                });
            }
            if let Some(end) = previous_end
                && window.start() < end
            {
                return Err(ControlObservationError::WindowOrder {
                    index,
                    previous_end: end,
                    actual_start: window.start(),
                });
            }
            let frames = usize::try_from(window.frames().get()).map_err(|_| {
                ControlObservationError::ResourceOverflow {
                    resource: ControlObservationResource::WindowPcmScalars,
                }
            })?;
            // Every supported layout has at least one channel. Exact layout
            // multiplication is checked against the actual codec before opening.
            require_limit(
                ControlObservationResource::WindowPcmScalars,
                frames,
                limits.max_window_pcm_scalars,
            )?;
            previous_end = Some(window.end());
        }
        let mut windows = Vec::with_capacity(count);
        windows.push(baseline);
        windows.extend(response_windows);
        Ok(Self {
            source_clock,
            windows: windows.into_boxed_slice(),
            descriptor_dim,
            minimum_window_samples,
            limits,
        })
    }

    /// Exact latent clock of the measured control performance.
    pub const fn source_clock(&self) -> TimeBase {
        self.source_clock
    }

    /// The baseline followed by ordered response windows.
    pub fn windows(&self) -> &[ObservationWindow] {
        &self.windows
    }

    /// Caller-declared descriptor width, checked after every callback.
    pub const fn descriptor_dim(&self) -> NonZeroUsize {
        self.descriptor_dim
    }

    /// Caller-selected minimum complete-window duration, in samples per channel.
    pub const fn minimum_window_samples(&self) -> Samples {
        self.minimum_window_samples
    }

    /// The explicit retained-buffer policy.
    pub const fn limits(&self) -> ControlObservationLimits {
        self.limits
    }
}

fn allocation_limit<T>(
    maximum: usize,
    resource: ControlObservationResource,
) -> Result<(), ControlObservationError> {
    if maximum
        .checked_mul(std::mem::size_of::<T>())
        .is_none_or(|bytes| bytes > isize::MAX as usize)
    {
        return Err(ControlObservationError::InvalidLimit { resource });
    }
    Ok(())
}

pub(super) fn require_limit(
    resource: ControlObservationResource,
    actual: usize,
    maximum: usize,
) -> Result<(), ControlObservationError> {
    if actual > maximum {
        return Err(ControlObservationError::ResourceLimit {
            resource,
            actual,
            maximum,
        });
    }
    Ok(())
}
