//! Admission and unchanged-push diagnostics.

use std::time::Duration;

use helena::{FramePosition, FrameSpanError, Frames, Samples, TimeBase};

use super::ControlRuntimeResource;
use crate::control::{ControlCueError, ControlTrajectoryError};
use crate::vae::VaePushRefusal;

/// A trajectory-to-VAE composition rejected before any stream cache is created.
#[derive(Debug, thiserror::Error)]
pub enum ControlRuntimeError {
    /// A resource ceiling is zero where positivity is required or cannot fit.
    #[error("invalid {resource} limit")]
    InvalidLimit {
        /// Ceiling whose representation is invalid.
        resource: ControlRuntimeResource,
    },
    /// Algorithmic latency must have a positive ceiling.
    #[error("control runtime algorithmic latency limit must be positive")]
    InvalidLatencyLimit,
    /// The model would require unsupported conditioning or prefix recomputation.
    #[error("cached control runtime does not support {feature}")]
    UnsupportedModel {
        /// Model feature that prevents this cached, unconditioned path.
        feature: &'static str,
    },
    /// A fresh acoustic decoder begins at its own zero position.
    #[error("control runtime requires frame origin zero, received {actual:?}")]
    Origin {
        /// Supplied trajectory origin.
        actual: FramePosition,
    },
    /// The trajectory and model must agree representationally on their clock.
    #[error("control trajectory clock {trajectory} differs from decoder clock {decoder}")]
    ClockMismatch {
        /// Trajectory clock.
        trajectory: TimeBase,
        /// Decoder clock.
        decoder: TimeBase,
    },
    /// The trajectory must provide every exposed control coordinate.
    #[error("control trajectory width {trajectory} differs from surface width {surface}")]
    ControlWidth {
        /// Coordinates per trajectory frame.
        trajectory: usize,
        /// Coordinates expected by the surface.
        surface: usize,
    },
    /// Projection must produce exactly the model's latent width.
    #[error("projected latent width {surface} differs from model width {model}")]
    LatentWidth {
        /// Projected latent width.
        surface: usize,
        /// Width consumed by the VAE.
        model: usize,
    },
    /// A finite run must consist of whole configured blocks.
    #[error("control duration {frames} is not a whole number of {block} blocks")]
    PartialBlock {
        /// Supplied trajectory duration.
        frames: Frames,
        /// Decoder block size.
        block: Frames,
    },
    /// Checked geometry does not fit a host allocation or decoder counter.
    #[error("{resource} count overflows")]
    ResourceOverflow {
        /// Counter or allocation whose arithmetic overflowed.
        resource: ControlRuntimeResource,
    },
    /// A counted input or output exceeds its explicit ceiling.
    #[error("{resource} count {actual} exceeds limit {maximum}")]
    ResourceLimit {
        /// Resource being counted.
        resource: ControlRuntimeResource,
        /// Required count.
        actual: u64,
        /// Caller-selected ceiling.
        maximum: u64,
    },
    /// The exact block-plus-lookahead duration exceeds the latency ceiling.
    #[error("algorithmic latency of {samples} at {sample_rate} exceeds {maximum:?}")]
    LatencyLimit {
        /// Exact sample count covered by block plus lookahead.
        samples: Samples,
        /// Sample rate used to interpret that count.
        sample_rate: helena::SampleRate,
        /// Caller-selected ceiling.
        maximum: Duration,
    },
    /// The trajectory's own render budget cannot supply a decoder block.
    #[error("trajectory cannot supply a control block: {0}")]
    Trajectory(#[from] ControlTrajectoryError),
}

impl From<ControlRuntimeError> for helena::Error {
    fn from(reason: ControlRuntimeError) -> Self {
        match reason {
            ControlRuntimeError::ClockMismatch {
                trajectory,
                decoder,
            } => Self::ClockMismatch {
                left: trajectory,
                right: decoder,
            },
            ControlRuntimeError::UnsupportedModel { .. } => Self::Unsupported(reason.to_string()),
            _ => Self::validation(reason),
        }
    }
}

/// A guarded control composition rejected before creating a decoder cache.
#[derive(Debug, thiserror::Error)]
pub enum GuardedControlError {
    /// The unedited trajectory could not be admitted.
    #[error("release trajectory admission failed: {0}")]
    Release(#[source] ControlRuntimeError),
    /// The trigger-relative trajectory could not be admitted.
    #[error("edit trajectory admission failed: {0}")]
    Edit(#[source] ControlRuntimeError),
    /// The cue is incompatible with the admitted decoder run.
    #[error(transparent)]
    Cue(#[from] ControlCueError),
    /// The edit must cover the remaining run even if the first window qualifies.
    #[error("edit spans {actual} frames but the earliest cue requires {required}")]
    EditTooShort {
        /// Remaining duration at the earliest selectable cut.
        required: Frames,
        /// Duration supplied by the edit trajectory.
        actual: Frames,
    },
}

/// A rejected push that returns the entire owner unchanged.
#[derive(Debug, thiserror::Error)]
pub enum ControlPushRefusal {
    /// All admitted input frames were already consumed; finish can still drain.
    #[error("control trajectory is exhausted at {position:?}")]
    Exhausted {
        /// Exclusive end of the admitted trajectory.
        position: FramePosition,
    },
    /// Numeric preparation refused before decoder execution.
    #[error(transparent)]
    FrameSpan(#[from] FrameSpanError),
    /// The immutable trajectory could not render the next block.
    #[error("control rendering refused: {0}")]
    Trajectory(#[from] ControlTrajectoryError),
    /// Projection could not produce a finite latent block.
    #[error("control projection refused: {0}")]
    Projection(#[source] helena::Error),
    /// The decoder refused before changing any cache or acoustic state.
    #[error("control decoder refused: {0}")]
    Decoder(#[from] VaePushRefusal),
}

impl From<ControlPushRefusal> for helena::Error {
    fn from(reason: ControlPushRefusal) -> Self {
        match reason {
            ControlPushRefusal::Projection(cause) => cause,
            ControlPushRefusal::Decoder(cause) => cause.into(),
            _ => Self::validation(reason),
        }
    }
}
