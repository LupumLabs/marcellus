//! Explicit host-buffer and algorithmic-latency policy.

use std::time::Duration;

use helena::Frames;

use super::ControlRuntimeError;

/// A counted resource at the trajectory-to-decoder boundary.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ControlRuntimeResource {
    /// Latent frames accepted by one push.
    BlockFrames,
    /// Total latent frames admitted for this owner.
    HorizonFrames,
    /// Host control coordinates allocated for one push.
    ControlScalars,
    /// Host projected latents allocated for one push or upload.
    LatentScalars,
    /// Interleaved PCM scalars, including the synth's temporary held frame.
    OutputSamples,
    /// Decoder counters and streaming workspace geometry.
    DecoderCounter,
}

impl std::fmt::Display for ControlRuntimeResource {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::BlockFrames => "block frames",
            Self::HorizonFrames => "horizon frames",
            Self::ControlScalars => "control scalars per block",
            Self::LatentScalars => "latent scalars per block",
            Self::OutputSamples => "output samples per block",
            Self::DecoderCounter => "decoder counter",
        })
    }
}

/// Explicit admission ceilings for one cached control runtime.
///
/// Scalar limits bound individual host control, projected-latent, upload, and
/// PCM buffers. The output limit includes the extra amplitude frame synthesized
/// on a continuation push before narrowing its emission. Model activations,
/// fixed weights, and rolling caches use separate backend memory.
/// Algorithmic latency excludes compute and delivery time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ControlRuntimeLimits {
    max_block_frames: Frames,
    max_horizon_frames: Frames,
    max_control_scalars: usize,
    max_latent_scalars: usize,
    max_output_samples: usize,
    max_algorithmic_latency: Duration,
}

impl ControlRuntimeLimits {
    /// Validate resource ceilings without allocating or opening a decoder.
    ///
    /// Frame and latency ceilings must be positive. Scalar ceilings may be zero
    /// and must fit the byte arithmetic of a host `Vec<f32>`.
    pub fn new(
        max_block_frames: Frames,
        max_horizon_frames: Frames,
        max_control_scalars: usize,
        max_latent_scalars: usize,
        max_output_samples: usize,
        max_algorithmic_latency: Duration,
    ) -> Result<Self, ControlRuntimeError> {
        for (frames, resource) in [
            (max_block_frames, ControlRuntimeResource::BlockFrames),
            (max_horizon_frames, ControlRuntimeResource::HorizonFrames),
        ] {
            if frames.get() == 0 || usize::try_from(frames.get()).is_err() {
                return Err(ControlRuntimeError::InvalidLimit { resource });
            }
        }
        for (maximum, resource) in [
            (max_control_scalars, ControlRuntimeResource::ControlScalars),
            (max_latent_scalars, ControlRuntimeResource::LatentScalars),
            (max_output_samples, ControlRuntimeResource::OutputSamples),
        ] {
            if maximum
                .checked_mul(std::mem::size_of::<f32>())
                .is_none_or(|bytes| bytes > isize::MAX as usize)
            {
                return Err(ControlRuntimeError::InvalidLimit { resource });
            }
        }
        if max_algorithmic_latency.is_zero() {
            return Err(ControlRuntimeError::InvalidLatencyLimit);
        }
        Ok(Self {
            max_block_frames,
            max_horizon_frames,
            max_control_scalars,
            max_latent_scalars,
            max_output_samples,
            max_algorithmic_latency,
        })
    }

    /// Maximum latent frames consumed by one push.
    pub fn max_block_frames(self) -> Frames {
        self.max_block_frames
    }

    /// Maximum total latent frames admitted for this owner.
    pub fn max_horizon_frames(self) -> Frames {
        self.max_horizon_frames
    }

    /// Maximum control scalars in one rendered block.
    pub fn max_control_scalars(self) -> usize {
        self.max_control_scalars
    }

    /// Maximum latent scalars in one projected block or upload.
    pub fn max_latent_scalars(self) -> usize {
        self.max_latent_scalars
    }

    /// Maximum interleaved PCM scalars in a block, including temporary synthesis.
    pub fn max_output_samples(self) -> usize {
        self.max_output_samples
    }

    /// Maximum block-plus-lookahead latency on the exact decoder clock.
    pub fn max_algorithmic_latency(self) -> Duration {
        self.max_algorithmic_latency
    }
}
