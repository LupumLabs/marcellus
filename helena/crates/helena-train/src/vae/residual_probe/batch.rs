use helena::{Error, Result};

use crate::trainer::{PoolMetrics, TrainingBatchSource};

/// Frozen latent, carrier render, and waveform target for one residual-probe step.
///
/// Latents are channel-major `[latent_dim, latent_frames]`; waveforms use the
/// repository's interleaved PCM convention. The batch owns no encoder or carrier
/// capability, so a probe trainer cannot update either by construction.
#[derive(Clone, Debug)]
pub struct ResidualProbeBatch {
    latent_dim: usize,
    latent_frames: usize,
    latent: Vec<f32>,
    channels: u16,
    carrier: Vec<f32>,
    target: Vec<f32>,
    source: Option<TrainingBatchSource>,
}

impl ResidualProbeBatch {
    /// Validate one frozen probe example.
    pub fn new(
        latent_dim: usize,
        latent_frames: usize,
        latent: Vec<f32>,
        channels: u16,
        carrier: Vec<f32>,
        target: Vec<f32>,
    ) -> Result<Self> {
        if latent_dim == 0 || latent_frames == 0 || channels == 0 {
            return Err(Error::validation(
                "a residual probe batch needs positive latent_dim, latent_frames, and channels",
            ));
        }
        let expected_latent = latent_dim
            .checked_mul(latent_frames)
            .ok_or_else(|| Error::validation("residual probe latent shape overflows usize"))?;
        if latent.len() != expected_latent {
            return Err(Error::validation(format!(
                "residual probe latent has {} values, expected {expected_latent}",
                latent.len()
            )));
        }
        if target.is_empty()
            || target.len() != carrier.len()
            || !target.len().is_multiple_of(channels as usize)
        {
            return Err(Error::validation(format!(
                "residual probe carrier and target must be equal, non-empty whole-frame waveforms for {channels} channel(s)"
            )));
        }
        if let Some(index) = latent
            .iter()
            .chain(&carrier)
            .chain(&target)
            .position(|value| !value.is_finite())
        {
            return Err(Error::validation(format!(
                "residual probe batch contains a non-finite value at combined index {index}"
            )));
        }
        Ok(Self {
            latent_dim,
            latent_frames,
            latent,
            channels,
            carrier,
            target,
            source: None,
        })
    }

    /// Latent width.
    pub const fn latent_dim(&self) -> usize {
        self.latent_dim
    }

    /// Latent frame count.
    pub const fn latent_frames(&self) -> usize {
        self.latent_frames
    }

    /// Waveform channel count.
    pub const fn channels(&self) -> u16 {
        self.channels
    }

    /// Waveform samples per channel.
    pub fn samples_per_channel(&self) -> usize {
        self.target.len() / self.channels as usize
    }

    /// Frozen channel-major latent values.
    pub fn latent(&self) -> &[f32] {
        &self.latent
    }

    /// Frozen carrier waveform in interleaved order.
    pub fn carrier(&self) -> &[f32] {
        &self.carrier
    }

    /// Target waveform in interleaved order.
    pub fn target(&self) -> &[f32] {
        &self.target
    }

    /// Attach source coordinates used by the generic trainer's progress report.
    pub fn with_source(mut self, source: TrainingBatchSource) -> Self {
        self.source = Some(source);
        self
    }

    pub(super) fn channel_major(samples: &[f32], channels: usize) -> Vec<f32> {
        let frames = samples.len() / channels;
        let mut output = Vec::with_capacity(samples.len());
        for channel in 0..channels {
            for frame in 0..frames {
                output.push(samples[frame * channels + channel]);
            }
        }
        output
    }
}

impl PoolMetrics for ResidualProbeBatch {
    fn batch_source(&self) -> Option<TrainingBatchSource> {
        self.source
    }
}
