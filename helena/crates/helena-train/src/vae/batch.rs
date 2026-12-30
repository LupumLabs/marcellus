use helena::{Error, Result};
use helena_model::VaeFrameConditioning;

use crate::trainer::{PoolMetrics, TrainingBatchSource};

/// One self-supervised VAE training example: a single waveform clip.
///
/// The VAE reconstructs its input, so a batch carries just the clip; the encoder input
/// and reconstruction target are the same interleaved samples. Optional decoder
/// conditioning is derived from the clip, not stored as a second payload.
#[derive(Clone, Debug)]
pub struct WaveformBatch {
    channels: u16,
    samples: Vec<f32>,
    source: Option<TrainingBatchSource>,
}

impl WaveformBatch {
    /// A clip from interleaved PCM samples.
    ///
    /// Rejects a zero channel count, an empty clip, or a partial trailing frame. The
    /// stride-alignment the reconstruction needs is checked by [`super::VaeTrainer`].
    pub fn new(channels: u16, samples: Vec<f32>) -> Result<Self> {
        if channels == 0 {
            return Err(Error::validation(
                "a VAE training clip needs at least one channel",
            ));
        }
        if samples.is_empty() {
            return Err(Error::validation(
                "a VAE training clip needs at least one sample",
            ));
        }
        if !samples.len().is_multiple_of(channels as usize) {
            return Err(Error::validation(format!(
                "VAE training clip has {} interleaved samples, not a whole number of \
                 {channels}-channel frames",
                samples.len()
            )));
        }
        Ok(Self {
            channels,
            samples,
            source: None,
        })
    }

    /// Convenience constructor for mono tests and synthetic fixtures.
    pub fn mono(samples: Vec<f32>) -> Result<Self> {
        Self::new(1, samples)
    }

    /// Channel count.
    pub fn channels(&self) -> u16 {
        self.channels
    }

    /// Frames per channel.
    pub fn frames(&self) -> usize {
        self.samples.len() / self.channels as usize
    }

    /// The clip's interleaved samples.
    pub fn samples(&self) -> &[f32] {
        &self.samples
    }

    /// Source coordinates for a batch assembled from a manifest window.
    pub fn source(&self) -> Option<TrainingBatchSource> {
        self.source
    }

    pub(crate) fn with_source(mut self, source: TrainingBatchSource) -> Self {
        self.source = Some(source);
        self
    }

    /// Channel-major samples for Burn tensors shaped `[1, channels, frames]`.
    pub(crate) fn channel_major_samples(&self) -> Vec<f32> {
        let channels = self.channels as usize;
        let frames = self.frames();
        let mut out = Vec::with_capacity(self.samples.len());
        for channel in 0..channels {
            for frame in 0..frames {
                out.push(self.samples[frame * channels + channel]);
            }
        }
        out
    }

    pub(crate) fn frame_energy_conditioning(
        &self,
        samples_per_frame: usize,
    ) -> Result<VaeFrameConditioning> {
        VaeFrameConditioning::frame_energy(self.channels as usize, &self.samples, samples_per_frame)
    }
}

impl PoolMetrics for WaveformBatch {
    fn batch_source(&self) -> Option<TrainingBatchSource> {
        self.source
    }
}
