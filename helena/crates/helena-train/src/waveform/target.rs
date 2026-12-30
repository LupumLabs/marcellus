use burn::tensor::{Device, Tensor, TensorData};
use helena::{Error, Result};

use crate::trainer::PoolMetrics;
use crate::vae::WaveformBatch;

use super::{WaveformAutoDecoderFrameContext, WaveformMlpFrameContext};

/// A waveform target validated once at the optimization boundary.
#[derive(Clone, Debug)]
pub struct WaveformMlpTarget {
    channels: u16,
    samples: Vec<f32>,
    frame_context: WaveformMlpFrameContext,
}

impl WaveformMlpTarget {
    /// Validate channel shape and finiteness before training.
    pub fn new(batch: &WaveformBatch, expected_channels: usize) -> Result<Self> {
        Self::new_with_frame_context(
            batch,
            expected_channels,
            WaveformMlpFrameContext::global(batch.frames())?,
        )
    }

    /// Validate channel shape, finiteness, and frame-coordinate coverage.
    pub fn new_with_frame_context(
        batch: &WaveformBatch,
        expected_channels: usize,
        frame_context: WaveformMlpFrameContext,
    ) -> Result<Self> {
        let channels = usize::from(batch.channels());
        if channels != expected_channels {
            return Err(Error::validation(format!(
                "waveform_mlp training clip has {channels} channel(s), but the model expects {expected_channels}"
            )));
        }
        if frame_context.frames() != batch.frames() {
            return Err(Error::validation(format!(
                "waveform_mlp frame context has {} frame(s), but the training clip has {}",
                frame_context.frames(),
                batch.frames()
            )));
        }
        if let Some(pos) = batch
            .samples()
            .iter()
            .position(|sample| !sample.is_finite())
        {
            return Err(Error::validation(format!(
                "waveform_mlp training clip contains a non-finite sample at index {pos}"
            )));
        }
        Ok(Self {
            channels: batch.channels(),
            samples: batch.samples().to_vec(),
            frame_context,
        })
    }

    /// Target channel count.
    pub fn channels(&self) -> u16 {
        self.channels
    }

    /// Frames per channel.
    pub fn frames(&self) -> usize {
        self.samples.len() / usize::from(self.channels)
    }

    /// Interleaved target samples.
    pub fn samples(&self) -> &[f32] {
        &self.samples
    }

    /// Frame coordinate context used to build model inputs.
    pub fn frame_context(&self) -> &WaveformMlpFrameContext {
        &self.frame_context
    }

    pub(super) fn full_tensor(&self, device: &Device) -> Tensor<2> {
        Tensor::<2>::from_data(
            TensorData::new(
                self.samples.clone(),
                [self.frames(), usize::from(self.channels)],
            ),
            device,
        )
    }

    pub(super) fn sampled_tensor(
        &self,
        frame_indices: &[usize],
        device: &Device,
    ) -> Result<Tensor<2>> {
        if frame_indices.is_empty() {
            return Err(Error::validation(
                "waveform_mlp sampled frame batch must not be empty",
            ));
        }
        let channels = usize::from(self.channels);
        let mut values = Vec::with_capacity(frame_indices.len() * channels);
        for &frame in frame_indices {
            if frame >= self.frames() {
                return Err(Error::validation(format!(
                    "waveform_mlp sampled frame index {frame} exceeds target frame count {}",
                    self.frames()
                )));
            }
            let start = frame
                .checked_mul(channels)
                .ok_or_else(|| Error::validation("waveform_mlp sample offset overflows usize"))?;
            values.extend_from_slice(&self.samples[start..start + channels]);
        }
        Ok(Tensor::<2>::from_data(
            TensorData::new(values, [frame_indices.len(), channels]),
            device,
        ))
    }
}

impl PoolMetrics for WaveformMlpTarget {}

/// A waveform target for auto-decoder training or latent-only fitting.
#[derive(Clone, Debug)]
pub struct WaveformAutoDecoderTarget {
    channels: u16,
    samples: Vec<f32>,
    frame_context: WaveformAutoDecoderFrameContext,
}

impl WaveformAutoDecoderTarget {
    /// Validate channel shape, finite samples, and frame-context coverage.
    pub fn new(
        batch: &WaveformBatch,
        expected_channels: usize,
        frame_context: WaveformAutoDecoderFrameContext,
    ) -> Result<Self> {
        let channels = usize::from(batch.channels());
        if channels != expected_channels {
            return Err(Error::validation(format!(
                "waveform_auto_decoder training clip has {channels} channel(s), but the model expects {expected_channels}"
            )));
        }
        if frame_context.frames() != batch.frames() {
            return Err(Error::validation(format!(
                "waveform_auto_decoder frame context has {} frame(s), but the training clip has {}",
                frame_context.frames(),
                batch.frames()
            )));
        }
        if let Some(pos) = batch
            .samples()
            .iter()
            .position(|sample| !sample.is_finite())
        {
            return Err(Error::validation(format!(
                "waveform_auto_decoder training clip contains a non-finite sample at index {pos}"
            )));
        }
        Ok(Self {
            channels: batch.channels(),
            samples: batch.samples().to_vec(),
            frame_context,
        })
    }

    /// Target channel count.
    pub fn channels(&self) -> u16 {
        self.channels
    }

    /// Frames per channel.
    pub fn frames(&self) -> usize {
        self.samples.len() / usize::from(self.channels)
    }

    /// Frame coordinate and latent-index context.
    pub fn frame_context(&self) -> &WaveformAutoDecoderFrameContext {
        &self.frame_context
    }

    pub(super) fn full_tensor(&self, device: &Device) -> Tensor<2> {
        Tensor::<2>::from_data(
            TensorData::new(
                self.samples.clone(),
                [self.frames(), usize::from(self.channels)],
            ),
            device,
        )
    }

    pub(super) fn sampled_tensor(
        &self,
        frame_indices: &[usize],
        device: &Device,
    ) -> Result<Tensor<2>> {
        if frame_indices.is_empty() {
            return Err(Error::validation(
                "waveform_auto_decoder sampled frame batch must not be empty",
            ));
        }
        let channels = usize::from(self.channels);
        let mut values = Vec::with_capacity(frame_indices.len() * channels);
        for &frame in frame_indices {
            if frame >= self.frames() {
                return Err(Error::validation(format!(
                    "waveform_auto_decoder sampled frame index {frame} exceeds target frame count {}",
                    self.frames()
                )));
            }
            let start = frame.checked_mul(channels).ok_or_else(|| {
                Error::validation("waveform_auto_decoder sample offset overflows usize")
            })?;
            values.extend_from_slice(&self.samples[start..start + channels]);
        }
        Ok(Tensor::<2>::from_data(
            TensorData::new(values, [frame_indices.len(), channels]),
            device,
        ))
    }
}

impl PoolMetrics for WaveformAutoDecoderTarget {}
