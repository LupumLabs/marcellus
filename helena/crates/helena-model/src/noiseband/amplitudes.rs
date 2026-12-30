use burn::prelude::*;
use helena::{Error, Result};

/// The `[batch, channels × bands, frames]` per-channel, per-band amplitude
/// envelope at the decoder→synth boundary, owning its layout facts.
///
/// Rows are channel-major. Keeping the split with the tensor distinguishes, for
/// example, stereo with four bands from mono with eight bands.
#[derive(Clone, Debug)]
pub struct BandedAmplitudes {
    /// `[batch, channels * bands, frames]`, row-major `(channel, band)`.
    tensor: Tensor<3>,
    channels: usize,
    bands: usize,
}

impl BandedAmplitudes {
    pub(super) fn new(tensor: Tensor<3>, channels: usize, bands: usize) -> Result<Self> {
        let [batch, rows, frames] = tensor.dims();
        if rows != channels * bands {
            return Err(Error::shape(
                vec![batch, channels * bands, frames],
                tensor.dims().to_vec(),
            ));
        }
        if batch == 0 || frames == 0 {
            return Err(Error::validation(
                "band amplitudes require a nonempty batch and at least one frame",
            ));
        }
        Ok(Self {
            tensor,
            channels,
            bands,
        })
    }

    /// Output channel count.
    pub fn channels(&self) -> usize {
        self.channels
    }

    /// Frequency bands per output channel.
    pub fn bands(&self) -> usize {
        self.bands
    }

    /// Amplitude frames (the control-rate length).
    pub fn frames(&self) -> usize {
        self.tensor.dims()[2]
    }

    /// The raw `[batch, channels · bands, frames]` amplitude tensor.
    pub fn tensor(&self) -> &Tensor<3> {
        &self.tensor
    }

    /// Split a sample-rate `[batch, channels · bands, samples]` tensor (the
    /// upsampled envelope × noise) into `[batch, channels, bands, samples]` using
    /// *this* newtype's `(channels, bands)` layout, so the reshape that separates
    /// channels from bands lives in exactly one place. The row-major reshape peels
    /// `channels · bands` into `(channels, bands)`, matching the head's emission
    /// order, so summing over the band axis sums within each channel.
    pub(crate) fn split_channel_bands(&self, sample_rate_rows: Tensor<3>) -> Tensor<4> {
        let [batch, rows, samples] = sample_rate_rows.dims();
        debug_assert_eq!(rows, self.channels * self.bands);
        sample_rate_rows.reshape([batch, self.channels, self.bands, samples])
    }
}
