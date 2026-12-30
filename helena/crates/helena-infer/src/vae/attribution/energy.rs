use helena::{Error, Result};

/// Per-window output-energy envelope summary.
#[derive(Clone, Debug, PartialEq)]
pub struct VaeEnergyEnvelopeStats {
    frames: usize,
    channels: Vec<VaeEnergyEnvelopeChannelStats>,
}

impl VaeEnergyEnvelopeStats {
    pub(super) fn new(frames: usize, channels: Vec<VaeEnergyEnvelopeChannelStats>) -> Result<Self> {
        if frames == 0 {
            return Err(Error::validation(
                "VAE energy envelope attribution needs at least one frame",
            ));
        }
        if channels.is_empty() {
            return Err(Error::validation(
                "VAE energy envelope attribution needs at least one channel",
            ));
        }
        Ok(Self { frames, channels })
    }

    /// Frame-rate gain frames summarized per channel.
    pub fn frames(&self) -> usize {
        self.frames
    }

    /// Channel summaries, in output-channel order.
    pub fn channels(&self) -> &[VaeEnergyEnvelopeChannelStats] {
        &self.channels
    }
}

/// Summary statistics for one output-energy envelope channel.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct VaeEnergyEnvelopeChannelStats {
    channel: usize,
    min: f64,
    mean: f64,
    max: f64,
}

impl VaeEnergyEnvelopeChannelStats {
    pub(super) fn new(channel: usize, min: f64, mean: f64, max: f64) -> Result<Self> {
        if !(min.is_finite() && mean.is_finite() && max.is_finite()) {
            return Err(Error::validation(format!(
                "VAE energy envelope channel {channel} emitted non-finite gain stats"
            )));
        }
        if min <= 0.0 || mean <= 0.0 || max <= 0.0 || min > mean || mean > max {
            return Err(Error::validation(format!(
                "VAE energy envelope channel {channel} emitted invalid gain stats"
            )));
        }
        Ok(Self {
            channel,
            min,
            mean,
            max,
        })
    }

    /// Output channel index.
    pub fn channel(&self) -> usize {
        self.channel
    }

    /// Minimum gain over the window.
    pub fn min(&self) -> f64 {
        self.min
    }

    /// Mean gain over the window.
    pub fn mean(&self) -> f64 {
        self.mean
    }

    /// Maximum gain over the window.
    pub fn max(&self) -> f64 {
        self.max
    }
}
