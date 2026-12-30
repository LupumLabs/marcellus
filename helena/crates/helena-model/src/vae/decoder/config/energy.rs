use helena::{Error, Result};
use serde::{Deserialize, Serialize};

const MAX_ENERGY_GAIN: f64 = 16.0;

/// Optional latent-conditioned output-energy envelope.
///
/// `Disabled` preserves the decoder's previous waveform. `PerChannel` reserves one
/// frame-rate head row per output channel and maps logits through
/// `exp(tanh(logit) * ln(max_gain))`, yielding a positive multiplier in
/// `[1 / max_gain, max_gain]` with `0 -> 1`. The envelope is applied after carrier
/// and fine-detail rendering, so output energy has an explicit latent-conditioned
/// path without adding temporal state or changing the additive stratum contract.
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
pub enum DecoderEnergyEnvelopeConfig {
    /// No output-energy envelope.
    #[default]
    Disabled,
    /// One bounded positive gain envelope per output channel.
    PerChannel {
        /// Output channel count; must equal the synth's channel count.
        channels: usize,
        /// Symmetric gain range: output multiplier is in `[1 / max_gain, max_gain]`.
        max_gain: f64,
    },
}

impl DecoderEnergyEnvelopeConfig {
    /// Disabled output-energy envelope.
    pub const fn disabled() -> Self {
        Self::Disabled
    }

    /// Per-channel output-energy envelope.
    pub const fn per_channel(channels: usize, max_gain: f64) -> Self {
        Self::PerChannel { channels, max_gain }
    }

    /// Whether the envelope branch is disabled.
    pub const fn is_disabled(self) -> bool {
        matches!(self, Self::Disabled)
    }

    /// Extra head channels required by this branch.
    pub const fn head_channels(self) -> usize {
        match self {
            Self::Disabled => 0,
            Self::PerChannel { channels, .. } => channels,
        }
    }

    pub(super) fn checked_head_channels(self) -> Option<usize> {
        match self {
            Self::Disabled => Some(0),
            Self::PerChannel { channels, .. } => Some(channels),
        }
    }

    /// Check the branch's local invariants. Cross-boundary matching against the
    /// synth lives in [`VaeConfig`](super::super::super::VaeConfig).
    pub fn validate(self) -> Result<()> {
        match self {
            Self::Disabled => Ok(()),
            Self::PerChannel { channels, max_gain } => {
                if channels == 0 {
                    return Err(Error::validation(
                        "energy_envelope per_channel needs positive channels",
                    ));
                }
                if !max_gain.is_finite() || max_gain <= 1.0 || max_gain > MAX_ENERGY_GAIN {
                    return Err(Error::validation(format!(
                        "energy_envelope per_channel max_gain must be finite and in (1, {MAX_ENERGY_GAIN}]"
                    )));
                }
                Ok(())
            }
        }
    }
}
