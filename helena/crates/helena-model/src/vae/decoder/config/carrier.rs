use burn::prelude::*;
use burn::tensor::activation::sigmoid;
use helena::{Error, Result};
use serde::{Deserialize, Serialize};

const MAX_CARRIER_LEVEL: f64 = 1.0;

/// Activation applied to the direct carrier's final amplitude logits.
///
/// The choice is part of the self-describing [`super::DecoderConfig`] because it changes
/// the learned decoder function, not just training policy. `Linear` preserves the
/// original signed-amplitude behavior. `Sigmoid` turns the head into a bounded
/// positive envelope in `(0, 1)`, avoiding activation-time statistics and keeping
/// streamed and full forwards identical by construction.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum DecoderAmplitudeActivation {
    /// No activation; the head emits signed amplitudes.
    #[default]
    Linear,
    /// Bounded positive envelope, `sigmoid(logits)`.
    Sigmoid,
}

impl DecoderAmplitudeActivation {
    pub(in crate::vae::decoder) fn apply(self, logits: Tensor<3>) -> Tensor<3> {
        match self {
            Self::Linear => logits,
            Self::Sigmoid => sigmoid(logits),
        }
    }
}

/// How carrier amplitudes are represented by the decoder head.
///
/// `Direct` preserves the original one-logit-per-band parameterization and applies
/// [`DecoderAmplitudeActivation`]. `ShapeAndLevel` emits a nonnegative unit-L2 band
/// shape plus one signed bounded level per output channel. The signed level crosses
/// zero smoothly, so a zero logit is exact silence without introducing a dead
/// nonnegative gate. The shape owns relative band energy only; it cannot scale the
/// carrier independently of the bounded level.
#[derive(Clone, Copy, Debug, Default, PartialEq, Serialize, Deserialize)]
#[serde(tag = "type", rename_all = "snake_case", deny_unknown_fields)]
pub enum DecoderCarrierConfig {
    /// One independently activated logit per channel-band row.
    #[default]
    Direct,
    /// Unit-L2 nonnegative band shape times one bounded signed level per channel.
    ShapeAndLevel {
        /// Output channel count; must divide the decoder's amplitude width and
        /// equal the synth channel count at VAE composition.
        channels: usize,
        /// Maximum absolute per-channel level after the signed `tanh` gate.
        max_level: DecoderCarrierLevel,
    },
}

impl DecoderCarrierConfig {
    /// Original independently projected carrier amplitudes.
    pub const fn direct() -> Self {
        Self::Direct
    }

    /// Factorized carrier with normalized band shape and bounded channel level.
    pub const fn shape_and_level(channels: usize, max_level: DecoderCarrierLevel) -> Self {
        Self::ShapeAndLevel {
            channels,
            max_level,
        }
    }

    /// Output channels declared by a factorized carrier.
    pub const fn channels(self) -> Option<usize> {
        match self {
            Self::Direct => None,
            Self::ShapeAndLevel { channels, .. } => Some(channels),
        }
    }

    pub(super) fn head_channels(self, amplitude_channels: usize) -> usize {
        amplitude_channels.saturating_add(self.channels().unwrap_or(0))
    }

    pub(super) fn checked_head_channels(self, amplitude_channels: usize) -> Option<usize> {
        amplitude_channels.checked_add(self.channels().unwrap_or(0))
    }

    pub(super) fn validate(
        self,
        amplitude_channels: usize,
        amplitude_activation: DecoderAmplitudeActivation,
    ) -> Result<()> {
        match self {
            Self::Direct => Ok(()),
            Self::ShapeAndLevel { channels, .. } => {
                if channels == 0 {
                    return Err(Error::validation(
                        "shape_and_level carrier needs positive channels",
                    ));
                }
                if !amplitude_channels.is_multiple_of(channels) {
                    return Err(Error::validation(format!(
                        "shape_and_level carrier channels {channels} must divide decoder bands {amplitude_channels}"
                    )));
                }
                if amplitude_channels / channels < 2 {
                    return Err(Error::validation(
                        "shape_and_level carrier needs at least two bands per channel",
                    ));
                }
                if amplitude_activation != DecoderAmplitudeActivation::Linear {
                    return Err(Error::validation(
                        "shape_and_level carrier requires amplitude_activation = linear because it owns the carrier transform",
                    ));
                }
                self.checked_head_channels(amplitude_channels)
                    .ok_or_else(|| Error::validation("carrier head width overflows usize"))?;
                Ok(())
            }
        }
    }
}

/// Maximum absolute level of a shape-and-level carrier.
///
/// The carrier's channel-band amplitude vector has this value as an upper bound on
/// its L2 norm at every frame. Restricting the value to `(0, 1]` matches normalized
/// audio scale and prevents an untrusted config from constructing an unbounded
/// output-level policy.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "f64", into = "f64")]
pub struct DecoderCarrierLevel(f64);

impl DecoderCarrierLevel {
    /// Validate a maximum absolute carrier level in `(0, 1]`.
    pub fn new(max_level: f64) -> Result<Self> {
        if !max_level.is_finite() || max_level <= 0.0 || max_level > MAX_CARRIER_LEVEL {
            return Err(Error::validation(format!(
                "shape_and_level carrier max_level must be finite and in (0, {MAX_CARRIER_LEVEL}]"
            )));
        }
        Ok(Self(max_level))
    }

    /// Configured maximum absolute level.
    pub const fn get(self) -> f64 {
        self.0
    }
}

impl TryFrom<f64> for DecoderCarrierLevel {
    type Error = Error;

    fn try_from(value: f64) -> Result<Self> {
        Self::new(value)
    }
}

impl From<DecoderCarrierLevel> for f64 {
    fn from(value: DecoderCarrierLevel) -> Self {
        value.get()
    }
}
