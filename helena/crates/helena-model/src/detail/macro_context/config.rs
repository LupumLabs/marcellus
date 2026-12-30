use burn::tensor::Device;
use helena::{Error, Fingerprint, Result};
use helena_dsp::HaarNormalizationFingerprint;
use serde::{Deserialize, Serialize};

use super::HaarMacroAttention;
use crate::detail::HaarDetailProbeConfig;

pub(super) const CODE_FRAMES_PER_TOKEN: usize = 64;
pub(super) const CONTEXT_TOKENS: usize = 1_024;
pub(super) const MODEL_CHANNELS: usize = 64;
pub(super) const ATTENTION_HEADS: usize = 4;
pub(super) const MLP_CHANNELS: usize = 128;
const SOURCE_MARKER_VALUES: usize = 32;

#[derive(Clone, Copy, Debug)]
pub(super) struct MacroAttentionShape {
    pub(super) code_frames_per_token: usize,
    pub(super) context_tokens: usize,
    pub(super) model_channels: usize,
    pub(super) heads: usize,
    pub(super) mlp_channels: usize,
}

impl MacroAttentionShape {
    const PRODUCTION: Self = Self {
        code_frames_per_token: CODE_FRAMES_PER_TOKEN,
        context_tokens: CONTEXT_TOKENS,
        model_channels: MODEL_CHANNELS,
        heads: ATTENTION_HEADS,
        mlp_channels: MLP_CHANNELS,
    };

    pub(super) fn validate(self, code_channels: usize) -> Result<()> {
        if self.code_frames_per_token == 0
            || self.context_tokens == 0
            || self.model_channels == 0
            || self.heads == 0
            || self.mlp_channels == 0
        {
            return Err(Error::validation(
                "macro attention dimensions must all be positive",
            ));
        }
        if !self.model_channels.is_multiple_of(self.heads) {
            return Err(Error::validation(
                "macro attention heads must divide the model width",
            ));
        }
        code_channels
            .checked_mul(self.code_frames_per_token)
            .ok_or_else(|| Error::validation("macro attention token width overflows usize"))?;
        Ok(())
    }
}

/// Fixed first macro-attention topology for four-channel Haar codes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum HaarMacroAttentionTopology {
    /// Seal 64 fine frames per token and retain at most 1,024 raw records.
    #[default]
    Macro64x1024V1,
}

/// Opaque identity of the complete probe metadata and exact teacher weights.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct HaarMacroAttentionSourceIdentity(pub(super) Fingerprint);

impl HaarMacroAttentionSourceIdentity {
    pub(super) fn marker(self) -> [f32; SOURCE_MARKER_VALUES] {
        self.0.bytes().map(f32::from)
    }
}

/// Complete topology identity for one macro-attention sidecar.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HaarMacroAttentionConfig {
    topology: HaarMacroAttentionTopology,
}

impl HaarMacroAttentionConfig {
    /// The first macro-rate topology for four-channel Haar codes.
    pub const fn macro_64x1024_v1() -> Self {
        Self {
            topology: HaarMacroAttentionTopology::Macro64x1024V1,
        }
    }

    /// Versioned topology selected by this config.
    pub const fn topology(self) -> HaarMacroAttentionTopology {
        self.topology
    }

    /// Fine code frames sealed into one immutable macro record.
    pub const fn code_frames_per_token(self) -> usize {
        CODE_FRAMES_PER_TOKEN
    }

    /// Waveform samples represented by one macro record.
    pub const fn token_waveform_samples(self) -> usize {
        CODE_FRAMES_PER_TOKEN * HaarDetailProbeConfig::four_channel_v1().block_samples()
    }

    /// Maximum immutable macro records retained by one stream.
    pub const fn context_tokens(self) -> usize {
        CONTEXT_TOKENS
    }

    /// Fine code frames covered by a full macro memory.
    pub const fn context_code_frames(self) -> usize {
        CODE_FRAMES_PER_TOKEN * CONTEXT_TOKENS
    }

    /// Waveform samples covered by a full macro memory.
    pub const fn context_waveform_samples(self) -> usize {
        self.context_tokens() * self.token_waveform_samples()
    }

    /// Initialize a macro sidecar bound to one Haar normalization artifact.
    pub(crate) fn try_init(
        self,
        normalization: HaarNormalizationFingerprint,
        source_identity: HaarMacroAttentionSourceIdentity,
        device: &Device,
    ) -> Result<HaarMacroAttention> {
        HaarMacroAttention::try_init_with(
            self,
            MacroAttentionShape::PRODUCTION,
            normalization,
            source_identity,
            device,
        )
    }
}
