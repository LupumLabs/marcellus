use burn::nn::{GroupNormConfig, LinearConfig};
use burn::prelude::*;
use helena::{Error, Result};

use crate::denoiser::DenoiserConfig;

use super::attention::CrossAttentionConfig;
use super::blocks::{ResBlock, ResBlockConfig, UNetDecoderStage, UNetEncoderStage};
use super::layers::{one_by_one, same_conv, strided_conv, upsample_conv};
use super::model::UNetDenoiser;

pub(super) const MAX_WIDTH: usize = 1 << 14;
const MAX_DEPTH: usize = 16;
/// Cap on cross-attention heads; bounds the `[heads, frames, steps]` score
/// matrix together with the per-head interaction cap enforced at the input.
const MAX_ATTN_HEADS: usize = 64;

/// Configuration for a [`UNetDenoiser`].
#[derive(Config, Debug)]
pub struct UNetDenoiserConfig {
    /// Width of input/output latent frames.
    pub latent_dim: usize,
    /// Width of pooled conditioning.
    pub cond_dim: usize,
    /// Width of the noise-level embedding.
    pub time_dim: usize,
    /// Channel count at the finest scale.
    #[config(default = 32)]
    pub base_channels: usize,
    /// Per-scale channel multipliers, finest first.
    #[config(default = "vec![1, 2, 4]")]
    pub channel_mults: Vec<usize>,
    /// Dilated residual blocks per scale.
    #[config(default = 2)]
    pub blocks_per_stage: usize,
    /// Width of the shared FiLM conditioning embedding.
    #[config(default = 128)]
    pub emb_dim: usize,
    /// Number of groups for every GroupNorm.
    #[config(default = 8)]
    pub norm_groups: usize,
    /// Width of one temporal cross-attention source step. `0` disables
    /// cross-attention, leaving a pure conv backbone byte-identical to one
    /// configured without temporal conditioning.
    #[config(default = 0)]
    pub temporal_dim: usize,
    /// Attention heads for the coarse-scale cross-attention; must divide the
    /// bottleneck channel count when `temporal_dim > 0`.
    #[config(default = 4)]
    pub attn_heads: usize,
}

impl UNetDenoiserConfig {
    fn channels(&self) -> Vec<usize> {
        self.channel_mults
            .iter()
            .map(|m| self.base_channels * m)
            .collect()
    }

    /// Check the construction invariants `init` relies on, as a typed error.
    ///
    /// `init` routes through this, so a config-driven caller (the `PLAT-3`
    /// generator resolver) fails closed with [`Error::Validation`] at the trust
    /// boundary instead of tripping a panic deep in construction. Messages
    /// preserve the substrings the `init` rejection tests pin.
    pub fn validate(&self) -> Result<()> {
        if self.channel_mults.is_empty() || self.channel_mults.contains(&0) {
            return Err(Error::validation(
                "channel_mults must be non-empty with positive entries",
            ));
        }
        if self.latent_dim == 0
            || self.time_dim == 0
            || self.base_channels == 0
            || self.emb_dim == 0
        {
            return Err(Error::validation(
                "latent_dim, time_dim, base_channels, and emb_dim must each be positive",
            ));
        }
        if self.norm_groups == 0 || !self.base_channels.is_multiple_of(self.norm_groups) {
            return Err(Error::validation(format!(
                "base_channels {} must be a positive multiple of norm_groups {}",
                self.base_channels, self.norm_groups
            )));
        }
        let widths = [
            self.latent_dim,
            self.cond_dim,
            self.time_dim,
            self.base_channels,
            self.emb_dim,
        ];
        if !widths
            .iter()
            .chain(self.channel_mults.iter())
            .all(|&w| w <= MAX_WIDTH)
        {
            return Err(Error::validation(format!(
                "every width (latent/cond/time/base_channels/emb/channel_mults) must be <= {MAX_WIDTH}"
            )));
        }
        if self.blocks_per_stage > MAX_DEPTH || self.channel_mults.len() > MAX_DEPTH {
            return Err(Error::validation(format!(
                "blocks_per_stage and channel_mults length must each be <= {MAX_DEPTH}"
            )));
        }
        if self.temporal_dim > 0 {
            if self.temporal_dim > MAX_WIDTH {
                return Err(Error::validation(format!(
                    "temporal_dim must be <= {MAX_WIDTH}"
                )));
            }
            if self.attn_heads == 0 || self.attn_heads > MAX_ATTN_HEADS {
                return Err(Error::validation(format!(
                    "attn_heads must be in 1..={MAX_ATTN_HEADS}, got {}",
                    self.attn_heads
                )));
            }
            // `channels()` is safe now: channel_mults is non-empty and every
            // width is `<= MAX_WIDTH`, so the product cannot overflow.
            let bottleneck = *self.channels().last().expect("channel_mults non-empty");
            if !bottleneck.is_multiple_of(self.attn_heads) {
                return Err(Error::validation(format!(
                    "attn_heads {} must divide the bottleneck channel count {bottleneck}",
                    self.attn_heads
                )));
            }
        }
        Ok(())
    }

    /// Initialize the backbone on `device`.
    ///
    /// Panics if [`validate`](Self::validate) rejects the config; config-driven
    /// callers should `validate` first to surface the typed error.
    pub fn init(&self, device: &Device) -> UNetDenoiser {
        if let Err(e) = self.validate() {
            panic!("{e}");
        }

        let channels = self.channels();
        let num_down = channels.len() - 1;
        let groups = self.norm_groups;
        let emb = self.emb_dim;
        let bottleneck_channels = channels[num_down];

        let res_stack = |width: usize, dev: &Device| -> Vec<ResBlock> {
            (0..self.blocks_per_stage)
                .map(|b| ResBlockConfig::new(width, 1usize << b, emb, groups).init(dev))
                .collect()
        };

        let stem = same_conv(self.latent_dim, channels[0], device);
        let emb1 = LinearConfig::new(self.time_dim + self.cond_dim, emb).init(device);
        let emb2 = LinearConfig::new(emb, emb).init(device);

        let encoder = (0..num_down)
            .map(|i| UNetEncoderStage {
                blocks: res_stack(channels[i], device),
                downsample: strided_conv(channels[i], channels[i + 1], device),
            })
            .collect();

        let bottleneck = res_stack(bottleneck_channels, device);
        let cross_attn = (self.temporal_dim > 0).then(|| {
            CrossAttentionConfig::new(
                bottleneck_channels,
                self.temporal_dim,
                self.attn_heads,
                groups,
            )
            .init(device)
        });

        let decoder = (0..num_down)
            .rev()
            .map(|i| UNetDecoderStage {
                upsample: upsample_conv(channels[i + 1], channels[i], device),
                merge: one_by_one(2 * channels[i], channels[i], device),
                blocks: res_stack(channels[i], device),
            })
            .collect();

        let head_norm = GroupNormConfig::new(groups, channels[0]).init(device);
        let head_conv = same_conv(channels[0], self.latent_dim, device);

        UNetDenoiser {
            stem,
            emb1,
            emb2,
            encoder,
            bottleneck,
            cross_attn,
            decoder,
            head_norm,
            head_conv,
            latent_dim: self.latent_dim,
            cond_dim: self.cond_dim,
            time_dim: self.time_dim,
            temporal_dim: self.temporal_dim,
            downsample_factor: 1usize << num_down,
        }
    }
}

impl DenoiserConfig for UNetDenoiserConfig {
    type Denoiser = UNetDenoiser;

    fn build_denoiser(&self, device: &Device) -> UNetDenoiser {
        self.init(device)
    }

    fn dims(&self) -> (usize, usize, usize) {
        (self.latent_dim, self.cond_dim, self.time_dim)
    }
}
