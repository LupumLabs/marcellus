use burn::nn::{GroupNorm, GroupNormConfig, Linear, LinearConfig};
use burn::prelude::*;

/// Score added to padded source positions before softmax. Large and finite so a
/// fully attended row never produces a NaN the way `-inf` would.
const MASK_SCORE: f32 = -1.0e9;

#[derive(Config, Debug)]
pub(super) struct CrossAttentionConfig {
    /// Query/value model width (the coarse feature channel count).
    channels: usize,
    /// Width of one source-sequence step.
    source_dim: usize,
    /// Attention heads; must divide `channels`.
    heads: usize,
    /// Groups for the pre-norm over the query features.
    norm_groups: usize,
}

impl CrossAttentionConfig {
    pub(super) fn init(&self, device: &Device) -> CrossAttention {
        let proj = |c_in: usize, dev: &Device| LinearConfig::new(c_in, self.channels).init(dev);
        CrossAttention {
            norm: GroupNormConfig::new(self.norm_groups, self.channels).init(device),
            to_q: proj(self.channels, device),
            to_k: proj(self.source_dim, device),
            to_v: proj(self.source_dim, device),
            to_out: proj(self.channels, device),
            heads: self.heads,
            channels: self.channels,
        }
    }
}

/// Multi-head cross-attention from coarse query frames to a source sequence.
///
/// Queries are the U-Net's pre-normed coarse features; keys and values are the
/// projected temporal conditioning sequence. A residual add keeps the block an
/// additive refinement, so a freshly initialized attention does not destabilize
/// the conv path.
#[derive(Module, Debug)]
pub(super) struct CrossAttention {
    norm: GroupNorm,
    to_q: Linear,
    to_k: Linear,
    to_v: Linear,
    to_out: Linear,
    heads: usize,
    channels: usize,
}

impl CrossAttention {
    /// Number of attention heads (a factor of the score-matrix size).
    pub(super) fn heads(&self) -> usize {
        self.heads
    }

    /// Attend coarse features `[1, channels, frames]` to `source` `[steps, source_dim]`.
    ///
    /// `mask`, when present, is length `steps` (nonzero where valid); padded
    /// steps are excluded from the softmax. Returns `[1, channels, frames]`.
    pub(super) fn forward(
        &self,
        x: Tensor<3>,
        source: Tensor<2>,
        mask: Option<Tensor<1>>,
    ) -> Tensor<3> {
        let [batch, channels, frames] = x.dims();
        debug_assert_eq!(batch, 1, "cross-attention runs on one clip at a time");
        debug_assert_eq!(channels, self.channels, "query width must be channels");
        let heads = self.heads;
        let head_dim = channels / heads;
        let steps = source.dims()[0];

        // Pre-norm queries, then move to a [frames, channels] token layout.
        let q_in = self
            .norm
            .forward(x.clone())
            .reshape([channels, frames])
            .swap_dims(0, 1);
        let q = split_heads(self.to_q.forward(q_in), frames, heads, head_dim);
        let k = split_heads(self.to_k.forward(source.clone()), steps, heads, head_dim);
        let v = split_heads(self.to_v.forward(source), steps, heads, head_dim);

        let scale = 1.0 / (head_dim as f32).sqrt();
        let mut scores = q.matmul(k.swap_dims(1, 2)).mul_scalar(scale);
        if let Some(mask) = mask {
            let invalid = mask
                .reshape([1, 1, steps])
                .equal_elem(0.0)
                .expand([heads, frames, steps]);
            scores = scores.mask_fill(invalid, MASK_SCORE);
        }

        let context = crate::index_safe_softmax(scores, 2)
            .matmul(v)
            .swap_dims(0, 1)
            .reshape([frames, channels]);
        let out = self
            .to_out
            .forward(context)
            .swap_dims(0, 1)
            .reshape([1, channels, frames]);
        x + out
    }
}

/// Split a `[len, channels]` projection into `[heads, len, head_dim]`.
fn split_heads(t: Tensor<2>, len: usize, heads: usize, head_dim: usize) -> Tensor<3> {
    t.reshape([len, heads, head_dim]).swap_dims(0, 1)
}

#[cfg(all(test, not(target_family = "wasm")))]
#[test]
fn narrow_index_reductions_cross_attention_respects_late_unmasked_key() {
    crate::testutil::with_f32_i8_device(|device| {
        let attention = CrossAttentionConfig::new(2, 2, 1, 1).init(&device);
        let x = Tensor::ones([1, 2, 2], &device);
        let mut mask = [0.0f32; 129];
        mask[128] = 1.0;
        let actual = attention.forward(
            x.clone(),
            Tensor::zeros([129, 2], &device),
            Some(Tensor::from_floats(mask.as_slice(), &device)),
        );
        let expected = attention.forward(x, Tensor::zeros([1, 2], &device), None);
        assert!(crate::testutil::max_abs_diff(actual, expected) < 1e-6);
    });
}
