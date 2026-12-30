use burn::nn::conv::Conv1d;
use burn::nn::{GroupNorm, Linear};
use burn::prelude::*;
use burn::tensor::TensorData;
use burn::tensor::activation::silu;

use helena::diffusion::NoiseLevel;
use helena::{Error, Result};

use crate::denoiser::{Conditioning, Denoiser, noise_embedding};

use super::attention::CrossAttention;
use super::blocks::{ResBlock, UNetDecoderStage, UNetEncoderStage};

/// Cap on the `heads * coarse_frames * steps` cross-attention score matrix
/// (~256 MiB of f32) materialized per denoiser evaluation.
const MAX_ATTENTION_ELEMENTS: usize = 64 << 20;

/// The conv-dominant 1D U-Net velocity denoiser.
#[derive(Module, Debug)]
pub struct UNetDenoiser {
    pub(super) stem: Conv1d,
    pub(super) emb1: Linear,
    pub(super) emb2: Linear,
    pub(super) encoder: Vec<UNetEncoderStage>,
    pub(super) bottleneck: Vec<ResBlock>,
    /// Coarse-scale cross-attention; present only when `temporal_dim > 0`.
    pub(super) cross_attn: Option<CrossAttention>,
    pub(super) decoder: Vec<UNetDecoderStage>,
    pub(super) head_norm: GroupNorm,
    pub(super) head_conv: Conv1d,
    pub(super) latent_dim: usize,
    pub(super) cond_dim: usize,
    pub(super) time_dim: usize,
    pub(super) temporal_dim: usize,
    pub(super) downsample_factor: usize,
}

impl UNetDenoiser {
    fn conditioning_embedding(&self, level: NoiseLevel, cond: Tensor<2>) -> Tensor<2> {
        let device = cond.device();
        let emb = noise_embedding(level, self.time_dim);
        let emb = Tensor::<2>::from_data(TensorData::new(emb, [1, self.time_dim]), &device);
        let cond_clip = cond.mean_dim(0);
        let joined = Tensor::cat(vec![emb, cond_clip], 1);
        silu(self.emb2.forward(silu(self.emb1.forward(joined))))
    }

    /// Inherent shorthand for [`Denoiser::forward`].
    pub fn forward(
        &self,
        x_t: Tensor<2>,
        level: NoiseLevel,
        cond: Conditioning,
    ) -> Result<Tensor<2>> {
        <Self as Denoiser>::forward(self, x_t, level, cond)
    }

    /// Inherent shorthand for [`Denoiser::dims`].
    pub fn dims(&self) -> (usize, usize, usize) {
        <Self as Denoiser>::dims(self)
    }
}

impl Denoiser for UNetDenoiser {
    fn has_exact_lazy_shapes(&self) -> bool {
        true
    }

    fn forward(&self, x_t: Tensor<2>, level: NoiseLevel, cond: Conditioning) -> Result<Tensor<2>> {
        let device = cond.validate_for(self, &x_t)?;
        let [frames, latent_dim] = x_t.dims();
        if frames == 0 {
            return Err(Error::validation(
                "U-Net conditioning needs at least one frame",
            ));
        }
        self.validate_parameters(&device)?;
        let emb = self.conditioning_embedding(level, cond.global);
        let mut h = x_t.unsqueeze::<3>().swap_dims(1, 2);

        let pad =
            (self.downsample_factor - frames % self.downsample_factor) % self.downsample_factor;
        if pad > 0 {
            let tail = Tensor::<3>::zeros([1, latent_dim, pad], &device);
            h = Tensor::cat(vec![h, tail], 2);
        }

        h = self.stem.forward(h);

        let mut skips = Vec::with_capacity(self.encoder.len());
        for stage in &self.encoder {
            for block in &stage.blocks {
                h = block.forward(h, emb.clone());
            }
            skips.push(h.clone());
            h = stage.downsample.forward(h);
        }

        for block in &self.bottleneck {
            h = block.forward(h, emb.clone());
        }

        // Coarse-scale cross-attention to the optional temporal conditioning
        // sequence. Backbones built without it ignore `cond.temporal`.
        if let (Some(attn), Some(temporal)) = (&self.cross_attn, &cond.temporal) {
            h = attn.forward(h, temporal.features.clone(), temporal.mask.clone());
        }

        for (stage, skip) in self.decoder.iter().zip(skips.into_iter().rev()) {
            h = stage.upsample.forward(h);
            h = Tensor::cat(vec![h, skip], 1);
            h = stage.merge.forward(h);
            for block in &stage.blocks {
                h = block.forward(h, emb.clone());
            }
        }

        h = self.head_conv.forward(silu(self.head_norm.forward(h)));

        let v_hat = h
            .narrow(2, 0, frames)
            .swap_dims(1, 2)
            .reshape([frames, latent_dim]);
        debug_assert_eq!(v_hat.dims(), [frames, self.latent_dim]);
        Ok(v_hat)
    }

    fn dims(&self) -> (usize, usize, usize) {
        (self.latent_dim, self.cond_dim, self.time_dim)
    }

    fn temporal_dim(&self) -> Option<usize> {
        (self.temporal_dim > 0).then_some(self.temporal_dim)
    }

    fn check_attention_budget(&self, frames: usize, steps: usize) -> Result<()> {
        let Some(attn) = &self.cross_attn else {
            return Ok(());
        };
        // Attention runs on the bottleneck canvas: frames padded to a multiple
        // of the downsample factor, then divided by it.
        let coarse = frames.div_ceil(self.downsample_factor);
        let elements = attn
            .heads()
            .checked_mul(coarse)
            .and_then(|n| n.checked_mul(steps));
        if elements.is_none_or(|n| n > MAX_ATTENTION_ELEMENTS) {
            return Err(Error::validation(format!(
                "cross-attention score matrix ({} heads x {coarse} coarse frames x {steps} \
                 steps) exceeds the maximum of {MAX_ATTENTION_ELEMENTS} elements",
                attn.heads()
            )));
        }
        Ok(())
    }

    fn validate_parameters(&self, device: &Device) -> Result<()> {
        crate::weights::validate_weight_capacity(self)?;
        crate::validate_module_placement(self, device, burn::tensor::DType::F32)
    }

    fn device(&self) -> Device {
        self.stem.weight.lazy_device()
    }
}
