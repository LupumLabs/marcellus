use burn::module::Module;
use burn::prelude::*;
use burn::tensor::{DType, FloatDType};

use helena::diffusion::NoiseLevel;
use helena::{Error, Result};

/// A backbone configuration that builds a checkpoint-compatible denoiser.
pub trait DenoiserConfig {
    /// The backbone this config builds. It is a Burn [`Module`] so the keyed
    /// [`weights`](crate::weights) format can checkpoint it directly; the old
    /// `PlainWeights` marker is gone (exact-coverage checking replaced it).
    type Denoiser: Denoiser + Module;

    /// Build a fresh skeleton on `device`.
    fn build_denoiser(&self, device: &Device) -> Self::Denoiser;

    /// The backbone's `(latent_dim, cond_dim, time_dim)`.
    fn dims(&self) -> (usize, usize, usize);
}

/// Device-side conditioning for one clip's denoiser pass.
///
/// `global` is the always-present per-frame clip-level conditioning (the
/// device projection of `z_global`). `temporal`, when present, is a source
/// sequence the backbone may attend to at coarse scales; backbones without
/// cross-attention ignore it.
#[derive(Clone, Debug)]
pub struct Conditioning {
    /// Per-frame clip-level conditioning, shape `[frames, cond_dim]`.
    pub global: Tensor<2>,
    /// Optional source sequence for coarse-scale cross-attention.
    pub temporal: Option<TemporalConditioning>,
}

impl Conditioning {
    /// Clip-level conditioning only, with no temporal cross-attention sequence.
    pub fn clip(global: Tensor<2>) -> Self {
        Self {
            global,
            temporal: None,
        }
    }

    /// Attach a temporal cross-attention sequence.
    pub fn with_temporal(mut self, temporal: TemporalConditioning) -> Self {
        self.temporal = Some(temporal);
        self
    }

    /// Check only inputs consumed by this backbone, before creating the noise embedding.
    pub(crate) fn validate_for(&self, denoiser: &impl Denoiser, x_t: &Tensor<2>) -> Result<Device> {
        let device = denoiser.device();
        let (latent_dim, cond_dim, _) = denoiser.dims();
        let [frames, width] = x_t.dims();
        if width != latent_dim || self.global.dims() != [frames, cond_dim] {
            return Err(Error::validation(format!(
                "denoiser expected [frames, {latent_dim}] and [frames, {cond_dim}], got {:?} and {:?}",
                x_t.dims(),
                self.global.dims()
            )));
        }
        if device.settings().float_dtype != FloatDType::F32 {
            return Err(Error::validation("denoising requires an F32 device"));
        }
        crate::validate_tensor_placement(x_t, &device, DType::F32, "noisy latent")?;
        crate::validate_tensor_placement(&self.global, &device, DType::F32, "global conditioning")?;
        if let (Some(dim), Some(source)) = (denoiser.temporal_dim(), &self.temporal) {
            let [steps, width] = source.features.dims();
            if steps == 0 || width != dim {
                return Err(Error::validation(format!(
                    "temporal conditioning expected nonempty [steps, {dim}], got [{steps}, {width}]"
                )));
            }
            denoiser.check_attention_budget(frames, steps)?;
            crate::validate_tensor_placement(
                &source.features,
                &device,
                DType::F32,
                "temporal conditioning",
            )?;
            if let Some(mask) = &source.mask {
                if mask.dims() != [steps] {
                    return Err(Error::shape(vec![steps], mask.dims().to_vec()));
                }
                crate::validate_tensor_placement(mask, &device, DType::F32, "temporal mask")?;
            }
        }
        Ok(device)
    }
}

/// A temporal conditioning sequence for cross-attention.
///
/// `features` is `[src_steps, src_dim]`; `mask`, when present, is a length
/// `src_steps` validity mask (nonzero where valid, zero on padding) so a
/// padded sequence does not leak attention onto its padding.
#[derive(Clone, Debug)]
pub struct TemporalConditioning {
    /// Source feature sequence, shape `[src_steps, src_dim]`.
    pub features: Tensor<2>,
    /// Optional validity mask over `src_steps` (nonzero = valid).
    pub mask: Option<Tensor<1>>,
}

/// Check a denoiser's velocity before blending or comparing it with a target.
/// A broadcastable shape is still a broken prediction contract.
pub fn validate_velocity(
    velocity: &Tensor<2>,
    expected: [usize; 2],
    device: &Device,
) -> Result<()> {
    if velocity.dims() != expected {
        return Err(Error::validation(format!(
            "denoiser returned a velocity of shape {:?}, expected {expected:?}",
            velocity.dims()
        )));
    }
    crate::validate_tensor_placement(velocity, device, DType::F32, "denoiser velocity")
}

/// The v-prediction denoiser contract shared by diffusion backbones.
pub trait Denoiser {
    /// Predict F32 `v_hat` with the same `[frames, latent_dim]` shape, device
    /// and autodiff mode as `x_t`.
    ///
    /// Consumed inputs must match the backbone's F32 execution context.
    /// `cond.global` is per-frame `[frames, cond_dim]`. A backbone without
    /// cross-attention ignores `cond.temporal`.
    fn forward(&self, x_t: Tensor<2>, level: NoiseLevel, cond: Conditioning) -> Result<Tensor<2>>;

    /// The backbone's `(latent_dim, cond_dim, time_dim)`.
    fn dims(&self) -> (usize, usize, usize);

    /// The expected width of a temporal cross-attention source step, or `None`
    /// for backbones without cross-attention. Callers validate `z_temporal`
    /// against this and omit `cond.temporal` when it is `None`.
    fn temporal_dim(&self) -> Option<usize> {
        None
    }

    /// Reject a cross-attention workload whose score matrix would exceed the
    /// backbone's allocation budget, before any device tensor is built.
    ///
    /// `frames` is the query-canvas length and `steps` the source length. The
    /// default (for backbones without cross-attention) imposes no limit; a
    /// cross-attention backbone bounds the full `heads * coarse_frames * steps`
    /// product it materializes.
    fn check_attention_budget(&self, _frames: usize, _steps: usize) -> Result<()> {
        Ok(())
    }

    /// Whether every lazy shape already describes its logical HELW dimensions.
    /// Leave false for backbones with shape-changing Burn initializers.
    fn has_exact_lazy_shapes(&self) -> bool {
        false
    }

    /// Reject invalid architecture metadata without materializing any parameter.
    fn validate_architecture(&self) -> Result<()> {
        Ok(())
    }

    /// Check the checkpoint source before publishing. Unlike reload preflight,
    /// this may materialize parameters after validating their allocation budget.
    fn validate_for_save(&self) -> Result<()> {
        self.validate_architecture()
    }

    /// Device on which callers should build the denoiser inputs.
    fn device(&self) -> Device;

    /// Check every parameter against the input device, autodiff mode and F32 dtype.
    /// Parameter-free backbones have nothing to validate.
    fn validate_parameters(&self, device: &Device) -> Result<()>;

    /// Project tensors skipped by [`Module::valid`] on the owned inference copy.
    /// The trainer checks the completed copy against `device` before publishing it.
    fn project_unvisited_tensors(&mut self, _device: &Device) -> Result<()>
    where
        Self: Module,
    {
        Ok(())
    }
}
