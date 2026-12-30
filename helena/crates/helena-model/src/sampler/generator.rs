use std::num::NonZeroUsize;

use burn::prelude::*;

use helena::diffusion::{CosineSchedule, GuidanceSchedule, NoiseLevel};
use helena::{
    Conditioning, Continuous, Error, FrameSeq, GenerationParams, Latent, LatentGenerator,
    LatentNorm, Result, Tensor as HostTensor, TimeBase,
};

use crate::denoiser::{
    Conditioning as DeviceConditioning, Denoiser, MlpDenoiser, TemporalConditioning,
    validate_velocity,
};
use crate::mlp::{
    clip_conditioning, frame_count, guidance_scale, seed_and_temperature, temporal_source,
};

use super::runtime::{broadcast_rows, initial_noise};

/// Upper bound on a sampling step's host buffers.
const MAX_STEP_ELEMENTS: usize = 64 << 20;

/// Upper bound on denoiser evaluations per `generate`.
pub(super) const MAX_STEPS: usize = 1 << 13;

/// A few-step diffusion sampler over a trained [`Denoiser`] backbone.
pub struct DiffusionGenerator<D: Denoiser = MlpDenoiser> {
    denoiser: D,
    normalization: LatentNorm,
    schedule: CosineSchedule,
    guidance: GuidanceSchedule,
    time_base: TimeBase,
    steps: NonZeroUsize,
    latent_dim: usize,
    cond_dim: usize,
    step_width: usize,
    device: Device,
}

impl<D: Denoiser> DiffusionGenerator<D> {
    /// Wrap a trained `denoiser` with the run's normalization and schedule.
    ///
    /// The latent clock is a [`TimeBase`] (frames-per-second is `sample_rate /
    /// stride`, derived from the codec side), so the generated frame count and the
    /// decoder's clock cannot disagree.
    pub fn new(
        denoiser: D,
        normalization: LatentNorm,
        schedule: CosineSchedule,
        time_base: TimeBase,
        steps: NonZeroUsize,
    ) -> Result<Self> {
        let (latent_dim, cond_dim, time_dim) = denoiser.dims();
        if normalization.dim() != latent_dim {
            return Err(Error::shape(vec![latent_dim], vec![normalization.dim()]));
        }
        if steps.get() > MAX_STEPS {
            return Err(Error::validation(format!(
                "steps must be at most {MAX_STEPS}, got {steps}"
            )));
        }
        let step_width = latent_dim
            .checked_add(cond_dim)
            .and_then(|x| x.checked_add(time_dim))
            .ok_or_else(|| {
                Error::validation("denoiser dimensions (latent + cond + time) overflow usize")
            })?;
        denoiser.validate_architecture()?;
        let device = denoiser.device();
        if device.is_autodiff() || device.settings().float_dtype != burn::tensor::FloatDType::F32 {
            return Err(Error::validation(
                "diffusion sampling requires an F32 device without autodiff",
            ));
        }
        denoiser.validate_parameters(&device)?;
        // A parameter-free backbone may not have committed the device defaults.
        let settings = burn::backend::get_or_init_device_settings::<burn::backend::Dispatch>(
            device.as_dispatch(),
        );
        if settings.float_dtype != burn::tensor::FloatDType::F32 {
            return Err(Error::validation(
                "diffusion sampling requires F32 device defaults",
            ));
        }
        Ok(Self {
            denoiser,
            normalization,
            schedule,
            guidance: GuidanceSchedule::Constant,
            time_base,
            steps,
            latent_dim,
            cond_dim,
            step_width,
            device,
        })
    }

    /// The latent clock this generator emits on.
    pub fn time_base(&self) -> TimeBase {
        self.time_base
    }

    /// Set the classifier-free [`GuidanceSchedule`] applied over the chain.
    ///
    /// Defaults to [`GuidanceSchedule::Constant`] (the run's guidance at every
    /// step). A schedule only attenuates that scale toward neutral, so an
    /// unscheduled generator samples exactly as before this call would set it.
    pub fn with_guidance(mut self, guidance: GuidanceSchedule) -> Self {
        self.guidance = guidance;
        self
    }

    /// Conditional input: clip-level conditioning plus the temporal sequence.
    fn conditional(
        cond_dev: &Tensor<2>,
        temporal: Option<&TemporalConditioning>,
    ) -> DeviceConditioning {
        let mut cond = DeviceConditioning::clip(cond_dev.clone());
        if let Some(t) = temporal {
            cond = cond.with_temporal(t.clone());
        }
        cond
    }

    fn guided_velocity(
        &self,
        x_dev: Tensor<2>,
        level: NoiseLevel,
        cond_dev: &Tensor<2>,
        null_dev: Option<&Tensor<2>>,
        temporal: Option<&TemporalConditioning>,
        guidance: f32,
    ) -> Result<Tensor<2>> {
        let expected = x_dev.dims();
        let v_cond =
            self.denoiser
                .forward(x_dev.clone(), level, Self::conditional(cond_dev, temporal))?;
        validate_velocity(&v_cond, expected, &self.device)?;

        // Neutral intervals need no second pass. The null score drops temporal
        // conditioning as well as the clip-level vector.
        let Some(null) = null_dev.filter(|_| guidance != 1.0) else {
            return Ok(v_cond);
        };
        let v_uncond =
            self.denoiser
                .forward(x_dev, level, DeviceConditioning::clip(null.clone()))?;
        validate_velocity(&v_uncond, expected, &self.device)?;
        Ok(v_uncond
            .clone()
            .add(v_cond.sub(v_uncond).mul_scalar(guidance)))
    }
}

impl<D: Denoiser> LatentGenerator<Continuous> for DiffusionGenerator<D> {
    fn generate(
        &self,
        conditioning: &Conditioning,
        params: &GenerationParams,
    ) -> Result<Latent<Continuous>> {
        let cond_vec = clip_conditioning(conditioning, self.cond_dim)?;
        let frames = frame_count(
            params.duration.seconds(),
            self.time_base.frames_per_second() as f32,
        )?;
        if frames
            .checked_mul(self.step_width)
            .is_none_or(|n| n > MAX_STEP_ELEMENTS)
        {
            return Err(Error::validation(format!(
                "diffusion step input ({frames} x {}) exceeds the maximum \
                 of {MAX_STEP_ELEMENTS} elements",
                self.step_width
            )));
        }
        let temporal = match self.denoiser.temporal_dim() {
            Some(dim) => temporal_source(conditioning, dim)?,
            // Never silently ignore conditioning the backbone cannot consume.
            None if conditioning.temporal().is_some() => {
                return Err(Error::Unsupported(
                    "z_temporal was provided but this backbone has no cross-attention".into(),
                ));
            }
            None => None,
        };
        if let Some(t) = &temporal {
            self.denoiser.check_attention_budget(frames, t.steps())?;
        }
        let guidance = guidance_scale(params.guidance);
        let (seed, temperature) = seed_and_temperature(&params.seed);

        let mut x = HostTensor::new(
            [frames, self.latent_dim],
            initial_noise(frames * self.latent_dim, temperature, seed)?,
        )?;

        let cond_dev = broadcast_rows(&cond_vec, frames, self.cond_dim, &self.device);
        let temporal_dev = temporal.as_ref().map(|t| t.to_device(&self.device));
        // `is_neutral()` replaces the old `== 1.0` check: only a non-neutral scale
        // pays for the unconditional (null) pass.
        let null_dev = (!params.guidance.is_neutral())
            .then(|| Tensor::<2>::zeros([frames, self.cond_dim], &self.device));

        let steps = self.steps.get();
        for i in 0..steps {
            let level = self.schedule.level((steps - i) as f32 / steps as f32)?;
            let next_level = self.schedule.level((steps - i - 1) as f32 / steps as f32)?;

            let x_dev =
                Tensor::<2>::from_data(TensorData::new(x.data().to_vec(), x.shape()), &self.device);
            // The schedule attenuates the run's guidance toward neutral per level;
            // `null_dev` stays gated on the base scale, which is its ceiling.
            let step_guidance = self.guidance.guidance_at(level, guidance);
            let v_dev = self.guided_velocity(
                x_dev,
                level,
                &cond_dev,
                null_dev.as_ref(),
                temporal_dev.as_ref(),
                step_guidance,
            )?;
            let v = HostTensor::new(
                [frames, self.latent_dim],
                v_dev
                    .try_into_data()
                    .map_err(|e| {
                        Error::validation(format!("cannot read DiffusionGenerator output: {e}"))
                    })?
                    .try_into_vec::<f32>()
                    .map_err(|e| {
                        Error::validation(format!("DiffusionGenerator requires F32 output: {e}"))
                    })?,
            )?;

            let x0 = level.signal_from_velocity(&x, &v)?;
            let eps = level.noise_from_velocity(&x, &v)?;
            x = next_level.diffuse(&x0, &eps)?;
        }

        // The sampled standardized latent is a continuous frame sequence by
        // construction; `FrameSeq` re-proves its rank-2-ness and finiteness (so a
        // divergent chain fails closed), then normalization inverts into codec
        // space. The old `AudioLatent` enum + `unreachable!()` are gone: the kind
        // is a type parameter now.
        let standardized = FrameSeq::from_tensor(x).map_err(|e| match e {
            Error::NonFinite { .. } => Error::validation(
                "generated latent is non-finite; the denoiser or normalization diverged",
            ),
            other => other,
        })?;
        let latent = self.normalization.unstandardize(&standardized)?;
        Ok(Latent::new(latent, self.time_base))
    }
}
