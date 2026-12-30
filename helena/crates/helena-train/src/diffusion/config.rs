use burn::config::Config;
use burn::module::Module;
use burn::optim::AdamConfig;
use burn::tensor::Device;
use rand::SeedableRng;
use rand::rngs::StdRng;

use helena::diffusion::{CosineSchedule, LogitNormalDensity, MinSnrGamma};
use helena::{Error, LatentNorm, Result};
use helena_model::weights::validate_weight_capacity;
use helena_model::{Denoiser, MlpDenoiser, MlpDenoiserConfig};

use super::trainer::DiffusionTrainer;
use crate::trainer::{LearningRate, SteppableModule};

/// Configuration for a [`DiffusionTrainer`].
///
/// `latent_dim` must match the fitted [`LatentNorm`] dimension handed to
/// construction. The standardized target width is the denoiser's velocity width.
#[derive(Config, Debug)]
pub struct DiffusionTrainerConfig {
    /// Width of an `x_t` / velocity frame.
    pub latent_dim: usize,
    /// Width of the `z_global` conditioning vector.
    pub cond_dim: usize,
    /// Width of the denoiser's noise-level embedding.
    pub time_dim: usize,
    /// Hidden width of the default MLP denoiser.
    pub hidden_dim: usize,
    /// Adam learning rate.
    #[config(default = 1e-3)]
    pub learning_rate: f64,
    /// Conditioning dropout probability for classifier-free guidance training.
    #[config(default = 0.1)]
    pub cond_dropout_prob: f64,
    /// Min-SNR-gamma clip for v-prediction loss weighting.
    ///
    /// `None` (the default) is the unweighted velocity MSE. `Some(clip)`
    /// reweights so the effective clean-target weight is `min(SNR, clip)`,
    /// correcting the v-objective's implicit high-SNR over-emphasis; the clip
    /// must be finite and positive. See [`MinSnrGamma`] (`DEFAULT = 5.0`).
    #[config(default = "None")]
    pub min_snr_gamma: Option<f64>,
    /// Schedule-time sampling density for the noise level drawn each step.
    ///
    /// `None` (the default) draws `t` uniformly over the whole schedule. `Some`
    /// draws from a logit-normal concentrated on the mid-SNR band a few-step
    /// sampler traverses coarsely, instead of the trivial high-SNR tail. The
    /// validated [`LogitNormalDensity`] makes an out-of-range density
    /// unrepresentable here, so this needs no boundary check.
    #[config(default = "None")]
    pub timestep_density: Option<LogitNormalDensity>,
    /// Seed for the host RNG used by dropout, schedule time, and noise.
    #[config(default = 0)]
    pub seed: u64,
}

impl DiffusionTrainerConfig {
    /// Initialize the default MLP-backed trainer.
    ///
    /// Seed the backend before calling this method when reproducible initial
    /// weights are required.
    pub fn init(
        &self,
        normalization: LatentNorm,
        schedule: CosineSchedule,
        device: &Device,
    ) -> Result<DiffusionTrainer<MlpDenoiser>> {
        self.check(&normalization)?;
        // Validate the clip before allocating weights or drawing backend RNG, so
        // a bad config fails closed without side effects.
        let min_snr = self.min_snr()?;
        crate::runtime::require_training_device(device)?;
        self.latent_dim
            .checked_add(self.cond_dim)
            .and_then(|n| n.checked_add(self.time_dim))
            .ok_or_else(|| Error::validation("MLP denoiser input width overflows usize"))?;
        let denoiser = MlpDenoiserConfig::new(
            self.latent_dim,
            self.cond_dim,
            self.time_dim,
            self.hidden_dim,
        )
        .init(device);
        validate_weight_capacity(&denoiser)?;
        denoiser.validate_architecture()?;
        crate::runtime::lock_training_defaults(device)?;
        Ok(self.wrap(denoiser, normalization, schedule, min_snr, device))
    }

    /// Build a trainer around an existing denoiser.
    ///
    /// Bound the complete lazy inventory before verifying device, autodiff
    /// mode and dtype. Even the declared device can come from a lazy weight.
    pub fn from_denoiser<D>(
        &self,
        denoiser: D,
        normalization: LatentNorm,
        schedule: CosineSchedule,
    ) -> Result<DiffusionTrainer<D>>
    where
        D: Denoiser + Module,
    {
        validate_weight_capacity(&denoiser)?;
        denoiser.validate_architecture()?;
        let dims = denoiser.dims();
        if dims != (self.latent_dim, self.cond_dim, self.time_dim) {
            return Err(Error::validation(format!(
                "denoiser widths (latent {}, cond {}, time {}) do not match config \
                 (latent {}, cond {}, time {})",
                dims.0, dims.1, dims.2, self.latent_dim, self.cond_dim, self.time_dim
            )));
        }
        self.check(&normalization)?;
        let min_snr = self.min_snr()?;
        let device = denoiser.device();
        crate::runtime::require_training_device(&device)?;
        helena_model::validate_module_placement(&denoiser, &device, burn::tensor::DType::F32)?;
        // Frozen tensors may be excluded from module visitation.
        denoiser.validate_parameters(&device)?;
        crate::runtime::lock_training_defaults(&device)?;
        Ok(self.wrap(denoiser, normalization, schedule, min_snr, &device))
    }

    /// Parse and validate the optional [`MinSnrGamma`] clip.
    ///
    /// Called at the trust boundary before any weights allocate, so an invalid
    /// clip is rejected with [`Error::Validation`] without side effects.
    fn min_snr(&self) -> Result<Option<MinSnrGamma>> {
        self.min_snr_gamma
            .map(|clip| MinSnrGamma::new(clip as f32))
            .transpose()
    }

    fn check(&self, normalization: &LatentNorm) -> Result<()> {
        if normalization.dim() != self.latent_dim {
            return Err(Error::shape(
                vec![self.latent_dim],
                vec![normalization.dim()],
            ));
        }
        if self.time_dim == 0 {
            return Err(Error::validation(
                "time_dim must be >= 1 so the denoiser is schedule-aware",
            ));
        }
        // The finite-positive learning-rate invariant is the one `LearningRate`
        // definition, not a hand-rolled check restated per trainer.
        LearningRate::new(self.learning_rate)?;
        if !self.cond_dropout_prob.is_finite() || !(0.0..=1.0).contains(&self.cond_dropout_prob) {
            return Err(Error::validation(format!(
                "cond_dropout_prob must be in [0, 1], got {}",
                self.cond_dropout_prob
            )));
        }
        Ok(())
    }

    /// Assemble the trainer from already-validated parts.
    ///
    /// Infallible: every config invariant is checked by the callers
    /// ([`Self::check`] and [`Self::min_snr`]) before allocation.
    fn wrap<D>(
        &self,
        denoiser: D,
        normalization: LatentNorm,
        schedule: CosineSchedule,
        min_snr: Option<MinSnrGamma>,
        device: &Device,
    ) -> DiffusionTrainer<D>
    where
        D: Denoiser + Module,
    {
        DiffusionTrainer {
            denoiser: SteppableModule::new(denoiser),
            optimizer: AdamConfig::new().init(),
            normalization,
            schedule,
            learning_rate: self.learning_rate,
            cond_dropout_prob: self.cond_dropout_prob,
            min_snr,
            timestep_density: self.timestep_density,
            latent_dim: self.latent_dim,
            cond_dim: self.cond_dim,
            rng: StdRng::seed_from_u64(self.seed),
            device: device.clone(),
        }
    }
}
