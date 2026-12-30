use std::path::Path;

use burn::module::Module;
use burn::optim::GradientsParams;
use burn::tensor::{Device, Tensor as BurnTensor, TensorData};
use rand::Rng;
use rand::rngs::StdRng;
use rand_distr::StandardNormal;

use helena::diffusion::{CosineSchedule, LogitNormalDensity, MinSnrGamma, NoiseLevel};
use helena::{Error, LatentNorm, RecipeFingerprint, Result, Tensor};
use helena_model::denoiser::validate_velocity;
use helena_model::{Conditioning, Denoiser, clip_conditioning, temporal_source};

use crate::checkpoint::{CheckpointMeta, DiffusionCheckpointMeta};
use crate::trainer::{
    SaveCheckpoint, SteppableModule, SynchronizedTrainStep, TrainBatch, TrainStep,
    TrainStepMetrics, synchronize_backend,
};

/// Upper bound on a diffusion step's host buffers.
const MAX_STEP_ELEMENTS: usize = 64 << 20;

/// A continuous-latent diffusion prior under training.
///
/// The denoiser lives in a [`SteppableModule`] (Burn optimizer steps take the module
/// by value): it is present between steps by construction, so a non-finite loss can
/// return early without the module ever being observed absent.
pub struct DiffusionTrainer<D>
where
    D: Denoiser + Module,
{
    pub(super) denoiser: SteppableModule<D>,
    pub(super) optimizer: burn::optim::ModuleOptimizer,
    pub(super) normalization: LatentNorm,
    pub(super) schedule: CosineSchedule,
    pub(super) learning_rate: f64,
    pub(super) cond_dropout_prob: f64,
    /// `Some` enables Min-SNR-gamma reweighting of the velocity MSE; `None`
    /// leaves the loss byte-identical to a plain MSE.
    pub(super) min_snr: Option<MinSnrGamma>,
    /// `Some` draws the schedule time from a logit-normal mid-SNR density; `None`
    /// draws uniformly in `t`, byte-identical to the prior trainer.
    pub(super) timestep_density: Option<LogitNormalDensity>,
    pub(super) latent_dim: usize,
    pub(super) cond_dim: usize,
    pub(super) rng: StdRng,
    pub(super) device: Device,
}

impl<D> DiffusionTrainer<D>
where
    D: Denoiser + Module,
{
    /// The denoiser under training on the autodiff backend.
    pub fn denoiser(&self) -> &D {
        self.denoiser.get()
    }

    /// Project a snapshot onto the same hardware without autodiff.
    /// A failed projection leaves the trainer untouched.
    pub fn trained_denoiser(&self) -> Result<D> {
        let trained = self.denoiser();
        let device = self.device.clone().without_autodiff();
        let mut projected = trained.valid();
        projected.project_unvisited_tensors(&device)?;
        if !helena_model::same_execution_device(&projected.device(), &device) {
            return Err(Error::validation(
                "projected denoiser changed inference device",
            ));
        }
        if projected.dims() != trained.dims() || projected.temporal_dim() != trained.temporal_dim()
        {
            return Err(Error::validation("projected denoiser changed dimensions"));
        }
        helena_model::validate_module_placement(&projected, &device, burn::tensor::DType::F32)?;
        projected.validate_parameters(&device)?;
        Ok(projected)
    }

    /// The fitted target-space normalization persisted with diffusion checkpoints.
    pub fn normalization(&self) -> &LatentNorm {
        &self.normalization
    }

    /// The noise schedule persisted with diffusion checkpoints.
    pub fn schedule(&self) -> CosineSchedule {
        self.schedule
    }
}

impl<D> TrainStep for DiffusionTrainer<D>
where
    D: Denoiser + Module,
{
    type Batch = TrainBatch;

    fn train_step(&mut self, batch: &TrainBatch) -> Result<TrainStepMetrics> {
        // The target is a `Latent<Continuous>`: continuous *by type*, rank-2 and
        // finite *by construction* (the `FrameSeq` invariants). The old
        // `AudioLatent::Continuous` destructure and the non-finite scan are gone —
        // the payload type carries both facts.
        let target = batch.target.repr();
        let frames = target.frames();
        let latent_dim = target.dim();
        if frames == 0 {
            return Err(Error::validation(
                "diffusion training requires at least one frame",
            ));
        }
        if latent_dim != self.latent_dim {
            return Err(Error::shape(vec![self.latent_dim], vec![latent_dim]));
        }

        let denoiser_ref = self.denoiser.get();
        let (latent, cond, time) = denoiser_ref.dims();
        let temporal_dim = denoiser_ref.temporal_dim();
        let input_width = latent.checked_add(cond).and_then(|w| w.checked_add(time));
        if input_width
            .and_then(|w| frames.checked_mul(w))
            .is_none_or(|n| n > MAX_STEP_ELEMENTS)
        {
            return Err(Error::validation(format!(
                "diffusion step input ({frames} frames * denoiser width latent+cond+time) \
                 exceeds the maximum of {MAX_STEP_ELEMENTS} elements"
            )));
        }

        // Validate conditioning before dropout so malformed batches are never
        // accepted because a step happened to train the null score.
        let cond_vec = clip_conditioning(&batch.conditioning, self.cond_dim)?;
        let temporal = match temporal_dim {
            Some(dim) => temporal_source(&batch.conditioning, dim)?,
            // Never silently ignore conditioning the backbone cannot consume.
            None if batch.conditioning.temporal().is_some() => {
                return Err(Error::Unsupported(
                    "z_temporal was provided but this backbone has no cross-attention".into(),
                ));
            }
            None => None,
        };
        if let Some(t) = &temporal {
            self.denoiser
                .get()
                .check_attention_budget(frames, t.steps())?;
        }

        // Standardize the continuous target into the space the denoiser trains in.
        // `LatentNorm` operates on `FrameSeq` directly; view it as the host `Tensor`
        // the noise level's diffuse/velocity math operates on.
        let x0 = self.normalization.standardize(target)?.to_tensor();

        // A rejected denoiser prediction must not consume the next batch's draws.
        let mut rng = self.rng.clone();
        let dropped = rng.random::<f64>() < self.cond_dropout_prob;
        // A logit-normal density biases the time toward the mid-SNR band; None
        // keeps the uniform draw, preserving the legacy RNG sequence byte for byte.
        let t = match self.timestep_density {
            Some(density) => density.sample(rng.sample(StandardNormal)),
            None => rng.random_range(0.0f32..1.0),
        };
        let level: NoiseLevel = self.schedule.level(t)?;
        let eps_data: Vec<f32> = (0..frames * latent_dim)
            .map(|_| rng.sample(StandardNormal))
            .collect();
        let eps = Tensor::new([frames, latent_dim], eps_data)?;

        let x_t = level.diffuse(&x0, &eps)?;
        let v_target = level.velocity_target(&x0, &eps)?;

        let cond_row = if dropped {
            vec![0.0; self.cond_dim]
        } else {
            cond_vec
        };
        let mut cond_data = Vec::with_capacity(frames * self.cond_dim);
        for _ in 0..frames {
            cond_data.extend_from_slice(&cond_row);
        }

        let x_t = BurnTensor::<2>::from_data(
            TensorData::new(x_t.into_values(), [frames, latent_dim]),
            &self.device,
        );
        let cond = BurnTensor::<2>::from_data(
            TensorData::new(cond_data, [frames, self.cond_dim]),
            &self.device,
        );
        let v_target = BurnTensor::<2>::from_data(
            TensorData::new(v_target.into_values(), [frames, latent_dim]),
            &self.device,
        );

        // Condition dropout drops all conditioning, temporal included, so the
        // null score the sampler extrapolates from is truly unconditional.
        let conditioning = match (&temporal, dropped) {
            (Some(t), false) => Conditioning::clip(cond).with_temporal(t.to_device(&self.device)),
            _ => Conditioning::clip(cond),
        };

        let v_hat = self.denoiser.get().forward(x_t, level, conditioning)?;
        validate_velocity(&v_hat, [frames, latent_dim], &self.device)?;
        let diff = v_hat - v_target;
        let loss = diff.clone().mul(diff).mean();
        // Min-SNR-gamma reweights the per-SNR emphasis; skipping the multiply
        // when disabled keeps the autodiff graph identical to a plain MSE.
        let loss = match self.min_snr {
            Some(clip) => loss.mul_scalar(level.velocity_min_snr_weight(clip)),
            None => loss,
        };
        let loss_value = loss
            .clone()
            .try_into_scalar::<f32>()
            .map_err(|e| Error::validation(format!("diffusion loss readback failed: {e}")))?;
        let metrics = TrainStepMetrics::new(loss_value)?;

        if !loss.is_tracked() {
            return Err(Error::validation("diffusion loss is not tracked"));
        }
        let grads = loss.backward();
        crate::trainer::ensure_gradients_finite(&grads, self.denoiser.get(), "diffusion")?;
        let grads = GradientsParams::from_grads(grads, self.denoiser.get());
        if grads.is_empty() {
            return Err(Error::validation(
                "diffusion loss has no denoiser gradients",
            ));
        }

        let learning_rate = self.learning_rate;
        let optimizer = &mut self.optimizer;
        self.denoiser
            .step(|denoiser| optimizer.step(learning_rate, denoiser, grads));
        self.rng = rng;

        Ok(metrics)
    }
}

impl<D> SynchronizedTrainStep for DiffusionTrainer<D>
where
    D: Denoiser + Module,
{
    fn synchronize(&self) -> Result<()> {
        synchronize_backend(&self.device)
    }
}

impl<D> SaveCheckpoint for DiffusionTrainer<D>
where
    D: Denoiser + Module,
{
    fn save_checkpoint(
        &self,
        dir: &Path,
        run_id: &str,
        step: u64,
        recipe: &RecipeFingerprint,
    ) -> Result<CheckpointMeta> {
        let meta = DiffusionCheckpointMeta::save_denoiser(
            dir,
            &self.trained_denoiser()?,
            self.normalization(),
            self.schedule(),
            run_id,
            step,
            *recipe,
        )?;
        Ok(meta.provenance)
    }
}
