use std::collections::HashSet;
use std::f64::consts::FRAC_PI_2;
use std::path::Path;
use std::time::Instant;

use burn::module::{ModuleMapper, ModuleVisitor, Param, ParamId};
use burn::optim::GradientsParams;
use burn::prelude::*;
use helena::{Error, Fingerprint, RecipeFingerprint, Result, TimeBase, time::require_same_clock};
use helena_model::{
    MAX_PRIOR_ENERGY_SAMPLES, MAX_PRIOR_LOSS_INPUT_ABS, PriorRngState, TemporalPrior,
    TemporalPriorCheckpointMeta, TemporalPriorConfig, TemporalPriorHead, save_temporal_prior,
    temporal_prior_energy_distance, temporal_prior_gaussian_nll, temporal_prior_huber_loss,
};
use rand::SeedableRng;
use rand::rngs::StdRng;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::runtime::{require_training_device, same_execution_context};
use crate::trainer::LearningRate;

use super::corpus::{TemporalPriorCorpus, TemporalPriorSplit};

const NOISE_SEED_SALT: u64 = 0x9E37_79B9_7F4A_7C15;
const MIN_NORMAL_F32_LR: f64 = f32::MIN_POSITIVE as f64;
/// Burn casts the Adam bias-correction exponent to `i32`.
const MAX_ADAM_STEPS: u64 = i32::MAX as u64;

fn serialize_optional_grad_clip_norm<S>(
    value: &Option<f32>,
    serializer: S,
) -> std::result::Result<S::Ok, S::Error>
where
    S: Serializer,
{
    match value {
        Some(v) if v.is_finite() && *v >= f32::MIN_POSITIVE => serializer.serialize_f32(*v),
        Some(v) => Err(serde::ser::Error::custom(format!(
            "grad_clip_norm must be finite and >= f32::MIN_POSITIVE, got {v}"
        ))),
        None => serializer.serialize_none(),
    }
}

fn deserialize_present_grad_clip_norm<'de, D>(
    deserializer: D,
) -> std::result::Result<Option<f32>, D::Error>
where
    D: Deserializer<'de>,
{
    let v = f32::deserialize(deserializer)?;
    if !v.is_finite() || v < f32::MIN_POSITIVE {
        return Err(serde::de::Error::custom(format!(
            "grad_clip_norm must be finite and >= f32::MIN_POSITIVE, got {v}"
        )));
    }
    Ok(Some(v))
}

/// Hyperparameters for training a [`TemporalPrior`] with Adam + warmup/cosine LR.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TemporalPriorTrainConfig {
    pub learning_rate: f64,
    pub min_learning_rate: f64,
    pub warmup_steps: u64,
    pub total_steps: u64,
    pub batch_size: usize,
    pub seq_blocks: usize,
    pub huber_delta: f32,
    pub energy_samples: usize,
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        serialize_with = "serialize_optional_grad_clip_norm",
        deserialize_with = "deserialize_present_grad_clip_norm"
    )]
    pub grad_clip_norm: Option<f32>,
    pub seed: u64,
}

fn cosine_decay_lr(base_lr: f64, min_lr: f64, span: u64, elapsed: u64) -> f64 {
    if elapsed == 0 {
        return base_lr;
    }
    if elapsed >= span {
        return min_lr;
    }
    // `sin(pi/2 * remaining / span)^2 == 0.5 * (1 + cos(pi * elapsed / span))`,
    // avoiding catastrophic cancellation near `elapsed = span - 1`.
    let remaining = span - elapsed;
    let half_angle = FRAC_PI_2 * (remaining as f64 / span as f64);
    let cosine = half_angle.sin().powi(2);
    (min_lr + (base_lr - min_lr) * cosine).clamp(min_lr, base_lr)
}

impl TemporalPriorTrainConfig {
    /// Validate training hyperparameters before allocating model or optimizer state.
    pub fn validate(&self) -> Result<()> {
        let lr = LearningRate::new(self.learning_rate)?.get();
        if lr < MIN_NORMAL_F32_LR {
            return Err(Error::validation(format!(
                "learning_rate must be at least f32::MIN_POSITIVE ({MIN_NORMAL_F32_LR}), got {lr}"
            )));
        }
        if !self.min_learning_rate.is_finite()
            || self.min_learning_rate < 0.0
            || self.min_learning_rate > lr
        {
            return Err(Error::validation(format!(
                "min_learning_rate must be finite in [0, learning_rate], got {}",
                self.min_learning_rate
            )));
        }
        if self.min_learning_rate > 0.0 && self.min_learning_rate < MIN_NORMAL_F32_LR {
            return Err(Error::validation(format!(
                "positive min_learning_rate must be at least f32::MIN_POSITIVE ({MIN_NORMAL_F32_LR}), got {}",
                self.min_learning_rate
            )));
        }
        if self.total_steps == 0 || self.total_steps > MAX_ADAM_STEPS {
            return Err(Error::validation(format!(
                "total_steps must be in 1..={MAX_ADAM_STEPS}, got {}",
                self.total_steps
            )));
        }
        if self.warmup_steps > self.total_steps {
            return Err(Error::validation(format!(
                "warmup_steps ({}) must not exceed total_steps ({})",
                self.warmup_steps, self.total_steps
            )));
        }
        if self.warmup_steps > 0 {
            let first_warmup = lr / self.warmup_steps as f64;
            if first_warmup < MIN_NORMAL_F32_LR || LearningRate::new(first_warmup).is_err() {
                return Err(Error::validation(format!(
                    "first warmup learning rate ({first_warmup}) underflows normal positive f32 ({MIN_NORMAL_F32_LR})"
                )));
            }
        }
        let decay_steps = self.total_steps.saturating_sub(self.warmup_steps);
        if self.min_learning_rate == 0.0 && decay_steps > 2 {
            let span = decay_steps - 1;
            let penultimate = cosine_decay_lr(lr, 0.0, span, span - 1);
            if penultimate < MIN_NORMAL_F32_LR || LearningRate::new(penultimate).is_err() {
                return Err(Error::validation(format!(
                    "cosine decay penultimate learning rate ({penultimate}) underflows normal positive f32 ({MIN_NORMAL_F32_LR})"
                )));
            }
        }
        if self.batch_size == 0 {
            return Err(Error::validation("batch_size must be at least 1"));
        }
        if self.seq_blocks < 2 {
            return Err(Error::validation(
                "seq_blocks must be at least 2 for causal next-block training",
            ));
        }
        if !self.huber_delta.is_finite() || self.huber_delta < f32::MIN_POSITIVE {
            return Err(Error::validation(format!(
                "huber_delta must be finite and >= f32::MIN_POSITIVE, got {}",
                self.huber_delta
            )));
        }
        if !(2..=MAX_PRIOR_ENERGY_SAMPLES).contains(&self.energy_samples) {
            return Err(Error::validation(format!(
                "energy_samples must be in 2..={MAX_PRIOR_ENERGY_SAMPLES}, got {}",
                self.energy_samples
            )));
        }
        if let Some(clip) = self.grad_clip_norm
            && (!clip.is_finite() || clip < f32::MIN_POSITIVE)
        {
            return Err(Error::validation(format!(
                "grad_clip_norm must be finite and >= f32::MIN_POSITIVE, got {clip}"
            )));
        }
        Ok(())
    }

    /// Learning rate at zero-based optimization step `step` (linear warmup + cosine decay).
    ///
    /// At and beyond `total_steps`, the rate stays at `min_learning_rate`.
    pub fn lr_at_step(&self, step: u64) -> Result<f64> {
        self.validate()?;
        if step >= self.total_steps {
            return Ok(self.min_learning_rate);
        }
        if self.warmup_steps > 0 && step < self.warmup_steps {
            let frac = (step.saturating_add(1) as f64 / self.warmup_steps as f64).min(1.0);
            let floor = (self.learning_rate / self.warmup_steps as f64).min(self.learning_rate);
            return Ok((self.learning_rate * frac).clamp(floor, self.learning_rate));
        }
        let decay_steps = self.total_steps.saturating_sub(self.warmup_steps);
        if decay_steps <= 1 {
            return Ok(self.learning_rate);
        }
        let span = decay_steps - 1;
        let elapsed = step.saturating_sub(self.warmup_steps).min(span);
        Ok(cosine_decay_lr(
            self.learning_rate,
            self.min_learning_rate,
            span,
            elapsed,
        ))
    }

    fn effective_samples(&self, head: TemporalPriorHead) -> usize {
        match head {
            TemporalPriorHead::EnergyDistance { .. } => self.energy_samples,
            TemporalPriorHead::DeterministicHuber | TemporalPriorHead::DiagonalGaussian => 1,
        }
    }
}

/// Metrics produced by one committed optimization step.
#[derive(Clone, Copy, Debug, PartialEq, Serialize, Deserialize)]
pub struct TemporalPriorStepMetrics {
    pub step: u64,
    pub learning_rate: f64,
    pub loss: f64,
}

/// Held-out scorecard on non-overlapping windows. Primary and Huber losses
/// include each start block. MSEs, baselines and seam statistics use only
/// blocks with a predecessor in the same window.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct TemporalPriorEvalMetrics {
    pub windows_evaluated: usize,
    pub primary_loss: f64,
    pub huber_loss: f64,
    pub causal_mse: f64,
    pub repeat_prev_block_mse: f64,
    pub hold_last_frame_mse: f64,
    /// Relative MSE reduction vs. holding the previous block's last frame;
    /// `None` when `hold_last_frame_mse == 0.0` (constant target).
    pub mse_gain_vs_hold_last_frame: Option<f64>,
    pub gaussian_nll: Option<f64>,
    pub energy_distance: Option<f64>,
    /// Mean predicted seam jump divided by mean within-block ground-truth step;
    /// `None` when `block_frames == 1` or within-block step is zero.
    pub block_boundary_jump_ratio: Option<f64>,
}

/// Summary returned by [`TemporalPriorTrainer::train_corpus`].
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
pub struct TemporalPriorTrainReport {
    pub steps_completed: u64,
    pub initial_train_loss: f64,
    pub final_train_loss: f64,
    pub min_train_loss: f64,
    pub elapsed_secs: f64,
    pub eval: TemporalPriorEvalMetrics,
}

pub(super) use crate::adam::TransactionalAdam as PriorOptimizer;

// Burn extracts gradients by tensor node. Preserve parameter IDs and values,
// but give each parameter its own trainable leaf, even for tied or frozen inputs.
struct RebindIndependentLeaves;

impl ModuleMapper for RebindIndependentLeaves {
    fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
        // Set the parameter flag as well as the tensor flag so valid().train() restores it.
        param.map(Tensor::detach).set_require_grad(true)
    }
}

/// Transactional trainer for [`TemporalPrior`] across CPU and Metal WGPU backends.
///
/// Bound at construction to one frozen VAE `codec_artifact_fingerprint` and
/// latent `time_base`, enforced on every corpus training/evaluation call and
/// stamped directly onto saved checkpoints. Any non-finite loss, parameter,
/// optimizer moment, or backend readback failure discards the staged step
/// without mutating model weights, Adam state, step counter, or owned RNG streams.
pub struct TemporalPriorTrainer {
    prior: TemporalPrior,
    optimizer: PriorOptimizer,
    config: TemporalPriorTrainConfig,
    codec_artifact_fingerprint: Fingerprint,
    time_base: TimeBase,
    batch_rng: StdRng,
    noise_rng: PriorRngState,
    step: u64,
    device: Device,
}

impl TemporalPriorTrainer {
    /// Construct a trainer on an F32 autodiff device with fresh weights bound to
    /// `(codec_artifact_fingerprint, time_base)`.
    ///
    /// Preflights hyperparameter validity, Huber gradient scale, and full
    /// sequence workspace ceilings before initializing model parameters.
    /// `train_config.seed` governs owned batch sampling and energy-noise replay;
    /// fresh parameter initialization uses Burn's module initializer, so
    /// bit-identical replay across runs requires identical starting weights
    /// via [`from_prior`](Self::from_prior).
    pub fn new(
        prior_config: TemporalPriorConfig,
        train_config: TemporalPriorTrainConfig,
        codec_artifact_fingerprint: Fingerprint,
        time_base: TimeBase,
        device: &Device,
    ) -> Result<Self> {
        prior_config.validate()?;
        train_config.validate()?;
        prior_config.validate_training_workload(
            train_config.batch_size,
            train_config.seq_blocks,
            train_config.effective_samples(prior_config.head),
        )?;
        validate_huber_gradient_scale(
            &prior_config,
            train_config.batch_size,
            train_config.seq_blocks,
            train_config.huber_delta,
        )?;
        require_training_device(device)?;
        let prior = TemporalPrior::try_init(prior_config, device)?;
        Self::from_prior(
            prior,
            train_config,
            codec_artifact_fingerprint,
            time_base,
            device,
        )
    }

    /// Construct a trainer from an F32 autodiff [`TemporalPrior`] snapshot
    /// bound to `(codec_artifact_fingerprint, time_base)`.
    ///
    /// The snapshot must match the device and its autodiff checkpointing strategy.
    /// Replay determinism is a local property of the starting weights and
    /// `train_config.seed` (no dependency on process-global backend RNG).
    pub fn from_prior(
        prior: TemporalPrior,
        train_config: TemporalPriorTrainConfig,
        codec_artifact_fingerprint: Fingerprint,
        time_base: TimeBase,
        device: &Device,
    ) -> Result<Self> {
        prior.config().validate()?;
        train_config.validate()?;
        prior.config().validate_training_workload(
            train_config.batch_size,
            train_config.seq_blocks,
            train_config.effective_samples(prior.config().head),
        )?;
        validate_huber_gradient_scale(
            prior.config(),
            train_config.batch_size,
            train_config.seq_blocks,
            train_config.huber_delta,
        )?;
        require_training_device(device)?;
        prior.validate_parameter_shapes()?;
        ensure_unique_param_ids(&prior)?;
        ensure_params_f32_on_device_and_finite(&prior, device)?;

        let prior = prior.map(&mut RebindIndependentLeaves);

        // Global gradient norm clipping is performed with overflow-safe scaling
        // in `validate_and_clip_gradients` rather than Burn's raw `grad.square()`
        // clipper, so finite large gradients (~1e20) never overflow to zero.
        let optimizer = PriorOptimizer::new();
        let batch_rng = StdRng::seed_from_u64(train_config.seed);
        let noise_rng = PriorRngState::from_seed(train_config.seed ^ NOISE_SEED_SALT);

        Ok(Self {
            prior,
            optimizer,
            config: train_config,
            codec_artifact_fingerprint,
            time_base,
            batch_rng,
            noise_rng,
            step: 0,
            device: device.clone(),
        })
    }

    pub fn prior(&self) -> &TemporalPrior {
        &self.prior
    }

    pub const fn train_config(&self) -> &TemporalPriorTrainConfig {
        &self.config
    }

    pub const fn codec_artifact_fingerprint(&self) -> Fingerprint {
        self.codec_artifact_fingerprint
    }

    pub const fn time_base(&self) -> TimeBase {
        self.time_base
    }

    pub const fn step(&self) -> u64 {
        self.step
    }

    pub fn device(&self) -> &Device {
        &self.device
    }

    /// Execute one transactional Adam update on `blocks: [batch, seq_blocks, block_frames, latent_dim]`.
    pub fn train_step(&mut self, blocks: Tensor<4>) -> Result<TemporalPriorStepMetrics> {
        let device = self.device.clone();
        self.train_step_with_hooks(
            blocks,
            |_, _| {},
            |staged_prior, staged_optimizer| {
                ensure_params_f32_on_device_and_finite(staged_prior, &device)?;
                ensure_optimizer_finite(staged_optimizer)
            },
        )
    }

    #[cfg(test)]
    pub(super) fn train_step_with_staged_hook(
        &mut self,
        blocks: Tensor<4>,
        after_adam: impl FnOnce(&mut TemporalPrior, &mut PriorOptimizer),
    ) -> Result<TemporalPriorStepMetrics> {
        let device = self.device.clone();
        self.train_step_with_hooks(blocks, after_adam, |staged_prior, staged_optimizer| {
            ensure_params_f32_on_device_and_finite(staged_prior, &device)?;
            ensure_optimizer_finite(staged_optimizer)
        })
    }

    #[cfg(test)]
    pub(super) fn train_step_with_validator<V>(
        &mut self,
        blocks: Tensor<4>,
        validate_staged: V,
    ) -> Result<TemporalPriorStepMetrics>
    where
        V: FnOnce(&TemporalPrior, &PriorOptimizer) -> Result<()>,
    {
        self.train_step_with_hooks(blocks, |_, _| {}, validate_staged)
    }

    fn train_step_with_hooks<H, V>(
        &mut self,
        blocks: Tensor<4>,
        after_adam: H,
        validate_staged: V,
    ) -> Result<TemporalPriorStepMetrics>
    where
        H: FnOnce(&mut TemporalPrior, &mut PriorOptimizer),
        V: FnOnce(&TemporalPrior, &PriorOptimizer) -> Result<()>,
    {
        if blocks.dtype() != burn::tensor::DType::F32 {
            return Err(Error::validation(format!(
                "temporal prior training batch has unsupported dtype {:?}, expected F32",
                blocks.dtype()
            )));
        }
        if !same_execution_context(&blocks.device(), &self.device) {
            return Err(Error::validation(
                "temporal prior training batch resides on a different device than the trainer",
            ));
        }
        // Supervision is constant, even if the caller supplied a tracked leaf.
        let blocks = blocks.set_require_grad(false);
        let [batch, seq_blocks, frames, dim] = blocks.dims();
        let cfg = self.prior.config();
        if batch == 0 || seq_blocks < 2 || frames != cfg.block_frames || dim != cfg.latent_dim {
            return Err(Error::shape(
                vec![
                    batch.max(1),
                    seq_blocks.max(2),
                    cfg.block_frames,
                    cfg.latent_dim,
                ],
                vec![batch, seq_blocks, frames, dim],
            ));
        }
        cfg.validate_training_workload(batch, seq_blocks, self.config.effective_samples(cfg.head))?;
        validate_huber_gradient_scale(cfg, batch, seq_blocks, self.config.huber_delta)?;
        let max_abs = cfg.max_abs_latent.unwrap_or(MAX_PRIOR_LOSS_INPUT_ABS);
        ensure_bounded_input(&blocks, max_abs)?;

        let next_step = self
            .step
            .checked_add(1)
            .filter(|&s| s <= MAX_ADAM_STEPS)
            .ok_or_else(|| {
                Error::validation(format!(
                    "temporal prior step counter exceeds Burn Adam i32 ceiling ({MAX_ADAM_STEPS})"
                ))
            })?;
        let lr = self.config.lr_at_step(self.step)?;
        // A clone shares leaves with caller forwards and abandoned attempts.
        // Keep the backward graph private to this transaction.
        let staged_prior = self.prior.clone().map(&mut RebindIndependentLeaves);
        let mut staged_noise_rng = self.noise_rng.clone();

        let loss = match cfg.head {
            TemporalPriorHead::DeterministicHuber => {
                let pred = staged_prior.forward_deterministic(blocks.clone())?;
                temporal_prior_huber_loss(pred, blocks, self.config.huber_delta)?
            }
            TemporalPriorHead::DiagonalGaussian => {
                let pred = staged_prior.forward_gaussian(blocks.clone())?;
                temporal_prior_gaussian_nll(&pred, blocks)?
            }
            TemporalPriorHead::EnergyDistance { noise_dim } => {
                let noise = draw_energy_noise(
                    batch,
                    self.config.energy_samples,
                    seq_blocks,
                    noise_dim,
                    &mut staged_noise_rng,
                    &self.device,
                )?;
                let samples = staged_prior.forward_energy_samples(blocks.clone(), noise)?;
                temporal_prior_energy_distance(samples, blocks)?
            }
        };

        let loss_scalar = read_scalar_f32(loss.clone(), "temporal prior training loss")?;
        if !loss_scalar.is_finite() {
            return Err(Error::NonFinite {
                context: "temporal prior training loss",
            });
        }

        let grads = loss.backward();
        let mut grads_params = GradientsParams::from_grads(grads, &staged_prior);
        validate_and_clip_gradients(&staged_prior, &mut grads_params, self.config.grad_clip_norm)?;
        let mut staged_optimizer = self.optimizer.clone();
        let mut staged_prior = staged_optimizer.step(lr, staged_prior, grads_params);
        after_adam(&mut staged_prior, &mut staged_optimizer);
        validate_staged(&staged_prior, &staged_optimizer)?;

        self.prior = staged_prior;
        self.optimizer = staged_optimizer;
        self.noise_rng = staged_noise_rng;
        self.step = next_step;

        Ok(TemporalPriorStepMetrics {
            step: self.step,
            learning_rate: lr,
            loss: f64::from(loss_scalar),
        })
    }

    /// Run `total_steps` additional updates, then evaluate on the held-out split.
    ///
    /// A retry keeps committed updates and starts another full run. The schedule
    /// and `steps_completed` are cumulative. All updates beyond the original
    /// schedule use `min_learning_rate`, including zero.
    pub fn train_corpus(
        &mut self,
        corpus: &TemporalPriorCorpus,
        eval_max_windows: usize,
        on_step: impl FnMut(TemporalPriorStepMetrics),
    ) -> Result<TemporalPriorTrainReport> {
        self.train_corpus_inner(corpus, eval_max_windows, on_step, |_, _, _| Ok(()))
    }

    #[cfg(test)]
    pub(super) fn train_corpus_with_validator<V>(
        &mut self,
        corpus: &TemporalPriorCorpus,
        eval_max_windows: usize,
        on_step: impl FnMut(TemporalPriorStepMetrics),
        validate_step: V,
    ) -> Result<TemporalPriorTrainReport>
    where
        V: FnMut(u64, &TemporalPrior, &PriorOptimizer) -> Result<()>,
    {
        self.train_corpus_inner(corpus, eval_max_windows, on_step, validate_step)
    }

    fn train_corpus_inner<V>(
        &mut self,
        corpus: &TemporalPriorCorpus,
        eval_max_windows: usize,
        mut on_step: impl FnMut(TemporalPriorStepMetrics),
        mut validate_step: V,
    ) -> Result<TemporalPriorTrainReport>
    where
        V: FnMut(u64, &TemporalPrior, &PriorOptimizer) -> Result<()>,
    {
        self.validate_corpus_compatibility(corpus)?;
        let cfg = self.prior.config();
        let block_frames = cfg.block_frames;
        let seq_blocks = self.config.seq_blocks;
        if corpus.eligible_window_count(TemporalPriorSplit::Train, block_frames, seq_blocks)? == 0 {
            return Err(Error::validation(
                "temporal prior train split has no windows long enough for seq_blocks * block_frames",
            ));
        }
        if corpus.eligible_window_count(TemporalPriorSplit::Eval, block_frames, seq_blocks)? == 0 {
            return Err(Error::validation(
                "temporal prior eval split has no windows long enough for seq_blocks * block_frames",
            ));
        }
        if eval_max_windows == 0 {
            return Err(Error::validation("eval_max_windows must be at least 1"));
        }
        self.step
            .checked_add(self.config.total_steps)
            .filter(|&s| s <= MAX_ADAM_STEPS)
            .ok_or_else(|| {
                Error::validation(format!(
                    "temporal prior step counter exceeds Burn Adam i32 ceiling ({MAX_ADAM_STEPS})"
                ))
            })?;

        let started = Instant::now();
        let mut initial_train_loss = None;
        let mut final_train_loss = 0.0;
        let mut min_train_loss = f64::INFINITY;

        for step_idx in 0..self.config.total_steps {
            let mut staged_batch_rng = self.batch_rng.clone();
            let batch = corpus.sample_batch(
                TemporalPriorSplit::Train,
                block_frames,
                seq_blocks,
                self.config.batch_size,
                &mut staged_batch_rng,
                &self.device,
            )?;
            let device = self.device.clone();
            let metrics = self.train_step_with_hooks(
                batch,
                |_, _| {},
                |staged_prior, staged_optimizer| {
                    ensure_params_f32_on_device_and_finite(staged_prior, &device)?;
                    ensure_optimizer_finite(staged_optimizer)?;
                    validate_step(step_idx, staged_prior, staged_optimizer)
                },
            )?;
            self.batch_rng = staged_batch_rng;

            if initial_train_loss.is_none() {
                initial_train_loss = Some(metrics.loss);
            }
            final_train_loss = metrics.loss;
            if metrics.loss < min_train_loss {
                min_train_loss = metrics.loss;
            }
            on_step(metrics);
        }

        let eval = self.evaluate(corpus, eval_max_windows, self.config.seed ^ 0xA5A5_5A5A)?;
        Ok(TemporalPriorTrainReport {
            steps_completed: self.step,
            initial_train_loss: initial_train_loss.unwrap_or(0.0),
            final_train_loss,
            min_train_loss,
            elapsed_secs: started.elapsed().as_secs_f64(),
            eval,
        })
    }

    /// Evaluate the current inference weights on deterministic non-overlapping eval windows.
    pub fn evaluate(
        &self,
        corpus: &TemporalPriorCorpus,
        max_windows: usize,
        eval_seed: u64,
    ) -> Result<TemporalPriorEvalMetrics> {
        self.validate_corpus_compatibility(corpus)?;
        evaluate_prior(
            &self.prior,
            corpus,
            self.config.seq_blocks,
            self.config.batch_size,
            max_windows,
            self.config.huber_delta,
            self.config.energy_samples,
            eval_seed,
            &self.device,
        )
    }

    /// Persist the current inference weights and versioned checkpoint sidecar,
    /// stamping this trainer's bound `(codec_artifact_fingerprint, time_base)`.
    pub fn save_checkpoint(
        &self,
        dir: impl AsRef<Path>,
        run_id: impl Into<String>,
        recipe: RecipeFingerprint,
    ) -> Result<TemporalPriorCheckpointMeta> {
        save_temporal_prior(
            dir,
            &self.prior.valid(),
            run_id,
            self.step,
            recipe,
            self.codec_artifact_fingerprint,
            self.time_base,
        )
    }

    fn validate_corpus_compatibility(&self, corpus: &TemporalPriorCorpus) -> Result<()> {
        if corpus.codec_artifact_fingerprint() != self.codec_artifact_fingerprint {
            return Err(Error::validation(format!(
                "corpus codec artifact {} does not match trainer codec artifact {}",
                corpus.codec_artifact_fingerprint(),
                self.codec_artifact_fingerprint
            )));
        }
        require_same_clock(self.time_base, corpus.time_base())?;
        let cfg = self.prior.config();
        if corpus.latent_dim() != cfg.latent_dim {
            return Err(Error::shape(
                vec![cfg.latent_dim],
                vec![corpus.latent_dim()],
            ));
        }
        let max_allowed = cfg.max_abs_latent.unwrap_or(MAX_PRIOR_LOSS_INPUT_ABS);
        if corpus.observed_max_abs_latent() > max_allowed {
            return Err(Error::validation(format!(
                "corpus observed_max_abs_latent ({}) exceeds prior max_abs_latent ({max_allowed})",
                corpus.observed_max_abs_latent()
            )));
        }
        Ok(())
    }
}

/// Evaluate any inference-backend [`TemporalPrior`] incrementally on
/// deterministic non-overlapping eval windows.
///
/// Because a bare [`TemporalPrior`] does not carry codec or clock provenance,
/// callers must establish `(codec_artifact_fingerprint, time_base)` compatibility
/// beforehand (for example via [`helena_model::load_temporal_prior`] or
/// [`TemporalPriorTrainer::evaluate`]).
#[allow(clippy::too_many_arguments)]
pub fn evaluate_prior(
    prior: &TemporalPrior,
    corpus: &TemporalPriorCorpus,
    seq_blocks: usize,
    batch_size: usize,
    max_windows: usize,
    huber_delta: f32,
    energy_samples: usize,
    eval_seed: u64,
    device: &Device,
) -> Result<TemporalPriorEvalMetrics> {
    if seq_blocks < 2 {
        return Err(Error::validation("seq_blocks must be at least 2"));
    }
    if !huber_delta.is_finite() || huber_delta <= 0.0 {
        return Err(Error::validation(format!(
            "huber_delta must be finite and positive, got {huber_delta}"
        )));
    }
    if !(2..=MAX_PRIOR_ENERGY_SAMPLES).contains(&energy_samples) {
        return Err(Error::validation(format!(
            "energy_samples must be in 2..={MAX_PRIOR_ENERGY_SAMPLES}, got {energy_samples}"
        )));
    }
    let cfg = prior.config();
    cfg.validate()?;
    let samples = match cfg.head {
        TemporalPriorHead::EnergyDistance { .. } => energy_samples,
        TemporalPriorHead::DeterministicHuber | TemporalPriorHead::DiagonalGaussian => 1,
    };
    cfg.validate_training_workload(batch_size, seq_blocks, samples)?;
    prior.validate_parameter_shapes()?;
    let prior = prior.valid();
    let device = &device.clone().inner();
    ensure_params_f32_on_device_and_finite(&prior, device)?;

    if corpus.latent_dim() != cfg.latent_dim {
        return Err(Error::shape(
            vec![cfg.latent_dim],
            vec![corpus.latent_dim()],
        ));
    }
    let max_allowed = cfg.max_abs_latent.unwrap_or(MAX_PRIOR_LOSS_INPUT_ABS);
    if corpus.observed_max_abs_latent() > max_allowed {
        return Err(Error::validation(format!(
            "corpus observed_max_abs_latent ({}) exceeds prior max_abs_latent ({max_allowed})",
            corpus.observed_max_abs_latent()
        )));
    }

    let mut eval_rng = PriorRngState::from_seed(eval_seed);
    let mut windows_evaluated = 0usize;
    let mut primary_sum = 0.0f64;
    let mut huber_sum = 0.0f64;
    let mut causal_sq_err = 0.0f64;
    let mut repeat_sq_err = 0.0f64;
    let mut hold_sq_err = 0.0f64;
    let mut causal_elems = 0usize;
    let mut seam_jump_sum = 0.0f64;
    let mut seam_jump_count = 0usize;
    let mut within_jump_sum = 0.0f64;
    let mut within_jump_count = 0usize;

    corpus.for_each_non_overlapping_batch(
        TemporalPriorSplit::Eval,
        cfg.block_frames,
        seq_blocks,
        batch_size,
        max_windows,
        device,
        |batch| {
            let [b, s, f, d] = batch.dims();
            let weight = b as f64;
            let (point_pred, stochastic_score) = match cfg.head {
                TemporalPriorHead::DeterministicHuber => {
                    (prior.forward_deterministic(batch.clone())?, None)
                }
                TemporalPriorHead::DiagonalGaussian => {
                    let pred = prior.forward_gaussian(batch.clone())?;
                    let nll = read_scalar_f32(
                        temporal_prior_gaussian_nll(&pred, batch.clone())?,
                        "eval gaussian nll",
                    )?;
                    (pred.mean, Some(f64::from(nll)))
                }
                TemporalPriorHead::EnergyDistance { noise_dim } => {
                    let noise =
                        draw_energy_noise(b, energy_samples, s, noise_dim, &mut eval_rng, device)?;
                    let samples = prior.forward_energy_samples(batch.clone(), noise)?;
                    let ed = read_scalar_f32(
                        temporal_prior_energy_distance(samples.clone(), batch.clone())?,
                        "eval energy distance",
                    )?;
                    let point_mean = samples.mean_dim(1).reshape([b, s, f, d]);
                    (point_mean, Some(f64::from(ed)))
                }
            };
            let huber_val = f64::from(read_scalar_f32(
                temporal_prior_huber_loss(point_pred.clone(), batch.clone(), huber_delta)?,
                "eval common huber loss",
            )?);
            let primary_val = stochastic_score.unwrap_or(huber_val);
            if !primary_val.is_finite() || !huber_val.is_finite() {
                return Err(Error::NonFinite {
                    context: "temporal prior evaluation metric",
                });
            }
            primary_sum += primary_val * weight;
            huber_sum += huber_val * weight;
            windows_evaluated += b;

            let gt = read_vec_f32(batch, "eval ground-truth")?;
            let pr = read_vec_f32(point_pred, "eval prediction")?;

            let block_stride = f * d;
            let win_stride = s * block_stride;
            for w in 0..b {
                let w_base = w * win_stride;
                for t in 1..s {
                    let cur_base = w_base + t * block_stride;
                    let prev_base = w_base + (t - 1) * block_stride;
                    let prev_last_frame = prev_base + (f - 1) * d;

                    let mut seam_sq = 0.0f64;
                    for c in 0..d {
                        let diff = f64::from(pr[cur_base + c]) - f64::from(gt[prev_last_frame + c]);
                        seam_sq += diff * diff;
                    }
                    seam_jump_sum += seam_sq.sqrt();
                    seam_jump_count += 1;

                    for fr in 0..f {
                        let cur_fr = cur_base + fr * d;
                        let prev_fr = prev_base + fr * d;
                        if fr > 0 {
                            let prev_in_block = cur_base + (fr - 1) * d;
                            let mut step_sq = 0.0f64;
                            for c in 0..d {
                                let diff =
                                    f64::from(gt[cur_fr + c]) - f64::from(gt[prev_in_block + c]);
                                step_sq += diff * diff;
                            }
                            within_jump_sum += step_sq.sqrt();
                            within_jump_count += 1;
                        }
                        for c in 0..d {
                            let y = f64::from(gt[cur_fr + c]);
                            let p = f64::from(pr[cur_fr + c]);
                            let r = f64::from(gt[prev_fr + c]);
                            let h = f64::from(gt[prev_last_frame + c]);
                            causal_sq_err += (p - y) * (p - y);
                            repeat_sq_err += (r - y) * (r - y);
                            hold_sq_err += (h - y) * (h - y);
                            causal_elems += 1;
                        }
                    }
                }
            }
            Ok(())
        },
    )?;

    let denom_w = windows_evaluated as f64;
    let denom_e = causal_elems as f64;
    let causal_mse = causal_sq_err / denom_e;
    let repeat_prev_block_mse = repeat_sq_err / denom_e;
    let hold_last_frame_mse = hold_sq_err / denom_e;
    let mse_gain_vs_hold_last_frame = (hold_last_frame_mse > 0.0)
        .then_some((hold_last_frame_mse - causal_mse) / hold_last_frame_mse);
    let mean_seam = if seam_jump_count > 0 {
        seam_jump_sum / seam_jump_count as f64
    } else {
        0.0
    };
    let block_boundary_jump_ratio = if within_jump_count > 0 {
        let mean_within = within_jump_sum / within_jump_count as f64;
        (mean_within > 0.0).then_some(mean_seam / mean_within)
    } else {
        None
    };

    let primary_loss = primary_sum / denom_w;
    Ok(TemporalPriorEvalMetrics {
        windows_evaluated,
        primary_loss,
        huber_loss: huber_sum / denom_w,
        causal_mse,
        repeat_prev_block_mse,
        hold_last_frame_mse,
        mse_gain_vs_hold_last_frame,
        gaussian_nll: matches!(cfg.head, TemporalPriorHead::DiagonalGaussian)
            .then_some(primary_loss),
        energy_distance: matches!(cfg.head, TemporalPriorHead::EnergyDistance { .. })
            .then_some(primary_loss),
        block_boundary_jump_ratio,
    })
}

/// Reject deterministic Huber workloads where the maximum per-element backward
/// gradient `huber_delta / supervised_elements` underflows normal positive `f32`
/// (preventing silent zero-gradient steps on both CPU and FTZ GPUs).
fn validate_huber_gradient_scale(
    cfg: &TemporalPriorConfig,
    batch: usize,
    seq_blocks: usize,
    huber_delta: f32,
) -> Result<()> {
    if !matches!(cfg.head, TemporalPriorHead::DeterministicHuber) {
        return Ok(());
    }
    // The start embedding predicts the first block, so the mean includes it.
    let supervised_elems = batch
        .checked_mul(seq_blocks)
        .and_then(|v| v.checked_mul(cfg.block_frames))
        .and_then(|v| v.checked_mul(cfg.latent_dim))
        .ok_or_else(|| {
            Error::validation("temporal prior Huber supervised element count overflow")
        })?;
    if supervised_elems == 0 {
        return Err(Error::validation(
            "temporal prior Huber supervised element count must be non-zero",
        ));
    }
    // Burn rounds the reciprocal to the tensor dtype before multiplying.
    let mean_scale = (1.0 / supervised_elems as f64) as f32;
    let max_elem_grad = huber_delta * mean_scale;
    if !max_elem_grad.is_finite() || max_elem_grad < f32::MIN_POSITIVE {
        return Err(Error::validation(format!(
            "deterministic Huber max per-element gradient ({huber_delta} / {supervised_elems} = {max_elem_grad:e}) underflows normal positive f32"
        )));
    }
    Ok(())
}

fn read_scalar_f32(tensor: Tensor<1>, label: &str) -> Result<f32> {
    tensor
        .try_into_scalar::<f32>()
        .map_err(|err| Error::validation(format!("{label} scalar readback failed: {err}")))
}

fn read_vec_f32<const D: usize>(tensor: Tensor<D>, label: &str) -> Result<Vec<f32>> {
    tensor
        .try_into_data()
        .map_err(|err| Error::validation(format!("{label} readback failed: {err}")))?
        .try_into_vec::<f32>()
        .map_err(|err| Error::validation(format!("{label} f32 conversion failed: {err:?}")))
}

fn draw_energy_noise(
    batch: usize,
    samples: usize,
    seq_blocks: usize,
    noise_dim: usize,
    rng: &mut PriorRngState,
    device: &Device,
) -> Result<Tensor<4>> {
    let total = batch
        .checked_mul(samples)
        .and_then(|v| v.checked_mul(seq_blocks))
        .and_then(|v| v.checked_mul(noise_dim))
        .ok_or_else(|| Error::validation("energy noise shape overflow"))?;
    let draws = rng.draw_standard_normal(total)?;
    Ok(Tensor::from_data(
        TensorData::new(draws, [batch, samples, seq_blocks, noise_dim]),
        device,
    ))
}

/// Reject duplicate Burn `ParamId`s so `GradientsParams` cannot overwrite one
/// parameter's gradient and leave another un-updated.
fn ensure_unique_param_ids(prior: &TemporalPrior) -> Result<()> {
    struct UniqueIds {
        seen: HashSet<ParamId>,
        duplicate: bool,
    }
    impl ModuleVisitor for UniqueIds {
        fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
            if !self.seen.insert(param.id) {
                self.duplicate = true;
            }
        }
    }
    let mut visitor = UniqueIds {
        seen: HashSet::new(),
        duplicate: false,
    };
    prior.visit(&mut visitor);
    if visitor.duplicate {
        return Err(Error::validation(
            "temporal prior snapshot contains duplicate parameter IDs",
        ));
    }
    Ok(())
}

/// Validate detached input batch finiteness and `max_abs_latent` bound before forward.
fn ensure_bounded_input(blocks: &Tensor<4>, max_abs: f32) -> Result<()> {
    let non_finite = blocks.clone().is_finite().bool_not().float().sum();
    let over = blocks
        .clone()
        .abs()
        .lower_equal_elem(max_abs)
        .bool_not()
        .float()
        .sum();
    let counts = read_vec_f32(
        Tensor::cat(vec![non_finite, over], 0),
        "training input check",
    )?;
    if counts.first().copied().unwrap_or(1.0) != 0.0 {
        return Err(Error::NonFinite {
            context: "temporal prior training input",
        });
    }
    if counts.get(1).copied().unwrap_or(1.0) != 0.0 {
        return Err(Error::validation(format!(
            "temporal prior training input exceeds max_abs_latent {max_abs}"
        )));
    }
    Ok(())
}

/// Normalize only for the L2 reduction. Applying the clip ratio to the original
/// gradients preserves small, representable components across large dynamic ranges.
pub(super) fn validate_and_clip_gradients(
    prior: &TemporalPrior,
    grads: &mut GradientsParams,
    clip_norm: Option<f32>,
) -> Result<()> {
    struct Inspect<'a> {
        grads: &'a GradientsParams,
        nonfinite: Vec<Tensor<1>>,
        maxes: Vec<Tensor<1>>,
        missing: Vec<usize>,
    }
    impl ModuleVisitor for Inspect<'_> {
        fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
            if let Some(g) = self.grads.get::<D>(param.id) {
                self.nonfinite
                    .push(g.clone().is_finite().bool_not().float().sum().reshape([1]));
                self.maxes.push(g.abs().max().reshape([1]));
            } else {
                self.missing.push(self.maxes.len() + self.missing.len());
            }
        }
    }
    let mut inspect = Inspect {
        grads,
        nonfinite: Vec::new(),
        maxes: Vec::new(),
        missing: Vec::new(),
    };
    prior.visit(&mut inspect);
    if !inspect.missing.is_empty() {
        return Err(Error::validation(format!(
            "temporal prior backward produced missing gradients at parameter indices {:?}",
            inspect.missing
        )));
    }
    if inspect.maxes.is_empty() {
        return Err(Error::validation(
            "temporal prior backward produced no gradients",
        ));
    }
    let bad = read_scalar_f32(
        Tensor::cat(inspect.nonfinite, 0).sum(),
        "temporal prior gradient finiteness",
    )?;
    if !bad.is_finite() || bad > 0.0 {
        return Err(Error::NonFinite {
            context: "temporal prior gradients",
        });
    }
    let max_abs = read_scalar_f32(
        Tensor::cat(inspect.maxes, 0).max(),
        "temporal prior gradient max",
    )?;
    if !max_abs.is_finite() {
        return Err(Error::NonFinite {
            context: "temporal prior gradients",
        });
    }
    let Some(clip) = clip_norm else {
        return Ok(());
    };
    if max_abs == 0.0 {
        return Ok(());
    }

    struct ScaledSumSq<'a> {
        grads: &'a GradientsParams,
        divisor: f32,
        terms: Vec<Tensor<1>>,
    }
    impl ModuleVisitor for ScaledSumSq<'_> {
        fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
            if let Some(g) = self.grads.get::<D>(param.id) {
                self.terms.push(
                    g.div_scalar(self.divisor)
                        .powf_scalar(2.0)
                        .sum()
                        .reshape([1]),
                );
            }
        }
    }
    // Keep the divisor and its reciprocal normal, even for a reciprocal-based backend.
    let divisor = max_abs.clamp(f32::MIN_POSITIVE, f32::MIN_POSITIVE.recip());
    let mut sum_sq = ScaledSumSq {
        grads,
        divisor,
        terms: Vec::new(),
    };
    prior.visit(&mut sum_sq);
    let partials = read_vec_f32(
        Tensor::cat(sum_sq.terms, 0),
        "temporal prior scaled gradient sum_sq",
    )?;
    let sum_sq_f64: f64 = partials.into_iter().map(f64::from).sum();
    let scaled_norm_f64 = sum_sq_f64.sqrt();
    let global_norm_f64 = f64::from(divisor) * scaled_norm_f64;
    if !scaled_norm_f64.is_finite() || scaled_norm_f64 <= 0.0 || !global_norm_f64.is_finite() {
        return Err(Error::NonFinite {
            context: "temporal prior gradient norm",
        });
    }
    if global_norm_f64 <= f64::from(clip) {
        return Ok(());
    }
    // Split tiny ratios into normal factors <= 1. Even MIN_POSITIVE / MAX
    // needs at most two exact power-of-two shifts before the final multiply.
    let mut ratio = f64::from(clip) / global_norm_f64;
    let mut shifted_max = max_abs;
    let mut shifts = 0;
    while shifts < 2 && ratio < f64::from(f32::MIN_POSITIVE) {
        ratio /= f64::from(f32::MIN_POSITIVE);
        shifted_max *= f32::MIN_POSITIVE;
        shifts += 1;
    }
    let factor = ratio as f32;
    if !factor.is_finite() {
        return Err(Error::NonFinite {
            context: "temporal prior gradient clip factor",
        });
    }
    // Even the largest component would vanish on a flush-to-zero backend.
    if factor < f32::MIN_POSITIVE || shifted_max * factor < f32::MIN_POSITIVE {
        return Err(Error::validation(
            "temporal prior clipped gradient maximum underflows normal positive f32",
        ));
    }

    struct ScaleGrads<'a> {
        grads: &'a mut GradientsParams,
        shifts: u8,
        factor: f32,
    }
    impl ModuleVisitor for ScaleGrads<'_> {
        fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
            if let Some(mut g) = self.grads.remove::<D>(param.id) {
                for _ in 0..self.shifts {
                    g = g.mul_scalar(f32::MIN_POSITIVE);
                }
                self.grads.register(param.id, g.mul_scalar(self.factor));
            }
        }
    }
    let mut scaler = ScaleGrads {
        grads,
        shifts,
        factor,
    };
    prior.visit(&mut scaler);
    Ok(())
}

/// Verify every float parameter is F32, resides on `expected_device`, and is
/// finite using a single float violation sum (safe on narrow-bool backends).
fn ensure_params_f32_on_device_and_finite(
    prior: &TemporalPrior,
    expected_device: &Device,
) -> Result<()> {
    struct ParamCheck<'a> {
        expected_device: &'a Device,
        terms: Vec<Tensor<1>>,
        bad_dtype: Option<burn::tensor::DType>,
        device_mismatch: bool,
    }
    impl ModuleVisitor for ParamCheck<'_> {
        fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
            let val = param.val();
            if val.dtype() != burn::tensor::DType::F32 {
                if self.bad_dtype.is_none() {
                    self.bad_dtype = Some(val.dtype());
                }
                return;
            }
            if !same_execution_context(&val.device(), self.expected_device) {
                self.device_mismatch = true;
                return;
            }
            let v = val.is_finite().bool_not().float().sum().reshape([1]);
            self.terms.push(v);
        }
    }
    let mut visitor = ParamCheck {
        expected_device,
        terms: Vec::new(),
        bad_dtype: None,
        device_mismatch: false,
    };
    prior.visit(&mut visitor);
    if let Some(dt) = visitor.bad_dtype {
        return Err(Error::validation(format!(
            "temporal prior parameter has unsupported dtype {dt:?}, expected F32"
        )));
    }
    if visitor.device_mismatch {
        return Err(Error::validation(
            "temporal prior parameter device or autodiff context differs from the trainer/evaluator",
        ));
    }
    if visitor.terms.is_empty() {
        return Err(Error::validation(
            "temporal prior exposes no float parameters",
        ));
    }
    let bad = read_scalar_f32(
        Tensor::cat(visitor.terms, 0).sum(),
        "temporal prior parameter finiteness",
    )?;
    if !bad.is_finite() || bad > 0.0 {
        return Err(Error::NonFinite {
            context: "temporal prior parameters",
        });
    }
    Ok(())
}

fn ensure_optimizer_finite(optimizer: &PriorOptimizer) -> Result<()> {
    let terms = optimizer.moment_violations();
    if terms.is_empty() {
        return Err(Error::validation(
            "temporal prior optimizer produced no state; step discarded",
        ));
    }
    let bad = read_scalar_f32(
        Tensor::cat(terms, 0).sum(),
        "temporal prior Adam state finiteness",
    )?;
    if !bad.is_finite() || bad > 0.0 {
        return Err(Error::NonFinite {
            context: "temporal prior Adam optimizer moments",
        });
    }
    Ok(())
}
