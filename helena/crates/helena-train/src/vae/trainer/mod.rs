use burn::config::Config;
use burn::module::Module;
use burn::optim::AdamConfig;
use burn::tensor::{Device, Tensor, TensorData};
use rand::rngs::StdRng;
use rand::{Rng, SeedableRng};
use rand_distr::StandardNormal;
use serde::{Deserialize, Serialize};

use helena::Result;
use helena_model::{
    NoiseBandSynth, Vae, VaeBetaSchedule, VaeConditioningConfig, VaeConfig, VaeParams,
    deserialize_present_logvar_clamp,
};

use crate::trainer::{LearningRate, SteppableModule};

use super::diagnostics::VaeStepDiagnostics;
use super::objective::VaeObjective;
use super::smoothness::InterpolationConsistency;

const LOSS_SPIKE_EMA_ALPHA: f64 = 0.01;
const LOSS_SPIKE_FACTOR: f64 = 10.0;

const DEFAULT_LEARNING_RATE: f64 = 1e-4;

fn default_learning_rate() -> f64 {
    DEFAULT_LEARNING_RATE
}

/// Configuration for a [`VaeTrainer`]: the optimizer hyperparameters and optional
/// training-time posterior `logvar` clamp.
///
/// The reconstruction/KL trade-off (β) and the reconstruction resolutions live in the
/// [`VaeObjective`] handed to [`init`](Self::init), not here, so the objective stays the
/// single owner of the loss definition (`SYNTH-5a`). Construct via [`Self::new`] and its
/// `with_*` builders; the struct is `#[non_exhaustive]` so additive optimizer controls do
/// not become downstream source breaks. Serialized configs omit default `lr_schedule` and
/// `logvar_clamp` fields and default them on load so legacy `{ learning_rate, seed }`
/// payloads remain readable.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
#[non_exhaustive]
pub struct VaeTrainerConfig {
    /// Adam base learning rate.
    #[serde(default = "default_learning_rate")]
    pub learning_rate: f64,
    /// Seed for the trainer's *owned* host RNG (the reparameterization ε and the
    /// smoothness probe direction δ). Replay is a local property of this seed (A9):
    /// two runs with the same `seed`, config, and data produce bit-identical loss
    /// curves, independent of any process-global backend RNG state.
    #[serde(default)]
    pub seed: u64,
    /// Schedule for applying `learning_rate` over optimization steps.
    #[serde(default, skip_serializing_if = "VaeLrSchedule::is_constant")]
    pub lr_schedule: VaeLrSchedule,
    /// Optional training-time `[min, max]` clamp on encoder `posterior.logvar`.
    #[serde(
        default,
        skip_serializing_if = "Option::is_none",
        deserialize_with = "deserialize_present_logvar_clamp"
    )]
    pub logvar_clamp: Option<VaeLogvarClamp>,
}

impl std::fmt::Display for VaeTrainerConfig {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(&burn::config::config_to_json(self))
    }
}

impl Default for VaeTrainerConfig {
    fn default() -> Self {
        Self::new()
    }
}

impl Config for VaeTrainerConfig {}

impl VaeTrainerConfig {
    /// Construct a trainer config with default hyperparameters (`learning_rate = 1e-4`,
    /// constant schedule, unclamped `logvar`, `seed = 0`).
    pub const fn new() -> Self {
        Self {
            learning_rate: DEFAULT_LEARNING_RATE,
            lr_schedule: VaeLrSchedule::Constant,
            logvar_clamp: None,
            seed: 0,
        }
    }

    /// Set the base Adam learning rate.
    pub const fn with_learning_rate(mut self, learning_rate: f64) -> Self {
        self.learning_rate = learning_rate;
        self
    }

    /// Set the optimizer learning-rate schedule.
    pub const fn with_lr_schedule(mut self, lr_schedule: VaeLrSchedule) -> Self {
        self.lr_schedule = lr_schedule;
        self
    }

    /// Set or clear the training-time posterior `logvar` clamp.
    pub const fn with_logvar_clamp(mut self, logvar_clamp: Option<VaeLogvarClamp>) -> Self {
        self.logvar_clamp = logvar_clamp;
        self
    }

    /// Set the host RNG seed for reparameterization and smoothness probes.
    pub const fn with_seed(mut self, seed: u64) -> Self {
        self.seed = seed;
        self
    }

    /// Validate optimizer hyperparameters before allocating tensors or opening checkpoints.
    pub fn validate(&self) -> Result<()> {
        let learning_rate = LearningRate::new(self.learning_rate)?;
        self.lr_schedule.validate_for_base_lr(learning_rate.get())
    }

    /// Assemble a fresh trainer from a VAE backbone config and its reconstruction + KL objective.
    ///
    /// Takes the [`VaeConfig`] rather than a pre-built [`Vae`] so the trainer *owns* the
    /// architecture that produced its weights: a checkpoint records this exact config, and
    /// reload rebuilds the skeleton from it (`SYNTH-5c`). Building internally also makes the
    /// stored config and the trained networks provably one and the same, an invariant a
    /// caller-supplied `Vae` could violate. `objective` and `device` share the backend
    /// device the VAE is built on. The config and learning rate are validated at the trust
    /// boundary (a typed error, not a panic) before ownership is taken.
    pub fn init(
        &self,
        config: &VaeConfig,
        objective: VaeObjective,
        beta_schedule: VaeBetaSchedule,
        smoothness: Option<InterpolationConsistency>,
        diagnostics: VaeStepDiagnostics,
        device: &Device,
    ) -> Result<VaeTrainer> {
        self.validate()?;
        config.validate()?;
        validate_objectives(config, &objective, smoothness.as_ref(), device)?;
        let vae = config.try_init(device)?;
        let (encoder, decoder, synth) = vae.into_parts();
        let params = VaeParams::from_parts(encoder, decoder);
        self.init_with_parts(VaeTrainerInit {
            config,
            params,
            synth,
            objective,
            beta_schedule,
            smoothness,
            diagnostics,
            device,
            steps_completed: 0,
        })
    }

    pub(crate) fn init_with_parts(&self, init: VaeTrainerInit<'_>) -> Result<VaeTrainer> {
        // The finite-positive learning-rate and schedule invariants are validated once
        // here at the trust boundary.
        self.validate()?;
        let learning_rate = LearningRate::new(self.learning_rate)?;
        init.config.validate()?;
        validate_objectives(
            init.config,
            &init.objective,
            init.smoothness.as_ref(),
            init.device,
        )?;
        let total_stride = init.config.encoder.total_stride();
        // The smoothness objective decodes probe clips of the reconstruction's length, so a
        // clip must satisfy every active objective's framing minimum.
        let min_signal_len = init.objective.min_signal_len().max(
            init.smoothness
                .as_ref()
                .map_or(0, InterpolationConsistency::min_signal_len),
        );
        Ok(VaeTrainer {
            params: SteppableModule::new(init.params),
            synth: init.synth,
            objective: init.objective,
            beta_schedule: init.beta_schedule,
            smoothness: init.smoothness,
            diagnostics: init.diagnostics,
            optimizer: AdamConfig::new().init(),
            learning_rate: learning_rate.get(),
            lr_schedule: self.lr_schedule,
            logvar_clamp: self.logvar_clamp,
            input_channels: init.config.encoder.in_channels,
            total_stride,
            min_signal_len,
            config: init.config.clone(),
            device: init.device.clone(),
            steps_completed: init.steps_completed,
            loss_ema: None,
            rng: StdRng::seed_from_u64(self.seed),
        })
    }
}

pub(crate) fn validate_min_covariance_workload_for_len(
    config: &VaeConfig,
    spread: Option<helena_model::VaeLatentSpread>,
    min_signal_len: usize,
) -> Result<()> {
    let Some(spread) = spread else {
        return Ok(());
    };
    let total_stride = config.encoder.total_stride();
    let min_observations = min_signal_len.div_ceil(total_stride).max(2);
    spread.validate_covariance_workload(config.encoder.latent_dim, min_observations)
}

fn validate_objectives(
    config: &VaeConfig,
    objective: &VaeObjective,
    smoothness: Option<&InterpolationConsistency>,
    device: &Device,
) -> Result<()> {
    crate::runtime::require_training_device(device)?;
    objective.validate_training_device(device)?;
    if let Some(smoothness) = smoothness {
        smoothness.validate_training_device(device)?;
    }
    let min_signal_len = objective
        .min_signal_len()
        .max(smoothness.map_or(0, InterpolationConsistency::min_signal_len));
    validate_min_covariance_workload_for_len(config, objective.latent_spread(), min_signal_len)
}

pub(crate) struct VaeTrainerInit<'a> {
    pub(crate) config: &'a VaeConfig,
    pub(crate) params: VaeParams,
    pub(crate) synth: NoiseBandSynth,
    pub(crate) objective: VaeObjective,
    pub(crate) beta_schedule: VaeBetaSchedule,
    pub(crate) smoothness: Option<InterpolationConsistency>,
    pub(crate) diagnostics: VaeStepDiagnostics,
    pub(crate) device: &'a Device,
    pub(crate) steps_completed: u64,
}

/// A causal continuous-latent VAE under training (`SYNTH-5b`).
///
/// One [`train_step`](crate::trainer::TrainStep::train_step) reconstructs a waveform
/// clip through the reparameterized autoencoder, scores it with the reconstruction + KL
/// [`VaeObjective`] (`SYNTH-5a`), and steps an optimizer over the encoder + decoder
/// [`VaeParams`]. The gradient-free [`NoiseBandSynth`] decode stage rides alongside the
/// params, out of the optimized module, mirroring the [`Vae`] composite's own boundary.
/// It drives the same generic [`Trainer`](crate::Trainer) loop as the conditional-generator
/// trainers, over a [`WaveformBatch`](crate::vae::WaveformBatch) rather than a `TrainBatch`.
///
/// The reparameterization ε and the smoothness probe direction δ draw from the trainer's
/// *owned* host [`StdRng`], seeded at construction (A9), never the process-global backend
/// RNG. Replay is therefore local to this trainer's seed, so two same-seeded runs are
/// bit-identical even under parallel `cargo test`. The deterministic inference path decodes
/// the posterior mean and draws nothing.
///
/// The params live in a [`SteppableModule`] because a Burn optimizer step takes the module
/// by value; the wrapper keeps them present between steps by construction.
pub struct VaeTrainer {
    params: SteppableModule<VaeParams>,
    synth: NoiseBandSynth,
    objective: VaeObjective,
    beta_schedule: VaeBetaSchedule,
    /// The optional interpolation-consistency smoothness term (`SYNTH-6`). `None` trains on
    /// reconstruction + KL alone (and skips the probe decodes); `Some` adds the smoothness
    /// penalty over a random latent-interpolation step each step.
    smoothness: Option<InterpolationConsistency>,
    diagnostics: VaeStepDiagnostics,
    optimizer: burn::optim::ModuleOptimizer,
    learning_rate: f64,
    lr_schedule: VaeLrSchedule,
    logvar_clamp: Option<VaeLogvarClamp>,
    input_channels: usize,
    total_stride: usize,
    min_signal_len: usize,
    /// The backbone config, retained so a checkpoint can record the architecture and β
    /// that produced these weights and reload can rebuild the skeleton (`SYNTH-5c`).
    config: VaeConfig,
    device: Device,
    steps_completed: u64,
    loss_ema: Option<f64>,
    /// The owned host RNG for ε and δ. Seeded once at construction; its draw order is
    /// fixed and documented on [`train_step`](crate::trainer::TrainStep::train_step) so
    /// replay is exact.
    rng: StdRng,
}

impl VaeTrainer {
    /// The encoder + decoder under training on the autodiff backend.
    pub fn params(&self) -> &VaeParams {
        self.params.get()
    }

    /// The trained VAE projected onto the inference backend: a validated, ready-to-run
    /// pipeline for in-memory inference, the twin of
    /// [`load_vae`](crate::checkpoint::load_vae) (which reassembles the same pipeline from a
    /// checkpoint). Projects the encoder/decoder off the autodiff backend, rebuilds the
    /// gradient-free synth from config, and reassembles via
    /// [`Vae::from_conditioned_parts`]. The reassembly cannot fail: the trainer was built
    /// from a config [`VaeConfig::validate`] accepted, so the composition invariants
    /// already hold.
    pub fn trained_vae(&self) -> Vae {
        let (encoder, decoder) = self.params().valid().into_parts();
        let synth = self
            .config
            .synth
            .try_init(&self.device.clone().inner())
            .expect("a trainer built from a validated config yields a valid synth");
        Vae::from_conditioned_parts(encoder, decoder, synth, self.config.conditioning)
            .expect("a trainer built from a validated config yields a composable Vae")
    }

    fn beta_for_next_step(&self) -> f64 {
        self.beta_schedule
            .beta_for_completed_steps(self.objective.beta(), self.steps_completed)
    }

    fn learning_rate_for_next_step(&self) -> f64 {
        self.lr_schedule
            .learning_rate_for_validated_base_lr(self.learning_rate, self.steps_completed)
    }

    /// Draw a standard-normal tensor the same shape as `like`, from the trainer's
    /// *owned* host RNG, and upload it (A9).
    ///
    /// The compact latent makes host generation + a single [`TensorData`] upload cheap,
    /// and it is what makes VAE replay a local property of the trainer's seed rather than
    /// of the process-global backend RNG. Takes `&mut self` for the RNG; the device is the
    /// trainer's fixed one, matching `like`.
    fn host_normal_like(&mut self, like: &Tensor<3>) -> Tensor<3> {
        let dims = like.dims();
        let n = dims[0] * dims[1] * dims[2];
        let values: Vec<f32> = (0..n).map(|_| self.rng.sample(StandardNormal)).collect();
        Tensor::<3>::from_data(TensorData::new(values, dims), &self.device)
    }

    pub(super) fn decoder_conditioning(
        &self,
        batch: &super::batch::WaveformBatch,
        latent_frames: usize,
    ) -> Result<Option<Tensor<3>>> {
        match self.config.conditioning {
            VaeConditioningConfig::Disabled => Ok(None),
            VaeConditioningConfig::FrameEnergy { channels }
            | VaeConditioningConfig::FrameEnergyFilm { channels }
            | VaeConditioningConfig::FrameEnergyBodyFilm { channels } => {
                let conditioning = batch.frame_energy_conditioning(self.total_stride)?;
                if conditioning.feature_dim() != channels || conditioning.frames() != latent_frames
                {
                    return Err(helena::Error::shape(
                        vec![channels, latent_frames],
                        vec![conditioning.feature_dim(), conditioning.frames()],
                    ));
                }
                Ok(Some(conditioning.to_tensor(&self.device)))
            }
        }
    }

    fn next_loss_ema(previous: Option<f64>, loss: f32) -> (Option<f64>, bool) {
        let loss = f64::from(loss);
        let next = previous.map_or(loss, |ema| {
            (1.0 - LOSS_SPIKE_EMA_ALPHA) * ema + LOSS_SPIKE_EMA_ALPHA * loss
        });
        let spike = previous.is_some_and(|ema| ema > 0.0 && loss >= ema * LOSS_SPIKE_FACTOR);
        (Some(next), spike)
    }
}

mod checkpoint;
mod schedule;
mod step;

pub use helena_model::{MAX_LOGVAR_CLAMP_BOUND, MIN_LOGVAR_CLAMP_BOUND, VaeLogvarClamp};
pub use schedule::VaeLrSchedule;

#[cfg(test)]
mod tests;
