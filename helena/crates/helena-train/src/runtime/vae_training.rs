use std::num::NonZeroU64;
use std::path::Path;

use burn::tensor::Device;
use helena::{Error, RecipeFingerprint, Result};
use helena_model::weights::load_declared_weights;
use helena_model::{
    NoiseBandSynth, VaeBetaSchedule, VaeCheckpointMeta, VaeConfig, VaeFreeBits, VaeLatentSpread,
    VaeParams,
};

use super::VaeTrainingBackend;
use crate::metrics::RunMetrics;
use crate::mrstft::MultiResolutionStftLoss;
use crate::trainer::{
    CheckpointSchedule, NoTrainProgress, SaveCheckpoint, SynchronizedTrainStep, TrainProgress,
    Trainer,
};
use crate::vae::{
    ComplexStftLoss, FineDetailWaveformLoss, FrameEnergyVariationLoss, InterpolationConsistency,
    VaeObjective, VaeReconstructionObjective, VaeStepDiagnostics, VaeTrainerConfig, VaeTrainerInit,
    WaveformBatch, WaveformL1Loss,
};

/// Optional interpolation-consistency smoothness settings for a VAE run.
#[derive(Clone, Copy, Debug)]
pub struct InterpolationConsistencySpec {
    /// Penalty weight λ.
    pub weight: f64,
    /// Latent probe scale ε.
    pub perturbation: f64,
}

/// A fully specified causal-VAE training run.
pub struct VaeTrainSpec<'a> {
    /// The rate-consistent VAE architecture to train.
    pub config: &'a VaeConfig,
    /// Self-supervised waveform clips, usually from
    /// [`crate::dataset::assemble_waveform_batches`].
    pub data: &'a [WaveformBatch],
    /// Optimizer settings.
    pub trainer: VaeTrainerConfig,
    /// β in `reconstruction + β·KL`.
    pub beta: f64,
    /// Schedule for applying `beta` over optimization steps.
    pub beta_schedule: VaeBetaSchedule,
    /// Optional posterior-mean spread policy for active-subspace training.
    pub latent_spread: Option<VaeLatentSpread>,
    /// Optional free-bits KL floor for active-subspace training.
    pub free_bits: Option<VaeFreeBits>,
    /// Reconstruction terms for decoded waveform training.
    pub reconstruction: VaeReconstructionSpec<'a>,
    /// Optional interpolation-consistency smoothness objective.
    pub smoothness: Option<InterpolationConsistencySpec>,
    /// Optional per-step VAE diagnostics that can add backend synchronization.
    pub diagnostics: VaeStepDiagnostics,
    /// Total optimization steps (nonzero at the type level).
    pub max_steps: NonZeroU64,
    /// Record a loss sample every `log_every` steps (nonzero at the type level).
    pub log_every: NonZeroU64,
    /// Optional synchronized step-timing warmup.
    pub step_timing_warmup_steps: Option<NonZeroU64>,
    /// Seed for weight init (backend RNG) and the trainer's owned host RNG (ε/δ).
    pub seed: u64,
    /// Concrete training backend. The checkpoint format stays backend-neutral.
    pub backend: VaeTrainingBackend,
    /// Checkpoint cadence, destination directory, and recipe hash.
    pub checkpoints: CheckpointSchedule,
    /// Optional starting checkpoint for continuation training.
    pub resume_from: Option<VaeResumeSpec<'a>>,
    /// Run identifier recorded in metrics and checkpoint provenance.
    pub run_id: String,
}

/// Backend-independent VAE reconstruction objective configuration.
#[derive(Clone, Copy, Debug)]
pub struct VaeReconstructionSpec<'a> {
    stft_resolutions: &'a [(usize, usize)],
    waveform_l1: WaveformL1Loss,
    complex_stft: ComplexStftLoss,
    fine_detail_waveform_l1: FineDetailWaveformLoss,
    frame_energy_variation: FrameEnergyVariationLoss,
}

impl<'a> VaeReconstructionSpec<'a> {
    /// MR-STFT-only reconstruction, matching the original objective.
    pub fn spectral(stft_resolutions: &'a [(usize, usize)]) -> Self {
        Self {
            stft_resolutions,
            waveform_l1: WaveformL1Loss::DISABLED,
            complex_stft: ComplexStftLoss::DISABLED,
            fine_detail_waveform_l1: FineDetailWaveformLoss::DISABLED,
            frame_energy_variation: FrameEnergyVariationLoss::DISABLED,
        }
    }

    /// MR-STFT plus optional final-waveform, phase-aware, and fine-detail terms.
    pub fn new(
        stft_resolutions: &'a [(usize, usize)],
        waveform_l1: WaveformL1Loss,
        complex_stft: ComplexStftLoss,
        fine_detail_waveform_l1: FineDetailWaveformLoss,
    ) -> Self {
        Self {
            stft_resolutions,
            waveform_l1,
            complex_stft,
            fine_detail_waveform_l1,
            frame_energy_variation: FrameEnergyVariationLoss::DISABLED,
        }
    }

    /// Attach final-waveform frame-energy variation supervision.
    pub fn with_frame_energy_variation(mut self, loss: FrameEnergyVariationLoss) -> Self {
        self.frame_energy_variation = loss;
        self
    }

    /// MR-STFT `(window, hop)` pairs used by reconstruction and smoothness.
    pub fn stft_resolutions(self) -> &'a [(usize, usize)] {
        self.stft_resolutions
    }

    /// Sample-domain reconstruction policy.
    pub fn waveform_l1(self) -> WaveformL1Loss {
        self.waveform_l1
    }

    /// Phase-aware complex-STFT reconstruction policy.
    pub fn complex_stft(self) -> ComplexStftLoss {
        self.complex_stft
    }

    /// Sample-domain reconstruction policy for the deterministic fine-detail stratum.
    pub fn fine_detail_waveform_l1(self) -> FineDetailWaveformLoss {
        self.fine_detail_waveform_l1
    }

    /// Final-waveform frame-energy variation policy.
    pub fn frame_energy_variation(self) -> FrameEnergyVariationLoss {
        self.frame_energy_variation
    }

    fn validate_against(self, config: &VaeConfig) -> Result<()> {
        if self.fine_detail_waveform_l1.is_enabled() && config.decoder.fine_detail.is_disabled() {
            return Err(Error::validation(
                "enabled fine_detail_loss requires a non-disabled vae.decoder.fine_detail",
            ));
        }
        if self.fine_detail_waveform_l1.requires_latent_skip_ablation()
            && !config.decoder.fine_detail_head.uses_latent_skip()
        {
            return Err(Error::validation(
                "fine_detail latent-skip correction loss requires a latent-skip decoder fine_detail_head",
            ));
        }
        if let Some(samples_per_frame) = self.frame_energy_variation.samples_per_frame()
            && samples_per_frame.get() != config.encoder.total_stride()
        {
            return Err(Error::validation(format!(
                "frame-energy variation samples_per_frame {} must equal encoder total stride {}",
                samples_per_frame,
                config.encoder.total_stride()
            )));
        }
        Ok(())
    }
}

/// Checkpoint identity used to initialize a VAE continuation run.
#[derive(Clone, Copy, Debug)]
pub struct VaeResumeSpec<'a> {
    /// Checkpoint directory containing `vae-checkpoint.json` and the weights blob.
    pub checkpoint_dir: &'a Path,
    /// Recipe fingerprint recorded by the source checkpoint (A6 reload gate).
    pub recipe: &'a RecipeFingerprint,
}

/// Train a causal continuous-latent VAE on waveform clips.
///
/// This is the self-supervised counterpart to [`super::train`]. It keeps the
/// concrete Burn backend inside `helena-train::runtime`, constructs the
/// reconstruction and optional smoothness objectives on the training device,
/// validates the VAE config before any tensor allocation, and drives the same
/// generic [`Trainer`] loop with VAE checkpoints.
pub fn train_vae(spec: VaeTrainSpec<'_>) -> Result<RunMetrics> {
    train_vae_with_progress(spec, &NoTrainProgress)
}

/// Train a causal continuous-latent VAE with progress callbacks.
pub fn train_vae_with_progress(
    spec: VaeTrainSpec<'_>,
    progress: &dyn TrainProgress,
) -> Result<RunMetrics> {
    let device = spec.backend.device()?;
    train_vae_on(spec, progress, device)
}

fn train_vae_on(
    spec: VaeTrainSpec<'_>,
    progress: &dyn TrainProgress,
    device: Device,
) -> Result<RunMetrics> {
    device.seed(spec.seed);

    spec.trainer.validate()?;
    spec.config.validate()?;
    spec.reconstruction.validate_against(spec.config)?;
    let min_signal_len = spec
        .reconstruction
        .stft_resolutions()
        .iter()
        .map(|&(window, _)| window)
        .max()
        .unwrap_or(0)
        .max(
            spec.reconstruction
                .frame_energy_variation()
                .samples_per_frame()
                .map_or(0, |width| width.get().saturating_mul(2)),
        );
    crate::vae::validate_min_covariance_workload_for_len(
        spec.config,
        spec.latent_spread,
        min_signal_len,
    )?;
    validate_vae_batch_channels(spec.config, spec.data)?;
    if let Some(latent_spread) = spec.latent_spread {
        let total_stride = spec.config.encoder.total_stride();
        for batch in spec.data {
            let observations = batch.frames() / total_stride;
            latent_spread
                .validate_covariance_workload(spec.config.encoder.latent_dim, observations)?;
        }
    }
    let reconstruction = VaeReconstructionObjective::new(
        MultiResolutionStftLoss::new(spec.reconstruction.stft_resolutions(), &device)?,
        spec.reconstruction.waveform_l1(),
        spec.reconstruction.complex_stft(),
        spec.reconstruction.fine_detail_waveform_l1(),
    )
    .with_frame_energy_variation(spec.reconstruction.frame_energy_variation());
    let mut objective = VaeObjective::new(reconstruction, spec.beta)?;
    if let Some(latent_spread) = spec.latent_spread {
        objective = objective.with_latent_spread(latent_spread);
    }
    if let Some(free_bits) = spec.free_bits {
        objective = objective.with_free_bits(free_bits);
    }
    let smoothness = spec
        .smoothness
        .map(|smoothness| {
            InterpolationConsistency::new(
                MultiResolutionStftLoss::new(spec.reconstruction.stft_resolutions(), &device)?,
                smoothness.weight,
                smoothness.perturbation,
            )
        })
        .transpose()?;

    let initial = initial_vae_parts(&spec, &device)?;
    // The trainer owns the host RNG for ε/δ, so one run seed replays regardless
    // of the backend RNG consumed by weight init.
    let trainer_config = spec.trainer.clone().with_seed(spec.seed);
    let mut trainer = trainer_config.init_with_parts(VaeTrainerInit {
        config: spec.config,
        params: initial.params,
        synth: initial.synth,
        objective,
        beta_schedule: spec.beta_schedule,
        smoothness,
        diagnostics: spec.diagnostics,
        device: &device,
        steps_completed: initial.steps_completed,
    })?;
    drive_vae(&mut trainer, &spec, progress)
}

struct InitialVaeParts {
    params: VaeParams,
    synth: NoiseBandSynth,
    steps_completed: u64,
}

fn initial_vae_parts(spec: &VaeTrainSpec<'_>, device: &Device) -> Result<InitialVaeParts> {
    let resume = match spec.resume_from {
        Some(resume) => {
            let meta = VaeCheckpointMeta::load_from_dir(resume.checkpoint_dir)?;
            validate_resume_checkpoint(&meta, spec, resume.recipe)?;
            Some((
                meta.provenance.resolve_weights(resume.checkpoint_dir)?,
                meta.provenance.step,
            ))
        }
        None => None,
    };

    let vae = spec.config.try_init(device)?;
    let (encoder, decoder, synth) = vae.into_parts();
    let skeleton = VaeParams::from_parts(encoder, decoder);
    let (params, steps_completed) = if let Some((weights, steps_completed)) = resume {
        let params = load_declared_weights(skeleton, weights)?;
        device.seed(spec.seed);
        (params, steps_completed)
    } else {
        (skeleton, 0)
    };
    Ok(InitialVaeParts {
        params,
        synth,
        steps_completed,
    })
}

fn validate_resume_checkpoint(
    meta: &VaeCheckpointMeta,
    spec: &VaeTrainSpec<'_>,
    expected_recipe: &RecipeFingerprint,
) -> Result<()> {
    meta.provenance.verify_recipe(expected_recipe)?;
    if serde_json::to_value(&meta.config)? != serde_json::to_value(spec.config)? {
        return Err(Error::validation(
            "resume checkpoint VAE config does not match this run config",
        ));
    }
    if meta.beta != spec.beta {
        return Err(Error::validation(format!(
            "resume checkpoint beta {} does not match this run beta {}",
            meta.beta, spec.beta
        )));
    }
    if meta.beta_schedule != spec.beta_schedule {
        return Err(Error::validation(
            "resume checkpoint beta_schedule does not match this run beta_schedule",
        ));
    }
    if meta.latent_spread != spec.latent_spread {
        return Err(Error::validation(
            "resume checkpoint latent_spread does not match this run latent_spread",
        ));
    }
    if meta.free_bits != spec.free_bits {
        return Err(Error::validation(
            "resume checkpoint free_bits does not match this run free_bits",
        ));
    }
    if meta.logvar_clamp != spec.trainer.logvar_clamp {
        return Err(Error::validation(
            "resume checkpoint logvar_clamp does not match this run logvar_clamp",
        ));
    }
    Ok(())
}

fn validate_vae_batch_channels(config: &VaeConfig, data: &[WaveformBatch]) -> Result<()> {
    let expected = config.encoder.in_channels;
    for (index, batch) in data.iter().enumerate() {
        let channels = usize::from(batch.channels());
        if channels != expected {
            return Err(Error::validation(format!(
                "vae batch {index} has {channels} channels but config expects {expected}"
            )));
        }
    }
    Ok(())
}

fn drive_vae<M: SynchronizedTrainStep<Batch = WaveformBatch> + SaveCheckpoint>(
    trainer: &mut M,
    spec: &VaeTrainSpec<'_>,
    progress: &dyn TrainProgress,
) -> Result<RunMetrics> {
    let driver = Trainer::new(spec.max_steps, spec.log_every);
    match spec.step_timing_warmup_steps {
        Some(warmup_steps) => driver
            .with_step_timing(warmup_steps)?
            .run_with_checkpoints_and_progress(
                trainer,
                spec.data,
                spec.run_id.clone(),
                &spec.checkpoints,
                progress,
            ),
        None => driver.run_with_checkpoints_and_progress(
            trainer,
            spec.data,
            spec.run_id.clone(),
            &spec.checkpoints,
            progress,
        ),
    }
}
