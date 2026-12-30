//! Resolve training and inference devices at the boundary.
//!
//! CPU training uses NdArray with reverse-mode autodiff. GPU training and
//! post-train diagnostics share one WGPU device. Inference uses untracked
//! tensors. Checkpoints store backend-independent f32 weights.

use std::num::NonZeroU64;

use burn::tensor::{Device, FloatDType};
use helena::diffusion::CosineSchedule;
use helena::{Error, LatentNorm, Result};

use crate::generator::BuiltinGenerator;
use crate::metrics::RunMetrics;
use crate::trainer::{
    CheckpointSchedule, NoTrainProgress, SaveCheckpoint, TrainBatch, TrainProgress, TrainStep,
    Trainer,
};

mod active_rank_runtime;
mod bakeoff_runtime;
mod corpus_group;
mod detail_adapter_training;
mod detail_macro_attention_training;
mod detail_macro_prior_training;
mod detail_training;
mod generation;
mod residual_probe_training;
mod vae_training;
mod waveform_overfit;

pub use active_rank_runtime::{
    VaeActiveRankRuntime, VaeActiveRankSpec, analyze_trained_vae_active_rank,
    analyze_trained_vae_active_rank_with_progress, analyze_trained_vae_active_rank_with_runtime,
    analyze_trained_vae_active_rank_with_runtime_and_progress,
};
pub use bakeoff_runtime::{BakeoffOutcome, BakeoffSpec, run_bakeoff};
pub use detail_adapter_training::{
    FrozenHaarDetailAdapterCorpus, HaarDetailAdapterCorpusRuntime, HaarDetailAdapterTrainSpec,
    freeze_trained_haar_detail_adapter_corpus,
    freeze_trained_haar_detail_adapter_corpus_with_progress,
    freeze_trained_haar_detail_adapter_corpus_with_runtime_and_progress, train_haar_detail_adapter,
    train_haar_detail_adapter_with_progress,
};
pub use detail_macro_attention_training::{
    FrozenHaarMacroAttentionCorpus, HaarMacroAttentionCorpusRuntime, HaarMacroAttentionCorpusSpec,
    HaarMacroAttentionTrainSpec, freeze_trained_haar_macro_attention_corpus,
    freeze_trained_haar_macro_attention_corpus_with_progress,
    freeze_trained_haar_macro_attention_corpus_with_runtime_and_progress,
    freeze_trained_vae_haar_macro_attention_corpus,
    freeze_trained_vae_haar_macro_attention_corpus_with_runtime_and_progress,
    train_haar_macro_attention, train_haar_macro_attention_with_progress,
};
pub use detail_macro_prior_training::{
    FrozenHaarMacroPriorCorpus, HaarMacroPriorTrainSpec, freeze_trained_haar_macro_prior_corpus,
    train_haar_macro_prior, train_haar_macro_prior_with_progress,
};
pub use detail_training::{
    FrozenHaarDetailCorpus, HaarDetailProbeTrainSpec, freeze_trained_vae_haar_detail_corpus,
    freeze_trained_vae_haar_detail_corpus_with_runtime_and_progress, train_haar_detail_probe,
    train_haar_detail_probe_with_progress,
};
pub use generation::{GenerateSpec, load_trained_generator};
pub use residual_probe_training::{
    FrozenResidualProbeCorpus, NoResidualProbeCorpusProgress, ResidualProbeCorpusProgress,
    ResidualProbeCorpusRuntime, ResidualProbeTrainSpec, freeze_trained_vae_residual_probe_corpus,
    freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress, train_residual_probe,
    train_residual_probe_with_progress,
};
pub use vae_training::{
    InterpolationConsistencySpec, VaeReconstructionSpec, VaeResumeSpec, VaeTrainSpec, train_vae,
    train_vae_with_progress,
};
pub use waveform_overfit::{
    WaveformAutoDecoderEvaluationSpec, WaveformAutoDecoderLatentAudits,
    WaveformAutoDecoderLatentFitAudit, WaveformAutoDecoderOverfit, WaveformAutoDecoderOverfitSpec,
    WaveformMlpEvaluationSpec, WaveformMlpOverfit, WaveformMlpOverfitSpec,
    train_waveform_auto_decoder_overfit, train_waveform_auto_decoder_overfit_with_progress,
    train_waveform_mlp_overfit, train_waveform_mlp_overfit_with_progress,
};

pub(crate) use helena_model::same_execution_device as same_execution_context;

pub(crate) fn require_training_device(device: &Device) -> Result<()> {
    if !device.is_autodiff() {
        return Err(Error::validation("training requires an autodiff device"));
    }
    require_f32_dtype(device.settings().float_dtype, "training")
}

/// After validation, commit the same defaults Burn will use for lazy weights.
/// A concurrent configure can win the race, so check the committed dtype.
pub(crate) fn lock_training_defaults(device: &Device) -> Result<()> {
    lock_f32_defaults(device, "training")
}

pub(crate) fn lock_f32_defaults(device: &Device, operation: &str) -> Result<()> {
    let settings =
        burn::backend::get_or_init_device_settings::<burn::backend::Dispatch>(device.as_dispatch());
    require_f32_dtype(settings.float_dtype, operation)
}

fn require_f32_dtype(dtype: FloatDType, operation: &str) -> Result<()> {
    if dtype != FloatDType::F32 {
        return Err(Error::validation(format!(
            "{operation} requires F32 runtime dtype, got {dtype:?}"
        )));
    }
    Ok(())
}

#[cfg(all(test, not(target_family = "wasm")))]
pub(crate) fn with_fresh_device(test: impl FnOnce(Device)) {
    const CHILD: &str = "HELENA_TRAIN_DEVICE_TEST";
    let thread = std::thread::current();
    let name = thread.name().unwrap();
    if std::env::var(CHILD).as_deref() == Ok(name) {
        test(helena_model::cpu_device());
        return;
    }
    let output = std::process::Command::new(std::env::current_exe().unwrap())
        .args(["--exact", name])
        .env(CHILD, name)
        .output()
        .unwrap();
    assert!(
        output.status.success() && String::from_utf8_lossy(&output.stdout).contains("1 passed"),
        "{output:?}"
    );
}

/// A fully specified training run on the default CPU backend.
pub struct TrainSpec<'a> {
    /// The resolved objective + backbone (the recipe; see [`BuiltinGenerator`]).
    pub generator: &'a BuiltinGenerator,
    /// Paired training examples (see [`crate::dataset::assemble_batches`]).
    pub data: &'a [TrainBatch],
    /// Fitted target normalization. Required by the diffusion variants; ignored by
    /// the `"mlp"` baseline, which regresses raw targets (PRD §16.4 floor).
    pub normalization: Option<LatentNorm>,
    /// Noise schedule for the diffusion variants.
    pub schedule: CosineSchedule,
    /// Total optimization steps (nonzero at the type level; the `max(1)` repair is gone).
    pub max_steps: NonZeroU64,
    /// Record a loss sample every `log_every` steps (nonzero at the type level).
    pub log_every: NonZeroU64,
    /// Seed for the backend RNG before initial weights are drawn. A fresh
    /// process (one `helena train` invocation) is then deterministic; the host
    /// step RNG that replays schedule time, noise, and dropout is seeded
    /// separately by the diffusion config (NFR-012).
    pub seed: u64,
    /// Checkpoint cadence, destination directory, and recipe hash.
    pub checkpoints: CheckpointSchedule,
    /// Run identifier recorded in metrics and checkpoint provenance.
    pub run_id: String,
}

/// Concrete backend used for VAE training.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum VaeTrainingBackend {
    /// Reverse-mode autodiff over the CPU `ndarray` backend.
    Cpu,
    /// Reverse-mode autodiff over Burn's WGPU backend.
    Wgpu,
}

impl VaeTrainingBackend {
    fn device(self) -> Result<Device> {
        let device = match self {
            Self::Cpu => helena_model::cpu_device(),
            Self::Wgpu => helena_model::wgpu_device()?,
        }
        .autodiff();
        require_training_device(&device)?;
        Ok(device)
    }

    /// Stable lowercase name for CLI reports and local run scripts.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Cpu => "cpu",
            Self::Wgpu => "wgpu",
        }
    }
}

/// Concrete backend used for direct waveform overfit training.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WaveformTrainingBackend {
    /// Reverse-mode autodiff over the CPU `ndarray` backend.
    Cpu,
    /// Reverse-mode autodiff over Burn's WGPU backend.
    Wgpu,
}

impl WaveformTrainingBackend {
    fn device(self) -> Result<Device> {
        let device = match self {
            Self::Cpu => helena_model::cpu_device(),
            Self::Wgpu => helena_model::wgpu_device()?,
        }
        .autodiff();
        require_training_device(&device)?;
        Ok(device)
    }

    /// Stable lowercase name for CLI reports and scripts.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Cpu => "cpu",
            Self::Wgpu => "wgpu",
        }
    }
}

/// Concrete backend used for VAE inference-only diagnostics.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum VaeInferenceBackend {
    /// Plain CPU ndarray tensors.
    Cpu,
    /// Burn's WGPU backend.
    Wgpu,
}

impl VaeInferenceBackend {
    /// Stable lowercase name for CLI reports and scripts.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Cpu => "cpu",
            Self::Wgpu => "wgpu",
        }
    }
}

/// Validate that the selected VAE training backend is usable in this process.
///
/// The WGPU initializer registers the selected device before model allocation.
pub fn validate_vae_training_backend(backend: VaeTrainingBackend) -> Result<()> {
    backend.device().map(drop)
}

/// Validate that the selected direct waveform training backend is usable.
pub fn validate_waveform_training_backend(backend: WaveformTrainingBackend) -> Result<()> {
    backend.device().map(drop)
}

/// Check the selected device's current defaults without allocating tensors.
pub fn validate_vae_inference_backend(backend: VaeInferenceBackend) -> Result<()> {
    let device = match backend {
        VaeInferenceBackend::Cpu => helena_model::cpu_device(),
        VaeInferenceBackend::Wgpu => helena_model::wgpu_device()?,
    };
    require_inference_device(&device)
}

fn require_inference_device(device: &Device) -> Result<()> {
    if device.is_autodiff() || device.settings().float_dtype != burn::tensor::FloatDType::F32 {
        return Err(Error::validation("inference requires a plain f32 device"));
    }
    Ok(())
}

/// Train `spec.generator` on the default CPU backend, publishing checkpoints.
///
/// Seeds the backend before constructing any model so initial weights are
/// reproducible, then dispatches the recipe:
///
/// - `"mlp"` -> [`MlpTrainer`](crate::MlpTrainer) (the L2 baseline; raw targets);
/// - `"diffusion"` -> a [`UNetDenoiser`](helena_model::UNetDenoiser) wrapped by
///   [`DiffusionTrainerConfig::from_denoiser`](crate::DiffusionTrainerConfig::from_denoiser);
/// - `"diffusion_mlp"` -> the default MLP denoiser via
///   [`DiffusionTrainerConfig::init`](crate::DiffusionTrainerConfig::init).
///
/// The diffusion variants require `normalization`; absent it the run fails before
/// any step with [`Error::Validation`], so a missing `fit-stats` artifact is a
/// clear precondition error rather than a silent un-normalized run.
pub fn train(spec: TrainSpec<'_>) -> Result<RunMetrics> {
    train_with_progress(spec, &NoTrainProgress)
}

/// Train `spec.generator` with progress callbacks.
pub fn train_with_progress(
    spec: TrainSpec<'_>,
    progress: &dyn TrainProgress,
) -> Result<RunMetrics> {
    let device = helena_model::cpu_device().autodiff();
    device.seed(spec.seed);

    match spec.generator {
        BuiltinGenerator::Mlp(config) => {
            let mut trainer = config.init(&device)?;
            drive(&mut trainer, &spec, progress)
        }
        BuiltinGenerator::Diffusion {
            trainer: config,
            backbone,
        } => {
            let normalization = require_normalization(&spec, "diffusion")?;
            // `BuiltinGenerator::Diffusion` has public fields, so a caller can
            // hand-build a config the resolver never validated; fail closed here
            // rather than panic inside `UNetDenoiser::init`.
            backbone.validate()?;
            let denoiser = backbone.init(&device);
            let mut trainer = config.from_denoiser(denoiser, normalization, spec.schedule)?;
            drive(&mut trainer, &spec, progress)
        }
        BuiltinGenerator::DiffusionMlp(config) => {
            let normalization = require_normalization(&spec, "diffusion_mlp")?;
            let mut trainer = config.init(normalization, spec.schedule, &device)?;
            drive(&mut trainer, &spec, progress)
        }
    }
}

/// Drive a concrete trainer through the generic loop with checkpointing.
///
/// This entry point serves the conditional-generator trainers, so it fixes the batch to
/// [`TrainBatch`]; a self-supervised trainer over a different batch drives the same loop
/// through its own entry point.
fn drive<M: TrainStep<Batch = TrainBatch> + SaveCheckpoint>(
    trainer: &mut M,
    spec: &TrainSpec<'_>,
    progress: &dyn TrainProgress,
) -> Result<RunMetrics> {
    Trainer::new(spec.max_steps, spec.log_every).run_with_checkpoints_and_progress(
        trainer,
        spec.data,
        spec.run_id.clone(),
        &spec.checkpoints,
        progress,
    )
}

/// Drive the VAE's self-supervised trainer through the generic loop.
fn require_normalization(spec: &TrainSpec<'_>, kind: &str) -> Result<LatentNorm> {
    spec.normalization.clone().ok_or_else(|| {
        Error::validation(format!(
            "the {kind:?} generator requires fitted target normalization; run `fit-stats` first"
        ))
    })
}

#[cfg(test)]
mod tests;
