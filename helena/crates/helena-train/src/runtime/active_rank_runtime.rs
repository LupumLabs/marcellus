use std::num::NonZeroUsize;
use std::path::Path;

use helena::{RecipeFingerprint, Result};

use super::{VaeInferenceBackend, validate_vae_inference_backend};
use crate::active_rank::{
    ActiveRankCheckpoint, ActiveRankConfig, ActiveRankProgress, ActiveRankReport,
    analyze_vae_active_rank_batched_with_progress,
    analyze_vae_active_rank_with_progress as analyze_loaded_vae_active_rank_with_progress,
};
use crate::checkpoint::load_vae;
use crate::vae::WaveformBatch;

/// Active-rank runtime resource choices.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct VaeActiveRankRuntime {
    backend: VaeInferenceBackend,
    batch_size: NonZeroUsize,
}

impl VaeActiveRankRuntime {
    /// CPU default preserving the original one-window Rayon encode path.
    pub fn cpu() -> Self {
        Self {
            backend: VaeInferenceBackend::Cpu,
            batch_size: NonZeroUsize::new(1).expect("1 is non-zero"),
        }
    }

    /// Build an active-rank runtime config.
    pub fn new(backend: VaeInferenceBackend, batch_size: NonZeroUsize) -> Self {
        Self {
            backend,
            batch_size,
        }
    }

    /// Backend used to reload and encode the VAE.
    pub fn backend(&self) -> VaeInferenceBackend {
        self.backend
    }

    /// Maximum same-shaped waveform windows per encode call.
    pub fn batch_size(&self) -> NonZeroUsize {
        self.batch_size
    }
}

impl Default for VaeActiveRankRuntime {
    fn default() -> Self {
        Self::cpu()
    }
}

/// A post-hoc active-rank analysis over a trained causal VAE checkpoint.
pub struct VaeActiveRankSpec<'a> {
    /// Checkpoint directory written by [`super::train_vae`].
    pub checkpoint_dir: &'a Path,
    /// Expected recipe hash, verified before any weights load.
    pub recipe: &'a RecipeFingerprint,
    /// Self-supervised waveform clips to encode for the train-wide subspace read.
    pub data: &'a [WaveformBatch],
    /// Energy threshold used to select the exposed principal-axis prefix.
    pub config: ActiveRankConfig,
}

/// Reload a trained VAE and measure the active latent subspace on `spec.data`.
///
/// This is the diagnostic counterpart to [`super::train_vae`]: checkpoint identity
/// is verified first, weights are loaded onto the default CPU inference backend,
/// then the deterministic active-rank core encodes the provided waveform batches.
/// Use [`analyze_trained_vae_active_rank_with_runtime`] for WGPU or batched
/// diagnostics. The report is post-hoc; it does not mutate the checkpoint or
/// narrow the model itself.
pub fn analyze_trained_vae_active_rank(spec: VaeActiveRankSpec<'_>) -> Result<ActiveRankReport> {
    analyze_trained_vae_active_rank_with_progress(spec, &crate::active_rank::NoActiveRankProgress)
}

/// Reload a trained VAE and measure active rank with progress callbacks.
pub fn analyze_trained_vae_active_rank_with_progress(
    spec: VaeActiveRankSpec<'_>,
    progress: &dyn ActiveRankProgress,
) -> Result<ActiveRankReport> {
    analyze_trained_vae_active_rank_with_runtime_and_progress(
        spec,
        VaeActiveRankRuntime::default(),
        progress,
    )
}

/// Reload a trained VAE with an explicit active-rank runtime.
pub fn analyze_trained_vae_active_rank_with_runtime(
    spec: VaeActiveRankSpec<'_>,
    runtime: VaeActiveRankRuntime,
) -> Result<ActiveRankReport> {
    analyze_trained_vae_active_rank_with_runtime_and_progress(
        spec,
        runtime,
        &crate::active_rank::NoActiveRankProgress,
    )
}

/// Reload a trained VAE with explicit runtime and progress callbacks.
pub fn analyze_trained_vae_active_rank_with_runtime_and_progress(
    spec: VaeActiveRankSpec<'_>,
    runtime: VaeActiveRankRuntime,
    progress: &dyn ActiveRankProgress,
) -> Result<ActiveRankReport> {
    validate_vae_inference_backend(runtime.backend())?;
    match runtime.backend() {
        VaeInferenceBackend::Cpu => analyze_trained_vae_active_rank_on_cpu(spec, runtime, progress),
        VaeInferenceBackend::Wgpu => {
            analyze_trained_vae_active_rank_on_wgpu(spec, runtime, progress)
        }
    }
}

fn analyze_trained_vae_active_rank_on_cpu(
    spec: VaeActiveRankSpec<'_>,
    runtime: VaeActiveRankRuntime,
    progress: &dyn ActiveRankProgress,
) -> Result<ActiveRankReport> {
    let device = helena_model::cpu_device();
    let (meta, vae) = load_vae(spec.checkpoint_dir, spec.recipe, &device)?;
    let checkpoint = active_rank_checkpoint(meta);
    let report = if runtime.batch_size().get() == 1 {
        analyze_loaded_vae_active_rank_with_progress(
            &vae,
            spec.data,
            spec.config,
            &device,
            progress,
        )?
    } else {
        analyze_vae_active_rank_batched_with_progress(
            &vae,
            spec.data,
            spec.config,
            runtime.batch_size(),
            &device,
            progress,
        )?
    };
    Ok(report.with_checkpoint(checkpoint))
}

fn analyze_trained_vae_active_rank_on_wgpu(
    spec: VaeActiveRankSpec<'_>,
    runtime: VaeActiveRankRuntime,
    progress: &dyn ActiveRankProgress,
) -> Result<ActiveRankReport> {
    let device = helena_model::wgpu_device()?;
    let (meta, vae) = load_vae(spec.checkpoint_dir, spec.recipe, &device)?;
    let checkpoint = active_rank_checkpoint(meta);
    Ok(analyze_vae_active_rank_batched_with_progress(
        &vae,
        spec.data,
        spec.config,
        runtime.batch_size(),
        &device,
        progress,
    )?
    .with_checkpoint(checkpoint))
}

fn active_rank_checkpoint(meta: helena_model::VaeCheckpointMeta) -> ActiveRankCheckpoint {
    ActiveRankCheckpoint::new(
        meta.provenance.run_id,
        meta.provenance.step,
        // Carry the typed fingerprint's `sha256:...` display for provenance.
        meta.provenance.recipe.to_string(),
    )
}
