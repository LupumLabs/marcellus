use std::num::{NonZeroU64, NonZeroUsize};
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

use burn::module::Module;
use burn::tensor::Device;
use helena::{Error, Fingerprint, RecipeFingerprint, Result};
use helena_model::{
    CausalResidualDecoderConfig, ResidualProbeCheckpointMeta, VaeCheckpointMeta,
    load_vae_with_weights_fingerprint,
};
use rayon::prelude::*;

use super::corpus_group::equal_shape_group_end;
use super::{
    VaeInferenceBackend, VaeReconstructionSpec, VaeTrainingBackend, validate_vae_inference_backend,
};
use crate::metrics::RunMetrics;
use crate::mrstft::MultiResolutionStftLoss;
use crate::trainer::{
    CheckpointSchedule, NoTrainProgress, SaveCheckpoint, SynchronizedTrainStep, TrainProgress,
    TrainStep, TrainStepMetrics, Trainer,
};
use crate::vae::{
    ResidualProbeBatch, ResidualProbeObjective, ResidualProbeTrainer, ResidualProbeTrainerConfig,
    VaeReconstructionObjective, WaveformBatch, freeze_residual_probe_batch,
    freeze_residual_probe_batches,
};

/// CPU-materialized corpus with no live source-model capability.
pub struct FrozenResidualProbeCorpus {
    source_vae: VaeCheckpointMeta,
    source_weights: Fingerprint,
    batches: Vec<ResidualProbeBatch>,
}

impl FrozenResidualProbeCorpus {
    /// Exact VAE checkpoint metadata that defined the frozen representation.
    pub fn source_vae(&self) -> &VaeCheckpointMeta {
        &self.source_vae
    }

    /// Frozen posterior means, carrier renders, and targets.
    pub fn batches(&self) -> &[ResidualProbeBatch] {
        &self.batches
    }

    /// Digest of the exact source weights bytes loaded during freezing.
    pub const fn source_weights(&self) -> Fingerprint {
        self.source_weights
    }
}

/// Backend strategy for materializing a frozen residual-probe corpus.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ResidualProbeCorpusRuntime {
    /// Freeze independent windows across the Rayon worker pool.
    CpuParallel,
    /// Freeze bounded adjacent equal-shaped groups on WGPU.
    Wgpu { batch_size: NonZeroUsize },
}

impl ResidualProbeCorpusRuntime {
    /// CPU-parallel corpus freezing.
    pub const fn cpu_parallel() -> Self {
        Self::CpuParallel
    }

    /// WGPU corpus freezing with a maximum same-shaped group size.
    pub const fn wgpu(batch_size: NonZeroUsize) -> Self {
        Self::Wgpu { batch_size }
    }

    /// Concrete inference backend used to load and execute the source VAE.
    pub const fn backend(self) -> VaeInferenceBackend {
        match self {
            Self::CpuParallel => VaeInferenceBackend::Cpu,
            Self::Wgpu { .. } => VaeInferenceBackend::Wgpu,
        }
    }

    /// Maximum windows in one backend forward pass.
    pub const fn batch_size(self) -> NonZeroUsize {
        match self {
            Self::CpuParallel => NonZeroUsize::MIN,
            Self::Wgpu { batch_size } => batch_size,
        }
    }
}

impl Default for ResidualProbeCorpusRuntime {
    fn default() -> Self {
        Self::cpu_parallel()
    }
}

/// Progress sink for corpus materialization before optimizer step one.
pub trait ResidualProbeCorpusProgress: Sync {
    /// Called after checkpoint loading and before the first source-model forward pass.
    fn started(&self, _total_batches: usize) {}

    /// Called after one or more windows have been frozen successfully.
    fn batches_frozen(&self, _completed_batches: usize, _total_batches: usize) {}

    /// Called after all device tensors have been exported into owned host values.
    fn finished(&self, _total_batches: usize) {}
}

/// No-op corpus progress sink.
pub struct NoResidualProbeCorpusProgress;

impl ResidualProbeCorpusProgress for NoResidualProbeCorpusProgress {}

/// Load one explicit source checkpoint and freeze windows across the CPU worker pool.
pub fn freeze_trained_vae_residual_probe_corpus(
    checkpoint_dir: impl AsRef<Path>,
    source_recipe: &RecipeFingerprint,
    data: &[WaveformBatch],
) -> Result<FrozenResidualProbeCorpus> {
    freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress(
        checkpoint_dir,
        source_recipe,
        data,
        ResidualProbeCorpusRuntime::default(),
        &NoResidualProbeCorpusProgress,
    )
}

/// Load one source checkpoint and materialize a backend-bounded frozen corpus.
pub fn freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress(
    checkpoint_dir: impl AsRef<Path>,
    source_recipe: &RecipeFingerprint,
    data: &[WaveformBatch],
    runtime: ResidualProbeCorpusRuntime,
    progress: &dyn ResidualProbeCorpusProgress,
) -> Result<FrozenResidualProbeCorpus> {
    if data.is_empty() {
        return Err(Error::validation(
            "a residual probe corpus needs at least one waveform batch",
        ));
    }
    validate_vae_inference_backend(runtime.backend())?;
    match runtime {
        ResidualProbeCorpusRuntime::CpuParallel => freeze_trained_vae_residual_probe_corpus_on_cpu(
            checkpoint_dir.as_ref(),
            source_recipe,
            data,
            progress,
        ),
        ResidualProbeCorpusRuntime::Wgpu { batch_size } => {
            freeze_trained_vae_residual_probe_corpus_on_wgpu(
                checkpoint_dir.as_ref(),
                source_recipe,
                data,
                batch_size,
                progress,
            )
        }
    }
}

fn freeze_trained_vae_residual_probe_corpus_on_cpu(
    checkpoint_dir: &Path,
    source_recipe: &RecipeFingerprint,
    data: &[WaveformBatch],
    progress: &dyn ResidualProbeCorpusProgress,
) -> Result<FrozenResidualProbeCorpus> {
    let device = helena_model::cpu_device();
    let (source_vae, vae, source_weights) =
        load_vae_with_weights_fingerprint(checkpoint_dir, source_recipe, &device)?;
    progress.started(data.len());
    let completed = AtomicUsize::new(0);
    // Indexed parallel collection preserves the source order; only progress completion is raced.
    let batches = data
        .par_iter()
        .map(|batch| {
            let result = freeze_residual_probe_batch(&vae, batch, &device);
            if result.is_ok() {
                let done = completed.fetch_add(1, Ordering::Relaxed) + 1;
                progress.batches_frozen(done, data.len());
            }
            result
        })
        .collect::<Vec<_>>()
        .into_iter()
        .collect::<Result<Vec<_>>>()?;
    progress.finished(data.len());
    Ok(FrozenResidualProbeCorpus {
        source_vae,
        source_weights,
        batches,
    })
}

fn freeze_trained_vae_residual_probe_corpus_on_wgpu(
    checkpoint_dir: &Path,
    source_recipe: &RecipeFingerprint,
    data: &[WaveformBatch],
    batch_size: NonZeroUsize,
    progress: &dyn ResidualProbeCorpusProgress,
) -> Result<FrozenResidualProbeCorpus> {
    let device = helena_model::wgpu_device()?;
    let (source_vae, vae, source_weights) =
        load_vae_with_weights_fingerprint(checkpoint_dir, source_recipe, &device)?;
    progress.started(data.len());
    let mut batches = Vec::with_capacity(data.len());
    let mut start = 0usize;
    while start < data.len() {
        let end = equal_shape_group_end(data, start, batch_size);
        batches.extend(freeze_residual_probe_batches(
            &vae,
            &data[start..end],
            &device,
        )?);
        progress.batches_frozen(end, data.len());
        start = end;
    }
    progress.finished(data.len());
    Ok(FrozenResidualProbeCorpus {
        source_vae,
        source_weights,
        batches,
    })
}

/// Fully specified training run for an independently owned frozen residual probe.
pub struct ResidualProbeTrainSpec<'a> {
    /// Residual decoder topology. Must match the source latent/audio clock.
    pub config: &'a CausalResidualDecoderConfig,
    /// CPU-frozen corpus; no source model is reachable during optimization.
    pub corpus: &'a FrozenResidualProbeCorpus,
    /// Probe optimizer policy.
    pub trainer: ResidualProbeTrainerConfig,
    /// Reconstruction terms applied to carrier plus residual and residual target.
    pub reconstruction: VaeReconstructionSpec<'a>,
    /// Total optimizer steps.
    pub max_steps: NonZeroU64,
    /// Loss-sample cadence.
    pub log_every: NonZeroU64,
    /// Backend weight-initialization seed.
    pub seed: u64,
    /// Concrete optimization backend for the independently owned probe.
    pub backend: VaeTrainingBackend,
    /// Checkpoint schedule and probe recipe.
    pub checkpoints: CheckpointSchedule,
    /// Run identifier recorded in checkpoint provenance and metrics.
    pub run_id: String,
}

/// Train a frozen residual probe with no progress callbacks.
pub fn train_residual_probe(spec: ResidualProbeTrainSpec<'_>) -> Result<RunMetrics> {
    train_residual_probe_with_progress(spec, &NoTrainProgress)
}

/// Train a frozen residual probe while reporting generic trainer progress.
pub fn train_residual_probe_with_progress(
    spec: ResidualProbeTrainSpec<'_>,
    progress: &dyn TrainProgress,
) -> Result<RunMetrics> {
    let device = spec.backend.device()?;
    ResidualProbeCheckpointMeta::validate_composition(spec.config, spec.corpus.source_vae())?;
    if spec.corpus.batches().is_empty() {
        return Err(Error::validation(
            "a residual probe training run needs at least one frozen batch",
        ));
    }
    validate_probe_reconstruction(&spec)?;
    train_residual_probe_on(spec, progress, device)
}

fn validate_probe_reconstruction(spec: &ResidualProbeTrainSpec<'_>) -> Result<()> {
    let samples_per_latent = spec.config.samples_out(1);
    let frame_energy = spec.reconstruction.frame_energy_variation();
    if let Some(width) = frame_energy.samples_per_frame()
        && width.get() != samples_per_latent
    {
        return Err(Error::validation(format!(
            "residual probe frame-energy samples_per_frame {} must equal the probe clock {samples_per_latent}",
            width.get()
        )));
    }
    let max_window = spec
        .reconstruction
        .stft_resolutions()
        .iter()
        .map(|&(window, _)| window)
        .max()
        .ok_or_else(|| Error::validation("a residual probe needs at least one STFT resolution"))?;
    let minimum_samples = frame_energy
        .samples_per_frame()
        .map_or(max_window, |width| max_window.max(width.get() * 2));
    for (index, batch) in spec.corpus.batches().iter().enumerate() {
        if batch.latent_dim() != spec.config.latent_dim
            || usize::from(batch.channels()) != spec.config.channels
        {
            return Err(Error::shape(
                vec![spec.config.latent_dim, spec.config.channels],
                vec![batch.latent_dim(), usize::from(batch.channels())],
            ));
        }
        let expected_samples = batch
            .latent_frames()
            .checked_mul(samples_per_latent)
            .ok_or_else(|| Error::validation("residual probe batch framing overflows usize"))?;
        let actual_samples = batch.samples_per_channel();
        if actual_samples != expected_samples {
            return Err(Error::shape(vec![expected_samples], vec![actual_samples]));
        }
        if actual_samples < minimum_samples {
            return Err(Error::validation(format!(
                "residual probe batch {index} has {actual_samples} samples per channel, below objective minimum {minimum_samples}"
            )));
        }
    }
    Ok(())
}

fn train_residual_probe_on(
    spec: ResidualProbeTrainSpec<'_>,
    progress: &dyn TrainProgress,
    device: Device,
) -> Result<RunMetrics> {
    device.seed(spec.seed);
    let reconstruction: VaeReconstructionObjective = VaeReconstructionObjective::new(
        MultiResolutionStftLoss::new(spec.reconstruction.stft_resolutions(), &device)?,
        spec.reconstruction.waveform_l1(),
        spec.reconstruction.complex_stft(),
        spec.reconstruction.fine_detail_waveform_l1(),
    )
    .with_frame_energy_variation(spec.reconstruction.frame_energy_variation());
    let objective = ResidualProbeObjective::new(reconstruction)?;
    let trainer = spec.trainer.init(spec.config, objective, &device)?;
    let mut trainer = CheckpointingResidualProbeTrainer {
        trainer,
        source_vae: spec.corpus.source_vae().clone(),
        source_weights: spec.corpus.source_weights(),
    };
    Trainer::new(spec.max_steps, spec.log_every).run_with_checkpoints_and_progress(
        &mut trainer,
        spec.corpus.batches(),
        spec.run_id,
        &spec.checkpoints,
        progress,
    )
}

struct CheckpointingResidualProbeTrainer {
    trainer: ResidualProbeTrainer,
    source_vae: VaeCheckpointMeta,
    source_weights: Fingerprint,
}

impl TrainStep for CheckpointingResidualProbeTrainer {
    type Batch = ResidualProbeBatch;

    fn train_step(&mut self, batch: &Self::Batch) -> Result<TrainStepMetrics> {
        self.trainer.train_step(batch)
    }
}

impl SynchronizedTrainStep for CheckpointingResidualProbeTrainer {
    fn synchronize(&self) -> Result<()> {
        self.trainer.synchronize()
    }
}

impl SaveCheckpoint for CheckpointingResidualProbeTrainer {
    fn save_checkpoint(
        &self,
        dir: &Path,
        run_id: &str,
        step: u64,
        recipe: &RecipeFingerprint,
    ) -> Result<helena_model::CheckpointMeta> {
        let meta = ResidualProbeCheckpointMeta::save_decoder(
            dir,
            &self.trainer.decoder().valid(),
            self.source_vae.clone(),
            self.source_weights,
            run_id,
            step,
            *recipe,
        )?;
        Ok(meta.provenance)
    }
}
