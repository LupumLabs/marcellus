use std::num::NonZeroU64;
use std::path::Path;
use std::sync::atomic::{AtomicUsize, Ordering};

use burn::module::Module;
use burn::tensor::Device;
use helena::{Error, RecipeFingerprint, Result};
use helena_model::{
    HaarDetailAdapterCheckpointMeta, HaarDetailAdapterConfig, HaarDetailAdapterInputPath,
    HaarDetailAdapterSource, HaarDetailProbeCheckpointMeta, VaeCheckpointMeta,
    load_haar_detail_probe_with_weights_fingerprint, load_vae_with_weights_fingerprint,
};
use rayon::prelude::*;

use super::corpus_group::equal_shape_group_end;
use super::{ResidualProbeCorpusRuntime, VaeTrainingBackend, validate_vae_inference_backend};
use crate::detail::{
    HaarDetailAdapterBatch, HaarDetailAdapterTrainer, HaarDetailAdapterTrainerConfig,
    freeze_haar_detail_adapter_batch, freeze_haar_detail_adapter_batches,
};
use crate::metrics::RunMetrics;
use crate::trainer::{
    CheckpointSchedule, NoTrainProgress, SaveCheckpoint, SynchronizedTrainStep, TrainProgress,
    TrainStep, TrainStepMetrics, Trainer,
};
use crate::vae::WaveformBatch;
use crate::{NoResidualProbeCorpusProgress, ResidualProbeCorpusProgress};

/// Host-owned adapter corpus with no live VAE or Haar capability.
pub struct FrozenHaarDetailAdapterCorpus {
    source: HaarDetailAdapterSource,
    config: HaarDetailAdapterConfig,
    batches: Vec<HaarDetailAdapterBatch>,
}

impl FrozenHaarDetailAdapterCorpus {
    /// Exact frozen VAE and Haar checkpoint composition used during materialization.
    pub const fn source(&self) -> &HaarDetailAdapterSource {
        &self.source
    }

    /// Frozen latent and teacher-code examples.
    pub fn batches(&self) -> &[HaarDetailAdapterBatch] {
        &self.batches
    }

    /// Exact adapter topology whose required inputs were materialized.
    pub const fn config(&self) -> &HaarDetailAdapterConfig {
        &self.config
    }
}

/// Frozen-source execution and deterministic adapter input policy.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HaarDetailAdapterCorpusRuntime {
    freeze: ResidualProbeCorpusRuntime,
    input_path: HaarDetailAdapterInputPath,
}

impl HaarDetailAdapterCorpusRuntime {
    /// Pair one bounded freeze runtime with the adapter input it must materialize.
    pub const fn new(
        freeze: ResidualProbeCorpusRuntime,
        input_path: HaarDetailAdapterInputPath,
    ) -> Self {
        Self { freeze, input_path }
    }

    /// Concrete source-model freeze runtime.
    pub const fn freeze(self) -> ResidualProbeCorpusRuntime {
        self.freeze
    }

    /// Deterministic information retained after source models are dropped.
    pub const fn input_path(self) -> HaarDetailAdapterInputPath {
        self.input_path
    }
}

/// Authenticate both frozen checkpoints and materialize adapter examples on CPU.
pub fn freeze_trained_haar_detail_adapter_corpus(
    vae_dir: impl AsRef<Path>,
    vae_recipe: &RecipeFingerprint,
    probe_dir: impl AsRef<Path>,
    probe_recipe: &RecipeFingerprint,
    data: &[WaveformBatch],
    input_path: HaarDetailAdapterInputPath,
) -> Result<FrozenHaarDetailAdapterCorpus> {
    freeze_trained_haar_detail_adapter_corpus_with_progress(
        vae_dir,
        vae_recipe,
        probe_dir,
        probe_recipe,
        data,
        input_path,
        &NoResidualProbeCorpusProgress,
    )
}

/// Materialize an authenticated corpus while reporting bounded freeze progress.
pub fn freeze_trained_haar_detail_adapter_corpus_with_progress(
    vae_dir: impl AsRef<Path>,
    vae_recipe: &RecipeFingerprint,
    probe_dir: impl AsRef<Path>,
    probe_recipe: &RecipeFingerprint,
    data: &[WaveformBatch],
    input_path: HaarDetailAdapterInputPath,
    progress: &dyn ResidualProbeCorpusProgress,
) -> Result<FrozenHaarDetailAdapterCorpus> {
    freeze_trained_haar_detail_adapter_corpus_with_runtime_and_progress(
        vae_dir,
        vae_recipe,
        probe_dir,
        probe_recipe,
        data,
        HaarDetailAdapterCorpusRuntime::new(ResidualProbeCorpusRuntime::cpu_parallel(), input_path),
        progress,
    )
}

/// Materialize an authenticated corpus through an explicit bounded runtime.
pub fn freeze_trained_haar_detail_adapter_corpus_with_runtime_and_progress(
    vae_dir: impl AsRef<Path>,
    vae_recipe: &RecipeFingerprint,
    probe_dir: impl AsRef<Path>,
    probe_recipe: &RecipeFingerprint,
    data: &[WaveformBatch],
    runtime: HaarDetailAdapterCorpusRuntime,
    progress: &dyn ResidualProbeCorpusProgress,
) -> Result<FrozenHaarDetailAdapterCorpus> {
    if data.is_empty() {
        return Err(Error::validation(
            "a detail adapter corpus needs at least one waveform batch",
        ));
    }
    validate_vae_inference_backend(runtime.freeze().backend())?;
    let vae_dir = vae_dir.as_ref();
    let probe_dir = probe_dir.as_ref();
    let source = load_adapter_source(vae_dir, vae_recipe, probe_dir, probe_recipe)?;
    let config = source.adapter_config_with_input_path(runtime.input_path());
    config.validate()?;
    let spec = AdapterFreezeSpec {
        vae_dir,
        vae_recipe,
        probe_dir,
        probe_recipe,
        data,
        source,
        config,
        progress,
    };
    match runtime.freeze() {
        ResidualProbeCorpusRuntime::CpuParallel => freeze_adapter_corpus_on_cpu(spec),
        ResidualProbeCorpusRuntime::Wgpu { batch_size } => {
            freeze_adapter_corpus_on_wgpu(spec, batch_size)
        }
    }
}

struct AdapterFreezeSpec<'a> {
    vae_dir: &'a Path,
    vae_recipe: &'a RecipeFingerprint,
    probe_dir: &'a Path,
    probe_recipe: &'a RecipeFingerprint,
    data: &'a [WaveformBatch],
    source: HaarDetailAdapterSource,
    config: HaarDetailAdapterConfig,
    progress: &'a dyn ResidualProbeCorpusProgress,
}

fn load_adapter_source(
    vae_dir: &Path,
    vae_recipe: &RecipeFingerprint,
    probe_dir: &Path,
    probe_recipe: &RecipeFingerprint,
) -> Result<HaarDetailAdapterSource> {
    let vae_meta = VaeCheckpointMeta::load_from_dir(vae_dir)?;
    vae_meta.provenance.verify_recipe(vae_recipe)?;
    let probe_meta = HaarDetailProbeCheckpointMeta::load_from_dir(probe_dir)?;
    probe_meta.provenance.verify_recipe(probe_recipe)?;
    let probe_weights = probe_meta.provenance.weights_fingerprint(probe_dir)?;
    let source = HaarDetailAdapterSource::new(probe_meta, probe_weights)?;
    source.verify_checkpoints(vae_dir, probe_dir)?;
    Ok(source)
}

fn freeze_adapter_corpus_on_cpu(
    spec: AdapterFreezeSpec<'_>,
) -> Result<FrozenHaarDetailAdapterCorpus> {
    let device = helena_model::cpu_device();
    let (loaded_vae_meta, vae, loaded_vae_weights) =
        load_vae_with_weights_fingerprint(spec.vae_dir, spec.vae_recipe, &device)?;
    let (loaded_probe_meta, probe, loaded_probe_weights) =
        load_haar_detail_probe_with_weights_fingerprint(
            spec.probe_dir,
            spec.probe_recipe,
            &device,
        )?;
    spec.source.verify_loaded_sources(
        &loaded_vae_meta,
        loaded_vae_weights,
        &loaded_probe_meta,
        loaded_probe_weights,
    )?;
    let (teacher, _) = probe.into_parts();

    spec.progress.started(spec.data.len());
    let completed = AtomicUsize::new(0);
    let batches = spec
        .data
        .par_iter()
        .map(|batch| {
            let result = freeze_haar_detail_adapter_batch(
                &spec.source,
                &spec.config,
                &vae,
                &teacher,
                batch,
                &device,
            );
            if result.is_ok() {
                let done = completed.fetch_add(1, Ordering::Relaxed) + 1;
                spec.progress.batches_frozen(done, spec.data.len());
            }
            result
        })
        .collect::<Vec<_>>()
        .into_iter()
        .collect::<Result<Vec<_>>>()?;
    spec.progress.finished(spec.data.len());
    Ok(FrozenHaarDetailAdapterCorpus {
        source: spec.source,
        config: spec.config,
        batches,
    })
}

fn freeze_adapter_corpus_on_wgpu(
    spec: AdapterFreezeSpec<'_>,
    batch_size: std::num::NonZeroUsize,
) -> Result<FrozenHaarDetailAdapterCorpus> {
    let device = helena_model::wgpu_device()?;
    let (loaded_vae_meta, vae, loaded_vae_weights) =
        load_vae_with_weights_fingerprint(spec.vae_dir, spec.vae_recipe, &device)?;
    let (loaded_probe_meta, probe, loaded_probe_weights) =
        load_haar_detail_probe_with_weights_fingerprint(
            spec.probe_dir,
            spec.probe_recipe,
            &device,
        )?;
    spec.source.verify_loaded_sources(
        &loaded_vae_meta,
        loaded_vae_weights,
        &loaded_probe_meta,
        loaded_probe_weights,
    )?;
    let (teacher, _) = probe.into_parts();

    spec.progress.started(spec.data.len());
    let mut batches = Vec::with_capacity(spec.data.len());
    let mut start = 0usize;
    while start < spec.data.len() {
        let end = equal_shape_group_end(spec.data, start, batch_size);
        batches.extend(freeze_haar_detail_adapter_batches(
            &spec.source,
            &spec.config,
            &vae,
            &teacher,
            &spec.data[start..end],
            &device,
        )?);
        spec.progress.batches_frozen(end, spec.data.len());
        start = end;
    }
    spec.progress.finished(spec.data.len());
    Ok(FrozenHaarDetailAdapterCorpus {
        source: spec.source,
        config: spec.config,
        batches,
    })
}

/// Fully specified adapter-only training run.
pub struct HaarDetailAdapterTrainSpec<'a> {
    /// Authenticated, capability-free training corpus.
    pub corpus: &'a FrozenHaarDetailAdapterCorpus,
    /// Adapter optimizer policy.
    pub trainer: HaarDetailAdapterTrainerConfig,
    /// Total optimizer steps.
    pub max_steps: NonZeroU64,
    /// Loss-sample cadence.
    pub log_every: NonZeroU64,
    /// Backend weight-initialization seed.
    pub seed: u64,
    /// Concrete optimization backend.
    pub backend: VaeTrainingBackend,
    /// Checkpoint schedule and split-bound adapter recipe.
    pub checkpoints: CheckpointSchedule,
    /// Run identifier recorded in metrics and checkpoint provenance.
    pub run_id: String,
}

/// Train the authenticated adapter arm with no progress callbacks.
pub fn train_haar_detail_adapter(spec: HaarDetailAdapterTrainSpec<'_>) -> Result<RunMetrics> {
    train_haar_detail_adapter_with_progress(spec, &NoTrainProgress)
}

/// Train the authenticated adapter arm through the generic checkpointed runner.
pub fn train_haar_detail_adapter_with_progress(
    spec: HaarDetailAdapterTrainSpec<'_>,
    progress: &dyn TrainProgress,
) -> Result<RunMetrics> {
    let device = spec.backend.device()?;
    if spec.corpus.batches().is_empty() {
        return Err(Error::validation(
            "a detail adapter training run needs at least one frozen batch",
        ));
    }
    train_haar_detail_adapter_on(spec, progress, device)
}

fn train_haar_detail_adapter_on(
    spec: HaarDetailAdapterTrainSpec<'_>,
    progress: &dyn TrainProgress,
    device: Device,
) -> Result<RunMetrics> {
    device.seed(spec.seed);
    let trainer = spec
        .trainer
        .init(spec.corpus.source(), spec.corpus.config(), &device)?;
    let mut trainer = CheckpointingHaarDetailAdapterTrainer {
        trainer,
        source: spec.corpus.source().clone(),
    };
    Trainer::new(spec.max_steps, spec.log_every).run_with_checkpoints_and_progress(
        &mut trainer,
        spec.corpus.batches(),
        spec.run_id,
        &spec.checkpoints,
        progress,
    )
}

struct CheckpointingHaarDetailAdapterTrainer {
    trainer: HaarDetailAdapterTrainer,
    source: HaarDetailAdapterSource,
}

impl TrainStep for CheckpointingHaarDetailAdapterTrainer {
    type Batch = HaarDetailAdapterBatch;

    fn train_step(&mut self, batch: &Self::Batch) -> Result<TrainStepMetrics> {
        self.trainer.train_step(batch)
    }
}

impl SynchronizedTrainStep for CheckpointingHaarDetailAdapterTrainer {
    fn synchronize(&self) -> Result<()> {
        self.trainer.synchronize()
    }
}

impl SaveCheckpoint for CheckpointingHaarDetailAdapterTrainer {
    fn save_checkpoint(
        &self,
        dir: &Path,
        run_id: &str,
        step: u64,
        recipe: &RecipeFingerprint,
    ) -> Result<helena_model::CheckpointMeta> {
        let meta = HaarDetailAdapterCheckpointMeta::save_adapter(
            dir,
            &self.trainer.adapter().valid(),
            self.source.clone(),
            run_id,
            step,
            *recipe,
        )?;
        Ok(meta.provenance)
    }
}
