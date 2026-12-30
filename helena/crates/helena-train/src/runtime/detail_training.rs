use std::num::NonZeroU64;
use std::path::Path;

use burn::module::Module;
use burn::tensor::Device;
use helena::{Error, RecipeFingerprint, Result};
use helena_model::{HaarDetailProbeCheckpointMeta, HaarDetailProbeSource, VaeCheckpointMeta};

use super::{
    ResidualProbeCorpusProgress, ResidualProbeCorpusRuntime, VaeTrainingBackend,
    freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress,
};
use crate::detail::{
    HaarDetailProbeBatch, HaarDetailProbeTrainer, HaarDetailProbeTrainerConfig,
    HaarDetailResidualBatch, HaarDetailTrainingCorpus,
};
use crate::metrics::RunMetrics;
use crate::trainer::{
    CheckpointSchedule, NoTrainProgress, PoolMetrics, SaveCheckpoint, SynchronizedTrainStep,
    TrainProgress, TrainStep, TrainStepMetrics, Trainer,
};
use crate::vae::WaveformBatch;

/// Normalized residual corpus with no live source-model capability.
pub struct FrozenHaarDetailCorpus {
    source: HaarDetailProbeSource,
    training: HaarDetailTrainingCorpus,
}

impl FrozenHaarDetailCorpus {
    /// Exact source checkpoint and weights that defined the residuals.
    pub const fn source(&self) -> &HaarDetailProbeSource {
        &self.source
    }

    /// Immutable normalization fitted while consuming the training residuals.
    pub const fn normalization(&self) -> &helena_dsp::HaarNormalization {
        self.training.normalization()
    }

    /// Normalized probe batches.
    pub fn batches(&self) -> &[HaarDetailProbeBatch] {
        self.training.batches()
    }
}

/// Authenticate a source VAE, render its carrier, and consume signed residuals.
pub fn freeze_trained_vae_haar_detail_corpus(
    checkpoint_dir: impl AsRef<Path>,
    source_recipe: &RecipeFingerprint,
    data: &[WaveformBatch],
) -> Result<FrozenHaarDetailCorpus> {
    freeze_trained_vae_haar_detail_corpus_with_runtime_and_progress(
        checkpoint_dir,
        source_recipe,
        data,
        ResidualProbeCorpusRuntime::default(),
        &super::NoResidualProbeCorpusProgress,
    )
}

/// Materialize residuals with a bounded source runtime and progress sink.
pub fn freeze_trained_vae_haar_detail_corpus_with_runtime_and_progress(
    checkpoint_dir: impl AsRef<Path>,
    source_recipe: &RecipeFingerprint,
    data: &[WaveformBatch],
    runtime: ResidualProbeCorpusRuntime,
    progress: &dyn ResidualProbeCorpusProgress,
) -> Result<FrozenHaarDetailCorpus> {
    let checkpoint_dir = checkpoint_dir.as_ref();
    let source_meta = VaeCheckpointMeta::load_from_dir(checkpoint_dir)?;
    source_meta.provenance.verify_recipe(source_recipe)?;
    HaarDetailProbeSource::validate_vae(&source_meta)?;
    let frozen = freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress(
        checkpoint_dir,
        source_recipe,
        data,
        runtime,
        progress,
    )?;
    let source = HaarDetailProbeSource::new(frozen.source_vae().clone(), frozen.source_weights())?;
    if frozen.batches().len() != data.len() {
        return Err(Error::validation(format!(
            "Haar detail freeze returned {} residuals for {} source windows",
            frozen.batches().len(),
            data.len()
        )));
    }
    let residuals = haar_detail_residual_batches(&frozen)?;
    let training = HaarDetailTrainingCorpus::fit(residuals)?;
    Ok(FrozenHaarDetailCorpus { source, training })
}

pub(super) fn haar_detail_residual_batches(
    frozen: &super::FrozenResidualProbeCorpus,
) -> Result<Vec<HaarDetailResidualBatch>> {
    frozen
        .batches()
        .iter()
        .map(|frozen| {
            let residual = frozen
                .target()
                .iter()
                .zip(frozen.carrier())
                .map(|(target, carrier)| target - carrier)
                .collect();
            let batch = HaarDetailResidualBatch::new(frozen.channels(), residual)?;
            Ok(match frozen.batch_source() {
                Some(source) => batch.with_source(source),
                None => batch,
            })
        })
        .collect()
}

/// Fully specified run for one band-owned Haar probe topology.
pub struct HaarDetailProbeTrainSpec<'a> {
    /// Consumed, normalized residual corpus.
    pub corpus: &'a FrozenHaarDetailCorpus,
    /// Probe optimizer policy.
    pub trainer: HaarDetailProbeTrainerConfig,
    /// Total optimizer steps.
    pub max_steps: NonZeroU64,
    /// Loss-sample cadence.
    pub log_every: NonZeroU64,
    /// Backend weight-initialization seed.
    pub seed: u64,
    /// Concrete optimization backend.
    pub backend: VaeTrainingBackend,
    /// Checkpoint schedule and probe recipe.
    pub checkpoints: CheckpointSchedule,
    /// Run identifier recorded in metrics and checkpoint provenance.
    pub run_id: String,
}

/// Train a Haar probe with no progress callbacks.
pub fn train_haar_detail_probe(spec: HaarDetailProbeTrainSpec<'_>) -> Result<RunMetrics> {
    train_haar_detail_probe_with_progress(spec, &NoTrainProgress)
}

/// Train a Haar probe through the generic checkpointed runner.
pub fn train_haar_detail_probe_with_progress(
    spec: HaarDetailProbeTrainSpec<'_>,
    progress: &dyn TrainProgress,
) -> Result<RunMetrics> {
    let device = spec.backend.device()?;
    if spec.corpus.batches().is_empty() {
        return Err(Error::validation(
            "a Haar detail training run needs at least one normalized batch",
        ));
    }
    spec.trainer.validate_batches(spec.corpus.batches())?;
    train_haar_detail_probe_on(spec, progress, device)
}

fn train_haar_detail_probe_on(
    spec: HaarDetailProbeTrainSpec<'_>,
    progress: &dyn TrainProgress,
    device: Device,
) -> Result<RunMetrics> {
    device.seed(spec.seed);
    let trainer = spec
        .trainer
        .init(spec.corpus.normalization().clone(), &device)?;
    let mut trainer = CheckpointingHaarDetailProbeTrainer {
        objective: trainer.objective_profile(),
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

struct CheckpointingHaarDetailProbeTrainer {
    trainer: HaarDetailProbeTrainer,
    objective: helena_model::HaarDetailProbeObjectiveProfile,
    source: HaarDetailProbeSource,
}

impl TrainStep for CheckpointingHaarDetailProbeTrainer {
    type Batch = HaarDetailProbeBatch;

    fn train_step(&mut self, batch: &Self::Batch) -> Result<TrainStepMetrics> {
        self.trainer.train_step(batch)
    }
}

impl SynchronizedTrainStep for CheckpointingHaarDetailProbeTrainer {
    fn synchronize(&self) -> Result<()> {
        self.trainer.synchronize()
    }
}

impl SaveCheckpoint for CheckpointingHaarDetailProbeTrainer {
    fn save_checkpoint(
        &self,
        dir: &Path,
        run_id: &str,
        step: u64,
        recipe: &RecipeFingerprint,
    ) -> Result<helena_model::CheckpointMeta> {
        let meta = HaarDetailProbeCheckpointMeta::save_probe_with_objective(
            dir,
            &self.trainer.probe().valid(),
            self.objective,
            self.trainer.normalization().clone(),
            self.source.clone(),
            run_id,
            step,
            *recipe,
        )?;
        Ok(meta.provenance)
    }
}
