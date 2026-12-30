use std::num::NonZeroU64;
use std::path::Path;

use burn::module::Module;
use burn::tensor::Device;
use helena::{Error, RecipeFingerprint, Result};
use helena_model::{
    HaarDetailProbeCheckpointMeta, HaarDetailProbeConfig, HaarDetailProbeSource,
    HaarMacroAttentionCheckpointMeta, HaarMacroAttentionSource, VaeCheckpointMeta,
};

use super::{
    NoResidualProbeCorpusProgress, ResidualProbeCorpusProgress, ResidualProbeCorpusRuntime,
    VaeInferenceBackend, VaeTrainingBackend,
    freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress,
    validate_vae_inference_backend,
};
use crate::detail::{
    HaarDetailProbeBatch, HaarDetailResidualBatch, HaarMacroAttentionBatch,
    HaarMacroAttentionTrainer, HaarMacroAttentionTrainerConfig, freeze_haar_macro_attention_batch,
    validate_macro_extent,
};
use crate::metrics::RunMetrics;
use crate::trainer::{
    CheckpointSchedule, NoTrainProgress, SaveCheckpoint, SynchronizedTrainStep, TrainProgress,
    TrainStep, TrainStepMetrics, Trainer,
};
use crate::vae::WaveformBatch;

/// Host-owned long-sequence codes and targets bound to one exact teacher.
pub struct FrozenHaarMacroAttentionCorpus {
    source: HaarMacroAttentionSource,
    batches: Vec<HaarMacroAttentionBatch>,
}

impl FrozenHaarMacroAttentionCorpus {
    /// Exact four-channel checkpoint used to normalize and encode every batch.
    pub const fn source(&self) -> &HaarMacroAttentionSource {
        &self.source
    }

    /// Frozen long-sequence training examples.
    pub fn batches(&self) -> &[HaarMacroAttentionBatch] {
        &self.batches
    }
}

/// Forward-only backend used while materializing the long macro corpus.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum HaarMacroAttentionCorpusRuntime {
    /// Sequential host execution with one bounded teacher operation at a time.
    #[default]
    Cpu,
    /// Sequential execution on the selected WGPU adapter.
    Wgpu,
}

impl HaarMacroAttentionCorpusRuntime {
    fn backend(self) -> VaeInferenceBackend {
        match self {
            Self::Cpu => VaeInferenceBackend::Cpu,
            Self::Wgpu => VaeInferenceBackend::Wgpu,
        }
    }
}

/// Complete raw-audio provenance and runtime policy for a macro corpus.
pub struct HaarMacroAttentionCorpusSpec<'a> {
    /// Directory containing the VAE whose carrier defines signed residuals.
    pub source_vae_dir: &'a Path,
    /// Expected source VAE recipe.
    pub source_vae_recipe: &'a RecipeFingerprint,
    /// Directory containing the four-channel Haar teacher.
    pub teacher_dir: &'a Path,
    /// Expected Haar teacher recipe.
    pub teacher_recipe: &'a RecipeFingerprint,
    /// Coherent waveform excerpts to encode.
    pub data: &'a [WaveformBatch],
    /// Bounded backend policy for source VAE execution.
    pub source_runtime: ResidualProbeCorpusRuntime,
    /// Bounded backend policy for Haar teacher execution.
    pub teacher_runtime: HaarMacroAttentionCorpusRuntime,
}

/// Derive signed residuals from the teacher's exact source VAE, then freeze them.
pub fn freeze_trained_vae_haar_macro_attention_corpus(
    spec: HaarMacroAttentionCorpusSpec<'_>,
) -> Result<FrozenHaarMacroAttentionCorpus> {
    freeze_trained_vae_haar_macro_attention_corpus_with_runtime_and_progress(
        spec,
        &NoResidualProbeCorpusProgress,
        &NoResidualProbeCorpusProgress,
    )
}

/// Derive and freeze a source-authenticated corpus through explicit bounded runtimes.
pub fn freeze_trained_vae_haar_macro_attention_corpus_with_runtime_and_progress(
    spec: HaarMacroAttentionCorpusSpec<'_>,
    source_progress: &dyn ResidualProbeCorpusProgress,
    teacher_progress: &dyn ResidualProbeCorpusProgress,
) -> Result<FrozenHaarMacroAttentionCorpus> {
    if spec.data.is_empty() {
        return Err(Error::validation(
            "a macro attention corpus needs at least one waveform excerpt",
        ));
    }
    for (index, batch) in spec.data.iter().enumerate() {
        validate_macro_extent(batch.frames()).map_err(|error| {
            Error::validation(format!(
                "macro attention waveform {index} failed extent validation: {error}"
            ))
        })?;
    }

    let teacher_meta = HaarDetailProbeCheckpointMeta::load_from_dir(spec.teacher_dir)?;
    teacher_meta.provenance.verify_recipe(spec.teacher_recipe)?;
    if teacher_meta.config != HaarDetailProbeConfig::four_channel_v1() {
        return Err(Error::validation(
            "macro attention requires a four_channel_v1 Haar teacher",
        ));
    }
    let source_meta = VaeCheckpointMeta::load_from_dir(spec.source_vae_dir)?;
    source_meta
        .provenance
        .verify_recipe(spec.source_vae_recipe)?;
    teacher_meta.source.verify_vae_metadata(&source_meta)?;
    let (residual_source, residuals) = {
        let source = freeze_trained_vae_residual_probe_corpus_with_runtime_and_progress(
            spec.source_vae_dir,
            spec.source_vae_recipe,
            spec.data,
            spec.source_runtime,
            source_progress,
        )?;
        teacher_meta
            .source
            .verify_loaded_vae(source.source_vae(), source.source_weights())?;
        let residual_source =
            HaarDetailProbeSource::new(source.source_vae().clone(), source.source_weights())?;
        let residuals = super::detail_training::haar_detail_residual_batches(&source)?;
        (residual_source, residuals)
    };
    freeze_haar_macro_attention_corpus(
        spec.teacher_dir,
        spec.teacher_recipe,
        &residuals,
        spec.teacher_runtime,
        teacher_progress,
        ResidualSourceExpectation::Exact(&residual_source),
    )
}

#[derive(Clone, Copy)]
enum ResidualSourceExpectation<'a> {
    CallerAuthenticated,
    Exact(&'a HaarDetailProbeSource),
}

impl ResidualSourceExpectation<'_> {
    fn verify(self, teacher: &HaarMacroAttentionSource) -> Result<()> {
        match self {
            Self::CallerAuthenticated => Ok(()),
            Self::Exact(source) => teacher
                .probe()
                .source
                .verify_loaded_vae(source.vae(), source.weights()),
        }
    }
}

/// Authenticate and freeze independent residual excerpts on CPU.
pub fn freeze_trained_haar_macro_attention_corpus(
    teacher_dir: impl AsRef<Path>,
    teacher_recipe: &RecipeFingerprint,
    residuals: &[HaarDetailResidualBatch],
) -> Result<FrozenHaarMacroAttentionCorpus> {
    freeze_trained_haar_macro_attention_corpus_with_progress(
        teacher_dir,
        teacher_recipe,
        residuals,
        &NoResidualProbeCorpusProgress,
    )
}

/// Freeze a CPU corpus while reporting completed residual excerpts.
pub fn freeze_trained_haar_macro_attention_corpus_with_progress(
    teacher_dir: impl AsRef<Path>,
    teacher_recipe: &RecipeFingerprint,
    residuals: &[HaarDetailResidualBatch],
    progress: &dyn ResidualProbeCorpusProgress,
) -> Result<FrozenHaarMacroAttentionCorpus> {
    freeze_trained_haar_macro_attention_corpus_with_runtime_and_progress(
        teacher_dir,
        teacher_recipe,
        residuals,
        HaarMacroAttentionCorpusRuntime::default(),
        progress,
    )
}

/// Freeze a corpus through an explicit bounded forward-only backend.
pub fn freeze_trained_haar_macro_attention_corpus_with_runtime_and_progress(
    teacher_dir: impl AsRef<Path>,
    teacher_recipe: &RecipeFingerprint,
    residuals: &[HaarDetailResidualBatch],
    runtime: HaarMacroAttentionCorpusRuntime,
    progress: &dyn ResidualProbeCorpusProgress,
) -> Result<FrozenHaarMacroAttentionCorpus> {
    freeze_haar_macro_attention_corpus(
        teacher_dir,
        teacher_recipe,
        residuals,
        runtime,
        progress,
        ResidualSourceExpectation::CallerAuthenticated,
    )
}

fn freeze_haar_macro_attention_corpus(
    teacher_dir: impl AsRef<Path>,
    teacher_recipe: &RecipeFingerprint,
    residuals: &[HaarDetailResidualBatch],
    runtime: HaarMacroAttentionCorpusRuntime,
    progress: &dyn ResidualProbeCorpusProgress,
    source_expectation: ResidualSourceExpectation<'_>,
) -> Result<FrozenHaarMacroAttentionCorpus> {
    if residuals.is_empty() {
        return Err(Error::validation(
            "a macro attention corpus needs at least one residual excerpt",
        ));
    }
    for (index, residual) in residuals.iter().enumerate() {
        validate_macro_extent(residual.samples_per_channel()).map_err(|error| {
            Error::validation(format!(
                "macro attention residual {index} failed extent validation: {error}"
            ))
        })?;
    }
    validate_vae_inference_backend(runtime.backend())?;
    let teacher_dir = teacher_dir.as_ref();
    match runtime {
        HaarMacroAttentionCorpusRuntime::Cpu => freeze_macro_corpus_on_cpu(
            teacher_dir,
            teacher_recipe,
            residuals,
            progress,
            source_expectation,
        ),
        HaarMacroAttentionCorpusRuntime::Wgpu => freeze_macro_corpus_on_wgpu(
            teacher_dir,
            teacher_recipe,
            residuals,
            progress,
            source_expectation,
        ),
    }
}

fn freeze_one(
    teacher: &helena_model::HaarMacroAttentionTeacher,
    residual: HaarDetailResidualBatch,
) -> Result<HaarMacroAttentionBatch> {
    let batch = HaarDetailProbeBatch::from_residual(residual, teacher.normalization_artifact())?;
    freeze_haar_macro_attention_batch(teacher, &batch)
}

fn freeze_macro_corpus_on_cpu(
    teacher_dir: &Path,
    teacher_recipe: &RecipeFingerprint,
    residuals: &[HaarDetailResidualBatch],
    progress: &dyn ResidualProbeCorpusProgress,
    source_expectation: ResidualSourceExpectation<'_>,
) -> Result<FrozenHaarMacroAttentionCorpus> {
    let device = helena_model::cpu_device();
    let (source, teacher) =
        HaarMacroAttentionSource::load_teacher_checkpoint(teacher_dir, teacher_recipe, &device)?;
    source_expectation.verify(&source)?;
    progress.started(residuals.len());
    let mut batches = Vec::with_capacity(residuals.len());
    for (index, residual) in residuals.iter().cloned().enumerate() {
        batches.push(freeze_one(&teacher, residual)?);
        progress.batches_frozen(index + 1, residuals.len());
    }
    progress.finished(residuals.len());
    Ok(FrozenHaarMacroAttentionCorpus { source, batches })
}

fn freeze_macro_corpus_on_wgpu(
    teacher_dir: &Path,
    teacher_recipe: &RecipeFingerprint,
    residuals: &[HaarDetailResidualBatch],
    progress: &dyn ResidualProbeCorpusProgress,
    source_expectation: ResidualSourceExpectation<'_>,
) -> Result<FrozenHaarMacroAttentionCorpus> {
    let device = helena_model::wgpu_device()?;
    let (source, teacher) =
        HaarMacroAttentionSource::load_teacher_checkpoint(teacher_dir, teacher_recipe, &device)?;
    source_expectation.verify(&source)?;
    progress.started(residuals.len());
    let mut batches = Vec::with_capacity(residuals.len());
    for (index, residual) in residuals.iter().cloned().enumerate() {
        batches.push(freeze_one(&teacher, residual)?);
        progress.batches_frozen(index + 1, residuals.len());
    }
    progress.finished(residuals.len());
    Ok(FrozenHaarMacroAttentionCorpus { source, batches })
}

/// Fully specified macro-only training run.
pub struct HaarMacroAttentionTrainSpec<'a> {
    /// Authenticated host-owned training corpus.
    pub corpus: &'a FrozenHaarMacroAttentionCorpus,
    /// Directory containing the exact teacher bound by `corpus`.
    pub teacher_dir: &'a Path,
    /// Optimizer and scored-suffix policy.
    pub trainer: HaarMacroAttentionTrainerConfig,
    /// Total optimizer steps.
    pub max_steps: NonZeroU64,
    /// Loss-sample cadence.
    pub log_every: NonZeroU64,
    /// Backend weight-initialization seed.
    pub seed: u64,
    /// Concrete optimization backend.
    pub backend: VaeTrainingBackend,
    /// Checkpoint cadence and macro recipe.
    pub checkpoints: CheckpointSchedule,
    /// Run identifier recorded in metrics and checkpoint provenance.
    pub run_id: String,
}

/// Train macro attention with no progress callbacks.
pub fn train_haar_macro_attention(spec: HaarMacroAttentionTrainSpec<'_>) -> Result<RunMetrics> {
    train_haar_macro_attention_with_progress(spec, &NoTrainProgress)
}

/// Train macro attention through the generic checkpointed runner.
pub fn train_haar_macro_attention_with_progress(
    spec: HaarMacroAttentionTrainSpec<'_>,
    progress: &dyn TrainProgress,
) -> Result<RunMetrics> {
    if spec.corpus.batches().is_empty() {
        return Err(Error::validation(
            "a macro attention training run needs at least one frozen batch",
        ));
    }
    spec.trainer.validate_batches(spec.corpus.batches())?;
    let device = spec.backend.device()?;
    train_macro_attention_on(spec, progress, device)
}

fn train_macro_attention_on(
    spec: HaarMacroAttentionTrainSpec<'_>,
    progress: &dyn TrainProgress,
    device: Device,
) -> Result<RunMetrics> {
    device.seed(spec.seed);
    let teacher = spec
        .corpus
        .source()
        .load_teacher(spec.teacher_dir, &device)?;
    let trainer = spec.trainer.init(teacher.into_decoder())?;
    let mut trainer = CheckpointingHaarMacroAttentionTrainer {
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

struct CheckpointingHaarMacroAttentionTrainer {
    trainer: HaarMacroAttentionTrainer,
    source: HaarMacroAttentionSource,
}

impl TrainStep for CheckpointingHaarMacroAttentionTrainer {
    type Batch = HaarMacroAttentionBatch;

    fn train_step(&mut self, batch: &Self::Batch) -> Result<TrainStepMetrics> {
        self.trainer.train_step(batch)
    }
}

impl SynchronizedTrainStep for CheckpointingHaarMacroAttentionTrainer {
    fn synchronize(&self) -> Result<()> {
        self.trainer.synchronize()
    }
}

impl SaveCheckpoint for CheckpointingHaarMacroAttentionTrainer {
    fn save_checkpoint(
        &self,
        dir: &Path,
        run_id: &str,
        step: u64,
        recipe: &RecipeFingerprint,
    ) -> Result<helena_model::CheckpointMeta> {
        let meta = HaarMacroAttentionCheckpointMeta::save_attention(
            dir,
            &self.trainer.attention().valid(),
            self.source.clone(),
            run_id,
            step,
            *recipe,
        )?;
        Ok(meta.provenance)
    }
}
