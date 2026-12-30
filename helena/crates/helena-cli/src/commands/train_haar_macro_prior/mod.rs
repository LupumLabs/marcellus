use std::fs;
use std::io::Write;
use std::num::{NonZeroU64, NonZeroUsize};
use std::time::Instant;

use helena::{Error, ExperimentSpec, RecipeFingerprint, Result};
use helena_data::audio::SegmentFrames;
use helena_infer::HaarMacroPriorRolloutTokens;
use helena_model::{
    HaarDetailProbeCheckpointMeta, HaarMacroAttentionCheckpointMeta, HaarMacroPriorConfig,
    HaarMacroPriorObjectiveProfile, HaarMacroPriorSource, VaeCheckpointMeta,
};
use helena_train::runtime::{
    FrozenHaarMacroPriorCorpus, HaarMacroAttentionCorpusRuntime, HaarMacroAttentionCorpusSpec,
    HaarMacroPriorTrainSpec, freeze_trained_haar_macro_prior_corpus,
    freeze_trained_vae_haar_macro_attention_corpus_with_runtime_and_progress,
    train_haar_macro_prior_with_progress,
};
use helena_train::{
    CheckpointSchedule, HaarMacroPriorTargetTokens, HaarMacroPriorTrainerConfig,
    ResidualProbeCorpusRuntime, RunMetrics, VaeTrainingBackend,
};

use crate::commands::TrainHaarMacroPriorArgs;
use crate::commands::haar_detail_split::HaarDetailFrameSplit;
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, path_string, write_json};
use crate::commands::train_haar_detail_probe::validate_source_coverage;
use crate::commands::train_haar_macro_attention::{
    MacroExcerptLayout, source_report, source_runtime_name, teacher_runtime_name,
    validate_source_sample_rate,
};
use crate::commands::train_residual_probe::corpus_runtime;
use crate::commands::train_residual_probe::data::{ResidualProbeData, ResidualProbeDataSpec};
use crate::commands::train_residual_probe::progress::{
    StderrResidualProbeCorpusProgress, StderrResidualProbeProgress,
};
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::reports::{BestCheckpointReport, HaarMacroPriorSourceReport, TrainHaarMacroPriorReport};

const COMMAND: &str = "train-haar-macro-prior";
const LOG_EVERY: NonZeroU64 = NonZeroU64::new(100).unwrap();

pub(super) fn train_haar_macro_prior(
    args: TrainHaarMacroPriorArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    let experiment = load_spec(&args.config)?;
    if experiment.training().batch_size().get() != 1 {
        return Err(Error::Unsupported(format!(
            "training.batch_size {} is not supported for the macro prior; set batch_size = 1",
            experiment.training().batch_size()
        )));
    }
    let backend = VaeTrainingBackend::from(args.backend);
    helena_train::validate_vae_training_backend(backend)?;
    let source_runtime = corpus_runtime(backend, args.freeze_batch_size)?;
    let teacher_runtime = match backend {
        VaeTrainingBackend::Cpu => HaarMacroAttentionCorpusRuntime::Cpu,
        VaeTrainingBackend::Wgpu => HaarMacroAttentionCorpusRuntime::Wgpu,
    };
    let source_recipe = parse_recipe_fingerprint(&args.source_recipe_hash)?;
    let teacher_recipe = parse_recipe_fingerprint(&args.teacher_recipe_hash)?;
    let attention_recipe = parse_recipe_fingerprint(&args.attention_recipe_hash)?;
    preflight_source_chain(
        &args,
        &experiment,
        &source_recipe,
        &teacher_recipe,
        &attention_recipe,
    )?;

    let segment_frames = SegmentFrames::new(
        experiment.sample_rate(),
        experiment.target_audio().segmentation().window_seconds(),
        experiment.target_audio().segmentation().overlap_seconds(),
    )?;
    let layout = MacroExcerptLayout::validate(&experiment, &segment_frames)?;
    let target_tokens = matched_target_tokens(args.target_tokens.get())?;
    if target_tokens.get() >= layout.tokens {
        return Err(Error::validation(
            "macro prior target suffix must leave at least one prefix token",
        ));
    }
    let trainer = HaarMacroPriorTrainerConfig::new(experiment.training().learning_rate());
    let prior_config = args.learning_contract.prior_config();
    let objective = args.learning_contract.objective();
    let split = HaarDetailFrameSplit::load(
        &args.split,
        experiment.sample_rate().get(),
        segment_frames.window_frames(),
        segment_frames.hop_frames(),
    )?;
    let training_regions = split.training_regions()?;
    let data = ResidualProbeData::load(
        ResidualProbeDataSpec {
            config_path: &args.config,
            manifest: None,
            root: None,
            audio: &args.audio,
            max_windows: args.max_windows,
            command: COMMAND,
            purpose: "macro-prior training",
            regions: Some(&training_regions),
        },
        &experiment,
        &VaeCheckpointMeta::load_from_dir(&args.source_checkpoint)?,
        layout.samples,
    )?;
    split.authenticate(data.digests(), data.source_frames())?;
    validate_source_coverage(
        data.batches()
            .iter()
            .map(helena_train::WaveformBatch::source),
        split.source_count(),
        COMMAND,
    )?;

    let source_progress = StderrResidualProbeCorpusProgress::for_command(COMMAND, source_runtime);
    let teacher_progress_runtime = match teacher_runtime {
        HaarMacroAttentionCorpusRuntime::Cpu => ResidualProbeCorpusRuntime::cpu_parallel(),
        HaarMacroAttentionCorpusRuntime::Wgpu => {
            ResidualProbeCorpusRuntime::wgpu(NonZeroUsize::new(1).unwrap())
        }
    };
    let teacher_progress =
        StderrResidualProbeCorpusProgress::for_command(COMMAND, teacher_progress_runtime);
    let freeze_started = Instant::now();
    let attention_corpus =
        freeze_trained_vae_haar_macro_attention_corpus_with_runtime_and_progress(
            HaarMacroAttentionCorpusSpec {
                source_vae_dir: &args.source_checkpoint,
                source_vae_recipe: &source_recipe,
                teacher_dir: &args.teacher_checkpoint,
                teacher_recipe: &teacher_recipe,
                data: data.batches(),
                source_runtime,
                teacher_runtime,
            },
            &source_progress,
            &teacher_progress,
        )?;
    let corpus = freeze_trained_haar_macro_prior_corpus(
        &args.attention_checkpoint,
        &attention_recipe,
        &attention_corpus,
        target_tokens,
    )?;
    if args.learning_contract
        == crate::commands::HaarMacroPriorLearningContract::FactorizedPhysicalHaarMlp256
    {
        corpus.validate_factorized_physical_gain_bounds()?;
    }
    if prior_config.stochastic_physical_support().is_some() {
        corpus.validate_stochastic_physical_targets(prior_config)?;
    }
    let freeze_seconds = freeze_started.elapsed().as_secs_f64();
    let recipe = split.macro_prior_recipe(
        &experiment,
        corpus.source(),
        args.learning_contract,
        trainer,
        target_tokens.get(),
        args.max_windows.get(),
    )?;
    let max_steps = experiment.training().max_steps();
    let checkpoint_every = args.checkpoint_every.unwrap_or(max_steps);
    fs::create_dir_all(&args.out)?;
    let checkpoints =
        CheckpointSchedule::new(&args.out, checkpoint_every, recipe)?.with_best_epoch_mean_loss();
    let progress = StderrResidualProbeProgress::for_command(COMMAND, backend.as_str());
    let metrics = train_haar_macro_prior_with_progress(
        HaarMacroPriorTrainSpec {
            corpus: &corpus,
            attention_dir: &args.attention_checkpoint,
            teacher_dir: &args.teacher_checkpoint,
            trainer,
            prior_config,
            objective,
            max_steps,
            log_every: LOG_EVERY,
            seed: experiment.training().seed(),
            backend,
            checkpoints,
            run_id: experiment.experiment_name().to_owned(),
        },
        &progress,
    )?;
    write_json(
        stdout,
        &build_report(
            &args,
            &experiment,
            &split,
            &data,
            &corpus,
            layout,
            source_runtime,
            teacher_runtime,
            freeze_seconds,
            prior_config,
            objective,
            recipe,
            metrics,
        )?,
    )
}

fn preflight_source_chain(
    args: &TrainHaarMacroPriorArgs,
    experiment: &ExperimentSpec,
    source_recipe: &RecipeFingerprint,
    teacher_recipe: &RecipeFingerprint,
    attention_recipe: &RecipeFingerprint,
) -> Result<()> {
    let source_meta = VaeCheckpointMeta::load_from_dir(&args.source_checkpoint)?;
    source_meta.provenance.verify_recipe(source_recipe)?;
    validate_source_sample_rate(
        source_meta.config.synth.sample_rate,
        experiment.sample_rate().get(),
    )?;
    let teacher_meta = HaarDetailProbeCheckpointMeta::load_from_dir(&args.teacher_checkpoint)?;
    teacher_meta.provenance.verify_recipe(teacher_recipe)?;
    teacher_meta.verify_source_checkpoint(&args.source_checkpoint)?;
    let attention_meta =
        HaarMacroAttentionCheckpointMeta::load_from_dir(&args.attention_checkpoint)?;
    attention_meta.provenance.verify_recipe(attention_recipe)?;
    attention_meta
        .source
        .verify_checkpoint(&args.teacher_checkpoint)?;
    Ok(())
}

fn matched_target_tokens(tokens: usize) -> Result<HaarMacroPriorTargetTokens> {
    let rollout = HaarMacroPriorRolloutTokens::new(tokens)?;
    HaarMacroPriorTargetTokens::new(rollout.get())
}

#[allow(clippy::too_many_arguments)]
fn build_report(
    args: &TrainHaarMacroPriorArgs,
    experiment: &ExperimentSpec,
    split: &HaarDetailFrameSplit,
    data: &ResidualProbeData,
    corpus: &FrozenHaarMacroPriorCorpus,
    layout: MacroExcerptLayout,
    source_runtime: ResidualProbeCorpusRuntime,
    teacher_runtime: HaarMacroAttentionCorpusRuntime,
    freeze_seconds: f64,
    prior_config: HaarMacroPriorConfig,
    objective: HaarMacroPriorObjectiveProfile,
    recipe: RecipeFingerprint,
    metrics: RunMetrics,
) -> Result<TrainHaarMacroPriorReport> {
    let target_tokens = corpus.target_tokens().get();
    Ok(TrainHaarMacroPriorReport {
        project: experiment.project().to_owned(),
        experiment_name: experiment.experiment_name().to_owned(),
        backend: VaeTrainingBackend::from(args.backend).as_str().to_owned(),
        source_freeze: source_runtime_name(source_runtime),
        teacher_freeze: teacher_runtime_name(teacher_runtime).to_owned(),
        corpus_freeze_seconds: freeze_seconds,
        audio_files: data.digests().len(),
        excerpts: data.windows(),
        examples: corpus.batches().len(),
        excerpt_samples: layout.samples,
        excerpt_tokens: layout.tokens,
        selection_hop_samples: layout.hop_samples,
        target_tokens,
        minimum_prefix_tokens: layout.tokens - target_tokens,
        maximum_prefix_tokens: layout.tokens - 1,
        predicted_samples: target_tokens
            * helena_model::HaarMacroAttentionConfig::default().token_waveform_samples(),
        sample_rate: experiment.sample_rate().get(),
        channels: corpus
            .source()
            .attention()
            .source
            .probe()
            .source
            .vae()
            .config
            .synth
            .channels,
        learning_contract: args.learning_contract,
        topology: prior_config,
        objective,
        gain_head_parameter_delta: args.learning_contract.gain_head_parameter_delta(),
        innovation_projection_parameter_delta: args
            .learning_contract
            .innovation_projection_parameter_delta(),
        innovation_draw_policy: args.learning_contract.innovation_draw_policy(),
        source: prior_source_report(
            corpus.source(),
            &args.source_checkpoint,
            &args.teacher_checkpoint,
            &args.attention_checkpoint,
        ),
        frame_split: split.report(&args.split)?,
        max_windows: args.max_windows.get(),
        input_audio: audio_input_digest_reports(data.digests()),
        max_steps: experiment.training().max_steps().get(),
        steps: metrics.steps,
        final_loss: metrics.loss_curve.last().map(|&(_, loss)| loss),
        best_checkpoint: metrics
            .best_checkpoint
            .as_ref()
            .map(BestCheckpointReport::from),
        loss_samples: metrics.loss_samples,
        checkpoint_dir: path_string(&args.out),
        experiment_config_hash: experiment.config_fingerprint()?.to_string(),
        recipe_hash: recipe.to_string(),
    })
}

pub(super) fn prior_source_report(
    source: &HaarMacroPriorSource,
    source_checkpoint: &std::path::Path,
    teacher_checkpoint: &std::path::Path,
    attention_checkpoint: &std::path::Path,
) -> HaarMacroPriorSourceReport {
    let attention = source.attention();
    HaarMacroPriorSourceReport {
        attention_checkpoint_dir: path_string(attention_checkpoint),
        attention_recipe_hash: attention.provenance.recipe.to_string(),
        attention_run_id: attention.provenance.run_id.clone(),
        attention_step: attention.provenance.step,
        attention_weights: attention.weights.to_string(),
        macro_attention: source_report(&attention.source, source_checkpoint, teacher_checkpoint),
    }
}

#[cfg(test)]
mod tests;
