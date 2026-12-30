use std::fs;
use std::io::Write;
use std::num::NonZeroU64;
use std::time::Instant;

use helena::{Error, ExperimentSpec, RecipeFingerprint, Result};
use helena_model::{
    HaarDetailAdapterInputPath, HaarDetailAdapterSource, HaarDetailProbeCheckpointMeta,
    HaarDetailProbeConfig, VaeCheckpointMeta,
};
use helena_train::{
    CheckpointSchedule, FrozenHaarDetailAdapterCorpus, HaarDetailAdapterCorpusRuntime,
    HaarDetailAdapterTrainSpec, HaarDetailAdapterTrainerConfig, ResidualProbeCorpusRuntime,
    RunMetrics, VaeTrainingBackend,
    freeze_trained_haar_detail_adapter_corpus_with_runtime_and_progress,
    train_haar_detail_adapter_with_progress,
};

use crate::commands::haar_detail_split::HaarDetailFrameSplit;
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, path_string, write_json};
use crate::commands::train_haar_detail_probe::validate_source_coverage;
use crate::commands::train_residual_probe::corpus_runtime;
use crate::commands::train_residual_probe::data::{ResidualProbeData, ResidualProbeDataSpec};
use crate::commands::train_residual_probe::progress::{
    StderrResidualProbeCorpusProgress, StderrResidualProbeProgress,
};
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::commands::{HaarDetailAdapterInput, TrainHaarDetailAdapterArgs};
use crate::reports::{
    BestCheckpointReport, HaarDetailAdapterSourceReport, ResidualProbeSourceReport,
    TrainHaarDetailAdapterReport,
};

const COMMAND: &str = "train-haar-detail-adapter";
const LOG_EVERY: NonZeroU64 = NonZeroU64::new(100).unwrap();

pub(super) fn train_haar_detail_adapter(
    args: TrainHaarDetailAdapterArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    let experiment = load_spec(&args.config)?;
    if experiment.training().batch_size().get() != 1 {
        return Err(Error::Unsupported(format!(
            "training.batch_size {} is not supported for Haar detail adapter training; set batch_size = 1",
            experiment.training().batch_size()
        )));
    }
    let backend = VaeTrainingBackend::from(args.backend);
    helena_train::validate_vae_training_backend(backend)?;
    let freeze_runtime = corpus_runtime(backend, args.freeze_batch_size)?;
    let source_recipe = parse_recipe_fingerprint(&args.source_recipe_hash)?;
    let teacher_recipe = parse_recipe_fingerprint(&args.teacher_recipe_hash)?;
    let source_meta = VaeCheckpointMeta::load_from_dir(&args.source_checkpoint)?;
    source_meta.provenance.verify_recipe(&source_recipe)?;
    let teacher_meta = HaarDetailProbeCheckpointMeta::load_from_dir(&args.teacher_checkpoint)?;
    teacher_meta.provenance.verify_recipe(&teacher_recipe)?;
    let teacher_weights = teacher_meta
        .provenance
        .weights_fingerprint(&args.teacher_checkpoint)?;
    let source = HaarDetailAdapterSource::new(teacher_meta, teacher_weights)?;
    source.verify_checkpoints(&args.source_checkpoint, &args.teacher_checkpoint)?;
    if source.probe().source.vae().config.synth.sample_rate != experiment.sample_rate().get() {
        return Err(Error::validation(format!(
            "source VAE sample rate {} does not match experiment sample rate {}",
            source.probe().source.vae().config.synth.sample_rate,
            experiment.sample_rate().get()
        )));
    }

    let segmentation = experiment.target_audio().segmentation();
    let segment_frames = helena_data::audio::SegmentFrames::new(
        experiment.sample_rate(),
        segmentation.window_seconds(),
        segmentation.overlap_seconds(),
    )?;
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
            purpose: "Haar detail adapter training",
            regions: Some(&training_regions),
        },
        &experiment,
        source.probe().source.vae(),
        HaarDetailProbeConfig::default().block_samples(),
    )?;
    split.authenticate(data.digests(), data.source_frames())?;
    validate_source_coverage(
        data.batches().iter().map(|batch| batch.source()),
        split.source_count(),
        COMMAND,
    )?;

    let freeze_progress = StderrResidualProbeCorpusProgress::for_command(COMMAND, freeze_runtime);
    let freeze_started = Instant::now();
    let input_path = match args.input {
        HaarDetailAdapterInput::LatentOnly => HaarDetailAdapterInputPath::LatentOnly,
        HaarDetailAdapterInput::CarrierHaar => HaarDetailAdapterInputPath::CarrierHaar,
        HaarDetailAdapterInput::CarrierHaarHistory => {
            HaarDetailAdapterInputPath::CarrierHaarHistory
        }
        HaarDetailAdapterInput::CarrierHaarCausalTower => {
            HaarDetailAdapterInputPath::CarrierHaarCausalTower
        }
    };
    let corpus = freeze_trained_haar_detail_adapter_corpus_with_runtime_and_progress(
        &args.source_checkpoint,
        &source_recipe,
        &args.teacher_checkpoint,
        &teacher_recipe,
        data.batches(),
        HaarDetailAdapterCorpusRuntime::new(freeze_runtime, input_path),
        &freeze_progress,
    )?;
    let freeze_seconds = freeze_started.elapsed().as_secs_f64();
    if serde_json::to_value(corpus.source())? != serde_json::to_value(&source)? {
        return Err(Error::Checkpoint(
            "Haar detail adapter source changed during corpus materialization".to_owned(),
        ));
    }
    let recipe = split.adapter_recipe(
        &experiment,
        corpus.config().clone(),
        corpus.source(),
        args.max_windows.get(),
    )?;
    let max_steps = experiment.training().max_steps();
    let checkpoint_every = args.checkpoint_every.unwrap_or(max_steps);
    fs::create_dir_all(&args.out)?;
    let checkpoints =
        CheckpointSchedule::new(&args.out, checkpoint_every, recipe)?.with_best_epoch_mean_loss();
    let progress = StderrResidualProbeProgress::for_command(COMMAND, backend.as_str());
    let metrics = train_haar_detail_adapter_with_progress(
        HaarDetailAdapterTrainSpec {
            corpus: &corpus,
            trainer: HaarDetailAdapterTrainerConfig::new(experiment.training().learning_rate()),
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
            AdapterReportSpec {
                args: &args,
                experiment: &experiment,
                corpus: &corpus,
                data: &data,
                split: &split,
                freeze_runtime,
                freeze_seconds,
                recipe,
            },
            metrics,
        )?,
    )
}

struct AdapterReportSpec<'a> {
    args: &'a TrainHaarDetailAdapterArgs,
    experiment: &'a ExperimentSpec,
    corpus: &'a FrozenHaarDetailAdapterCorpus,
    data: &'a ResidualProbeData,
    split: &'a HaarDetailFrameSplit,
    freeze_runtime: ResidualProbeCorpusRuntime,
    freeze_seconds: f64,
    recipe: RecipeFingerprint,
}

fn build_report(
    spec: AdapterReportSpec<'_>,
    metrics: RunMetrics,
) -> Result<TrainHaarDetailAdapterReport> {
    let source = spec.corpus.source();
    Ok(TrainHaarDetailAdapterReport {
        project: spec.experiment.project().to_owned(),
        experiment_name: spec.experiment.experiment_name().to_owned(),
        backend: VaeTrainingBackend::from(spec.args.backend)
            .as_str()
            .to_owned(),
        corpus_freeze: crate::reports::ResidualProbeCorpusFreezeReport::new(
            spec.freeze_runtime,
            spec.freeze_seconds,
        ),
        audio_files: spec.data.digests().len(),
        windows: spec.data.windows(),
        sample_rate: spec.experiment.sample_rate().get(),
        channels: source.probe().source.vae().config.synth.channels,
        topology: spec.corpus.config().clone(),
        source: source_report(
            source,
            &spec.args.source_checkpoint,
            &spec.args.teacher_checkpoint,
        ),
        frame_split: spec.split.report(&spec.args.split)?,
        max_windows: spec.args.max_windows.get(),
        input_audio: audio_input_digest_reports(spec.data.digests()),
        max_steps: spec.experiment.training().max_steps().get(),
        steps: metrics.steps,
        final_loss: metrics.loss_curve.last().map(|&(_, loss)| loss),
        best_checkpoint: metrics
            .best_checkpoint
            .as_ref()
            .map(BestCheckpointReport::from),
        loss_samples: metrics.loss_samples,
        checkpoint_dir: path_string(&spec.args.out),
        experiment_config_hash: spec.experiment.config_fingerprint()?.to_string(),
        recipe_hash: spec.recipe.to_string(),
    })
}

pub(super) fn source_report(
    source: &HaarDetailAdapterSource,
    source_checkpoint: &std::path::Path,
    teacher_checkpoint: &std::path::Path,
) -> HaarDetailAdapterSourceReport {
    let teacher = source.probe();
    let vae = teacher.source.vae();
    HaarDetailAdapterSourceReport {
        vae: ResidualProbeSourceReport {
            checkpoint_dir: path_string(source_checkpoint),
            recipe_hash: vae.provenance.recipe.to_string(),
            run_id: vae.provenance.run_id.clone(),
            step: vae.provenance.step,
            weights_file: path_string(&vae.provenance.weights_file),
            weights_fingerprint: teacher.source.weights().to_string(),
        },
        teacher_checkpoint_dir: path_string(teacher_checkpoint),
        teacher_recipe_hash: teacher.provenance.recipe.to_string(),
        teacher_run_id: teacher.provenance.run_id.clone(),
        teacher_step: teacher.provenance.step,
        teacher_weights: source.probe_weights().to_string(),
        normalization_fingerprint: teacher.normalization.fingerprint().to_string(),
    }
}

#[cfg(test)]
mod tests {
    use clap::{Parser, ValueEnum};

    use super::*;

    #[test]
    fn cli_requires_both_frozen_checkpoints_split_and_three_audio_values() {
        let cli = crate::commands::Cli::try_parse_from([
            "helena",
            COMMAND,
            "--config",
            "experiment.toml",
            "--source-checkpoint",
            "vae",
            "--source-recipe-hash",
            &format!("sha256:{}", "a".repeat(64)),
            "--teacher-checkpoint",
            "teacher",
            "--teacher-recipe-hash",
            &format!("sha256:{}", "b".repeat(64)),
            "--split",
            "frame-split.json",
            "--audio",
            "000000.flac",
            "000001.flac",
            "000002.flac",
            "--out",
            "adapter",
            "--max-windows",
            "3",
            "--input",
            "carrier-haar",
        ])
        .unwrap();

        let crate::commands::Command::TrainHaarDetailAdapter(args) = cli.command else {
            panic!("parsed the wrong command");
        };
        assert_eq!(args.audio.len(), 3);
        assert_eq!(args.teacher_checkpoint, std::path::PathBuf::from("teacher"));
        assert!(matches!(args.input, HaarDetailAdapterInput::CarrierHaar));
        assert!(matches!(
            HaarDetailAdapterInput::from_str("carrier-haar-history", false).unwrap(),
            HaarDetailAdapterInput::CarrierHaarHistory
        ));
        assert!(matches!(
            HaarDetailAdapterInput::from_str("carrier-haar-causal-tower", false).unwrap(),
            HaarDetailAdapterInput::CarrierHaarCausalTower
        ));
    }
}
