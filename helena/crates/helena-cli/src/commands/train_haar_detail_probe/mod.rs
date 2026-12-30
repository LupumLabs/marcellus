use std::fs;
use std::io::Write;
use std::num::NonZeroU64;
use std::time::Instant;

use crate::commands::TrainHaarDetailProbeArgs;
use crate::commands::haar_detail_split::HaarDetailFrameSplit;
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, path_string, write_json};
use crate::commands::train_residual_probe::corpus_runtime;
use crate::commands::train_residual_probe::data::{ResidualProbeData, ResidualProbeDataSpec};
use crate::commands::train_residual_probe::progress::{
    StderrResidualProbeCorpusProgress, StderrResidualProbeProgress,
};
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::reports::{
    BestCheckpointReport, ResidualProbeCorpusFreezeReport, ResidualProbeSourceReport,
    TrainHaarDetailProbeReport,
};
use helena::{Error, ExperimentSpec, RecipeFingerprint, Result};
use helena_model::{HaarDetailProbeConfig, VaeCheckpointMeta};
use helena_train::{
    CheckpointSchedule, FrozenHaarDetailCorpus, HaarDetailProbeTrainSpec,
    HaarDetailProbeTrainerConfig, ResidualProbeCorpusRuntime, RunMetrics, TrainingBatchSource,
    VaeTrainingBackend, freeze_trained_vae_haar_detail_corpus_with_runtime_and_progress,
    train_haar_detail_probe_with_progress,
};

const COMMAND: &str = "train-haar-detail-probe";
const LOG_EVERY: NonZeroU64 = NonZeroU64::new(100).unwrap();

pub(super) fn train_haar_detail_probe(
    args: TrainHaarDetailProbeArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    let experiment = load_spec(&args.config)?;
    if experiment.training().batch_size().get() != 1 {
        return Err(Error::Unsupported(format!(
            "training.batch_size {} is not supported for Haar detail training; set batch_size = 1",
            experiment.training().batch_size()
        )));
    }
    let backend = VaeTrainingBackend::from(args.backend);
    helena_train::validate_vae_training_backend(backend)?;
    let runtime = corpus_runtime(backend, args.freeze_batch_size)?;
    let topology: HaarDetailProbeConfig = args.topology.into();
    let source_recipe = parse_recipe_fingerprint(&args.source_recipe_hash)?;
    let source_meta = VaeCheckpointMeta::load_from_dir(&args.source_checkpoint)?;
    source_meta.provenance.verify_recipe(&source_recipe)?;
    helena_model::HaarDetailProbeSource::validate_vae(&source_meta)?;
    if source_meta.config.synth.sample_rate != experiment.sample_rate().get() {
        return Err(Error::validation(format!(
            "source VAE sample rate {} does not match experiment sample rate {}",
            source_meta.config.synth.sample_rate,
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
            purpose: "Haar detail probe training",
            regions: Some(&training_regions),
        },
        &experiment,
        &source_meta,
        topology.block_samples(),
    )?;
    split.authenticate(data.digests(), data.source_frames())?;
    validate_batch_coverage(&data, split.source_count())?;
    let freeze_progress = StderrResidualProbeCorpusProgress::for_command(COMMAND, runtime);
    let freeze_started = Instant::now();
    let corpus = freeze_trained_vae_haar_detail_corpus_with_runtime_and_progress(
        &args.source_checkpoint,
        &source_recipe,
        data.batches(),
        runtime,
        &freeze_progress,
    )?;
    let freeze_seconds = freeze_started.elapsed().as_secs_f64();
    let objective = args.objective.into();
    let recipe = split.recipe(
        &experiment,
        corpus.source(),
        args.max_windows.get(),
        topology,
        objective,
    )?;
    let max_steps = experiment.training().max_steps();
    let checkpoint_every = args.checkpoint_every.unwrap_or(max_steps);
    fs::create_dir_all(&args.out)?;
    let checkpoints =
        CheckpointSchedule::new(&args.out, checkpoint_every, recipe)?.with_best_epoch_mean_loss();
    let progress = StderrResidualProbeProgress::for_command(COMMAND, backend.as_str());
    let metrics = train_haar_detail_probe_with_progress(
        HaarDetailProbeTrainSpec {
            corpus: &corpus,
            trainer: HaarDetailProbeTrainerConfig::new(
                experiment.training().learning_rate(),
                topology,
            )
            .with_objective(objective),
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
            HaarDetailReportSpec {
                args: &args,
                experiment: &experiment,
                corpus: &corpus,
                data: &data,
                split: &split,
                runtime,
                freeze_seconds,
                recipe,
            },
            metrics,
        )?,
    )
}

fn validate_batch_coverage(data: &ResidualProbeData, source_count: usize) -> Result<()> {
    validate_source_coverage(
        data.batches().iter().map(|batch| batch.source()),
        source_count,
        COMMAND,
    )
}

pub(super) fn validate_source_coverage(
    sources: impl IntoIterator<Item = Option<TrainingBatchSource>>,
    source_count: usize,
    command: &str,
) -> Result<()> {
    let mut covered = vec![false; source_count];
    for source in sources {
        let source = source.ok_or_else(|| {
            Error::validation("Haar detail training window has no source coordinates")
        })?;
        let present = covered.get_mut(source.item_index).ok_or_else(|| {
            Error::validation(format!(
                "Haar detail training window references unexpected item {}",
                source.item_index
            ))
        })?;
        *present = true;
    }
    if !covered.into_iter().all(|present| present) {
        return Err(Error::validation(format!(
            "{command} needs at least one selected window from each split source; increase --max-windows"
        )));
    }
    Ok(())
}

struct HaarDetailReportSpec<'a> {
    args: &'a TrainHaarDetailProbeArgs,
    experiment: &'a ExperimentSpec,
    corpus: &'a FrozenHaarDetailCorpus,
    data: &'a ResidualProbeData,
    split: &'a HaarDetailFrameSplit,
    runtime: ResidualProbeCorpusRuntime,
    freeze_seconds: f64,
    recipe: RecipeFingerprint,
}

fn build_report(
    spec: HaarDetailReportSpec<'_>,
    metrics: RunMetrics,
) -> Result<TrainHaarDetailProbeReport> {
    let source = spec.corpus.source();
    Ok(TrainHaarDetailProbeReport {
        project: spec.experiment.project().to_owned(),
        experiment_name: spec.experiment.experiment_name().to_owned(),
        backend: VaeTrainingBackend::from(spec.args.backend)
            .as_str()
            .to_owned(),
        topology: spec.args.topology.into(),
        objective: spec.args.objective.into(),
        corpus_freeze: ResidualProbeCorpusFreezeReport::new(spec.runtime, spec.freeze_seconds),
        audio_files: spec.data.digests().len(),
        windows: spec.data.windows(),
        sample_rate: spec.experiment.sample_rate().get(),
        channels: source.vae().config.synth.channels,
        source: ResidualProbeSourceReport {
            checkpoint_dir: path_string(&spec.args.source_checkpoint),
            recipe_hash: source.vae().provenance.recipe.to_string(),
            run_id: source.vae().provenance.run_id.clone(),
            step: source.vae().provenance.step,
            weights_file: path_string(&source.vae().provenance.weights_file),
            weights_fingerprint: source.weights().to_string(),
        },
        normalization_fingerprint: spec.corpus.normalization().fingerprint().to_string(),
        normalization_observations: spec.corpus.normalization().observations(),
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

#[cfg(test)]
mod tests {
    use clap::Parser;

    use super::*;

    #[test]
    fn cli_requires_split_and_three_audio_values() {
        let cli = crate::commands::Cli::try_parse_from([
            "helena",
            COMMAND,
            "--config",
            "experiment.toml",
            "--source-checkpoint",
            "source",
            "--source-recipe-hash",
            &format!("sha256:{}", "a".repeat(64)),
            "--split",
            "frame-split.json",
            "--audio",
            "000000.flac",
            "000001.flac",
            "000002.flac",
            "--out",
            "probe",
            "--max-windows",
            "3",
            "--topology",
            "four-channel-v1",
            "--objective",
            "transient-spectral-v1",
        ])
        .unwrap();

        let crate::commands::Command::TrainHaarDetailProbe(args) = cli.command else {
            panic!("parsed the wrong command");
        };
        assert_eq!(args.audio.len(), 3);
        assert_eq!(args.split, std::path::PathBuf::from("frame-split.json"));
        assert_eq!(format!("{:?}", args.topology), "FourChannelV1");
        assert_eq!(format!("{:?}", args.objective), "TransientSpectralV1");
    }

    #[test]
    fn bounded_windows_must_cover_every_split_source() {
        let source = |item_index| Some(TrainingBatchSource::waveform_window(item_index, 0, 0));
        assert!(validate_source_coverage([source(0), source(1), source(2)], 3, COMMAND).is_ok());
        assert!(validate_source_coverage([source(0), source(1), source(1)], 3, COMMAND).is_err());
        assert!(validate_source_coverage([source(0), source(1), None], 3, COMMAND).is_err());
        assert!(validate_source_coverage([source(0), source(1), source(3)], 3, COMMAND).is_err());
    }
}
