use std::io::Write;
use std::num::NonZeroUsize;

use helena::{Error, Result};
use helena_infer::{VaeInferenceRuntime, load_trained_haar_detail_adapter_evaluator_with_runtime};
use helena_model::{HaarDetailAdapterCheckpointMeta, HaarDetailProbeConfig};
use helena_train::{TrainingBatchSource, WaveformBatch};

use crate::commands::EvaluateHaarDetailAdapterTrainingCodesArgs;
use crate::commands::evaluate_haar_detail_adapter::{original_waveforms, teacher_code_diagnostics};
use crate::commands::haar_detail_split::HaarDetailFrameSplit;
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, path_string, write_json};
use crate::commands::train_haar_detail_adapter::source_report;
use crate::commands::train_haar_detail_probe::validate_source_coverage;
use crate::commands::train_residual_probe::data::{ResidualProbeData, ResidualProbeDataSpec};
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::reports::{
    EvaluateHaarDetailAdapterTrainingCodesReport, HaarDetailTrainingWindowReport,
};

const COMMAND: &str = "evaluate-haar-detail-adapter-training-codes";
const MAX_TRAINING_WINDOWS: usize = 4_096;

pub(super) fn evaluate_haar_detail_adapter_training_codes(
    args: EvaluateHaarDetailAdapterTrainingCodesArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    if args.training_max_windows.get() > MAX_TRAINING_WINDOWS {
        return Err(Error::validation(format!(
            "{COMMAND} supports at most {MAX_TRAINING_WINDOWS} training windows"
        )));
    }
    let experiment = load_spec(&args.config)?;
    let recipe = parse_recipe_fingerprint(&args.recipe_hash)?;
    let checkpoint_meta = HaarDetailAdapterCheckpointMeta::load_from_dir(&args.checkpoint)?;
    checkpoint_meta.provenance.verify_recipe(&recipe)?;
    checkpoint_meta
        .source
        .verify_checkpoints(&args.source_checkpoint, &args.teacher_checkpoint)?;
    let source_vae = checkpoint_meta.source.probe().source.vae();
    if source_vae.config.synth.sample_rate != experiment.sample_rate().get() {
        return Err(Error::validation(format!(
            "adapter source sample rate {} does not match experiment sample rate {}",
            source_vae.config.synth.sample_rate,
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
    let recomputed_recipe = split.adapter_recipe(
        &experiment,
        checkpoint_meta.config.clone(),
        &checkpoint_meta.source,
        args.training_max_windows.get(),
    )?;
    if recomputed_recipe != recipe {
        return Err(Error::validation(format!(
            "Haar detail frame split and training window cap derive adapter recipe {recomputed_recipe}, but the checkpoint requires {recipe}"
        )));
    }
    let training_regions = split.training_regions()?;
    let data = ResidualProbeData::load(
        ResidualProbeDataSpec {
            config_path: &args.config,
            manifest: None,
            root: None,
            audio: &args.audio,
            max_windows: args.training_max_windows,
            command: COMMAND,
            purpose: "Haar detail adapter training-code evaluation",
            regions: Some(&training_regions),
        },
        &experiment,
        source_vae,
        HaarDetailProbeConfig::default().block_samples(),
    )?;
    split.authenticate(data.digests(), data.source_frames())?;
    validate_source_coverage(
        data.batches().iter().map(WaveformBatch::source),
        split.source_count(),
        COMMAND,
    )?;
    if data.windows() != args.training_max_windows.get() {
        return Err(Error::validation(format!(
            "authenticated training complement yielded {} windows, but the checkpoint recipe requires {}",
            data.windows(),
            args.training_max_windows
        )));
    }
    let training_windows = training_window_reports(data.batches())?;
    let originals = original_waveforms(&data, experiment.sample_rate())?;

    let runtime = VaeInferenceRuntime::new(
        args.backend.into(),
        NonZeroUsize::new(1).expect("one is nonzero"),
    );
    let (loaded_meta, evaluator) = load_trained_haar_detail_adapter_evaluator_with_runtime(
        &args.checkpoint,
        &recipe,
        &args.source_checkpoint,
        &args.teacher_checkpoint,
        runtime,
    )?;
    if serde_json::to_value(&loaded_meta)? != serde_json::to_value(&checkpoint_meta)? {
        return Err(Error::Checkpoint(
            "Haar detail adapter metadata changed during evaluator startup".to_owned(),
        ));
    }
    let code_pairs = evaluator.evaluate_code_pairs(&originals)?;
    if code_pairs.len() != training_windows.len() {
        return Err(Error::validation(format!(
            "adapter returned {} code pairs for {} authenticated training windows",
            code_pairs.len(),
            training_windows.len()
        )));
    }

    let checkpoint_weights = loaded_meta
        .provenance
        .weights_fingerprint(&args.checkpoint)?;
    write_json(
        stdout,
        &EvaluateHaarDetailAdapterTrainingCodesReport {
            project: experiment.project().to_owned(),
            experiment_name: experiment.experiment_name().to_owned(),
            backend: args.backend.as_str().to_owned(),
            batch_size: 1,
            audio_files: data.digests().len(),
            windows: data.windows(),
            training_max_windows: args.training_max_windows.get(),
            sample_rate: experiment.sample_rate().get(),
            channels: source_vae.config.synth.channels,
            checkpoint_dir: path_string(&args.checkpoint),
            recipe_hash: recipe.to_string(),
            checkpoint_run_id: loaded_meta.provenance.run_id.clone(),
            checkpoint_step: loaded_meta.provenance.step,
            checkpoint_weights: checkpoint_weights.to_string(),
            source: source_report(
                &loaded_meta.source,
                &args.source_checkpoint,
                &args.teacher_checkpoint,
            ),
            frame_split: split.report(&args.split)?,
            input_audio: audio_input_digest_reports(data.digests()),
            training_windows,
            teacher_code_diagnostics: teacher_code_diagnostics(&code_pairs)?,
        },
    )
}

fn training_window_reports(
    batches: &[WaveformBatch],
) -> Result<Vec<HaarDetailTrainingWindowReport>> {
    batches
        .iter()
        .enumerate()
        .map(|(index, batch)| {
            let source = batch.source().ok_or_else(|| {
                Error::validation("Haar detail training window has no source coordinates")
            })?;
            Ok(training_window_report(index, source, batch.frames()))
        })
        .collect()
}

const fn training_window_report(
    index: usize,
    source: TrainingBatchSource,
    frames: usize,
) -> HaarDetailTrainingWindowReport {
    HaarDetailTrainingWindowReport {
        index,
        source_index: source.item_index,
        source_window_index: source.window_index,
        start_frame: source.start_frame,
        frames,
    }
}

#[cfg(test)]
mod tests {
    use clap::Parser;

    use super::*;

    fn parse_evaluator(training_max_windows: &str) -> EvaluateHaarDetailAdapterTrainingCodesArgs {
        let cli = crate::commands::Cli::try_parse_from([
            "helena",
            COMMAND,
            "--config",
            "experiment.toml",
            "--checkpoint",
            "adapter",
            "--recipe-hash",
            &format!("sha256:{}", "a".repeat(64)),
            "--source-checkpoint",
            "vae",
            "--teacher-checkpoint",
            "teacher",
            "--split",
            "frame-split.json",
            "--training-max-windows",
            training_max_windows,
            "--audio",
            "000000.flac",
            "000001.flac",
            "000002.flac",
        ])
        .unwrap();
        let crate::commands::Command::EvaluateHaarDetailAdapterTrainingCodes(args) = cli.command
        else {
            panic!("parsed the wrong command");
        };
        args
    }

    #[test]
    fn evaluator_cli_uses_the_training_cap_as_its_denominator() {
        let args = parse_evaluator("384");
        assert_eq!(args.training_max_windows.get(), 384);
        assert_eq!(args.audio.len(), 3);
        assert_eq!(args.teacher_checkpoint, std::path::PathBuf::from("teacher"));
    }

    #[test]
    fn evaluator_rejects_unbounded_training_windows_before_io() {
        let error =
            evaluate_haar_detail_adapter_training_codes(parse_evaluator("4097"), &mut Vec::new())
                .unwrap_err();
        assert!(error.to_string().contains("at most 4096 training windows"));
    }

    #[test]
    fn training_window_report_preserves_authenticated_coordinates() {
        let source = TrainingBatchSource::waveform_window(2, 17, 102_000);
        let report = training_window_report(4, source, 12_000);

        assert_eq!(report.index, 4);
        assert_eq!(report.source_index, 2);
        assert_eq!(report.source_window_index, 17);
        assert_eq!(report.start_frame, 102_000);
        assert_eq!(report.frames, 12_000);
    }

    #[test]
    fn training_window_reports_reject_batches_without_coordinates() {
        let batch = WaveformBatch::mono(vec![0.0; 32]).unwrap();
        assert!(training_window_reports(&[batch]).is_err());
    }
}
