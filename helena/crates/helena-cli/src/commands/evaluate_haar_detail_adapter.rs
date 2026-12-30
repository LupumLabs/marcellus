use std::io::Write;
use std::num::NonZeroUsize;

use helena::{ChannelLayout, Error, Pcm, Result};
use helena_dsp::HaarBand;
use helena_infer::{
    HaarDetailCodePair, VaeInferenceRuntime,
    load_trained_haar_detail_adapter_evaluator_with_runtime,
};
use helena_model::{HaarDetailAdapterCheckpointMeta, HaarDetailProbeConfig};

use crate::commands::EvaluateHaarDetailAdapterArgs;
use crate::commands::evaluate_haar_detail_probe::{
    evaluation_coordinates, mismatch_derangement, mismatch_reports, push_control,
};
use crate::commands::evaluate_residual_probe::metrics::target_residuals;
use crate::commands::haar_detail_split::HaarDetailFrameSplit;
use crate::commands::shared::{load_spec, parse_recipe_fingerprint, path_string, write_json};
use crate::commands::train_haar_detail_adapter::source_report;
use crate::commands::train_residual_probe::data::{ResidualProbeData, ResidualProbeDataSpec};
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::reports::{
    EvaluateHaarDetailAdapterReport, HaarDetailCodeBandReport, HaarDetailCodePairReport,
    ResidualProbeControlReport,
};

const COMMAND: &str = "evaluate-haar-detail-adapter";
const MAX_EVALUATION_WINDOWS: usize = 96;

pub(super) fn evaluate_haar_detail_adapter(
    args: EvaluateHaarDetailAdapterArgs,
    stdout: &mut impl Write,
) -> Result<()> {
    if args.max_windows.get() < 6 {
        return Err(Error::validation(
            "evaluate-haar-detail-adapter needs at least six windows to cover two blocks from each source",
        ));
    }
    if args.max_windows.get() > MAX_EVALUATION_WINDOWS {
        return Err(Error::validation(format!(
            "evaluate-haar-detail-adapter supports at most {MAX_EVALUATION_WINDOWS} windows"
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
    let evaluation_regions = split.evaluation_regions()?;
    let data = ResidualProbeData::load(
        ResidualProbeDataSpec {
            config_path: &args.config,
            manifest: None,
            root: None,
            audio: &args.audio,
            max_windows: args.max_windows,
            command: COMMAND,
            purpose: "Haar detail adapter evaluation",
            regions: Some(&evaluation_regions),
        },
        &experiment,
        source_vae,
        HaarDetailProbeConfig::default().block_samples(),
    )?;
    split.authenticate(data.digests(), data.source_frames())?;
    let coordinates = evaluation_coordinates(&split, data.batches())?;
    let mismatch_indices = mismatch_derangement(&coordinates, split.source_count())?;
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
    let evaluated = evaluator.evaluate_batch(&originals, &mismatch_indices)?;
    let target_residuals = target_residuals(&originals, evaluated.carriers())?;
    let mut controls = Vec::<ResidualProbeControlReport>::with_capacity(8);
    push_control(
        &mut controls,
        "identity",
        "adapter prediction from the target window decoded with its own carrier",
        &originals,
        evaluated.carriers(),
        &target_residuals,
        evaluated.identity(),
    )?;
    push_control(
        &mut controls,
        "zero",
        "all four adapter code groups replaced by zero",
        &originals,
        evaluated.carriers(),
        &target_residuals,
        evaluated.zero(),
    )?;
    push_control(
        &mut controls,
        "temporal_mean",
        "each adapter code coordinate replaced by its within-window temporal mean",
        &originals,
        evaluated.carriers(),
        &target_residuals,
        evaluated.temporal_mean(),
    )?;
    push_control(
        &mut controls,
        "mismatched_cross_block",
        "adapter code replaced by a same-source prediction from a distinct evaluation block",
        &originals,
        evaluated.carriers(),
        &target_residuals,
        evaluated.mismatch(),
    )?;
    for (band, name) in [
        (HaarBand::Low, "ablate_low"),
        (HaarBand::LowMid, "ablate_low_mid"),
        (HaarBand::HighMid, "ablate_high_mid"),
        (HaarBand::High, "ablate_high"),
    ] {
        push_control(
            &mut controls,
            name,
            "one adapter-owned Haar code group replaced by zero",
            &originals,
            evaluated.carriers(),
            &target_residuals,
            evaluated.band_ablation(band),
        )?;
    }

    let checkpoint_weights = loaded_meta
        .provenance
        .weights_fingerprint(&args.checkpoint)?;
    write_json(
        stdout,
        &EvaluateHaarDetailAdapterReport {
            project: experiment.project().to_owned(),
            experiment_name: experiment.experiment_name().to_owned(),
            backend: args.backend.as_str().to_owned(),
            batch_size: 1,
            audio_files: data.digests().len(),
            windows: data.windows(),
            max_windows: args.max_windows.get(),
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
            mismatch_pairs: mismatch_reports(&coordinates, &mismatch_indices),
            teacher_code_diagnostics: teacher_code_diagnostics(evaluated.code_pairs())?,
            controls,
        },
    )
}

pub(super) fn teacher_code_diagnostics(
    code_pairs: &[HaarDetailCodePair],
) -> Result<Vec<HaarDetailCodeBandReport>> {
    if code_pairs.is_empty() {
        return Err(Error::validation(
            "teacher-code diagnostics need at least one held-out window",
        ));
    }
    [
        HaarBand::Low,
        HaarBand::LowMid,
        HaarBand::HighMid,
        HaarBand::High,
    ]
    .into_iter()
    .map(|band| teacher_code_band_report(band, code_pairs))
    .collect()
}

fn teacher_code_band_report(
    band: HaarBand,
    code_pairs: &[HaarDetailCodePair],
) -> Result<HaarDetailCodeBandReport> {
    let metrics = code_pairs
        .iter()
        .map(|code_pair| {
            let pair = code_pair.band(band);
            code_metrics(pair.predicted(), pair.teacher())
        })
        .collect::<Result<Vec<_>>>()?;
    aggregate_code_metrics(band, &metrics)
}

fn aggregate_code_metrics(
    band: HaarBand,
    metrics: &[CodeMetrics],
) -> Result<HaarDetailCodeBandReport> {
    if metrics.is_empty() {
        return Err(Error::validation(
            "teacher-code band aggregation needs at least one window",
        ));
    }
    let mut pairs = Vec::with_capacity(metrics.len());
    let mut teacher_abs_sum = 0.0;
    let mut prediction_abs_sum = 0.0;
    let mut error_abs_sum = 0.0;
    let mut values = 0usize;
    for (index, metrics) in metrics.iter().enumerate() {
        teacher_abs_sum += metrics.teacher_mean_absolute_value * metrics.values as f64;
        prediction_abs_sum += metrics.prediction_mean_absolute_value * metrics.values as f64;
        error_abs_sum += metrics.mean_absolute_error * metrics.values as f64;
        values = values
            .checked_add(metrics.values)
            .ok_or_else(|| Error::validation("teacher-code diagnostic size overflows usize"))?;
        pairs.push(HaarDetailCodePairReport {
            index,
            values: metrics.values,
            teacher_mean_absolute_value: metrics.teacher_mean_absolute_value,
            prediction_mean_absolute_value: metrics.prediction_mean_absolute_value,
            mean_absolute_error: metrics.mean_absolute_error,
            normalized_error: metrics.normalized_error,
            centered_correlation: metrics.centered_correlation,
        });
    }
    let mean_teacher_absolute_value = teacher_abs_sum / values as f64;
    let mean_prediction_absolute_value = prediction_abs_sum / values as f64;
    let mean_absolute_error = error_abs_sum / values as f64;
    let correlations = metrics
        .iter()
        .filter_map(|metrics| metrics.centered_correlation)
        .collect::<Vec<_>>();
    Ok(HaarDetailCodeBandReport {
        band,
        windows: metrics.len(),
        values,
        value_weighted_mean_teacher_absolute_value: mean_teacher_absolute_value,
        value_weighted_mean_prediction_absolute_value: mean_prediction_absolute_value,
        value_weighted_mean_absolute_error: mean_absolute_error,
        value_weighted_normalized_error: finite_ratio(
            mean_absolute_error,
            mean_teacher_absolute_value,
        ),
        correlation_windows: correlations.len(),
        mean_window_centered_correlation: (!correlations.is_empty())
            .then(|| correlations.iter().sum::<f64>() / correlations.len() as f64),
        pairs,
    })
}

#[derive(Clone, Copy, Debug)]
struct CodeMetrics {
    values: usize,
    teacher_mean_absolute_value: f64,
    prediction_mean_absolute_value: f64,
    mean_absolute_error: f64,
    normalized_error: Option<f64>,
    centered_correlation: Option<f64>,
}

fn code_metrics(predicted: &[f32], teacher: &[f32]) -> Result<CodeMetrics> {
    if predicted.len() != teacher.len() || teacher.is_empty() {
        return Err(Error::validation(
            "predicted and teacher code groups must be non-empty and equal-length",
        ));
    }
    ensure_finite_codes(predicted, "adapter prediction")?;
    ensure_finite_codes(teacher, "teacher")?;
    let teacher_mean_absolute_value = mean_absolute_value(teacher);
    let prediction_mean_absolute_value = mean_absolute_value(predicted);
    let mean_absolute_error = mean_absolute_difference(predicted, teacher);
    Ok(CodeMetrics {
        values: teacher.len(),
        teacher_mean_absolute_value,
        prediction_mean_absolute_value,
        mean_absolute_error,
        normalized_error: finite_ratio(mean_absolute_error, teacher_mean_absolute_value),
        centered_correlation: centered_correlation(predicted, teacher),
    })
}

fn ensure_finite_codes(values: &[f32], label: &str) -> Result<()> {
    if let Some(index) = values.iter().position(|value| !value.is_finite()) {
        return Err(Error::validation(format!(
            "{label} code group contains a non-finite value at index {index}"
        )));
    }
    Ok(())
}

fn mean_absolute_value(values: &[f32]) -> f64 {
    values
        .iter()
        .map(|&value| f64::from(value).abs())
        .sum::<f64>()
        / values.len() as f64
}

fn mean_absolute_difference(left: &[f32], right: &[f32]) -> f64 {
    left.iter()
        .zip(right)
        .map(|(&left, &right)| (f64::from(left) - f64::from(right)).abs())
        .sum::<f64>()
        / left.len() as f64
}

fn centered_correlation(left: &[f32], right: &[f32]) -> Option<f64> {
    let samples = left.len();
    let left_mean = left.iter().map(|&value| f64::from(value)).sum::<f64>() / samples as f64;
    let right_mean = right.iter().map(|&value| f64::from(value)).sum::<f64>() / samples as f64;
    let mut covariance = 0.0;
    let mut left_energy = 0.0;
    let mut right_energy = 0.0;
    for (&left, &right) in left.iter().zip(right) {
        let left = f64::from(left) - left_mean;
        let right = f64::from(right) - right_mean;
        covariance += left * right;
        left_energy += left * left;
        right_energy += right * right;
    }
    let denominator = (left_energy * right_energy).sqrt();
    if denominator > 0.0 {
        Some((covariance / denominator).clamp(-1.0, 1.0))
    } else {
        None
    }
}

fn finite_ratio(numerator: f64, denominator: f64) -> Option<f64> {
    (denominator > 0.0).then_some(numerator / denominator)
}

pub(super) fn original_waveforms(
    data: &ResidualProbeData,
    sample_rate: helena::SampleRate,
) -> Result<Vec<Pcm>> {
    data.batches()
        .iter()
        .map(|batch| {
            Pcm::new(
                sample_rate,
                ChannelLayout::from_channels(batch.channels() as usize)?,
                batch.samples().to_vec(),
            )
        })
        .collect()
}

#[cfg(test)]
mod tests {
    use clap::Parser;

    use super::*;

    fn parse_evaluator(max_windows: &str) -> EvaluateHaarDetailAdapterArgs {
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
            "384",
            "--audio",
            "000000.flac",
            "000001.flac",
            "000002.flac",
            "--max-windows",
            max_windows,
        ])
        .unwrap();
        let crate::commands::Command::EvaluateHaarDetailAdapter(args) = cli.command else {
            panic!("parsed the wrong command");
        };
        args
    }

    #[test]
    fn evaluator_cli_binds_both_frozen_checkpoints_and_split() {
        let args = parse_evaluator("6");
        assert_eq!(args.audio.len(), 3);
        assert_eq!(args.training_max_windows.get(), 384);
        assert_eq!(args.teacher_checkpoint, std::path::PathBuf::from("teacher"));
    }

    #[test]
    fn evaluator_rejects_unbounded_windows_before_io() {
        let error =
            evaluate_haar_detail_adapter(parse_evaluator("97"), &mut Vec::new()).unwrap_err();
        assert!(error.to_string().contains("at most 96 windows"));
    }

    #[test]
    fn teacher_code_metrics_match_the_adapter_l1_objective_and_zero_baseline() {
        let teacher = [-2.0, -1.0, 1.0, 2.0];
        let identity = code_metrics(&teacher, &teacher).unwrap();
        assert_eq!(identity.values, 4);
        assert_eq!(identity.mean_absolute_error, 0.0);
        assert_eq!(identity.normalized_error, Some(0.0));
        assert!((identity.centered_correlation.unwrap() - 1.0).abs() < 1e-12);

        let zero = code_metrics(&[0.0; 4], &teacher).unwrap();
        assert_eq!(zero.normalized_error, Some(1.0));
        assert_eq!(zero.centered_correlation, None);
    }

    #[test]
    fn teacher_code_band_aggregation_is_value_weighted_and_counts_correlations() {
        let metrics = [
            code_metrics(&[1.0, -1.0], &[1.0, -1.0]).unwrap(),
            code_metrics(&[0.0, 0.0], &[2.0, -2.0]).unwrap(),
        ];
        let report = aggregate_code_metrics(HaarBand::High, &metrics).unwrap();

        assert_eq!(report.windows, 2);
        assert_eq!(report.values, 4);
        assert_eq!(report.value_weighted_mean_teacher_absolute_value, 1.5);
        assert_eq!(report.value_weighted_mean_prediction_absolute_value, 0.5);
        assert_eq!(report.value_weighted_mean_absolute_error, 1.0);
        assert_eq!(report.value_weighted_normalized_error, Some(2.0 / 3.0));
        assert_eq!(report.correlation_windows, 1);
        assert_eq!(report.mean_window_centered_correlation, Some(1.0));
    }

    #[test]
    fn teacher_code_metrics_reject_invalid_values_and_shapes() {
        assert!(code_metrics(&[1.0], &[1.0, 2.0]).is_err());
        assert!(code_metrics(&[], &[]).is_err());
        assert!(code_metrics(&[f32::NAN, 1.0], &[1.0, 2.0]).is_err());
    }
}
