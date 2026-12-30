use std::path::Path;

use helena::eval::{SignalPreservation, WaveformQuality};
use helena::{Error, Pcm, Result, SampleRate};
use helena_infer::write_wav;
use helena_train::WaveformBatch;

use super::super::targets::pcm_from_batch;
use super::{rms_error, source_coverage_report, stitch_window_pcm};
use crate::commands::shared::path_string;
use crate::reports::{
    SignalPreservationReport, WaveformOverfitEvaluationReport, WaveformOverfitGeneralizationReport,
    WaveformQualityReport,
};

pub(in crate::commands::waveform_overfit) fn heldout_evaluation_reports(
    heldout_windows: &[WaveformBatch],
    heldout_target_batch: Option<&WaveformBatch>,
    rendered: &[Pcm],
    sample_rate: SampleRate,
    out_dir: &Path,
) -> Result<Vec<WaveformOverfitEvaluationReport>> {
    if heldout_windows.is_empty() {
        if rendered.is_empty() {
            return Ok(Vec::new());
        }
        return Err(Error::validation(
            "waveform-overfit rendered held-out output without held-out windows",
        ));
    }
    if rendered.len() != 1 {
        return Err(Error::validation(format!(
            "waveform-overfit rendered {} held-out output(s), expected 1",
            rendered.len()
        )));
    }
    let heldout_target_batch = heldout_target_batch
        .ok_or_else(|| Error::validation("waveform-overfit held-out target batch is missing"))?;
    let target_pcm = pcm_from_batch(heldout_target_batch, sample_rate)?;
    let target = stitch_window_pcm(heldout_windows, &target_pcm)?;
    let reconstruction = stitch_window_pcm(heldout_windows, &rendered[0])?;
    let target_wav = out_dir.join("heldout_target.wav");
    let reconstruction_wav = out_dir.join("heldout_reconstruction.wav");
    write_wav(&target, &target_wav)?;
    write_wav(&reconstruction, &reconstruction_wav)?;

    let signal = SignalPreservation::measure(&target, &reconstruction)?;
    let target_quality = WaveformQuality::measure(&target)?;
    let reconstruction_quality = WaveformQuality::measure(&reconstruction)?;
    Ok(vec![WaveformOverfitEvaluationReport {
        label: "heldout".to_owned(),
        windows: heldout_windows.len(),
        target_frames: target.frames(),
        target_wav: path_string(&target_wav),
        reconstruction_wav: path_string(&reconstruction_wav),
        rms_error: rms_error(&target, &reconstruction)?,
        source: source_coverage_report(heldout_windows)?,
        target: WaveformQualityReport::from(&target_quality),
        reconstruction: WaveformQualityReport::from(&reconstruction_quality),
        signal: SignalPreservationReport::from(signal),
    }])
}

pub(in crate::commands::waveform_overfit) fn heldout_generalization_report(
    train_windows: usize,
    train_target_frames: usize,
    train_rms_error: f64,
    train_signal: SignalPreservation,
    evaluations: &[WaveformOverfitEvaluationReport],
) -> Result<Option<WaveformOverfitGeneralizationReport>> {
    match evaluations {
        [] => Ok(None),
        [evaluation] => Ok(Some(WaveformOverfitGeneralizationReport {
            evaluation_label: evaluation.label.clone(),
            train_windows,
            evaluation_windows: evaluation.windows,
            train_target_frames,
            evaluation_target_frames: evaluation.target_frames,
            train_rms_error,
            evaluation_rms_error: evaluation.rms_error,
            rms_error_ratio: positive_ratio(evaluation.rms_error, train_rms_error),
            train_max_abs_correlation: train_signal.max_abs_correlation(),
            evaluation_max_abs_correlation: evaluation.signal.max_abs_correlation,
            max_abs_correlation_delta: evaluation.signal.max_abs_correlation
                - train_signal.max_abs_correlation(),
            train_scale_invariant_snr_db: train_signal.scale_invariant_snr_db(),
            evaluation_scale_invariant_snr_db: evaluation.signal.scale_invariant_snr_db,
            scale_invariant_snr_db_delta: option_delta(
                evaluation.signal.scale_invariant_snr_db,
                train_signal.scale_invariant_snr_db(),
            ),
        })),
        many => Err(Error::validation(format!(
            "waveform-overfit generalization summary expected at most one evaluation, got {}",
            many.len()
        ))),
    }
}

fn positive_ratio(numerator: f64, denominator: f64) -> Option<f64> {
    if denominator > 0.0 {
        Some(numerator / denominator)
    } else {
        None
    }
}

fn option_delta(after: Option<f64>, before: Option<f64>) -> Option<f64> {
    Some(after? - before?)
}
