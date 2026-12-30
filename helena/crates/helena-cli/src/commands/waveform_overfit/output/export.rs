use std::path::{Path, PathBuf};

use helena::eval::{SignalPreservation, WaveformQuality};
use helena::{Pcm, Result, SampleRate};
use helena_infer::write_wav;
use helena_train::WaveformBatch;

use crate::reports::{
    WaveformOverfitEvaluationReport, WaveformOverfitGeneralizationReport,
    WaveformOverfitSourceCoverageReport,
};

use super::{
    heldout_evaluation_reports, heldout_generalization_report, rms_error, source_coverage_report,
    stitch_window_pcm,
};

pub(in crate::commands::waveform_overfit) struct WaveformOverfitExportSpec<'a> {
    pub(in crate::commands::waveform_overfit) train_windows: &'a [WaveformBatch],
    pub(in crate::commands::waveform_overfit) heldout_windows: &'a [WaveformBatch],
    pub(in crate::commands::waveform_overfit) heldout_target_batch: Option<&'a WaveformBatch>,
    pub(in crate::commands::waveform_overfit) training_target: &'a Pcm,
    pub(in crate::commands::waveform_overfit) reconstruction: &'a Pcm,
    pub(in crate::commands::waveform_overfit) rendered_evaluations: &'a [Pcm],
    pub(in crate::commands::waveform_overfit) sample_rate: SampleRate,
    pub(in crate::commands::waveform_overfit) out_dir: &'a Path,
}

pub(in crate::commands::waveform_overfit) struct WaveformOverfitExport {
    pub(in crate::commands::waveform_overfit) target: Pcm,
    pub(in crate::commands::waveform_overfit) target_wav: PathBuf,
    pub(in crate::commands::waveform_overfit) reconstruction_wav: PathBuf,
    pub(in crate::commands::waveform_overfit) training_source: WaveformOverfitSourceCoverageReport,
    pub(in crate::commands::waveform_overfit) evaluations: Vec<WaveformOverfitEvaluationReport>,
    pub(in crate::commands::waveform_overfit) signal: SignalPreservation,
    pub(in crate::commands::waveform_overfit) rms_error: f64,
    pub(in crate::commands::waveform_overfit) generalization:
        Option<WaveformOverfitGeneralizationReport>,
    pub(in crate::commands::waveform_overfit) target_quality: WaveformQuality,
    pub(in crate::commands::waveform_overfit) reconstruction_quality: WaveformQuality,
}

pub(in crate::commands::waveform_overfit) fn export_training_output(
    spec: WaveformOverfitExportSpec<'_>,
) -> Result<WaveformOverfitExport> {
    let target_wav = spec.out_dir.join("target.wav");
    let reconstruction_wav = spec.out_dir.join("reconstruction.wav");
    let target = stitch_window_pcm(spec.train_windows, spec.training_target)?;
    let reconstruction = stitch_window_pcm(spec.train_windows, spec.reconstruction)?;
    write_wav(&target, &target_wav)?;
    write_wav(&reconstruction, &reconstruction_wav)?;
    let training_source = source_coverage_report(spec.train_windows)?;
    let evaluations = heldout_evaluation_reports(
        spec.heldout_windows,
        spec.heldout_target_batch,
        spec.rendered_evaluations,
        spec.sample_rate,
        spec.out_dir,
    )?;

    let signal = SignalPreservation::measure(&target, &reconstruction)?;
    let rms_error = rms_error(&target, &reconstruction)?;
    let generalization = heldout_generalization_report(
        spec.train_windows.len(),
        target.frames(),
        rms_error,
        signal,
        &evaluations,
    )?;
    let target_quality = WaveformQuality::measure(&target)?;
    let reconstruction_quality = WaveformQuality::measure(&reconstruction)?;

    Ok(WaveformOverfitExport {
        target,
        target_wav,
        reconstruction_wav,
        training_source,
        evaluations,
        signal,
        rms_error,
        generalization,
        target_quality,
        reconstruction_quality,
    })
}
