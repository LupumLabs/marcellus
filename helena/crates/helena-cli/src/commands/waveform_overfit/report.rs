use std::num::{NonZeroU64, NonZeroUsize};

use helena::{ExperimentSpec, Result};
use helena_train::{RunMetrics, WaveformMlpSampling};

use crate::commands::WaveformOverfitArgs;
use crate::commands::shared::path_string;
use crate::commands::vae_audio_inputs::{AudioInputDigest, audio_input_digest_reports};
use crate::reports::{
    SignalPreservationReport, WaveformAutoDecoderAuditReport, WaveformAutoDecoderReport,
    WaveformMlpReport, WaveformOverfitReport, WaveformQualityReport,
};

use super::output::WaveformOverfitExport;
use super::targets::WaveformOverfitTargets;

pub(in crate::commands::waveform_overfit) struct WaveformOverfitModelReportSpec<'a> {
    pub(in crate::commands::waveform_overfit) channels: usize,
    pub(in crate::commands::waveform_overfit) hidden_dim: usize,
    pub(in crate::commands::waveform_overfit) hidden_layers: usize,
    pub(in crate::commands::waveform_overfit) coordinate_mode: &'a str,
    pub(in crate::commands::waveform_overfit) fourier_bands: usize,
    pub(in crate::commands::waveform_overfit) global_fourier_bands: usize,
    pub(in crate::commands::waveform_overfit) learning_rate: f64,
    pub(in crate::commands::waveform_overfit) train_sampling: WaveformMlpSampling,
    pub(in crate::commands::waveform_overfit) train_frames_per_step: usize,
    pub(in crate::commands::waveform_overfit) auto_decoder: Option<WaveformAutoDecoderReport>,
}

pub(in crate::commands::waveform_overfit) fn waveform_overfit_model_report(
    spec: WaveformOverfitModelReportSpec<'_>,
) -> WaveformMlpReport {
    WaveformMlpReport {
        channels: spec.channels,
        hidden_dim: spec.hidden_dim,
        hidden_layers: spec.hidden_layers,
        coordinate_mode: spec.coordinate_mode.to_owned(),
        fourier_bands: spec.fourier_bands,
        global_fourier_bands: spec.global_fourier_bands,
        learning_rate: spec.learning_rate,
        train_sampling: spec.train_sampling.as_str().to_owned(),
        train_frames_per_step: spec.train_frames_per_step,
        auto_decoder: spec.auto_decoder,
    }
}

pub(in crate::commands::waveform_overfit) struct WaveformOverfitReportSpec<'a> {
    pub(in crate::commands::waveform_overfit) args: &'a WaveformOverfitArgs,
    pub(in crate::commands::waveform_overfit) spec: &'a ExperimentSpec,
    pub(in crate::commands::waveform_overfit) input_digests: &'a [AudioInputDigest],
    pub(in crate::commands::waveform_overfit) targets: &'a WaveformOverfitTargets,
    pub(in crate::commands::waveform_overfit) output: WaveformOverfitExport,
    pub(in crate::commands::waveform_overfit) backend: &'a str,
    pub(in crate::commands::waveform_overfit) max_steps: NonZeroU64,
    pub(in crate::commands::waveform_overfit) metrics: RunMetrics,
    pub(in crate::commands::waveform_overfit) model: WaveformMlpReport,
    pub(in crate::commands::waveform_overfit) auto_decoder_audits:
        Vec<WaveformAutoDecoderAuditReport>,
}

pub(in crate::commands::waveform_overfit) fn waveform_overfit_report(
    spec: WaveformOverfitReportSpec<'_>,
) -> Result<WaveformOverfitReport> {
    let WaveformOverfitReportSpec {
        args,
        spec,
        input_digests,
        targets,
        output,
        backend,
        max_steps,
        metrics,
        model,
        auto_decoder_audits,
    } = spec;

    Ok(WaveformOverfitReport {
        project: spec.project().to_owned(),
        experiment_name: spec.experiment_name().to_owned(),
        backend: backend.to_owned(),
        audio_files: input_digests.len(),
        windows: targets.train_windows().len(),
        max_windows: args.max_windows.map(NonZeroUsize::get),
        heldout_windows: targets.heldout_windows().len(),
        sample_rate: spec.sample_rate().get(),
        channels: output.target.channels(),
        training_target_frames: targets.target_batch().frames(),
        target_frames: output.target.frames(),
        training_source: output.training_source,
        target_normalization: targets.target_normalization_report().cloned(),
        model,
        input_audio: audio_input_digest_reports(input_digests),
        max_steps: max_steps.get(),
        steps: metrics.steps,
        final_loss: metrics.loss_curve.last().map(|&(_, loss)| loss),
        loss_samples: metrics.loss_samples,
        target_wav: path_string(&output.target_wav),
        reconstruction_wav: path_string(&output.reconstruction_wav),
        rms_error: output.rms_error,
        target: WaveformQualityReport::from(&output.target_quality),
        reconstruction: WaveformQualityReport::from(&output.reconstruction_quality),
        signal: SignalPreservationReport::from(output.signal),
        generalization: output.generalization,
        evaluations: output.evaluations,
        auto_decoder_audits,
        config_hash: spec.config_fingerprint()?.to_string(),
    })
}
