use std::fs;
use std::io::Write;

use helena::{ExperimentSpec, Result};
use helena_train::{WaveformMlpSampling, WaveformTrainingBackend};

use crate::commands::WaveformOverfitArgs;
use crate::commands::shared::write_json;
use crate::commands::vae_audio_inputs::AudioInputDigest;
use crate::reports::WaveformAutoDecoderReport;

use super::coordinates::{WaveformAutoDecoderCoordinatePlan, WaveformSourceTimeline};
use super::output::{
    WaveformOverfitExportSpec, auto_decoder_audit_reports, export_training_output,
};
use super::progress::StderrWaveformProgress;
use super::report::{
    WaveformOverfitModelReportSpec, WaveformOverfitReportSpec, waveform_overfit_model_report,
    waveform_overfit_report,
};
use super::targets::WaveformOverfitTargets;

mod evaluation;
mod training;

use evaluation::AutoDecoderEvaluationPlan;
use training::{AutoDecoderOverfitInputs, AutoDecoderTrainingPlan, AutoDecoderTrainingPlanSpec};

pub(in crate::commands::waveform_overfit) struct WaveformAutoDecoderOverfitCommand<'a> {
    pub(in crate::commands::waveform_overfit) args: WaveformOverfitArgs,
    pub(in crate::commands::waveform_overfit) spec: &'a ExperimentSpec,
    pub(in crate::commands::waveform_overfit) input_digests: &'a [AudioInputDigest],
    pub(in crate::commands::waveform_overfit) targets: &'a WaveformOverfitTargets,
    pub(in crate::commands::waveform_overfit) backend: WaveformTrainingBackend,
    pub(in crate::commands::waveform_overfit) sampling: WaveformMlpSampling,
    pub(in crate::commands::waveform_overfit) train_frames_per_step: usize,
    pub(in crate::commands::waveform_overfit) coordinate_plan: WaveformAutoDecoderCoordinatePlan,
    pub(in crate::commands::waveform_overfit) source_timeline: Option<&'a WaveformSourceTimeline>,
}

pub(super) fn waveform_auto_decoder_overfit(
    command: WaveformAutoDecoderOverfitCommand<'_>,
    stdout: &mut impl Write,
) -> Result<()> {
    let args = command.args;
    let spec = command.spec;
    let targets = command.targets;
    let coordinate_plan = command.coordinate_plan;
    let backend = command.backend;

    let evaluation_plan =
        AutoDecoderEvaluationPlan::new(coordinate_plan, targets, command.source_timeline)?;
    let evaluation_specs = evaluation_plan.evaluation_specs();

    fs::create_dir_all(&args.out)?;
    let training_plan = AutoDecoderTrainingPlan::new(AutoDecoderTrainingPlanSpec {
        args: &args,
        spec,
        targets,
        coordinate_plan,
        backend,
    });
    let max_steps = training_plan.max_steps();
    let latent_fit_steps = training_plan.latent_fit_steps();
    let backend = training_plan.backend();
    let progress = StderrWaveformProgress::new(
        max_steps.get(),
        backend.as_str(),
        command.sampling.as_str(),
        command.train_frames_per_step,
        targets.target_batch().frames(),
    );
    let result = helena_train::train_waveform_auto_decoder_overfit_with_progress(
        training_plan.into_overfit_spec(AutoDecoderOverfitInputs {
            target: targets.target_batch(),
            sample_rate: spec.sample_rate(),
            sampling: command.sampling,
            frame_context: evaluation_plan.train_frame_context(),
            evaluations: &evaluation_specs,
            train_latent_fit_steps: args.train_latent_fit_steps,
            seed: spec.training().seed(),
            run_id: spec.experiment_name().to_owned(),
        }),
        &progress,
    )?;

    let output = export_training_output(WaveformOverfitExportSpec {
        train_windows: targets.train_windows(),
        heldout_windows: targets.heldout_windows(),
        heldout_target_batch: targets.heldout_target_batch(),
        training_target: targets.training_target(),
        reconstruction: &result.reconstruction,
        rendered_evaluations: &result.evaluations,
        sample_rate: spec.sample_rate(),
        out_dir: &args.out,
    })?;
    let auto_decoder_audits = auto_decoder_audit_reports(
        &output.target,
        &output.target_wav,
        targets.train_windows(),
        &result.latent_audits,
        &args.out,
    )?;

    let model = waveform_overfit_model_report(WaveformOverfitModelReportSpec {
        channels: output.target.channels(),
        hidden_dim: args.hidden_dim,
        hidden_layers: args.hidden_layers,
        coordinate_mode: coordinate_plan.coordinate_mode_name(),
        fourier_bands: args.fourier_bands,
        global_fourier_bands: coordinate_plan.global_fourier_bands(),
        learning_rate: spec.training().learning_rate(),
        train_sampling: command.sampling,
        train_frames_per_step: command.train_frames_per_step,
        auto_decoder: Some(WaveformAutoDecoderReport {
            latent_dim: coordinate_plan.latent_dim().get(),
            train_latents: evaluation_plan.train_frame_context().latent_count(),
            latent_init_scale: args.auto_decoder_latent_init_scale,
            heldout_latent_fit_steps: latent_fit_steps.get(),
            train_latent_fit_steps: args.train_latent_fit_steps.map(|steps| steps.get()),
        }),
    });
    let report = waveform_overfit_report(WaveformOverfitReportSpec {
        args: &args,
        spec,
        input_digests: command.input_digests,
        targets,
        output,
        backend: backend.as_str(),
        max_steps,
        metrics: result.metrics,
        model,
        auto_decoder_audits,
    })?;
    write_json(stdout, &report)
}
