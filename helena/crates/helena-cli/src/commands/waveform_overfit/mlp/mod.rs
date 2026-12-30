use std::fs;
use std::io::Write;

use helena::{ExperimentSpec, Result};
use helena_train::{WaveformMlpSampling, WaveformTrainingBackend};

use crate::commands::WaveformOverfitArgs;
use crate::commands::shared::write_json;
use crate::commands::vae_audio_inputs::AudioInputDigest;

use super::coordinates::{WaveformMlpCoordinatePlan, WaveformSourceTimeline};
use super::output::{WaveformOverfitExportSpec, export_training_output};
use super::progress::StderrWaveformProgress;
use super::report::{
    WaveformOverfitModelReportSpec, WaveformOverfitReportSpec, waveform_overfit_model_report,
    waveform_overfit_report,
};
use super::targets::WaveformOverfitTargets;

mod evaluation;
mod training;

use evaluation::MlpEvaluationPlan;
use training::{MlpOverfitInputs, MlpTrainingPlan, MlpTrainingPlanSpec};

pub(in crate::commands::waveform_overfit) struct WaveformMlpOverfitCommand<'a> {
    pub(in crate::commands::waveform_overfit) args: &'a WaveformOverfitArgs,
    pub(in crate::commands::waveform_overfit) spec: &'a ExperimentSpec,
    pub(in crate::commands::waveform_overfit) input_digests: &'a [AudioInputDigest],
    pub(in crate::commands::waveform_overfit) targets: &'a WaveformOverfitTargets,
    pub(in crate::commands::waveform_overfit) backend: WaveformTrainingBackend,
    pub(in crate::commands::waveform_overfit) sampling: WaveformMlpSampling,
    pub(in crate::commands::waveform_overfit) train_frames_per_step: usize,
    pub(in crate::commands::waveform_overfit) coordinate_plan: WaveformMlpCoordinatePlan,
    pub(in crate::commands::waveform_overfit) source_timeline: Option<&'a WaveformSourceTimeline>,
}

pub(super) fn waveform_mlp_overfit(
    command: WaveformMlpOverfitCommand<'_>,
    stdout: &mut impl Write,
) -> Result<()> {
    let args = command.args;
    let spec = command.spec;
    let targets = command.targets;
    let coordinate_plan = command.coordinate_plan;

    let evaluation_plan =
        MlpEvaluationPlan::new(coordinate_plan, targets, command.source_timeline)?;
    let evaluation_specs = evaluation_plan.evaluation_specs();

    fs::create_dir_all(&args.out)?;
    let training_plan = MlpTrainingPlan::new(MlpTrainingPlanSpec {
        args,
        spec,
        targets,
        coordinate_plan,
        backend: command.backend,
    });
    let max_steps = training_plan.max_steps();
    let backend = training_plan.backend();
    let progress = StderrWaveformProgress::new(
        max_steps.get(),
        backend.as_str(),
        command.sampling.as_str(),
        command.train_frames_per_step,
        targets.target_batch().frames(),
    );
    let result = helena_train::train_waveform_mlp_overfit_with_progress(
        training_plan.into_overfit_spec(MlpOverfitInputs {
            target: targets.target_batch(),
            sample_rate: spec.sample_rate(),
            sampling: command.sampling,
            frame_context: evaluation_plan.frame_context(),
            evaluations: &evaluation_specs,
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
        auto_decoder: None,
    });
    let report = waveform_overfit_report(WaveformOverfitReportSpec {
        args,
        spec,
        input_digests: command.input_digests,
        targets,
        output,
        backend: backend.as_str(),
        max_steps,
        metrics: result.metrics,
        model,
        auto_decoder_audits: Vec::new(),
    })?;
    write_json(stdout, &report)
}
