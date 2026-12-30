use std::num::{NonZeroU64, NonZeroUsize};

use helena::{ExperimentSpec, RecipeFingerprint};
use helena_train::{RunMetrics, VaeTrainingBackend};

use crate::commands::TrainVaeArgs;
use crate::commands::shared::path_string;
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::reports::{
    BestCheckpointReport, TrainVaeReport, TrainVaeTimingReport, VaeLossComponentSummaryReport,
    VaeResumeReport,
};

use super::config::VaeRunConfig;
use super::controls::TrainVaeControls;
use super::data::TrainVaeData;
use super::resume::ResolvedVaeResume;

pub(super) struct TrainVaeReportInputs<'a> {
    pub(super) args: &'a TrainVaeArgs,
    pub(super) experiment: &'a ExperimentSpec,
    pub(super) run: &'a VaeRunConfig,
    pub(super) controls: TrainVaeControls,
    pub(super) data: &'a TrainVaeData,
    pub(super) resume: Option<&'a ResolvedVaeResume>,
    pub(super) backend: VaeTrainingBackend,
    pub(super) max_steps: NonZeroU64,
    pub(super) config_hash: String,
    pub(super) recipe: &'a RecipeFingerprint,
}

pub(super) fn build_train_vae_report(
    inputs: TrainVaeReportInputs<'_>,
    metrics: RunMetrics,
) -> TrainVaeReport {
    let best_checkpoint = metrics
        .best_checkpoint
        .as_ref()
        .map(BestCheckpointReport::from);
    let timing = metrics.step_timing.map(TrainVaeTimingReport::from);
    TrainVaeReport {
        project: inputs.experiment.project().to_owned(),
        experiment_name: inputs.experiment.experiment_name().to_owned(),
        backend: inputs.backend.as_str().to_owned(),
        audio_files: inputs.data.audio_files(),
        windows: inputs.data.windows(),
        sample_rate: inputs.experiment.sample_rate().get(),
        channels: inputs.run.vae.synth.channels,
        vae: inputs.run.architecture_report(),
        beta: inputs.run.beta,
        beta_schedule: inputs.run.beta_schedule,
        lr_schedule: inputs.run.lr_schedule,
        logvar_clamp: inputs.run.logvar_clamp,
        latent_spread: inputs.run.latent_spread_report(),
        free_bits: inputs.run.free_bits_report(),
        time_domain_loss: inputs.run.time_domain_loss_report(),
        phase_loss: inputs.run.phase_loss_report(),
        fine_detail_loss: inputs.run.fine_detail_loss_report(),
        frame_energy_variation_loss: inputs.run.frame_energy_variation_loss_report(),
        reconstruction_resolutions: inputs.run.resolution_reports(),
        smoothness: inputs.run.smoothness_report(),
        resume_from: inputs.resume.map(VaeResumeReport::from),
        max_windows: inputs.controls.max_windows().map(NonZeroUsize::get),
        input_audio: audio_input_digest_reports(inputs.data.digests()),
        max_steps: inputs.max_steps.get(),
        steps: metrics.steps,
        timing,
        final_loss: metrics.loss_curve.last().map(|&(_, loss)| loss),
        best_checkpoint,
        loss_component_summary: VaeLossComponentSummaryReport::from_loss_samples(
            &metrics.loss_samples,
        ),
        loss_samples: metrics.loss_samples,
        checkpoint_dir: path_string(&inputs.args.out),
        config_hash: inputs.config_hash,
        recipe_hash: inputs.recipe.to_string(),
    }
}
