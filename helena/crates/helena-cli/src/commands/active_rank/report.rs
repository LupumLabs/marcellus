use std::num::NonZeroUsize;

use helena::{ExperimentSpec, Result};
use helena_model::VaeCheckpointMeta;
use helena_train::{ActiveRankReport, VaeActiveRankRuntime};

use crate::commands::ActiveRankArgs;
use crate::commands::shared::path_string;
use crate::commands::vae_audio_inputs::audio_input_digest_reports;
use crate::reports::{ActiveRankCliReport, ActiveRankTimingsReport};

use super::data::ActiveRankData;
use super::progress::CompletedActiveRankTimings;

pub(super) struct ActiveRankCliReportInputs<'a> {
    pub(super) args: &'a ActiveRankArgs,
    pub(super) experiment: &'a ExperimentSpec,
    pub(super) checkpoint_meta: &'a VaeCheckpointMeta,
    pub(super) runtime: VaeActiveRankRuntime,
    pub(super) data: &'a ActiveRankData,
    pub(super) active_rank: &'a ActiveRankReport,
    pub(super) setup_seconds: f64,
    pub(super) input_seconds: f64,
    pub(super) analysis_timings: CompletedActiveRankTimings,
    pub(super) artifact_write_seconds: f64,
    pub(super) total_seconds: f64,
}

pub(super) fn build_active_rank_cli_report(
    inputs: ActiveRankCliReportInputs<'_>,
) -> Result<ActiveRankCliReport> {
    let input_audio = audio_input_digest_reports(inputs.data.digests());
    Ok(ActiveRankCliReport {
        project: inputs.experiment.project().to_owned(),
        experiment_name: inputs.experiment.experiment_name().to_owned(),
        checkpoint: path_string(&inputs.args.checkpoint),
        recipe_hash: inputs.args.recipe_hash.clone(),
        out: path_string(&inputs.args.out),
        config: path_string(&inputs.args.config),
        config_hash: inputs.experiment.config_fingerprint()?.to_string(),
        checkpoint_run_id: inputs.checkpoint_meta.provenance.run_id.clone(),
        checkpoint_step: inputs.checkpoint_meta.provenance.step,
        sample_rate: inputs.checkpoint_meta.config.synth.sample_rate,
        channels: inputs.checkpoint_meta.config.synth.channels,
        backend: inputs.args.backend.as_str().to_owned(),
        batch_size: inputs.runtime.batch_size().get(),
        latent_dim: inputs.active_rank.latent_dim(),
        energy_fraction: inputs.active_rank.energy_fraction(),
        audio_files: input_audio.len(),
        windows: inputs.data.windows(),
        max_windows: inputs.args.max_windows.map(NonZeroUsize::get),
        input_audio,
        observation_count: inputs.active_rank.observation_count(),
        active_rank: inputs.active_rank.active_rank(),
        active_rank_fraction: inputs.active_rank.active_rank() as f64
            / inputs.active_rank.latent_dim() as f64,
        latent_layout: inputs.active_rank.latent_layout().clone(),
        timings_seconds: ActiveRankTimingsReport {
            setup: inputs.setup_seconds,
            input: inputs.input_seconds,
            runtime_load: inputs.analysis_timings.runtime_load,
            encode: inputs.analysis_timings.encode,
            spectrum: inputs.analysis_timings.spectrum,
            analysis: inputs.analysis_timings.analysis,
            artifact_write: inputs.artifact_write_seconds,
            total: inputs.total_seconds,
        },
    })
}
