use std::time::Duration;

use crate::commands::multisect::config::TrainVaeWorkload;
use crate::commands::multisect::execute::ValidatedTrainVaeOutcome;
use crate::commands::multisect::{CaseWorkloadIdentity, DataShape, PreparedCase};
use crate::commands::shared::path_string;
use crate::reports::AudioInputDigestReport;
use crate::reports::{MultisectCaseReport, MultisectWorkloadReport};

pub(super) fn workload_report(
    workload: &TrainVaeWorkload,
    data_shape: DataShape,
    audio_candidates: &[AudioInputDigestReport],
    case_workload: CaseWorkloadIdentity,
) -> MultisectWorkloadReport {
    MultisectWorkloadReport::TrainVae {
        backend: workload.backend().as_str().to_owned(),
        audio_candidates: audio_candidates.to_vec(),
        input_audio: case_workload.input_audio,
        windows: workload.windows().get(),
        steps: workload.steps().get(),
        warmup_steps: workload.warmup_steps().get(),
        sample_rate: data_shape.sample_rate,
        window_frames: data_shape.window_frames,
        overlap_frames: data_shape.overlap_frames,
        channels: case_workload.channels,
    }
}

pub(super) fn case_report(
    case: &PreparedCase,
    outcome: ValidatedTrainVaeOutcome,
    process_wall: Duration,
) -> MultisectCaseReport {
    MultisectCaseReport {
        id: case.id.clone(),
        experiment_config_source: path_string(&case.experiment_config.source),
        experiment_config_hash: case.experiment_config.hash.clone(),
        vae_config_source: path_string(&case.vae_config.source),
        vae_config_hash: case.vae_config.hash.clone(),
        recipe_hash: outcome.recipe_hash,
        final_loss: outcome.final_loss,
        cold_step_seconds: outcome.timing.cold_step_seconds,
        steady_seconds_per_step: outcome.timing.steady_seconds_per_step,
        training_seconds: outcome.timing.training_seconds,
        process_wall_seconds: process_wall.as_secs_f64(),
        steady_speedup_vs_first_case: 0.0,
    }
}
