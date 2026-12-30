use std::path::Path;

use helena::ClipDuration;
use helena::eval::ResponseCurve;

use crate::commands::shared::path_string;
use crate::reports::{ResponseCurveReport, SweepReport};

use super::controls::SweepControls;

pub(super) struct SweepReportSpec<'a> {
    pub(super) project: String,
    pub(super) experiment_name: String,
    pub(super) generator_kind: &'a str,
    pub(super) latent_dim: usize,
    pub(super) cond_dim: usize,
    pub(super) latent_hz: f32,
    pub(super) controls: SweepControls,
    pub(super) duration: ClipDuration,
    pub(super) seeds: Vec<u64>,
    pub(super) checkpoint: &'a Path,
    pub(super) config_hash: String,
    pub(super) response: &'a ResponseCurve,
}

pub(super) fn sweep_report(spec: SweepReportSpec<'_>) -> SweepReport {
    SweepReport {
        project: spec.project,
        experiment_name: spec.experiment_name,
        generator_kind: spec.generator_kind.to_owned(),
        latent_dim: spec.latent_dim,
        cond_dim: spec.cond_dim,
        latent_hz: spec.latent_hz,
        steps: spec.controls.sampler_steps().get(),
        duration_seconds: spec.duration.seconds(),
        control_dim: spec.controls.axis().get(),
        low: spec.controls.range().low(),
        high: spec.controls.range().high(),
        seeds: spec.seeds,
        checkpoint: path_string(spec.checkpoint),
        config_hash: spec.config_hash,
        response: ResponseCurveReport::from(spec.response),
    }
}
