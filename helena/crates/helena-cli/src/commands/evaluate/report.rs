use std::path::Path;

use helena::ClipDuration;

use crate::commands::shared::path_string;
use crate::reports::{
    AggregateMetrics, BootstrapReport, EvaluateReport, EvaluatedItemReport, SeedPolicyReport,
};

use super::controls::EvaluateControls;

pub(super) struct EvaluateReportSpec<'a> {
    pub(super) project: String,
    pub(super) experiment_name: String,
    pub(super) generator_kind: &'a str,
    pub(super) latent_dim: usize,
    pub(super) cond_dim: usize,
    pub(super) latent_hz: f32,
    pub(super) controls: EvaluateControls,
    pub(super) duration: ClipDuration,
    pub(super) checkpoint: &'a Path,
    pub(super) config_hash: String,
    pub(super) aggregate: AggregateMetrics,
    pub(super) outputs: Vec<EvaluatedItemReport>,
    pub(super) bootstrap: BootstrapReport,
}

pub(super) fn evaluate_report(spec: EvaluateReportSpec<'_>) -> EvaluateReport {
    EvaluateReport {
        project: spec.project,
        experiment_name: spec.experiment_name,
        generator_kind: spec.generator_kind.to_owned(),
        latent_dim: spec.latent_dim,
        cond_dim: spec.cond_dim,
        latent_hz: spec.latent_hz,
        steps: spec.controls.steps().get(),
        duration_seconds: spec.duration.seconds(),
        seed_policy: SeedPolicyReport::from(spec.controls.seed_policy()),
        items: spec.outputs.len(),
        checkpoint: path_string(spec.checkpoint),
        config_hash: spec.config_hash,
        aggregate: spec.aggregate,
        outputs: spec.outputs,
        bootstrap: spec.bootstrap,
    }
}
