use std::path::Path;

use helena::ClipDuration;

use crate::commands::shared::path_string;
use crate::reports::{BootstrapReport, DiversityDiagnosticsReport, DiversityReport};

use super::controls::DiversityControls;
use super::measurement::DiversityMeasurements;

pub(super) struct DiversityReportSpec<'a> {
    pub(super) project: String,
    pub(super) experiment_name: String,
    pub(super) generator_kind: &'a str,
    pub(super) latent_dim: usize,
    pub(super) cond_dim: usize,
    pub(super) latent_hz: f32,
    pub(super) controls: DiversityControls,
    pub(super) duration: ClipDuration,
    pub(super) seeds: Vec<u64>,
    pub(super) checkpoint: &'a Path,
    pub(super) config_hash: String,
    pub(super) measurements: DiversityMeasurements,
    pub(super) bootstrap: BootstrapReport,
}

pub(super) fn diversity_report(spec: DiversityReportSpec<'_>) -> DiversityReport {
    DiversityReport {
        project: spec.project,
        experiment_name: spec.experiment_name,
        generator_kind: spec.generator_kind.to_owned(),
        latent_dim: spec.latent_dim,
        cond_dim: spec.cond_dim,
        latent_hz: spec.latent_hz,
        steps: spec.controls.steps().get(),
        duration_seconds: spec.duration.seconds(),
        seeds: spec.seeds,
        items: spec.measurements.outputs.len(),
        checkpoint: path_string(spec.checkpoint),
        config_hash: spec.config_hash,
        diagnostics: DiversityDiagnosticsReport::from(&spec.measurements.diagnostics),
        mean_dispersion: spec.measurements.mean_dispersion,
        outputs: spec.measurements.outputs,
        bootstrap: spec.bootstrap,
    }
}
