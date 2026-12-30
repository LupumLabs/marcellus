use std::num::NonZeroUsize;
use std::path::Path;

use helena::GenerationParams;

use crate::commands::shared::path_string;
use crate::reports::{CorrelationReport, NeighborhoodReport, PreserveReport};

use super::limits::{PreserveControlDim, PreserveItemCount};
use super::measurement::PreservationMeasurements;

pub(super) struct PreserveReportSpec<'a> {
    pub(super) project: String,
    pub(super) experiment_name: String,
    pub(super) generator_kind: &'a str,
    pub(super) latent_dim: usize,
    pub(super) cond_dim: usize,
    pub(super) latent_hz: f32,
    pub(super) steps: NonZeroUsize,
    pub(super) params: &'a GenerationParams,
    pub(super) seed: u64,
    pub(super) control_dim: PreserveControlDim,
    pub(super) item_count: PreserveItemCount,
    pub(super) checkpoint: &'a Path,
    pub(super) config_hash: String,
    pub(super) measurements: &'a PreservationMeasurements,
}

pub(super) fn preserve_report(spec: PreserveReportSpec<'_>) -> PreserveReport {
    PreserveReport {
        project: spec.project,
        experiment_name: spec.experiment_name,
        generator_kind: spec.generator_kind.to_owned(),
        latent_dim: spec.latent_dim,
        cond_dim: spec.cond_dim,
        latent_hz: spec.latent_hz,
        steps: spec.steps.get(),
        duration_seconds: spec.params.duration.seconds(),
        seed: spec.seed,
        control_dim: spec.control_dim.get(),
        items: spec.item_count.get(),
        checkpoint: path_string(spec.checkpoint),
        config_hash: spec.config_hash,
        correlation: CorrelationReport::from(&spec.measurements.correlation),
        neighborhood: NeighborhoodReport::from(&spec.measurements.neighborhood),
    }
}
