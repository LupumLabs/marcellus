use helena::eval::GenerationDiagnostics;
use serde::Serialize;

use super::{BootstrapReport, ConfidenceIntervalReport};

#[derive(Debug, Serialize)]
pub(crate) struct DiversityReport {
    pub project: String,
    pub experiment_name: String,
    pub generator_kind: String,
    pub latent_dim: usize,
    pub cond_dim: usize,
    pub latent_hz: f32,
    /// Diffusion sampler steps used.
    pub steps: usize,
    pub duration_seconds: f32,
    /// Seed grid drawn per item.
    pub seeds: Vec<u64>,
    pub items: usize,
    pub checkpoint: String,
    pub config_hash: String,
    pub diagnostics: DiversityDiagnosticsReport,
    pub mean_dispersion: ConfidenceIntervalReport,
    pub outputs: Vec<DiversityItemReport>,
    pub bootstrap: BootstrapReport,
}

#[derive(Debug, Serialize)]
pub(crate) struct DiversityDiagnosticsReport {
    /// Mean within-condition dispersion across items.
    pub within_condition: f32,
    /// Spread of per-condition sample means.
    pub between_condition: f32,
    pub condition_count: usize,
    pub sample_count: usize,
}

impl From<&GenerationDiagnostics> for DiversityDiagnosticsReport {
    fn from(d: &GenerationDiagnostics) -> Self {
        Self {
            within_condition: d.within_condition(),
            between_condition: d.between_condition(),
            condition_count: d.condition_count(),
            sample_count: d.sample_count(),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct DiversityItemReport {
    pub item_id: String,
    pub dispersion: f32,
    pub samples: usize,
}
