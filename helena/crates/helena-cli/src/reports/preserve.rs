use helena::eval::{CorrelationPreservation, NeighborhoodPreservation};
use serde::Serialize;

/// Structure-preservation diagnostics: whether generated latents preserve source structure.
#[derive(Debug, Serialize)]
pub(crate) struct PreserveReport {
    pub project: String,
    pub experiment_name: String,
    pub generator_kind: String,
    pub latent_dim: usize,
    pub cond_dim: usize,
    pub latent_hz: f32,
    /// Diffusion sampler steps used by diffusion generators.
    pub steps: usize,
    pub duration_seconds: f32,
    /// The seed shared by every item's generation, so only conditioning varies.
    pub seed: u64,
    /// The conditioning dimension correlated against the output summary.
    pub control_dim: usize,
    pub items: usize,
    pub checkpoint: String,
    pub config_hash: String,
    pub correlation: CorrelationReport,
    pub neighborhood: NeighborhoodReport,
}

/// Correlation of the chosen source attribute with the generated latent's mean.
#[derive(Debug, Serialize)]
pub(crate) struct CorrelationReport {
    pub pearson: f32,
    pub spearman: f32,
    /// Paired observations correlated.
    pub count: usize,
}

impl From<&CorrelationPreservation> for CorrelationReport {
    fn from(c: &CorrelationPreservation) -> Self {
        Self {
            pearson: c.pearson(),
            spearman: c.spearman(),
            count: c.count(),
        }
    }
}

/// `k`-NN neighborhood overlap between conditioning space and generated latent space.
#[derive(Debug, Serialize)]
pub(crate) struct NeighborhoodReport {
    pub overlap: f32,
    /// Neighborhood size the overlap was measured at.
    pub k: usize,
    /// Items measured.
    pub count: usize,
}

impl From<&NeighborhoodPreservation> for NeighborhoodReport {
    fn from(n: &NeighborhoodPreservation) -> Self {
        Self {
            overlap: n.overlap(),
            k: n.k(),
            count: n.count(),
        }
    }
}
