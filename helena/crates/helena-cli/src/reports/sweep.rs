use helena::eval::ResponseCurve;
use serde::Serialize;

/// Controllability response curve: how a trained generator's output moves as one
/// conditioning dimension is edited low-to-high.
#[derive(Debug, Serialize)]
pub(crate) struct SweepReport {
    pub project: String,
    pub experiment_name: String,
    pub generator_kind: String,
    pub latent_dim: usize,
    pub cond_dim: usize,
    pub latent_hz: f32,
    /// Diffusion sampler steps used by diffusion generators.
    pub steps: usize,
    pub duration_seconds: f32,
    /// The swept `z_global` dimension.
    pub control_dim: usize,
    /// Sweep value at the first step.
    pub low: f32,
    /// Sweep value at the last step.
    pub high: f32,
    /// Seeds averaged per sweep step to isolate conditioning response from sampler noise.
    pub seeds: Vec<u64>,
    pub checkpoint: String,
    pub config_hash: String,
    pub response: ResponseCurveReport,
}

/// The scored ordered sweep.
#[derive(Debug, Serialize)]
pub(crate) struct ResponseCurveReport {
    /// L2 displacement of the mean output from the first to the last sweep step.
    pub net_response: f32,
    /// Net displacement over total path length.
    pub monotonicity: f32,
    /// Sweep steps scored.
    pub step_count: usize,
}

impl From<&ResponseCurve> for ResponseCurveReport {
    fn from(c: &ResponseCurve) -> Self {
        Self {
            net_response: c.net_response(),
            monotonicity: c.monotonicity(),
            step_count: c.step_count(),
        }
    }
}
