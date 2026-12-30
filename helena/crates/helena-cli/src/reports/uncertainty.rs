use helena::eval::ConfidenceInterval;
use serde::Serialize;

/// Clustered-bootstrap configuration recorded once for a report's intervals.
#[derive(Debug, Serialize)]
pub(crate) struct BootstrapReport {
    pub resamples: usize,
    pub confidence: f64,
    pub seed: u64,
}

impl BootstrapReport {
    pub fn new(resamples: usize, confidence: f64, seed: u64) -> Self {
        Self {
            resamples,
            confidence,
            seed,
        }
    }
}

/// Point estimate plus lower and upper percentile bounds.
#[derive(Debug, Serialize)]
pub(crate) struct ConfidenceIntervalReport {
    pub point: f64,
    pub lo: f64,
    pub hi: f64,
}

impl ConfidenceIntervalReport {
    pub(crate) fn new(ci: &ConfidenceInterval) -> Self {
        Self {
            point: ci.point(),
            lo: ci.lo(),
            hi: ci.hi(),
        }
    }
}
