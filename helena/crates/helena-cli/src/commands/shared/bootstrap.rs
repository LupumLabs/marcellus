use std::num::NonZeroUsize;

use helena::Result;
use helena::eval::ClusterBootstrap;

use crate::reports::BootstrapReport;

/// Enough replicates that default percentile bounds are stable run to run.
const DEFAULT_BOOTSTRAP_RESAMPLES: usize = 1000;
const DEFAULT_CONFIDENCE: f64 = 0.95;

/// Resolve shared bootstrap flags into the evaluator and its report provenance.
pub(in crate::commands) fn resolve_bootstrap(
    resamples: Option<NonZeroUsize>,
    confidence: Option<f64>,
    seed: u64,
) -> Result<(ClusterBootstrap, BootstrapReport)> {
    let resamples = resamples.unwrap_or_else(|| {
        NonZeroUsize::new(DEFAULT_BOOTSTRAP_RESAMPLES).expect("DEFAULT_BOOTSTRAP_RESAMPLES > 0")
    });
    let confidence = confidence.unwrap_or(DEFAULT_CONFIDENCE);
    let bootstrap = ClusterBootstrap::new(resamples, confidence, seed)?;
    Ok((
        bootstrap,
        BootstrapReport::new(resamples.get(), confidence, seed),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use helena::Error;

    #[test]
    fn defaults_are_recorded_in_report_provenance() {
        let (_bootstrap, report) = resolve_bootstrap(None, None, 42).unwrap();

        assert_eq!(report.resamples, DEFAULT_BOOTSTRAP_RESAMPLES);
        assert_eq!(report.confidence, DEFAULT_CONFIDENCE);
        assert_eq!(report.seed, 42);
    }

    #[test]
    fn explicit_options_are_recorded_in_report_provenance() {
        let resamples = NonZeroUsize::new(17).unwrap();

        let (_bootstrap, report) = resolve_bootstrap(Some(resamples), Some(0.8), 9).unwrap();

        assert_eq!(report.resamples, 17);
        assert_eq!(report.confidence, 0.8);
        assert_eq!(report.seed, 9);
    }

    #[test]
    fn invalid_confidence_is_rejected_before_report_construction() {
        let err = match resolve_bootstrap(None, Some(1.0), 42) {
            Ok(_) => panic!("invalid confidence was accepted"),
            Err(err) => err,
        };

        assert!(matches!(err, Error::Validation(_)));
    }
}
