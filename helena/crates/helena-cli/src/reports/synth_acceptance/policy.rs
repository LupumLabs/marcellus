use helena_infer::{Comparison, PolicyCheck, PolicyReport};
use serde::Serialize;

#[derive(Debug, Serialize)]
pub(crate) struct SynthAcceptancePolicyReport {
    pub passed: bool,
    pub checks: Vec<SynthAcceptancePolicyCheckReport>,
}

impl SynthAcceptancePolicyReport {
    /// Map an infer [`PolicyReport`] into the CLI report shape.
    pub(crate) fn from_policy(report: &PolicyReport) -> Self {
        Self {
            passed: report.passed(),
            checks: report
                .checks()
                .iter()
                .map(SynthAcceptancePolicyCheckReport::from)
                .collect(),
        }
    }
}

#[derive(Debug, Serialize)]
pub(crate) struct SynthAcceptancePolicyCheckReport {
    pub name: String,
    pub comparator: &'static str,
    pub metric: Option<f64>,
    pub threshold: f64,
    pub passed: bool,
}

impl From<&PolicyCheck> for SynthAcceptancePolicyCheckReport {
    fn from(check: &PolicyCheck) -> Self {
        Self {
            name: check.metric.clone(),
            comparator: match check.comparison {
                Comparison::AtLeast => ">=",
                Comparison::AtMost => "<=",
            },
            metric: check.observed,
            threshold: check.threshold,
            passed: check.passed,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn policy_check_report_maps_at_least_checks() {
        let check = PolicyCheck {
            metric: "active.active_rank".to_owned(),
            comparison: Comparison::AtLeast,
            observed: Some(4.0),
            threshold: 3.0,
            passed: true,
        };

        let report = SynthAcceptancePolicyCheckReport::from(&check);

        assert_eq!(report.name, "active.active_rank");
        assert_eq!(report.comparator, ">=");
        assert_eq!(report.metric, Some(4.0));
        assert_eq!(report.threshold, 3.0);
        assert!(report.passed);
    }

    #[test]
    fn policy_check_report_maps_at_most_checks() {
        let check = PolicyCheck {
            metric: "runtime.aggregate_real_time_factor".to_owned(),
            comparison: Comparison::AtMost,
            observed: Some(0.75),
            threshold: 1.0,
            passed: true,
        };

        let report = SynthAcceptancePolicyCheckReport::from(&check);

        assert_eq!(report.name, "runtime.aggregate_real_time_factor");
        assert_eq!(report.comparator, "<=");
        assert_eq!(report.metric, Some(0.75));
        assert_eq!(report.threshold, 1.0);
        assert!(report.passed);
    }
}
