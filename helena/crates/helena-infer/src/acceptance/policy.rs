//! Synth-acceptance threshold policy (absorbed from the CLI).
//!
//! An acceptance run can be gated on a set of thresholds — minimum active rank,
//! maximum sweep step-distance jitter, maximum OOD-KL ratio, and so on. The raw
//! thresholds deserialize into [`RawThresholdConfig`]; the only path to the
//! validated [`ThresholdPolicy`] is [`ThresholdPolicy::from_config`], which
//! proves each threshold's domain (a count is positive, a fraction is in
//! `[0, 1]`, a bound is finite and non-negative) through the newtypes below —
//! the raw→validated typestate (refoundation A5). [`ThresholdPolicy::evaluate`]
//! then scores a [`SynthAcceptanceReport`] into a [`PolicyReport`] of per-check
//! pass/fail results.
//!
//! This domain logic previously lived in the CLI's `synth_acceptance` command;
//! the refoundation brings it home to `helena-infer`. The CLI (wave 4) re-points
//! to it and maps [`PolicyReport`] into its own JSON report shape.

use helena::{Error, Result};
use serde::Deserialize;

use super::SynthAcceptanceReport;

/// The raw, deserialized threshold section of an acceptance config.
///
/// `deny_unknown_fields` so a typo'd threshold key fails closed at parse time
/// rather than being silently ignored (the CLI's strict-mirror discipline,
/// carried by the raw type itself).
#[derive(Clone, Debug, Default, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RawThresholdConfig {
    /// Minimum exposed active rank.
    pub min_active_rank: Option<usize>,
    /// Minimum active-rank fraction of the latent dimension.
    pub min_active_rank_fraction: Option<f64>,
    /// Maximum active-rank fraction of the latent dimension.
    pub max_active_rank_fraction: Option<f64>,
    /// Minimum fraction of KL carried by the active subspace's top dimension.
    pub min_top_active_kl_fraction: Option<f64>,
    /// Maximum sweep step-distance coefficient of variation (jitter).
    pub max_sweep_step_distance_cv: Option<f64>,
    /// Maximum single-step descriptor distance across any sweep.
    pub max_sweep_max_step_distance: Option<f64>,
    /// Maximum probe-to-in-domain OOD-KL mean ratio.
    pub max_ood_kl_ratio_to_in_domain: Option<f64>,
    /// Maximum sensitivity direction-norm coefficient of variation.
    pub max_sensitivity_direction_norm_cv: Option<f64>,
    /// Maximum aggregate decode real-time factor.
    pub max_runtime_aggregate_real_time_factor: Option<f64>,
    /// Maximum per-chunk decode real-time factor.
    pub max_runtime_chunk_real_time_factor: Option<f64>,
}

/// A validated synth-acceptance threshold policy.
#[derive(Clone, Copy, Debug)]
pub struct ThresholdPolicy {
    min_active_rank: Option<CountThreshold>,
    min_active_rank_fraction: Option<FractionThreshold>,
    max_active_rank_fraction: Option<FractionThreshold>,
    min_top_active_kl_fraction: Option<FractionThreshold>,
    max_sweep_step_distance_cv: Option<NonNegativeThreshold>,
    max_sweep_max_step_distance: Option<NonNegativeThreshold>,
    max_ood_kl_ratio_to_in_domain: Option<NonNegativeThreshold>,
    max_sensitivity_direction_norm_cv: Option<NonNegativeThreshold>,
    max_runtime_aggregate_real_time_factor: Option<NonNegativeThreshold>,
    max_runtime_chunk_real_time_factor: Option<NonNegativeThreshold>,
}

impl ThresholdPolicy {
    /// Validate a raw threshold config into a policy.
    ///
    /// Returns `Ok(None)` when no thresholds are configured, `Ok(Some(_))` for a
    /// policy with at least one check, and [`Error::Validation`] if a threshold
    /// is out of its domain or the section is present but empty.
    pub fn from_config(config: Option<&RawThresholdConfig>) -> Result<Option<Self>> {
        let Some(config) = config else {
            return Ok(None);
        };
        let policy = Self {
            min_active_rank: config
                .min_active_rank
                .map(|value| CountThreshold::new("thresholds.min_active_rank", value))
                .transpose()?,
            min_active_rank_fraction: config
                .min_active_rank_fraction
                .map(|value| FractionThreshold::new("thresholds.min_active_rank_fraction", value))
                .transpose()?,
            max_active_rank_fraction: config
                .max_active_rank_fraction
                .map(|value| FractionThreshold::new("thresholds.max_active_rank_fraction", value))
                .transpose()?,
            min_top_active_kl_fraction: config
                .min_top_active_kl_fraction
                .map(|value| FractionThreshold::new("thresholds.min_top_active_kl_fraction", value))
                .transpose()?,
            max_sweep_step_distance_cv: config
                .max_sweep_step_distance_cv
                .map(|value| {
                    NonNegativeThreshold::new("thresholds.max_sweep_step_distance_cv", value)
                })
                .transpose()?,
            max_sweep_max_step_distance: config
                .max_sweep_max_step_distance
                .map(|value| {
                    NonNegativeThreshold::new("thresholds.max_sweep_max_step_distance", value)
                })
                .transpose()?,
            max_ood_kl_ratio_to_in_domain: config
                .max_ood_kl_ratio_to_in_domain
                .map(|value| {
                    NonNegativeThreshold::new("thresholds.max_ood_kl_ratio_to_in_domain", value)
                })
                .transpose()?,
            max_sensitivity_direction_norm_cv: config
                .max_sensitivity_direction_norm_cv
                .map(|value| {
                    NonNegativeThreshold::new("thresholds.max_sensitivity_direction_norm_cv", value)
                })
                .transpose()?,
            max_runtime_aggregate_real_time_factor: config
                .max_runtime_aggregate_real_time_factor
                .map(|value| {
                    NonNegativeThreshold::new(
                        "thresholds.max_runtime_aggregate_real_time_factor",
                        value,
                    )
                })
                .transpose()?,
            max_runtime_chunk_real_time_factor: config
                .max_runtime_chunk_real_time_factor
                .map(|value| {
                    NonNegativeThreshold::new(
                        "thresholds.max_runtime_chunk_real_time_factor",
                        value,
                    )
                })
                .transpose()?,
        };
        if !policy.has_checks() {
            return Err(Error::validation(
                "synth acceptance [thresholds] must configure at least one threshold",
            ));
        }
        Ok(Some(policy))
    }

    fn has_checks(self) -> bool {
        self.min_active_rank.is_some()
            || self.min_active_rank_fraction.is_some()
            || self.max_active_rank_fraction.is_some()
            || self.min_top_active_kl_fraction.is_some()
            || self.max_sweep_step_distance_cv.is_some()
            || self.max_sweep_max_step_distance.is_some()
            || self.max_ood_kl_ratio_to_in_domain.is_some()
            || self.max_sensitivity_direction_norm_cv.is_some()
            || self.max_runtime_aggregate_real_time_factor.is_some()
            || self.max_runtime_chunk_real_time_factor.is_some()
    }

    /// Score `report` against every configured threshold.
    pub fn evaluate(self, report: &SynthAcceptanceReport) -> PolicyReport {
        let mut checks = Vec::new();
        if let Some(threshold) = self.min_active_rank {
            checks.push(PolicyCheck::at_least(
                "active.active_rank",
                Some(report.active().active_rank() as f64),
                threshold.get() as f64,
            ));
        }
        if let Some(threshold) = self.min_active_rank_fraction {
            checks.push(PolicyCheck::at_least(
                "active.active_rank_fraction",
                Some(report.active().active_rank_fraction()),
                threshold.get(),
            ));
        }
        if let Some(threshold) = self.max_active_rank_fraction {
            checks.push(PolicyCheck::at_most(
                "active.active_rank_fraction",
                report.active().active_rank_fraction(),
                threshold.get(),
            ));
        }
        if let Some(threshold) = self.min_top_active_kl_fraction {
            checks.push(PolicyCheck::at_least(
                "active.top_active_kl_fraction",
                report.active().top_active_kl_fraction(),
                threshold.get(),
            ));
        }
        if let Some(threshold) = self.max_sweep_step_distance_cv {
            let metric = report
                .sweeps()
                .iter()
                .map(|sweep| sweep.continuity().step_distance_cv())
                .fold(0.0, f64::max);
            checks.push(PolicyCheck::at_most(
                "sweeps.max_step_distance_cv",
                metric,
                threshold.get(),
            ));
        }
        if let Some(threshold) = self.max_sweep_max_step_distance {
            let metric = report
                .sweeps()
                .iter()
                .map(|sweep| sweep.continuity().max_step_distance())
                .fold(0.0, f64::max);
            checks.push(PolicyCheck::at_most(
                "sweeps.max_step_distance",
                metric,
                threshold.get(),
            ));
        }
        if let Some(threshold) = self.max_ood_kl_ratio_to_in_domain {
            checks.push(PolicyCheck::at_most_optional(
                "ood_kl.mean_ratio_to_in_domain",
                report.ood_kl().mean_ratio_to_in_domain(),
                threshold.get(),
            ));
        }
        if let Some(threshold) = self.max_sensitivity_direction_norm_cv {
            checks.push(PolicyCheck::at_most(
                "sensitivity.direction_norm_cv",
                report.sensitivity_ref().direction_norm_cv(),
                threshold.get(),
            ));
        }
        if let Some(threshold) = self.max_runtime_aggregate_real_time_factor {
            checks.push(PolicyCheck::at_most(
                "runtime.aggregate_real_time_factor",
                report.runtime().aggregate_real_time_factor(),
                threshold.get(),
            ));
        }
        if let Some(threshold) = self.max_runtime_chunk_real_time_factor {
            checks.push(PolicyCheck::at_most(
                "runtime.max_chunk_real_time_factor",
                report.runtime().max_chunk_real_time_factor(),
                threshold.get(),
            ));
        }
        PolicyReport { checks }
    }
}

/// The comparison direction of a threshold check.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Comparison {
    /// The metric must be at least the threshold.
    AtLeast,
    /// The metric must be at most the threshold.
    AtMost,
}

/// One evaluated threshold check.
#[derive(Clone, Debug, PartialEq)]
pub struct PolicyCheck {
    /// Dotted metric name (e.g. `"active.active_rank"`).
    pub metric: String,
    /// Comparison direction.
    pub comparison: Comparison,
    /// Observed value, or `None` if the metric was undefined for this run.
    pub observed: Option<f64>,
    /// The configured threshold.
    pub threshold: f64,
    /// Whether the check passed. An undefined metric fails.
    pub passed: bool,
}

impl PolicyCheck {
    fn at_least(metric: &str, observed: Option<f64>, threshold: f64) -> Self {
        let passed = observed.is_some_and(|value| value >= threshold);
        Self {
            metric: metric.to_owned(),
            comparison: Comparison::AtLeast,
            observed,
            threshold,
            passed,
        }
    }

    fn at_most(metric: &str, observed: f64, threshold: f64) -> Self {
        Self {
            metric: metric.to_owned(),
            comparison: Comparison::AtMost,
            observed: Some(observed),
            threshold,
            passed: observed <= threshold,
        }
    }

    fn at_most_optional(metric: &str, observed: Option<f64>, threshold: f64) -> Self {
        let passed = observed.is_some_and(|value| value <= threshold);
        Self {
            metric: metric.to_owned(),
            comparison: Comparison::AtMost,
            observed,
            threshold,
            passed,
        }
    }
}

/// The result of evaluating a [`ThresholdPolicy`] against a report.
#[derive(Clone, Debug, PartialEq)]
pub struct PolicyReport {
    checks: Vec<PolicyCheck>,
}

impl PolicyReport {
    /// The per-threshold checks, in configuration order.
    pub fn checks(&self) -> &[PolicyCheck] {
        &self.checks
    }

    /// Whether every configured check passed.
    pub fn passed(&self) -> bool {
        self.checks.iter().all(|check| check.passed)
    }
}

/// A positive count threshold.
#[derive(Clone, Copy, Debug)]
struct CountThreshold(usize);

impl CountThreshold {
    fn new(label: &str, value: usize) -> Result<Self> {
        if value == 0 {
            return Err(Error::validation(format!("{label} must be at least 1")));
        }
        Ok(Self(value))
    }

    fn get(self) -> usize {
        self.0
    }
}

/// A fraction threshold in `[0, 1]`.
#[derive(Clone, Copy, Debug)]
struct FractionThreshold(f64);

impl FractionThreshold {
    fn new(label: &str, value: f64) -> Result<Self> {
        if !value.is_finite() || !(0.0..=1.0).contains(&value) {
            return Err(Error::validation(format!(
                "{label} must be finite and in [0, 1], got {value}"
            )));
        }
        Ok(Self(value))
    }

    fn get(self) -> f64 {
        self.0
    }
}

/// A finite, non-negative bound threshold.
#[derive(Clone, Copy, Debug)]
struct NonNegativeThreshold(f64);

impl NonNegativeThreshold {
    fn new(label: &str, value: f64) -> Result<Self> {
        if !value.is_finite() || value < 0.0 {
            return Err(Error::validation(format!(
                "{label} must be finite and non-negative, got {value}"
            )));
        }
        Ok(Self(value))
    }

    fn get(self) -> f64 {
        self.0
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn empty_config_is_none() {
        assert!(ThresholdPolicy::from_config(None).unwrap().is_none());
    }

    #[test]
    fn present_but_empty_thresholds_are_rejected() {
        let config = RawThresholdConfig::default();
        assert!(ThresholdPolicy::from_config(Some(&config)).is_err());
    }

    #[test]
    fn out_of_domain_thresholds_are_rejected() {
        let bad_count = RawThresholdConfig {
            min_active_rank: Some(0),
            ..Default::default()
        };
        assert!(ThresholdPolicy::from_config(Some(&bad_count)).is_err());

        let bad_fraction = RawThresholdConfig {
            min_active_rank_fraction: Some(1.5),
            ..Default::default()
        };
        assert!(ThresholdPolicy::from_config(Some(&bad_fraction)).is_err());

        let bad_bound = RawThresholdConfig {
            max_ood_kl_ratio_to_in_domain: Some(-1.0),
            ..Default::default()
        };
        assert!(ThresholdPolicy::from_config(Some(&bad_bound)).is_err());
    }

    #[test]
    fn unknown_field_fails_to_parse() {
        let err = serde_json::from_str::<RawThresholdConfig>(r#"{"made_up": 1}"#);
        assert!(err.is_err());
    }

    proptest! {
        #[test]
        fn count_threshold_accepts_iff_positive(value in 0usize..1000) {
            let config = RawThresholdConfig {
                min_active_rank: Some(value),
                ..Default::default()
            };
            let policy = ThresholdPolicy::from_config(Some(&config));
            prop_assert_eq!(policy.is_ok(), value > 0);
        }

        #[test]
        fn fraction_threshold_accepts_iff_in_unit_interval(value in -2.0f64..3.0) {
            let config = RawThresholdConfig {
                max_active_rank_fraction: Some(value),
                ..Default::default()
            };
            let policy = ThresholdPolicy::from_config(Some(&config));
            prop_assert_eq!(policy.is_ok(), (0.0..=1.0).contains(&value));
        }

        #[test]
        fn non_negative_threshold_accepts_iff_non_negative(value in -5.0f64..5.0) {
            let config = RawThresholdConfig {
                max_sweep_step_distance_cv: Some(value),
                ..Default::default()
            };
            let policy = ThresholdPolicy::from_config(Some(&config));
            prop_assert_eq!(policy.is_ok(), value >= 0.0);
        }
    }
}
