use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fmt;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};
use rust_decimal::Decimal;
use scuro::{Currency, FiscalPeriod, KnowledgeTime, Money, MoneyError};
use serde::de::Visitor;
use serde::{Deserialize, Deserializer, Serialize};

use crate::distribution::{
    EnsembleRolloutError, InvalidTrajectoryEnsemble, MAX_ENSEMBLE_TRAJECTORIES, nearest_rank,
};
use crate::{
    CorporateDynamicsEnsemble, CorporateDynamicsError, CorporateDynamicsModel,
    CorporateDynamicsParameters, EnterpriseIntrinsicValueDistribution,
    EnterpriseTrajectoryValuation, EnterpriseValuationError, EnterpriseValuationLens,
    FirmFundamentalState, TerminalStructureAdjustments, TrajectoryStatus,
};

/// Maximum UTF-8 byte length admitted for a [`StressScenarioLabel`].
pub const MAX_STRESS_SCENARIO_LABEL_LEN: usize = 64;

/// Maximum counterfactual scenarios admitted in one [`FundamentalStressSuite`].
pub const MAX_STRESS_SCENARIOS: usize = 32;

/// Bounded printable-ASCII identifier for one counterfactual stress scenario
/// (for example `"rate_shock_plus_400bps"` or `"recession_credit_freeze"`).
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct StressScenarioLabel(Box<str>);

impl StressScenarioLabel {
    /// Validate a non-empty printable ASCII scenario label up to
    /// [`MAX_STRESS_SCENARIO_LABEL_LEN`] bytes without leading or trailing
    /// spaces.
    ///
    /// # Errors
    /// Returns [`InvalidStressScenarioLabel`] if empty, oversized, or
    /// containing disallowed bytes.
    pub fn try_new(raw: impl Into<String>) -> Result<Self, InvalidStressScenarioLabel> {
        let s = raw.into();
        if s.is_empty() {
            return Err(InvalidStressScenarioLabel::Empty);
        }
        if s.len() > MAX_STRESS_SCENARIO_LABEL_LEN {
            return Err(InvalidStressScenarioLabel::TooLong {
                limit: MAX_STRESS_SCENARIO_LABEL_LEN,
            });
        }
        if s.trim().len() != s.len() || !s.bytes().all(|b| (0x20..=0x7e).contains(&b)) {
            return Err(InvalidStressScenarioLabel::InvalidCharacter);
        }
        Ok(Self(s.into_boxed_str()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for StressScenarioLabel {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(&self.0)
    }
}

impl<'de> Deserialize<'de> for StressScenarioLabel {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct LabelVisitor;
        impl Visitor<'_> for LabelVisitor {
            type Value = StressScenarioLabel;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(
                    f,
                    "a printable ASCII stress scenario label of at most {MAX_STRESS_SCENARIO_LABEL_LEN} bytes"
                )
            }

            fn visit_str<E: serde::de::Error>(self, text: &str) -> Result<Self::Value, E> {
                if text.len() > MAX_STRESS_SCENARIO_LABEL_LEN {
                    return Err(E::custom(InvalidStressScenarioLabel::TooLong {
                        limit: MAX_STRESS_SCENARIO_LABEL_LEN,
                    }));
                }
                StressScenarioLabel::try_new(text).map_err(E::custom)
            }
        }
        deserializer.deserialize_str(LabelVisitor)
    }
}

/// Why a [`StressScenarioLabel`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidStressScenarioLabel {
    #[error("stress scenario label must not be empty")]
    Empty,
    #[error("stress scenario label exceeds the limit of {limit} bytes")]
    TooLong { limit: usize },
    #[error("stress scenario label must be printable ASCII without leading or trailing spaces")]
    InvalidCharacter,
}

/// One named counterfactual parameter configuration evaluated against a
/// baseline [`CorporateDynamicsParameters`] under synchronized common random
/// numbers.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FundamentalStressScenario {
    label: StressScenarioLabel,
    parameters: CorporateDynamicsParameters,
}

impl FundamentalStressScenario {
    #[must_use]
    pub const fn new(label: StressScenarioLabel, parameters: CorporateDynamicsParameters) -> Self {
        Self { label, parameters }
    }

    #[must_use]
    pub const fn label(&self) -> &StressScenarioLabel {
        &self.label
    }

    #[must_use]
    pub const fn parameters(&self) -> &CorporateDynamicsParameters {
        &self.parameters
    }
}

/// One named counterfactual [`CorporateDynamicsModel`] configuration (including
/// any attached [`crate::CorporateDynamicsExtensions`],
/// [`crate::DebtRolloverSchedule`], and [`crate::DeferredRevenueFloatPolicy`])
/// evaluated against a baseline [`CorporateDynamicsModel`] under synchronized
/// common random numbers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FundamentalStressModelScenario {
    label: StressScenarioLabel,
    model: CorporateDynamicsModel,
}

impl FundamentalStressModelScenario {
    #[must_use]
    pub const fn new(label: StressScenarioLabel, model: CorporateDynamicsModel) -> Self {
        Self { label, model }
    }

    #[must_use]
    pub const fn label(&self) -> &StressScenarioLabel {
        &self.label
    }

    #[must_use]
    pub const fn model(&self) -> &CorporateDynamicsModel {
        &self.model
    }
}

impl From<FundamentalStressScenario> for FundamentalStressModelScenario {
    fn from(scenario: FundamentalStressScenario) -> Self {
        Self {
            label: scenario.label,
            model: CorporateDynamicsModel::new(scenario.parameters),
        }
    }
}

/// Which configuration failed during [`FundamentalStressSuite::run`] or
/// [`FundamentalStressSuite::run_models`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum StressSuiteTarget {
    Baseline,
    Scenario(StressScenarioLabel),
}

impl fmt::Display for StressSuiteTarget {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Baseline => f.write_str("baseline"),
            Self::Scenario(label) => write!(f, "scenario `{label}`"),
        }
    }
}

/// Why [`FundamentalStressSuite::run`] or [`FundamentalStressSuite::run_models`]
/// failed.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum StressSuiteError {
    #[error("stress suite requires at least one scenario")]
    EmptyScenarios,
    #[error("stress suite exceeds maximum of {limit} scenarios")]
    TooManyScenarios { limit: usize },
    #[error("duplicate stress scenario label `{label}`")]
    DuplicateScenarioLabel { label: StressScenarioLabel },
    #[error("stress suite currency mismatch: expected {expected}, found {actual}")]
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    #[error("{target} rollout failed: {source}")]
    Rollout {
        target: StressSuiteTarget,
        #[source]
        source: EnsembleRolloutError<CorporateDynamicsError>,
    },
    #[error("{target} valuation failed: {source}")]
    Valuation {
        target: StressSuiteTarget,
        #[source]
        source: EnterpriseValuationError,
    },
    #[error("{target} monetary comparison failed: {source}")]
    Money {
        target: StressSuiteTarget,
        #[source]
        source: MoneyError,
    },
}

/// Paired Common-Random-Numbers (CRN) counterfactual outcome for one
/// [`FundamentalStressScenario`] or [`FundamentalStressModelScenario`] relative
/// to the baseline ensemble.
///
/// Every path `i` in `0..sample_count` shares the exact same
/// `SplitMixUnitSampler::for_path(base_seed, i)` stream (7 draws per period)
/// between baseline and stress scenario, isolating structural treatment effects
/// from Monte Carlo sampling noise.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FundamentalStressOutcome {
    label: StressScenarioLabel,
    valuation_distribution: EnterpriseIntrinsicValueDistribution,
    #[serde(with = "crate::exact_decimal")]
    insolvency_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    delta_insolvency_rate: Decimal,
    newly_insolvent_path_count: usize,
    cured_insolvency_path_count: usize,
    median_intrinsic_value_change: Money,
    median_intrinsic_value_change_ratio: Option<Decimal>,
    #[serde(with = "crate::exact_decimal")]
    paired_worse_intrinsic_value_fraction: Decimal,
    #[serde(with = "crate::exact_decimal")]
    paired_better_intrinsic_value_fraction: Decimal,
    paired_p10_intrinsic_value_delta: Money,
    paired_median_intrinsic_value_delta: Money,
    paired_p90_intrinsic_value_delta: Money,
    #[serde(with = "crate::exact_decimal")]
    refinancing_blocked_path_fraction: Decimal,
    #[serde(with = "crate::exact_decimal")]
    preferred_arrears_path_fraction: Decimal,
    #[serde(with = "crate::exact_decimal")]
    recession_period_fraction: Decimal,
}

impl FundamentalStressOutcome {
    #[must_use]
    pub const fn label(&self) -> &StressScenarioLabel {
        &self.label
    }

    #[must_use]
    pub const fn valuation_distribution(&self) -> &EnterpriseIntrinsicValueDistribution {
        &self.valuation_distribution
    }

    #[must_use]
    pub const fn insolvency_rate(&self) -> Decimal {
        self.insolvency_rate
    }

    /// Exact rational change `scenario_insolvency_rate - baseline_insolvency_rate`,
    /// rounded once nearest-even to `Decimal`.
    #[must_use]
    pub const fn delta_insolvency_rate(&self) -> Decimal {
        self.delta_insolvency_rate
    }

    /// Count of paired paths that survived as `GoingConcern` in baseline and
    /// became `LiquidityInsolvency` under this stress scenario.
    #[must_use]
    pub const fn newly_insolvent_path_count(&self) -> usize {
        self.newly_insolvent_path_count
    }

    /// Count of paired paths that were `LiquidityInsolvency` in baseline and
    /// survived as `GoingConcern` under this counterfactual scenario.
    #[must_use]
    pub const fn cured_insolvency_path_count(&self) -> usize {
        self.cured_insolvency_path_count
    }

    /// `scenario_median_intrinsic_value - baseline_median_intrinsic_value`.
    #[must_use]
    pub const fn median_intrinsic_value_change(&self) -> Money {
        self.median_intrinsic_value_change
    }

    /// `(scenario_median - baseline_median) / baseline_median`, or `None` when
    /// `baseline_median == 0`.
    #[must_use]
    pub const fn median_intrinsic_value_change_ratio(&self) -> Option<Decimal> {
        self.median_intrinsic_value_change_ratio
    }

    /// Fraction of paired paths where `scenario_equity_value < baseline_equity_value`.
    #[must_use]
    pub const fn paired_worse_intrinsic_value_fraction(&self) -> Decimal {
        self.paired_worse_intrinsic_value_fraction
    }

    /// Fraction of paired paths where `scenario_equity_value > baseline_equity_value`.
    #[must_use]
    pub const fn paired_better_intrinsic_value_fraction(&self) -> Decimal {
        self.paired_better_intrinsic_value_fraction
    }

    /// 10th-percentile (adverse tail) paired pathwise intrinsic-value delta
    /// (`scenario_equity_value[i] - baseline_equity_value[i]`).
    #[must_use]
    pub const fn paired_p10_intrinsic_value_delta(&self) -> Money {
        self.paired_p10_intrinsic_value_delta
    }

    /// Median paired pathwise intrinsic-value treatment effect
    /// (`scenario_equity_value[i] - baseline_equity_value[i]`).
    #[must_use]
    pub const fn paired_median_intrinsic_value_delta(&self) -> Money {
        self.paired_median_intrinsic_value_delta
    }

    /// 90th-percentile paired pathwise intrinsic-value delta
    /// (`scenario_equity_value[i] - baseline_equity_value[i]`).
    #[must_use]
    pub const fn paired_p90_intrinsic_value_delta(&self) -> Money {
        self.paired_p90_intrinsic_value_delta
    }

    #[must_use]
    pub const fn refinancing_blocked_path_fraction(&self) -> Decimal {
        self.refinancing_blocked_path_fraction
    }

    #[must_use]
    pub const fn preferred_arrears_path_fraction(&self) -> Decimal {
        self.preferred_arrears_path_fraction
    }

    #[must_use]
    pub const fn recession_period_fraction(&self) -> Decimal {
        self.recession_period_fraction
    }
}

/// Complete Common-Random-Numbers (CRN) counterfactual stress-testing report
/// pairing a baseline [`CorporateDynamicsModel`] ensemble with one or more
/// named stress scenarios under identical per-path random streams.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FundamentalStressSuite {
    base_seed: u64,
    sample_count: usize,
    baseline_valuation: EnterpriseIntrinsicValueDistribution,
    #[serde(with = "crate::exact_decimal")]
    baseline_insolvency_rate: Decimal,
    #[serde(with = "crate::exact_decimal")]
    baseline_refinancing_blocked_path_fraction: Decimal,
    #[serde(with = "crate::exact_decimal")]
    baseline_preferred_arrears_path_fraction: Decimal,
    #[serde(with = "crate::exact_decimal")]
    baseline_recession_period_fraction: Decimal,
    outcomes: Box<[FundamentalStressOutcome]>,
}

impl FundamentalStressSuite {
    /// Execute a synchronized Common-Random-Numbers counterfactual stress suite
    /// against `baseline_parameters` and every scenario in `scenarios`.
    ///
    /// Uses arrears-aware per-path [`EnterpriseTrajectoryValuation`] so each
    /// path's simulated ending cumulative preferred arrears are deducted
    /// exactly once before paired comparison. For models carrying
    /// [`crate::CorporateDynamicsExtensions`], [`crate::DebtRolloverSchedule`],
    /// or [`crate::DeferredRevenueFloatPolicy`], use [`Self::run_models`].
    ///
    /// # Errors
    /// Returns [`StressSuiteError`] if `scenarios` is empty or exceeds
    /// [`MAX_STRESS_SCENARIOS`], scenario labels duplicate, currencies mismatch,
    /// `sample_count` violates ensemble bounds, the annual period schedule is
    /// invalid, or rollout/valuation arithmetic fails.
    #[allow(clippy::too_many_arguments)]
    pub fn run(
        cutoff: KnowledgeTime,
        initial_state: &FirmFundamentalState,
        periods: &[FiscalPeriod],
        baseline_parameters: CorporateDynamicsParameters,
        scenarios: &[FundamentalStressScenario],
        lens: EnterpriseValuationLens,
        base_adjustments: Option<TerminalStructureAdjustments>,
        base_seed: u64,
        sample_count: usize,
    ) -> Result<Self, StressSuiteError> {
        if scenarios.is_empty() {
            return Err(StressSuiteError::EmptyScenarios);
        }
        if scenarios.len() > MAX_STRESS_SCENARIOS {
            return Err(StressSuiteError::TooManyScenarios {
                limit: MAX_STRESS_SCENARIOS,
            });
        }
        let baseline_model = CorporateDynamicsModel::new(baseline_parameters);
        let model_scenarios: Vec<FundamentalStressModelScenario> = scenarios
            .iter()
            .map(|scenario| {
                FundamentalStressModelScenario::new(
                    scenario.label.clone(),
                    CorporateDynamicsModel::new(scenario.parameters),
                )
            })
            .collect();
        Self::run_models(
            cutoff,
            initial_state,
            periods,
            &baseline_model,
            &model_scenarios,
            lens,
            base_adjustments,
            base_seed,
            sample_count,
        )
    }

    /// Execute a synchronized Common-Random-Numbers counterfactual stress suite
    /// comparing a full baseline [`CorporateDynamicsModel`] against one or more
    /// counterfactual [`FundamentalStressModelScenario`] models.
    ///
    /// Every period consumes the exact same 7-draw `SplitMixUnitSampler` stream
    /// across models regardless of attached [`crate::CorporateDynamicsExtensions`],
    /// [`crate::DebtRolloverSchedule`], or [`crate::DeferredRevenueFloatPolicy`],
    /// isolating structural capital-structure, debt-maturity, buyback, and
    /// customer-float treatment effects from Monte Carlo noise.
    ///
    /// # Errors
    /// Returns [`StressSuiteError`] if `scenarios` is empty or exceeds
    /// [`MAX_STRESS_SCENARIOS`], scenario labels duplicate, currencies mismatch,
    /// `sample_count` violates ensemble bounds, the annual period schedule is
    /// invalid, or rollout/valuation arithmetic fails.
    #[allow(clippy::too_many_arguments)]
    pub fn run_models(
        cutoff: KnowledgeTime,
        initial_state: &FirmFundamentalState,
        periods: &[FiscalPeriod],
        baseline_model: &CorporateDynamicsModel,
        scenarios: &[FundamentalStressModelScenario],
        lens: EnterpriseValuationLens,
        base_adjustments: Option<TerminalStructureAdjustments>,
        base_seed: u64,
        sample_count: usize,
    ) -> Result<Self, StressSuiteError> {
        validate_model_suite_inputs(
            initial_state,
            baseline_model,
            scenarios,
            base_adjustments,
            sample_count,
        )?;

        let currency = initial_state.currency();
        let (
            baseline_valuations,
            baseline_distribution,
            baseline_insolvency_rate,
            baseline_refinancing_blocked_path_fraction,
            baseline_preferred_arrears_path_fraction,
            baseline_recession_period_fraction,
        ) = {
            let baseline_ensemble = baseline_model
                .rollout_ensemble(cutoff, initial_state, periods, base_seed, sample_count)
                .map_err(|source| StressSuiteError::Rollout {
                    target: StressSuiteTarget::Baseline,
                    source,
                })?;
            let (valuations, distribution) = evaluate_dynamics_ensemble(
                &baseline_ensemble,
                baseline_model.parameters().initial_preferred_arrears(),
                lens,
                base_adjustments,
            )
            .map_err(|source| StressSuiteError::Valuation {
                target: StressSuiteTarget::Baseline,
                source,
            })?;
            let insolvency_rate = exact_ratio_to_decimal(
                BigInt::from(distribution.insolvent_count()),
                BigInt::from(sample_count),
            )
            .ok_or(StressSuiteError::Money {
                target: StressSuiteTarget::Baseline,
                source: MoneyError::Overflow { currency },
            })?;
            let refi_frac = baseline_ensemble.refinancing_blocked_path_fraction();
            let arrears_frac = baseline_ensemble.preferred_arrears_path_fraction();
            let rec_frac = baseline_ensemble.recession_period_fraction();
            // Drop baseline_ensemble before rolling out scenarios so at most
            // one trajectory ensemble is retained in memory at a time.
            (
                valuations,
                distribution,
                insolvency_rate,
                refi_frac,
                arrears_frac,
                rec_frac,
            )
        };

        let mut outcomes = Vec::with_capacity(scenarios.len());
        for scenario in scenarios {
            let target = StressSuiteTarget::Scenario(scenario.label.clone());
            let scenario_ensemble = scenario
                .model
                .rollout_ensemble(cutoff, initial_state, periods, base_seed, sample_count)
                .map_err(|source| StressSuiteError::Rollout {
                    target: target.clone(),
                    source,
                })?;
            let (scenario_valuations, scenario_distribution) = evaluate_dynamics_ensemble(
                &scenario_ensemble,
                scenario.model.parameters().initial_preferred_arrears(),
                lens,
                base_adjustments,
            )
            .map_err(|source| StressSuiteError::Valuation {
                target: target.clone(),
                source,
            })?;
            let refi_frac = scenario_ensemble.refinancing_blocked_path_fraction();
            let arrears_frac = scenario_ensemble.preferred_arrears_path_fraction();
            let rec_frac = scenario_ensemble.recession_period_fraction();
            drop(scenario_ensemble);

            outcomes.push(
                compare_scenario(
                    scenario.label.clone(),
                    currency,
                    sample_count,
                    &baseline_valuations,
                    &baseline_distribution,
                    &scenario_valuations,
                    scenario_distribution,
                    (refi_frac, arrears_frac, rec_frac),
                )
                .map_err(|source| StressSuiteError::Money { target, source })?,
            );
        }

        Ok(Self {
            base_seed,
            sample_count,
            baseline_valuation: baseline_distribution,
            baseline_insolvency_rate,
            baseline_refinancing_blocked_path_fraction,
            baseline_preferred_arrears_path_fraction,
            baseline_recession_period_fraction,
            outcomes: outcomes.into_boxed_slice(),
        })
    }

    #[must_use]
    pub const fn base_seed(&self) -> u64 {
        self.base_seed
    }

    #[must_use]
    pub const fn sample_count(&self) -> usize {
        self.sample_count
    }

    #[must_use]
    pub const fn baseline_valuation(&self) -> &EnterpriseIntrinsicValueDistribution {
        &self.baseline_valuation
    }

    #[must_use]
    pub const fn baseline_insolvency_rate(&self) -> Decimal {
        self.baseline_insolvency_rate
    }

    #[must_use]
    pub const fn baseline_refinancing_blocked_path_fraction(&self) -> Decimal {
        self.baseline_refinancing_blocked_path_fraction
    }

    #[must_use]
    pub const fn baseline_preferred_arrears_path_fraction(&self) -> Decimal {
        self.baseline_preferred_arrears_path_fraction
    }

    #[must_use]
    pub const fn baseline_recession_period_fraction(&self) -> Decimal {
        self.baseline_recession_period_fraction
    }

    #[must_use]
    pub fn outcomes(&self) -> &[FundamentalStressOutcome] {
        &self.outcomes
    }
}

fn validate_model_suite_inputs(
    initial_state: &FirmFundamentalState,
    baseline_model: &CorporateDynamicsModel,
    scenarios: &[FundamentalStressModelScenario],
    base_adjustments: Option<TerminalStructureAdjustments>,
    sample_count: usize,
) -> Result<(), StressSuiteError> {
    if scenarios.is_empty() {
        return Err(StressSuiteError::EmptyScenarios);
    }
    if scenarios.len() > MAX_STRESS_SCENARIOS {
        return Err(StressSuiteError::TooManyScenarios {
            limit: MAX_STRESS_SCENARIOS,
        });
    }
    if sample_count == 0 {
        return Err(StressSuiteError::Rollout {
            target: StressSuiteTarget::Baseline,
            source: EnsembleRolloutError::Ensemble(InvalidTrajectoryEnsemble::Empty),
        });
    }
    if sample_count > MAX_ENSEMBLE_TRAJECTORIES {
        return Err(StressSuiteError::Rollout {
            target: StressSuiteTarget::Baseline,
            source: EnsembleRolloutError::Ensemble(
                InvalidTrajectoryEnsemble::TooManyTrajectories {
                    limit: MAX_ENSEMBLE_TRAJECTORIES,
                },
            ),
        });
    }

    let expected_currency = initial_state.currency();
    let baseline_currency = baseline_model.parameters().currency();
    if baseline_currency != expected_currency {
        return Err(StressSuiteError::CurrencyMismatch {
            expected: expected_currency,
            actual: baseline_currency,
        });
    }
    if let Some(adj) = base_adjustments
        && adj.currency() != expected_currency
    {
        return Err(StressSuiteError::CurrencyMismatch {
            expected: expected_currency,
            actual: adj.currency(),
        });
    }

    let mut seen = BTreeSet::new();
    for scenario in scenarios {
        if !seen.insert(scenario.label.clone()) {
            return Err(StressSuiteError::DuplicateScenarioLabel {
                label: scenario.label.clone(),
            });
        }
        let scenario_currency = scenario.model.parameters().currency();
        if scenario_currency != expected_currency {
            return Err(StressSuiteError::CurrencyMismatch {
                expected: expected_currency,
                actual: scenario_currency,
            });
        }
    }
    Ok(())
}

fn evaluate_dynamics_ensemble(
    ensemble: &CorporateDynamicsEnsemble,
    initial_preferred_arrears: scuro::NonNegativeMoney,
    lens: EnterpriseValuationLens,
    base_adjustments: Option<TerminalStructureAdjustments>,
) -> Result<
    (
        Vec<EnterpriseTrajectoryValuation>,
        EnterpriseIntrinsicValueDistribution,
    ),
    EnterpriseValuationError,
> {
    let trajectories = ensemble.trajectory_ensemble().trajectories();
    let mut valuations = Vec::with_capacity(trajectories.len());
    for (trajectory, steps) in trajectories.iter().zip(ensemble.path_diagnostics().iter()) {
        let terminal_arrears = steps.last().map_or(
            initial_preferred_arrears,
            crate::CorporateDynamicsStepDiagnostics::ending_preferred_arrears,
        );
        let adjusted = TerminalStructureAdjustments::with_simulated_preferred_arrears(
            base_adjustments,
            terminal_arrears,
        )?;
        valuations.push(EnterpriseTrajectoryValuation::evaluate(
            trajectory, lens, adjusted,
        )?);
    }
    let distribution = EnterpriseIntrinsicValueDistribution::from_valuations(
        ensemble.trajectory_ensemble(),
        &valuations,
    )?;
    Ok((valuations, distribution))
}

#[allow(clippy::too_many_arguments)]
fn compare_scenario(
    label: StressScenarioLabel,
    currency: Currency,
    sample_count: usize,
    baseline_valuations: &[EnterpriseTrajectoryValuation],
    baseline_distribution: &EnterpriseIntrinsicValueDistribution,
    scenario_valuations: &[EnterpriseTrajectoryValuation],
    scenario_distribution: EnterpriseIntrinsicValueDistribution,
    scenario_diag_fractions: (Decimal, Decimal, Decimal),
) -> Result<FundamentalStressOutcome, MoneyError> {
    let (
        refinancing_blocked_path_fraction,
        preferred_arrears_path_fraction,
        recession_period_fraction,
    ) = scenario_diag_fractions;
    let mut newly_insolvent = 0_usize;
    let mut cured_insolvency = 0_usize;
    let mut worse_count = 0_usize;
    let mut better_count = 0_usize;
    let mut paired_deltas = Vec::with_capacity(sample_count);

    for (base_val, scen_val) in baseline_valuations.iter().zip(scenario_valuations.iter()) {
        let base_going = matches!(base_val.status(), TrajectoryStatus::GoingConcern);
        let scen_going = matches!(scen_val.status(), TrajectoryStatus::GoingConcern);
        if base_going && !scen_going {
            newly_insolvent += 1;
        } else if !base_going && scen_going {
            cured_insolvency += 1;
        }

        let b_eq = base_val.intrinsic_equity_value().amount();
        let s_eq = scen_val.intrinsic_equity_value().amount();
        match s_eq.cmp(&b_eq) {
            Ordering::Less => worse_count += 1,
            Ordering::Greater => better_count += 1,
            Ordering::Equal => {}
        }
        let delta = rounded_sub_money(s_eq, b_eq, currency)?;
        paired_deltas.push(delta);
    }
    paired_deltas.sort_by_key(|m| m.amount());

    let n_big = BigInt::from(sample_count);
    let scen_insolvent = scenario_distribution.insolvent_count();
    let base_insolvent = baseline_distribution.insolvent_count();
    let insolvency_rate = exact_ratio_to_decimal(BigInt::from(scen_insolvent), n_big.clone())
        .ok_or(MoneyError::Overflow { currency })?;
    let delta_insolvency_rate = exact_ratio_to_decimal(
        BigInt::from(scen_insolvent) - BigInt::from(base_insolvent),
        n_big.clone(),
    )
    .ok_or(MoneyError::Overflow { currency })?;

    let b_med = baseline_distribution.median().amount();
    let s_med = scenario_distribution.median().amount();
    let median_intrinsic_value_change = rounded_sub_money(s_med, b_med, currency)?;
    let median_intrinsic_value_change_ratio = if b_med.is_zero() {
        None
    } else {
        Some(exact_decimal_relative_change(s_med, b_med).ok_or(MoneyError::Overflow { currency })?)
    };

    let paired_worse_intrinsic_value_fraction =
        exact_ratio_to_decimal(BigInt::from(worse_count), n_big.clone())
            .ok_or(MoneyError::Overflow { currency })?;
    let paired_better_intrinsic_value_fraction =
        exact_ratio_to_decimal(BigInt::from(better_count), n_big)
            .ok_or(MoneyError::Overflow { currency })?;

    Ok(FundamentalStressOutcome {
        label,
        valuation_distribution: scenario_distribution,
        insolvency_rate,
        delta_insolvency_rate,
        newly_insolvent_path_count: newly_insolvent,
        cured_insolvency_path_count: cured_insolvency,
        median_intrinsic_value_change,
        median_intrinsic_value_change_ratio,
        paired_worse_intrinsic_value_fraction,
        paired_better_intrinsic_value_fraction,
        paired_p10_intrinsic_value_delta: nearest_rank(&paired_deltas, 10),
        paired_median_intrinsic_value_delta: nearest_rank(&paired_deltas, 50),
        paired_p90_intrinsic_value_delta: nearest_rank(&paired_deltas, 90),
        refinancing_blocked_path_fraction,
        preferred_arrears_path_fraction,
        recession_period_fraction,
    })
}

/// Subtract two rounded valuation amounts (`lhs - rhs`) via exact rational
/// arithmetic with one final nearest-even rounding at `Decimal` precision,
/// failing closed only on magnitude overflow.
fn rounded_sub_money(lhs: Decimal, rhs: Decimal, currency: Currency) -> Result<Money, MoneyError> {
    let pow10 = |s: u32| BigInt::from(10_u8).pow(s);
    let l_num = BigInt::from(lhs.mantissa());
    let r_num = BigInt::from(rhs.mantissa());
    let l_den = pow10(lhs.scale());
    let r_den = pow10(rhs.scale());
    let diff_num = l_num * &r_den - r_num * &l_den;
    let diff_den = l_den * r_den;
    let diff =
        exact_ratio_to_decimal(diff_num, diff_den).ok_or(MoneyError::Overflow { currency })?;
    Ok(Money::new(diff, currency))
}

fn exact_decimal_relative_change(new_val: Decimal, base_val: Decimal) -> Option<Decimal> {
    let pow10 = |s: u32| BigInt::from(10_u8).pow(s);
    let n_num = BigInt::from(new_val.mantissa());
    let b_num = BigInt::from(base_val.mantissa());
    let n_den = pow10(new_val.scale());
    let b_den = pow10(base_val.scale());
    // (new - base) / base = (n_num * b_den - b_num * n_den) / (b_num * n_den)
    let diff_num = &n_num * &b_den - &b_num * &n_den;
    let denom = b_num * n_den;
    exact_ratio_to_decimal(diff_num, denom)
}

/// Round an exact signed rational `num / den` (`den != 0`) nearest-even to
/// `Decimal` with scale-boundary distance comparison, returning `None` if true
/// magnitude exceeds `Decimal::MAX`.
fn exact_ratio_to_decimal(mut num: BigInt, mut den: BigInt) -> Option<Decimal> {
    if den.is_zero() {
        return None;
    }
    if den.is_negative() {
        num = -num;
        den = -den;
    }
    if num.is_zero() {
        return Some(Decimal::ZERO);
    }
    let negative = num.is_negative();
    let abs_num = num.abs();
    let g = abs_num.gcd(&den);
    let abs_num = abs_num / &g;
    let den = den / g;

    let u96_max = BigInt::from((1_u128 << 96) - 1);
    let (int_part, int_rem) = abs_num.div_rem(&den);
    if int_part > u96_max || (int_part == u96_max && !int_rem.is_zero()) {
        return None;
    }

    for scale in (0..=28_u32).rev() {
        let p10 = BigInt::from(10_u8).pow(scale);
        let scaled = &abs_num * &p10;
        let (q, r) = scaled.div_rem(&den);
        let twice_r = &r << 1_usize;
        let round_up = match twice_r.cmp(&den) {
            Ordering::Greater => true,
            Ordering::Equal => q.is_odd(),
            Ordering::Less => false,
        };
        let rounded_q = if round_up { q + 1_u8 } else { q };
        if rounded_q <= u96_max {
            if scale < 28 {
                let finer_scale = scale + 1;
                let p10_fine = BigInt::from(10_u8).pow(finer_scale);
                // Compare distance to c_low = u96_max / 10^finer_scale vs c_high = rounded_q / 10^scale
                // when c_low <= abs_num/den <= c_high.
                let lhs_low = &abs_num * &p10_fine;
                let rhs_low = &u96_max * &den;
                let lhs_high = &abs_num * &p10;
                let rhs_high = &rounded_q * &den;
                if lhs_low >= rhs_low && lhs_high <= rhs_high {
                    let dist_low = &lhs_low - &rhs_low;
                    let dist_high = (&rhs_high - &lhs_high) * BigInt::from(10_u8);
                    if dist_low < dist_high {
                        return bigint_to_signed_decimal(&u96_max, finer_scale, negative);
                    }
                }
            }
            return bigint_to_signed_decimal(&rounded_q, scale, negative);
        }
    }
    None
}

fn bigint_to_signed_decimal(magnitude: &BigInt, scale: u32, negative: bool) -> Option<Decimal> {
    let mantissa_u128 = magnitude.to_u128()?;
    let mantissa = i128::try_from(mantissa_u128).ok()?;
    let signed = if negative { -mantissa } else { mantissa };
    Decimal::try_from_i128_with_scale(signed, scale)
        .ok()
        .map(|d| d.normalize())
}
