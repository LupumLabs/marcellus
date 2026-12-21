use scuro::{
    Basis, Currency, Decimal, FirmId, FiscalPeriod, KnowledgeTime, LiquidationRealizationSchedule,
    LiquidationValuationError, Money, MoneyError, NonNegativeMoney,
};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use crate::{
    FirmFundamentalState, FundamentalTrajectory, FundamentalTransitionModel, InvalidTrajectory,
    MAX_TRAJECTORY_PERIODS, RolloutError, SplitMixUnitSampler, TrajectoryStatus,
};

/// Maximum number of projected trajectories summarized in one ensemble.
pub const MAX_ENSEMBLE_TRAJECTORIES: usize = 10_000;

/// How terminal intrinsic value combines capitalized earning power and
/// liquidating value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum TerminalFloorPolicy {
    EarningPowerOnly,
    MaxOfEarningPowerAndLiquidation,
    LiquidationFloorOnly,
}

/// Explicit caller-supplied valuation parameters for mapping fundamental
/// trajectories to an intrinsic-value distribution.
///
/// No valuation multiplier, discount factor, or liquidation haircut is
/// hard-coded in `claro`. Callers supply every assumption explicitly.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct ValuationLens {
    #[serde(with = "crate::exact_decimal")]
    earning_power_multiplier: Decimal,
    #[serde(with = "crate::exact_decimal")]
    discount_factor_per_period: Decimal,
    liquidation_schedule: LiquidationRealizationSchedule,
    terminal_floor_policy: TerminalFloorPolicy,
}

impl<'de> Deserialize<'de> for ValuationLens {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawValuationLens {
            #[serde(with = "crate::exact_decimal")]
            earning_power_multiplier: Decimal,
            #[serde(with = "crate::exact_decimal")]
            discount_factor_per_period: Decimal,
            liquidation_schedule: LiquidationRealizationSchedule,
            terminal_floor_policy: TerminalFloorPolicy,
        }
        let raw = RawValuationLens::deserialize(deserializer)?;
        Self::try_new(
            raw.earning_power_multiplier,
            raw.discount_factor_per_period,
            raw.liquidation_schedule,
            raw.terminal_floor_policy,
        )
        .map_err(D::Error::custom)
    }
}

impl ValuationLens {
    /// Construct a validated valuation lens.
    ///
    /// Requires `earning_power_multiplier > 0` and
    /// `0 < discount_factor_per_period <= 1`.
    ///
    /// # Errors
    /// Returns [`InvalidValuationLens`] when either parameter violates its
    /// economic domain.
    pub fn try_new(
        earning_power_multiplier: Decimal,
        discount_factor_per_period: Decimal,
        liquidation_schedule: LiquidationRealizationSchedule,
        terminal_floor_policy: TerminalFloorPolicy,
    ) -> Result<Self, InvalidValuationLens> {
        if earning_power_multiplier <= Decimal::ZERO {
            return Err(InvalidValuationLens::NonPositiveMultiplier);
        }
        if discount_factor_per_period <= Decimal::ZERO || discount_factor_per_period > Decimal::ONE
        {
            return Err(InvalidValuationLens::InvalidDiscountFactor);
        }
        Ok(Self {
            earning_power_multiplier,
            discount_factor_per_period,
            liquidation_schedule,
            terminal_floor_policy,
        })
    }

    #[must_use]
    pub const fn earning_power_multiplier(self) -> Decimal {
        self.earning_power_multiplier
    }

    #[must_use]
    pub const fn discount_factor_per_period(self) -> Decimal {
        self.discount_factor_per_period
    }

    #[must_use]
    pub const fn liquidation_schedule(self) -> LiquidationRealizationSchedule {
        self.liquidation_schedule
    }

    #[must_use]
    pub const fn terminal_floor_policy(self) -> TerminalFloorPolicy {
        self.terminal_floor_policy
    }
}

/// Why a caller-supplied [`ValuationLens`] was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidValuationLens {
    #[error("earning-power multiplier must be strictly positive")]
    NonPositiveMultiplier,
    #[error("per-period discount factor must lie in (0, 1]")]
    InvalidDiscountFactor,
}

/// Valuation summary for one admissible [`FundamentalTrajectory`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct TrajectoryValuation {
    status: TrajectoryStatus,
    pv_common_cash_distributions: Money,
    average_common_earning_power: Money,
    terminal_ncav: Money,
    terminal_liquidating_value: Money,
    intrinsic_equity_value: NonNegativeMoney,
}

impl TrajectoryValuation {
    /// Value one trajectory under an explicit [`ValuationLens`].
    ///
    /// Insolvent trajectories settle at the failed period by combining signed
    /// terminal liquidating value with any failed-period net common cash flow
    /// *before* applying the limited-liability floor at zero, discounted at the
    /// failure period, plus prior completed-period cash distributions. This
    /// keeps settlement valuation invariant to unfunded dividends or
    /// last-minute equity issuance during the failed period.
    /// `average_common_earning_power` averages each completed period's
    /// `balance_for_common` (which includes `non_operating_cash_items` net of
    /// the period's single aggregate `income_tax_expense`).
    /// Multi-period discounting, present-value accumulation, and terminal
    /// present-value addition use checked 28-digit base-10 arithmetic
    /// (nearest-even rounding on fractional precision, failing closed on
    /// magnitude overflow) so compounding does not fail on long horizons.
    ///
    /// # Errors
    /// Returns [`ValuationError`] if exact liquidation or checked monetary
    /// arithmetic overflows or cannot be represented.
    pub fn evaluate(
        trajectory: &FundamentalTrajectory,
        lens: ValuationLens,
    ) -> Result<Self, ValuationError> {
        let currency = trajectory.initial_state().currency();
        let transitions = trajectory.transitions();

        let mut discount = Decimal::ONE;
        let mut pv_distributions_amt = Decimal::ZERO;
        let mut earnings_sum = Money::zero(currency);

        for transition in transitions {
            discount = checked_decimal_mul(discount, lens.discount_factor_per_period, currency)?;
            let discounted_dist = round_money_mul(
                transition.net_common_cash_distribution(),
                discount,
                currency,
            )?;
            pv_distributions_amt = checked_decimal_add_rounded(
                pv_distributions_amt,
                discounted_dist.amount(),
                currency,
            )?;
            earnings_sum = earnings_sum.checked_add(transition.balance_for_common())?;
        }

        let average_common_earning_power = if transitions.is_empty() {
            Money::zero(currency)
        } else {
            let count = Decimal::from(transitions.len());
            let avg_amount = earnings_sum
                .amount()
                .checked_div(count)
                .ok_or(MoneyError::Overflow { currency })?;
            Money::new(avg_amount, currency)
        };

        let terminal_floors = trajectory.terminal_state().asset_floors();
        let terminal_ncav = terminal_floors.net_current_asset_value();
        let terminal_liquidating_value =
            terminal_floors.estimated_liquidating_value(lens.liquidation_schedule)?;

        let liquidation_equity = clamp_non_negative(terminal_liquidating_value);
        let terminal_equity = match trajectory.status() {
            TrajectoryStatus::LiquidityInsolvency { .. } => {
                // Settlement occurs at the failed period, one step after the
                // last completed transition. Reconcile failed-period net common
                // cash flow against signed liquidating value before applying
                // the limited-liability equity floor at zero.
                discount =
                    checked_decimal_mul(discount, lens.discount_factor_per_period, currency)?;
                let failed_common_flow = trajectory
                    .settlement_net_common_cash_distribution()
                    .unwrap_or_else(|| Money::zero(currency));
                let signed_settlement_amt = checked_decimal_add_rounded(
                    terminal_liquidating_value.amount(),
                    failed_common_flow.amount(),
                    currency,
                )?;
                clamp_non_negative(Money::new(signed_settlement_amt, currency))
            }
            TrajectoryStatus::GoingConcern => {
                let compute_earning_power = || -> Result<NonNegativeMoney, MoneyError> {
                    if average_common_earning_power.amount() <= Decimal::ZERO {
                        Ok(NonNegativeMoney::zero(currency))
                    } else {
                        let raw = round_money_mul(
                            average_common_earning_power,
                            lens.earning_power_multiplier,
                            currency,
                        )?;
                        Ok(clamp_non_negative(raw))
                    }
                };
                match lens.terminal_floor_policy {
                    TerminalFloorPolicy::EarningPowerOnly => compute_earning_power()?,
                    TerminalFloorPolicy::LiquidationFloorOnly => liquidation_equity,
                    TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation => {
                        let earning_power_equity = compute_earning_power()?;
                        if earning_power_equity.amount() >= liquidation_equity.amount() {
                            earning_power_equity
                        } else {
                            liquidation_equity
                        }
                    }
                }
            }
        };

        let pv_distributions = Money::new(pv_distributions_amt, currency);
        let pv_terminal = round_money_mul(terminal_equity.money(), discount, currency)?;
        let total_value_amt =
            checked_decimal_add_rounded(pv_distributions_amt, pv_terminal.amount(), currency)?;
        let intrinsic_equity_value = clamp_non_negative(Money::new(total_value_amt, currency));

        Ok(Self {
            status: trajectory.status(),
            pv_common_cash_distributions: pv_distributions,
            average_common_earning_power,
            terminal_ncav,
            terminal_liquidating_value,
            intrinsic_equity_value,
        })
    }

    #[must_use]
    pub const fn status(self) -> TrajectoryStatus {
        self.status
    }

    #[must_use]
    pub const fn pv_common_cash_distributions(self) -> Money {
        self.pv_common_cash_distributions
    }

    #[must_use]
    pub const fn average_common_earning_power(self) -> Money {
        self.average_common_earning_power
    }

    #[must_use]
    pub const fn terminal_ncav(self) -> Money {
        self.terminal_ncav
    }

    #[must_use]
    pub const fn terminal_liquidating_value(self) -> Money {
        self.terminal_liquidating_value
    }

    #[must_use]
    pub const fn intrinsic_equity_value(self) -> NonNegativeMoney {
        self.intrinsic_equity_value
    }
}

/// Bounded coherent ensemble of trajectories for one firm, cutoff, currency,
/// and reporting basis.
///
/// Callers are responsible for aligning trajectory starting economic dates,
/// reporting cadences, and horizon schedules so percentile and reversion
/// summaries compare like-for-like paths.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct TrajectoryEnsemble {
    firm: FirmId,
    cutoff: KnowledgeTime,
    currency: Currency,
    basis: Basis,
    trajectories: Box<[FundamentalTrajectory]>,
}

impl TrajectoryEnsemble {
    /// Validate coherence across a non-empty bounded collection of
    /// trajectories.
    ///
    /// # Errors
    /// Returns [`InvalidTrajectoryEnsemble`] if the collection is empty,
    /// exceeds [`MAX_ENSEMBLE_TRAJECTORIES`], or mixes firms, cutoffs,
    /// currencies, or reporting bases.
    pub fn try_new(
        trajectories: impl IntoIterator<Item = FundamentalTrajectory>,
    ) -> Result<Self, InvalidTrajectoryEnsemble> {
        let mut iter = trajectories.into_iter();
        let Some(first) = iter.next() else {
            return Err(InvalidTrajectoryEnsemble::Empty);
        };

        let firm = first.initial_state().firm().clone();
        let cutoff = first.cutoff();
        let currency = first.initial_state().currency();
        let basis = first.initial_state().basis();

        let mut all = vec![first];
        for trajectory in iter {
            if all.len() >= MAX_ENSEMBLE_TRAJECTORIES {
                return Err(InvalidTrajectoryEnsemble::TooManyTrajectories {
                    limit: MAX_ENSEMBLE_TRAJECTORIES,
                });
            }
            if trajectory.initial_state().firm() != &firm
                || trajectory.cutoff() != cutoff
                || trajectory.initial_state().currency() != currency
                || trajectory.initial_state().basis() != basis
            {
                return Err(InvalidTrajectoryEnsemble::IncoherentEnsemble);
            }
            all.push(trajectory);
        }

        Ok(Self {
            firm,
            cutoff,
            currency,
            basis,
            trajectories: all.into_boxed_slice(),
        })
    }

    /// Roll out `num_paths` independent deterministic trajectories for one
    /// firm using any [`FundamentalTransitionModel`], splitting `base_seed`
    /// deterministically per path via [`SplitMixUnitSampler::for_path`].
    ///
    /// # Errors
    /// Returns [`EnsembleRolloutError::Ensemble`] if `num_paths` is zero or
    /// exceeds [`MAX_ENSEMBLE_TRAJECTORIES`], or
    /// [`EnsembleRolloutError::Rollout`] if any trajectory fails causal,
    /// model, or accounting validation.
    pub fn rollout_many<M>(
        cutoff: KnowledgeTime,
        initial_state: &FirmFundamentalState,
        periods: impl IntoIterator<Item = FiscalPeriod>,
        model: &M,
        num_paths: usize,
        base_seed: u64,
    ) -> Result<Self, EnsembleRolloutError<M::Error>>
    where
        M: FundamentalTransitionModel,
    {
        if num_paths == 0 {
            return Err(EnsembleRolloutError::Ensemble(
                InvalidTrajectoryEnsemble::Empty,
            ));
        }
        if num_paths > MAX_ENSEMBLE_TRAJECTORIES {
            return Err(EnsembleRolloutError::Ensemble(
                InvalidTrajectoryEnsemble::TooManyTrajectories {
                    limit: MAX_ENSEMBLE_TRAJECTORIES,
                },
            ));
        }
        let mut period_vec = Vec::new();
        for period in periods {
            if period_vec.len() >= MAX_TRAJECTORY_PERIODS {
                return Err(EnsembleRolloutError::Rollout(RolloutError::Trajectory(
                    InvalidTrajectory::TooManyPeriods {
                        limit: MAX_TRAJECTORY_PERIODS,
                    },
                )));
            }
            period_vec.push(period);
        }

        let mut trajectories = Vec::with_capacity(num_paths);
        for path_idx in 0..num_paths {
            let mut sampler = SplitMixUnitSampler::for_path(base_seed, path_idx);
            let traj = FundamentalTrajectory::rollout(
                cutoff,
                initial_state.clone(),
                period_vec.iter().copied(),
                model,
                &mut sampler,
            )?;
            trajectories.push(traj);
        }
        Self::try_new(trajectories).map_err(EnsembleRolloutError::Ensemble)
    }

    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn basis(&self) -> Basis {
        self.basis
    }

    #[must_use]
    pub fn trajectories(&self) -> &[FundamentalTrajectory] {
        &self.trajectories
    }

    /// Summarize this ensemble into a distributional intrinsic-value object
    /// under `lens`.
    ///
    /// # Errors
    /// Returns [`ValuationError`] if any trajectory cannot be valued.
    pub fn intrinsic_value_distribution(
        &self,
        lens: ValuationLens,
    ) -> Result<IntrinsicValueDistribution, ValuationError> {
        IntrinsicValueDistribution::from_ensemble(self, lens)
    }

    /// Summarize the distribution of reversion horizons (in periods) for
    /// operating margins entering `target`.
    #[must_use]
    pub fn reversion_horizon_distribution(
        &self,
        target: ReversionTarget,
    ) -> ReversionHorizonDistribution {
        ReversionHorizonDistribution::from_ensemble(self, target)
    }
}

/// Caller-supplied equilibrium operating-margin target band `[lower, upper]`
/// used to measure reversion horizons across a [`TrajectoryEnsemble`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct ReversionTarget {
    #[serde(with = "crate::exact_decimal")]
    lower_operating_margin: Decimal,
    #[serde(with = "crate::exact_decimal")]
    upper_operating_margin: Decimal,
}

impl<'de> Deserialize<'de> for ReversionTarget {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawReversionTarget {
            #[serde(with = "crate::exact_decimal")]
            lower_operating_margin: Decimal,
            #[serde(with = "crate::exact_decimal")]
            upper_operating_margin: Decimal,
        }
        let raw = RawReversionTarget::deserialize(deserializer)?;
        Self::try_new(raw.lower_operating_margin, raw.upper_operating_margin)
            .map_err(D::Error::custom)
    }
}

impl ReversionTarget {
    /// Construct a validated closed target band `[lower, upper]`.
    ///
    /// # Errors
    /// Returns [`InvalidReversionTarget`] when `lower > upper`.
    pub fn try_new(
        lower_operating_margin: Decimal,
        upper_operating_margin: Decimal,
    ) -> Result<Self, InvalidReversionTarget> {
        if lower_operating_margin > upper_operating_margin {
            return Err(InvalidReversionTarget::InvertedBand);
        }
        Ok(Self {
            lower_operating_margin,
            upper_operating_margin,
        })
    }

    #[must_use]
    pub const fn lower_operating_margin(self) -> Decimal {
        self.lower_operating_margin
    }

    #[must_use]
    pub const fn upper_operating_margin(self) -> Decimal {
        self.upper_operating_margin
    }

    #[must_use]
    pub fn contains(self, margin: Decimal) -> bool {
        margin >= self.lower_operating_margin && margin <= self.upper_operating_margin
    }

    /// Exact test for `lower <= numerator / denominator <= upper` when
    /// `denominator > 0`, without intermediate `Decimal` division rounding.
    #[must_use]
    pub fn contains_ratio(self, numerator: Decimal, denominator: Decimal) -> bool {
        crate::exact_decimal::decimal_ratio_in_band(
            numerator,
            denominator,
            self.lower_operating_margin,
            self.upper_operating_margin,
        )
    }
}

/// Why a reversion target band was rejected.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidReversionTarget {
    #[error("reversion target lower bound cannot exceed upper bound")]
    InvertedBand,
}

/// Distributional summary of how many periods trajectories take to revert into
/// a caller-supplied [`ReversionTarget`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct ReversionHorizonDistribution {
    sample_count: usize,
    reverted_count: usize,
    never_reverted_going_concern_count: usize,
    insolvent_before_reversion_count: usize,
    min_periods: Option<usize>,
    p10_periods: Option<usize>,
    median_periods: Option<usize>,
    p90_periods: Option<usize>,
    max_periods: Option<usize>,
}

impl ReversionHorizonDistribution {
    fn from_ensemble(ensemble: &TrajectoryEnsemble, target: ReversionTarget) -> Self {
        let mut horizons = Vec::new();
        let mut never_reverted_going_concern_count = 0usize;
        let mut insolvent_before_reversion_count = 0usize;

        for trajectory in ensemble.trajectories() {
            let first_hit = trajectory
                .transitions()
                .iter()
                .enumerate()
                .find_map(|(idx, step)| {
                    let rev = step.proposal().revenue.amount();
                    target
                        .contains_ratio(step.recurring_ebit().amount(), rev)
                        .then_some(idx + 1)
                });
            if let Some(period_num) = first_hit {
                horizons.push(period_num);
            } else if trajectory.is_going_concern() {
                never_reverted_going_concern_count += 1;
            } else {
                insolvent_before_reversion_count += 1;
            }
        }

        horizons.sort_unstable();
        let (min_periods, p10_periods, median_periods, p90_periods, max_periods) =
            if horizons.is_empty() {
                (None, None, None, None, None)
            } else {
                (
                    Some(horizons[0]),
                    Some(nearest_rank(&horizons, 10)),
                    Some(nearest_rank(&horizons, 50)),
                    Some(nearest_rank(&horizons, 90)),
                    Some(horizons[horizons.len() - 1]),
                )
            };

        Self {
            sample_count: ensemble.trajectories().len(),
            reverted_count: horizons.len(),
            never_reverted_going_concern_count,
            insolvent_before_reversion_count,
            min_periods,
            p10_periods,
            median_periods,
            p90_periods,
            max_periods,
        }
    }

    #[must_use]
    pub const fn sample_count(self) -> usize {
        self.sample_count
    }

    #[must_use]
    pub const fn reverted_count(self) -> usize {
        self.reverted_count
    }

    #[must_use]
    pub const fn never_reverted_going_concern_count(self) -> usize {
        self.never_reverted_going_concern_count
    }

    #[must_use]
    pub const fn insolvent_before_reversion_count(self) -> usize {
        self.insolvent_before_reversion_count
    }

    #[must_use]
    pub const fn min_periods(self) -> Option<usize> {
        self.min_periods
    }

    #[must_use]
    pub const fn p10_periods(self) -> Option<usize> {
        self.p10_periods
    }

    #[must_use]
    pub const fn median_periods(self) -> Option<usize> {
        self.median_periods
    }

    #[must_use]
    pub const fn p90_periods(self) -> Option<usize> {
        self.p90_periods
    }

    #[must_use]
    pub const fn max_periods(self) -> Option<usize> {
        self.max_periods
    }
}

/// Distributional intrinsic-value summary capturing Graham and Dodd's
/// "range of approximate value" (Ch. 1), dispersion width, asset-floor
/// anchors, and solvency rate.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IntrinsicValueDistribution {
    firm: FirmId,
    cutoff: KnowledgeTime,
    currency: Currency,
    basis: Basis,
    sample_count: usize,
    going_concern_count: usize,
    insolvent_count: usize,
    minimum: NonNegativeMoney,
    p10: NonNegativeMoney,
    p25: NonNegativeMoney,
    median: NonNegativeMoney,
    p75: NonNegativeMoney,
    p90: NonNegativeMoney,
    maximum: NonNegativeMoney,
    interquartile_range: NonNegativeMoney,
    full_range: NonNegativeMoney,
    terminal_ncav_median: Money,
    terminal_liquidating_value_median: Money,
}

impl IntrinsicValueDistribution {
    fn from_ensemble(
        ensemble: &TrajectoryEnsemble,
        lens: ValuationLens,
    ) -> Result<Self, ValuationError> {
        let currency = ensemble.currency();
        let mut equity_values = Vec::with_capacity(ensemble.trajectories().len());
        let mut ncav_values = Vec::with_capacity(ensemble.trajectories().len());
        let mut liquidation_values = Vec::with_capacity(ensemble.trajectories().len());
        let mut going_concern_count = 0usize;
        let mut insolvent_count = 0usize;

        for trajectory in ensemble.trajectories() {
            let valuation = TrajectoryValuation::evaluate(trajectory, lens)?;
            if matches!(valuation.status(), TrajectoryStatus::GoingConcern) {
                going_concern_count += 1;
            } else {
                insolvent_count += 1;
            }
            equity_values.push(valuation.intrinsic_equity_value());
            ncav_values.push(valuation.terminal_ncav());
            liquidation_values.push(valuation.terminal_liquidating_value());
        }

        equity_values.sort_by_key(|v| v.amount());
        ncav_values.sort_by_key(|v| v.amount());
        liquidation_values.sort_by_key(|v| v.amount());

        let minimum = equity_values[0];
        let p10 = nearest_rank(&equity_values, 10);
        let p25 = nearest_rank(&equity_values, 25);
        let median = nearest_rank(&equity_values, 50);
        let p75 = nearest_rank(&equity_values, 75);
        let p90 = nearest_rank(&equity_values, 90);
        let maximum = equity_values[equity_values.len() - 1];

        let iqr_amt = checked_decimal_sub_rounded(p75.amount(), p25.amount(), currency)?;
        let interquartile_range = clamp_non_negative(Money::new(iqr_amt, currency));
        let full_amt = checked_decimal_sub_rounded(maximum.amount(), minimum.amount(), currency)?;
        let full_range = clamp_non_negative(Money::new(full_amt, currency));

        let terminal_ncav_median = nearest_rank(&ncav_values, 50);
        let terminal_liquidating_value_median = nearest_rank(&liquidation_values, 50);

        Ok(Self {
            firm: ensemble.firm().clone(),
            cutoff: ensemble.cutoff(),
            currency,
            basis: ensemble.basis(),
            sample_count: equity_values.len(),
            going_concern_count,
            insolvent_count,
            minimum,
            p10,
            p25,
            median,
            p75,
            p90,
            maximum,
            interquartile_range,
            full_range,
            terminal_ncav_median,
            terminal_liquidating_value_median,
        })
    }

    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn cutoff(&self) -> KnowledgeTime {
        self.cutoff
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn basis(&self) -> Basis {
        self.basis
    }

    #[must_use]
    pub const fn sample_count(&self) -> usize {
        self.sample_count
    }

    #[must_use]
    pub const fn going_concern_count(&self) -> usize {
        self.going_concern_count
    }

    #[must_use]
    pub const fn insolvent_count(&self) -> usize {
        self.insolvent_count
    }

    #[must_use]
    pub const fn minimum(&self) -> NonNegativeMoney {
        self.minimum
    }

    #[must_use]
    pub const fn p10(&self) -> NonNegativeMoney {
        self.p10
    }

    #[must_use]
    pub const fn p25(&self) -> NonNegativeMoney {
        self.p25
    }

    #[must_use]
    pub const fn median(&self) -> NonNegativeMoney {
        self.median
    }

    #[must_use]
    pub const fn p75(&self) -> NonNegativeMoney {
        self.p75
    }

    #[must_use]
    pub const fn p90(&self) -> NonNegativeMoney {
        self.p90
    }

    #[must_use]
    pub const fn maximum(&self) -> NonNegativeMoney {
        self.maximum
    }

    #[must_use]
    pub const fn interquartile_range(&self) -> NonNegativeMoney {
        self.interquartile_range
    }

    #[must_use]
    pub const fn full_range(&self) -> NonNegativeMoney {
        self.full_range
    }

    #[must_use]
    pub const fn terminal_ncav_median(&self) -> Money {
        self.terminal_ncav_median
    }

    #[must_use]
    pub const fn terminal_liquidating_value_median(&self) -> Money {
        self.terminal_liquidating_value_median
    }
}

/// Why a trajectory ensemble could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidTrajectoryEnsemble {
    #[error("trajectory ensemble requires at least one trajectory")]
    Empty,
    #[error("trajectory ensemble exceeds the limit of {limit} trajectories")]
    TooManyTrajectories { limit: usize },
    #[error("all trajectories in an ensemble must share firm, cutoff, currency, and basis")]
    IncoherentEnsemble,
}

/// Why an ensemble rollout failed.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum EnsembleRolloutError<E> {
    #[error(transparent)]
    Ensemble(#[from] InvalidTrajectoryEnsemble),
    #[error(transparent)]
    Rollout(#[from] RolloutError<E>),
}

/// Why trajectory or ensemble valuation failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum ValuationError {
    #[error(transparent)]
    Liquidation(#[from] LiquidationValuationError),
    #[error(transparent)]
    Money(#[from] MoneyError),
}

pub(crate) fn clamp_non_negative(value: Money) -> NonNegativeMoney {
    NonNegativeMoney::try_from(value).unwrap_or_else(|_| NonNegativeMoney::zero(value.currency()))
}

pub(crate) fn checked_decimal_add_rounded(
    lhs: Decimal,
    rhs: Decimal,
    currency: Currency,
) -> Result<Decimal, MoneyError> {
    lhs.checked_add(rhs)
        .map(|value| value.normalize())
        .ok_or(MoneyError::Overflow { currency })
}

pub(crate) fn checked_decimal_sub_rounded(
    lhs: Decimal,
    rhs: Decimal,
    currency: Currency,
) -> Result<Decimal, MoneyError> {
    lhs.checked_sub(rhs)
        .map(|value| value.normalize())
        .ok_or(MoneyError::Overflow { currency })
}

pub(crate) fn checked_decimal_mul(
    lhs: Decimal,
    rhs: Decimal,
    currency: Currency,
) -> Result<Decimal, MoneyError> {
    lhs.checked_mul(rhs)
        .map(|value| value.normalize())
        .ok_or(MoneyError::Overflow { currency })
}

pub(crate) fn round_money_mul(
    value: Money,
    factor: Decimal,
    currency: Currency,
) -> Result<Money, MoneyError> {
    let amount = value
        .amount()
        .checked_mul(factor)
        .map(|product| product.normalize())
        .ok_or(MoneyError::Overflow { currency })?;
    Ok(Money::new(amount, currency))
}

pub(crate) fn nearest_rank<T: Copy>(sorted: &[T], percentile: usize) -> T {
    let len = sorted.len();
    // Ceiling of (percentile / 100) * len, converted to 0-based index.
    let rank_1_based = (percentile * len).div_ceil(100);
    let idx = rank_1_based.saturating_sub(1).min(len - 1);
    sorted[idx]
}
