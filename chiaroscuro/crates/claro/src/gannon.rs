use std::borrow::Cow;
use std::cmp::Ordering;

use num_bigint::BigInt;
use num_integer::Integer;
use num_traits::{Signed, ToPrimitive, Zero};
use rust_decimal::Decimal;
use scuro::{
    BankBalanceSheetEarningBase, BankFundamentalSnapshot, BankNormalizedEarningPower,
    BankRateRegimeSpec, Basis, CivilDate, Currency, FirmId, FiscalPeriod,
    InsurerFundamentalSnapshot, InsurerNormalizedEarningPower, InsurerTwoBucketSpec,
    InvalidBankNormalizedEarningPower, InvalidInsurerNormalizedEarningPower,
    InvalidNetNetAssessment, KnowledgeTime, LiquidationRealizationSchedule, Money, MoneyError,
    NetNetBurnRunway, NetNetClaimAdjustments, NetNetSurvivalAssessment, NonNegativeMoney,
    RealizationFactor, StatutoryTaxRate,
};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use crate::corporate::{
    CapitalDisciplineError, EnterpriseValuationError, OperatingEarningPowerMetric,
    TerminalStructureAdjustments, resolve_terminal_adjustments, sum_decimals_money,
    validate_annual_period,
};
use crate::distribution::{
    TerminalFloorPolicy, TrajectoryEnsemble, clamp_non_negative, nearest_rank,
};
use crate::dynamics::CorporateDynamicsTrajectory;
use crate::trajectory::{FundamentalTrajectory, TrajectoryStatus};

fn ensure_same_currency(expected: Currency, actual: Currency) -> Result<(), MoneyError> {
    Money::zero(expected)
        .checked_cmp(Money::zero(actual))
        .map(|_| ())
        .map_err(MoneyError::from)
}

const MAX_RATE_TEXT_BYTES: usize = 64;

fn deserialize_bounded_exact_decimal<'de, D>(deserializer: D) -> Result<Decimal, D::Error>
where
    D: Deserializer<'de>,
{
    let text = Cow::<'de, str>::deserialize(deserializer)?;
    if text.len() > MAX_RATE_TEXT_BYTES {
        return Err(D::Error::custom(
            "decimal string exceeds maximum length of 64 bytes",
        ));
    }
    Decimal::from_str_exact(text.as_ref())
        .map_err(|_| D::Error::custom("expected an exact base-10 decimal string"))
}

fn deserialize_bounded_realization_factor<'de, D>(
    deserializer: D,
) -> Result<RealizationFactor, D::Error>
where
    D: Deserializer<'de>,
{
    let val = deserialize_bounded_exact_decimal(deserializer)?;
    RealizationFactor::try_new(val).map_err(D::Error::custom)
}

fn deserialize_bounded_tax_rate<'de, D>(deserializer: D) -> Result<StatutoryTaxRate, D::Error>
where
    D: Deserializer<'de>,
{
    let val = deserialize_bounded_exact_decimal(deserializer)?;
    StatutoryTaxRate::try_new(val).map_err(D::Error::custom)
}

fn deserialize_bounded_liquidation_schedule<'de, D>(
    deserializer: D,
) -> Result<LiquidationRealizationSchedule, D::Error>
where
    D: Deserializer<'de>,
{
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct StrictLiquidationSchedule {
        #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
        cash_assets: RealizationFactor,
        #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
        receivables: RealizationFactor,
        #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
        inventories: RealizationFactor,
        #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
        other_current_assets: RealizationFactor,
        #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
        net_fixed_and_misc_tangible_assets: RealizationFactor,
        #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
        intangible_assets: RealizationFactor,
    }
    let raw = StrictLiquidationSchedule::deserialize(deserializer)?;
    Ok(LiquidationRealizationSchedule {
        cash_assets: raw.cash_assets,
        receivables: raw.receivables,
        inventories: raw.inventories,
        other_current_assets: raw.other_current_assets,
        net_fixed_and_misc_tangible_assets: raw.net_fixed_and_misc_tangible_assets,
        intangible_assets: raw.intangible_assets,
    })
}

#[derive(Debug, Clone, PartialEq, Eq)]
struct ExactRational {
    num: BigInt,
    den: BigInt,
}

impl ExactRational {
    fn from_decimal(value: Decimal) -> Self {
        Self::new_reduced(BigInt::from(value.mantissa()), pow10_bigint(value.scale()))
    }

    fn from_decimal_ratio(numerator: Decimal, denominator: Decimal) -> Option<Self> {
        if denominator.is_zero() {
            return None;
        }
        let n_scale = numerator.scale();
        let d_scale = denominator.scale();
        let mut num = BigInt::from(numerator.mantissa());
        let mut den = BigInt::from(denominator.mantissa());
        if d_scale > n_scale {
            num *= pow10_bigint(d_scale - n_scale);
        } else if n_scale > d_scale {
            den *= pow10_bigint(n_scale - d_scale);
        }
        Some(Self::new_reduced(num, den))
    }

    fn new_reduced(mut num: BigInt, mut den: BigInt) -> Self {
        debug_assert!(!den.is_zero());
        if den.is_negative() {
            num = -num;
            den = -den;
        }
        if num.is_zero() {
            return Self {
                num,
                den: BigInt::from(1u8),
            };
        }
        let g = num.abs().gcd(&den);
        Self {
            num: num / &g,
            den: den / g,
        }
    }

    fn zero() -> Self {
        Self {
            num: BigInt::zero(),
            den: BigInt::from(1u8),
        }
    }

    fn one() -> Self {
        Self {
            num: BigInt::from(1u8),
            den: BigInt::from(1u8),
        }
    }

    fn is_positive(&self) -> bool {
        self.num.is_positive()
    }

    fn add(&self, rhs: &Self) -> Self {
        Self::new_reduced(
            &self.num * &rhs.den + &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }

    fn sub(&self, rhs: &Self) -> Self {
        Self::new_reduced(
            &self.num * &rhs.den - &rhs.num * &self.den,
            &self.den * &rhs.den,
        )
    }

    fn mul(&self, rhs: &Self) -> Self {
        Self::new_reduced(&self.num * &rhs.num, &self.den * &rhs.den)
    }

    fn div(&self, rhs: &Self) -> Option<Self> {
        if rhs.num.is_zero() {
            return None;
        }
        Some(Self::new_reduced(
            &self.num * &rhs.den,
            &self.den * &rhs.num,
        ))
    }

    fn clamp_non_negative(&self) -> Self {
        if self.num.is_positive() {
            self.clone()
        } else {
            Self::zero()
        }
    }

    fn average(&self, rhs: &Self) -> Self {
        let sum = self.add(rhs);
        Self::new_reduced(sum.num, sum.den * BigInt::from(2u8))
    }

    fn to_rounded_decimal(&self) -> Option<Decimal> {
        if self.num.is_zero() {
            return Some(Decimal::ZERO);
        }
        let negative = self.num.is_negative();
        let abs_num = self.num.abs();
        let u96_max = BigInt::from((1u128 << 96) - 1);
        let (int_part, int_rem) = abs_num.div_rem(&self.den);
        if int_part > u96_max || (int_part == u96_max && !int_rem.is_zero()) {
            return None;
        }
        let abs_rat = Self {
            num: abs_num.clone(),
            den: self.den.clone(),
        };
        for scale in (0..=28u32).rev() {
            let scaled = &abs_num * pow10_bigint(scale);
            let (q, r) = scaled.div_rem(&self.den);
            let twice_r = &r << 1usize;
            let round_up = match twice_r.cmp(&self.den) {
                Ordering::Greater => true,
                Ordering::Equal => q.is_odd(),
                Ordering::Less => false,
            };
            let rounded_q = if round_up { q + 1u8 } else { q };
            if rounded_q <= u96_max {
                if scale < 28 {
                    let finer_scale = scale + 1;
                    let c_low_rat = Self::new_reduced(u96_max.clone(), pow10_bigint(finer_scale));
                    let c_high_rat = Self::new_reduced(rounded_q.clone(), pow10_bigint(scale));
                    if abs_rat >= c_low_rat && abs_rat <= c_high_rat {
                        let dist_low = abs_rat.sub(&c_low_rat);
                        let dist_high = c_high_rat.sub(&abs_rat);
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
}

impl Ord for ExactRational {
    fn cmp(&self, other: &Self) -> Ordering {
        (&self.num * &other.den).cmp(&(&other.num * &self.den))
    }
}

impl PartialOrd for ExactRational {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

fn bigint_to_signed_decimal(magnitude: &BigInt, scale: u32, negative: bool) -> Option<Decimal> {
    let mantissa_u128 = magnitude.to_u128()?;
    let mantissa = i128::try_from(mantissa_u128).ok()?;
    let signed = if negative { -mantissa } else { mantissa };
    Decimal::try_from_i128_with_scale(signed, scale)
        .ok()
        .map(|d| d.normalize())
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn exact_median(values: &[ExactRational]) -> Option<ExactRational> {
    if values.is_empty() {
        return None;
    }
    let mut sorted = values.to_vec();
    sorted.sort();
    let mid = sorted.len() / 2;
    if sorted.len() % 2 == 1 {
        Some(sorted[mid].clone())
    } else {
        Some(sorted[mid - 1].average(&sorted[mid]))
    }
}

/// Specification for [`OwnedRealEstateSeparation`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OwnedRealEstateSeparationSpec {
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub appraised_real_estate_value: NonNegativeMoney,
    /// Historical carrying value of the separated real estate already sitting
    /// inside `terminal_state.net_fixed_assets()`; validated against
    /// `net_fixed_assets()` on both going-concern and insolvent paths so
    /// liquidation never double-counts book PP&E.
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub book_carrying_value_in_net_fixed_assets: NonNegativeMoney,
    /// Market-equivalent annual rent deducted from operating earning power
    /// before capitalizing operating EV so rent-free operating margins and
    /// owned real estate are never double-counted (Geoff Gannon).
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub imputed_annual_rent: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
    pub real_estate_realization: RealizationFactor,
}

/// Validated Geoff Gannon owned-real-estate separation overlay preventing
/// double-counting of rent-free operating earnings and hidden land/store value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct OwnedRealEstateSeparation {
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    appraised_real_estate_value: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    book_carrying_value_in_net_fixed_assets: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    imputed_annual_rent: NonNegativeMoney,
    real_estate_realization: RealizationFactor,
}

impl OwnedRealEstateSeparation {
    /// Validate single-currency coherence for an owned-real-estate separation
    /// overlay.
    ///
    /// # Errors
    /// Returns [`MoneyError::CurrencyMismatch`] when currencies differ.
    pub fn try_new(spec: OwnedRealEstateSeparationSpec) -> Result<Self, MoneyError> {
        let expected = spec.appraised_real_estate_value.currency();
        ensure_same_currency(
            expected,
            spec.book_carrying_value_in_net_fixed_assets.currency(),
        )?;
        ensure_same_currency(expected, spec.imputed_annual_rent.currency())?;
        Ok(Self {
            appraised_real_estate_value: spec.appraised_real_estate_value,
            book_carrying_value_in_net_fixed_assets: spec.book_carrying_value_in_net_fixed_assets,
            imputed_annual_rent: spec.imputed_annual_rent,
            real_estate_realization: spec.real_estate_realization,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.appraised_real_estate_value.currency()
    }

    #[must_use]
    pub const fn appraised_real_estate_value(self) -> NonNegativeMoney {
        self.appraised_real_estate_value
    }

    #[must_use]
    pub const fn book_carrying_value_in_net_fixed_assets(self) -> NonNegativeMoney {
        self.book_carrying_value_in_net_fixed_assets
    }

    #[must_use]
    pub const fn imputed_annual_rent(self) -> NonNegativeMoney {
        self.imputed_annual_rent
    }

    #[must_use]
    pub const fn real_estate_realization(self) -> RealizationFactor {
        self.real_estate_realization
    }
}

impl<'de> Deserialize<'de> for OwnedRealEstateSeparation {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let spec = OwnedRealEstateSeparationSpec::deserialize(deserializer)?;
        Self::try_new(spec).map_err(D::Error::custom)
    }
}

/// How [`NormalizedMarginEnterpriseLens`] derives the normalized operating
/// margin multiplied by terminal sustainable revenue (Geoff Gannon's
/// normalized-margin-times-sales appraisal).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum NormalizedMarginSource {
    /// Exact median of `metric / revenue` across all positive-revenue
    /// completed periods in the trajectory.
    TrajectoryMedianMargin { metric: OperatingEarningPowerMetric },
    /// Explicit caller-supplied cycle-normalized operating margin (for example
    /// from a 10-year historical record) applied to terminal revenue.
    ExplicitNormalizedMargin {
        #[serde(
            serialize_with = "crate::exact_decimal::serialize",
            deserialize_with = "deserialize_bounded_exact_decimal"
        )]
        margin: Decimal,
    },
}

/// Named-field specification for [`NormalizedMarginEnterpriseLens`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NormalizedMarginEnterpriseLensSpec {
    pub margin_source: NormalizedMarginSource,
    /// Optional operating metric used to measure terminal-period margin when
    /// comparing terminal margin against the normalized margin for overearning
    /// detection.
    ///
    /// When `margin_source` is [`NormalizedMarginSource::TrajectoryMedianMargin`],
    /// `Some(metric)` overrides the terminal comparison metric and `None` falls
    /// back to the median metric. When `margin_source` is
    /// [`NormalizedMarginSource::ExplicitNormalizedMargin`], `Some(metric)`
    /// enables `terminal_to_normalized_margin_ratio` and `None` omits it.
    pub terminal_comparison_metric: Option<OperatingEarningPowerMetric>,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub enterprise_multiplier: Decimal,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub discount_factor_per_period: Decimal,
    #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
    pub operating_cash_to_revenue_ratio: RealizationFactor,
    #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
    pub surplus_cash_agency_haircut: RealizationFactor,
    #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
    pub non_operating_investment_realization: RealizationFactor,
    #[serde(deserialize_with = "deserialize_bounded_liquidation_schedule")]
    pub liquidation_schedule: LiquidationRealizationSchedule,
    pub terminal_floor_policy: TerminalFloorPolicy,
}

/// Geoff Gannon normalized-margin enterprise valuation lens protecting against
/// cyclical peak overearning and supporting explicit owned-real-estate
/// separation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct NormalizedMarginEnterpriseLens {
    margin_source: NormalizedMarginSource,
    terminal_comparison_metric: Option<OperatingEarningPowerMetric>,
    #[serde(with = "crate::exact_decimal")]
    enterprise_multiplier: Decimal,
    #[serde(with = "crate::exact_decimal")]
    discount_factor_per_period: Decimal,
    operating_cash_to_revenue_ratio: RealizationFactor,
    surplus_cash_agency_haircut: RealizationFactor,
    non_operating_investment_realization: RealizationFactor,
    liquidation_schedule: LiquidationRealizationSchedule,
    terminal_floor_policy: TerminalFloorPolicy,
}

impl NormalizedMarginEnterpriseLens {
    /// Construct a validated normalized-margin enterprise valuation lens.
    ///
    /// # Errors
    /// Returns [`crate::InvalidValuationLens`] if `enterprise_multiplier <= 0`
    /// or `discount_factor_per_period` falls outside `(0, 1]`.
    pub fn try_new(
        spec: NormalizedMarginEnterpriseLensSpec,
    ) -> Result<Self, crate::InvalidValuationLens> {
        if spec.enterprise_multiplier <= Decimal::ZERO {
            return Err(crate::InvalidValuationLens::NonPositiveMultiplier);
        }
        if spec.discount_factor_per_period <= Decimal::ZERO
            || spec.discount_factor_per_period > Decimal::ONE
        {
            return Err(crate::InvalidValuationLens::InvalidDiscountFactor);
        }
        let margin_source = match spec.margin_source {
            NormalizedMarginSource::TrajectoryMedianMargin { metric } => {
                NormalizedMarginSource::TrajectoryMedianMargin { metric }
            }
            NormalizedMarginSource::ExplicitNormalizedMargin { margin } => {
                NormalizedMarginSource::ExplicitNormalizedMargin {
                    margin: margin.normalize(),
                }
            }
        };
        Ok(Self {
            margin_source,
            terminal_comparison_metric: spec.terminal_comparison_metric,
            enterprise_multiplier: spec.enterprise_multiplier.normalize(),
            discount_factor_per_period: spec.discount_factor_per_period.normalize(),
            operating_cash_to_revenue_ratio: spec.operating_cash_to_revenue_ratio,
            surplus_cash_agency_haircut: spec.surplus_cash_agency_haircut,
            non_operating_investment_realization: spec.non_operating_investment_realization,
            liquidation_schedule: spec.liquidation_schedule,
            terminal_floor_policy: spec.terminal_floor_policy,
        })
    }

    #[must_use]
    pub const fn margin_source(self) -> NormalizedMarginSource {
        self.margin_source
    }

    #[must_use]
    pub const fn terminal_comparison_metric(self) -> Option<OperatingEarningPowerMetric> {
        self.terminal_comparison_metric
    }

    #[must_use]
    pub const fn enterprise_multiplier(self) -> Decimal {
        self.enterprise_multiplier
    }

    #[must_use]
    pub const fn discount_factor_per_period(self) -> Decimal {
        self.discount_factor_per_period
    }

    #[must_use]
    pub const fn operating_cash_to_revenue_ratio(self) -> RealizationFactor {
        self.operating_cash_to_revenue_ratio
    }

    #[must_use]
    pub const fn surplus_cash_agency_haircut(self) -> RealizationFactor {
        self.surplus_cash_agency_haircut
    }

    #[must_use]
    pub const fn non_operating_investment_realization(self) -> RealizationFactor {
        self.non_operating_investment_realization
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

impl<'de> Deserialize<'de> for NormalizedMarginEnterpriseLens {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let spec = NormalizedMarginEnterpriseLensSpec::deserialize(deserializer)?;
        Self::try_new(spec).map_err(D::Error::custom)
    }
}

/// Why a Gannon normalized-margin appraisal failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum GannonValuationError {
    #[error(
        "separated real-estate book value ({}) exceeds terminal net fixed assets ({})",
        book_value.amount(),
        net_fixed_assets.amount()
    )]
    RealEstateBookValueExceedsNetFixedAssets {
        book_value: NonNegativeMoney,
        net_fixed_assets: NonNegativeMoney,
    },
    #[error(
        "nonzero imputed annual rent requires an annual terminal reporting period ({period:?}, {duration_days} days)"
    )]
    NonAnnualPeriodForImputedRent {
        period: FiscalPeriod,
        duration_days: i64,
    },
    #[error("nonzero imputed annual rent requires at least one completed annual reporting period")]
    MissingAnnualPeriodForImputedRent,
    #[error(transparent)]
    Enterprise(#[from] EnterpriseValuationError),
    #[error(transparent)]
    Money(#[from] MoneyError),
}

/// Normalized-margin enterprise appraisal result for one [`FundamentalTrajectory`].
///
/// Going-concern earning-power fields (`normalized_operating_margin`,
/// `normalized_operating_earning_power`, `post_rent_operating_earning_power`,
/// `operating_enterprise_value`, `total_prior_claims`,
/// `enterprise_implied_terminal_equity`, and
/// `terminal_to_normalized_margin_ratio`) are `Some(...)` only when the
/// trajectory is [`TrajectoryStatus::GoingConcern`] and the lens evaluates
/// earning power; they are `None` on [`TrajectoryStatus::LiquidityInsolvency`]
/// or [`TerminalFloorPolicy::LiquidationFloorOnly`] paths.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct NormalizedMarginTrajectoryValuation {
    status: TrajectoryStatus,
    pv_common_cash_distributions: Money,
    normalized_operating_margin: Option<Decimal>,
    terminal_to_normalized_margin_ratio: Option<Decimal>,
    normalized_operating_earning_power: Option<Money>,
    post_rent_operating_earning_power: Option<Money>,
    operating_enterprise_value: Option<NonNegativeMoney>,
    realized_owned_real_estate: NonNegativeMoney,
    required_operating_cash: NonNegativeMoney,
    surplus_unrestricted_cash: NonNegativeMoney,
    realized_surplus_cash: NonNegativeMoney,
    realized_non_operating_investments: NonNegativeMoney,
    total_prior_claims: Option<NonNegativeMoney>,
    enterprise_implied_terminal_equity: Option<NonNegativeMoney>,
    adjusted_terminal_liquidating_value: Money,
    intrinsic_equity_value: NonNegativeMoney,
}

impl NormalizedMarginTrajectoryValuation {
    /// Evaluate `trajectory` under `lens` with optional
    /// [`TerminalStructureAdjustments`] and optional
    /// [`OwnedRealEstateSeparation`].
    ///
    /// # Errors
    /// Returns [`GannonValuationError`] on currency mismatch, contradictory
    /// claim or real-estate book-value overlays, liquidation error, or
    /// arithmetic overflow.
    pub fn evaluate(
        trajectory: &FundamentalTrajectory,
        lens: NormalizedMarginEnterpriseLens,
        adjustments: Option<TerminalStructureAdjustments>,
        real_estate: Option<OwnedRealEstateSeparation>,
    ) -> Result<Self, GannonValuationError> {
        let currency = trajectory.initial_state().currency();
        let adj = resolve_terminal_adjustments(currency, adjustments)?;
        let re = validate_owned_real_estate(trajectory, real_estate, currency)?;
        let (unrestricted_cash_rat, other_non_current_claims_rat) =
            validate_terminal_claim_placements_exact(trajectory, adj, currency)?;

        let (pv_dist_rat, mut discount_rat) =
            accumulate_discounted_distributions(trajectory, lens.discount_factor_per_period);
        let pv_distributions = Money::new(
            pv_dist_rat
                .to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })?,
            currency,
        );

        let needs_earning_power = matches!(trajectory.status(), TrajectoryStatus::GoingConcern)
            && !matches!(
                lens.terminal_floor_policy,
                TerminalFloorPolicy::LiquidationFloorOnly
            );

        if needs_earning_power && re.imputed_annual_rent.amount() > Decimal::ZERO {
            validate_annual_terminal_period_for_rent(trajectory)?;
        }

        let ep = if needs_earning_power {
            Some(compute_normalized_earning_power(
                trajectory, lens, re, currency,
            )?)
        } else {
            None
        };

        let term = compute_normalized_terminal_components(
            trajectory,
            lens,
            adj,
            re,
            &unrestricted_cash_rat,
            &other_non_current_claims_rat,
            ep.as_ref().map(|v| &v.operating_ev_rat),
            currency,
        )?;

        let terminal_equity_rat = match trajectory.status() {
            TrajectoryStatus::LiquidityInsolvency { .. } => {
                discount_rat = discount_rat.mul(&ExactRational::from_decimal(
                    lens.discount_factor_per_period,
                ));
                let failed_common_flow = trajectory
                    .settlement_net_common_cash_distribution()
                    .unwrap_or_else(|| Money::zero(currency));
                term.adjusted_liq_rat
                    .add(&ExactRational::from_decimal(failed_common_flow.amount()))
                    .clamp_non_negative()
            }
            TrajectoryStatus::GoingConcern => {
                let liq_equity_rat = term.adjusted_liq_rat.clamp_non_negative();
                match (
                    lens.terminal_floor_policy,
                    term.enterprise_implied_terminal_equity_rat.as_ref(),
                ) {
                    (TerminalFloorPolicy::LiquidationFloorOnly, _) | (_, None) => liq_equity_rat,
                    (TerminalFloorPolicy::EarningPowerOnly, Some(ep_eq)) => ep_eq.clone(),
                    (TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation, Some(ep_eq)) => {
                        if ep_eq >= &liq_equity_rat {
                            ep_eq.clone()
                        } else {
                            liq_equity_rat
                        }
                    }
                }
            }
        };

        let pv_terminal_rat = terminal_equity_rat.mul(&discount_rat);
        let total_value_rat = pv_dist_rat.add(&pv_terminal_rat);
        let total_value_amt = total_value_rat
            .to_rounded_decimal()
            .ok_or(MoneyError::Overflow { currency })?;
        let intrinsic_equity_value = clamp_non_negative(Money::new(total_value_amt, currency));

        Ok(Self {
            status: trajectory.status(),
            pv_common_cash_distributions: pv_distributions,
            normalized_operating_margin: ep.as_ref().and_then(|v| v.normalized_margin),
            terminal_to_normalized_margin_ratio: ep
                .as_ref()
                .and_then(|v| v.terminal_to_normalized_ratio),
            normalized_operating_earning_power: ep.as_ref().map(|v| v.normalized_power),
            post_rent_operating_earning_power: ep.as_ref().map(|v| v.post_rent_power),
            operating_enterprise_value: ep.as_ref().map(|v| v.operating_ev),
            realized_owned_real_estate: term.realized_owned_real_estate,
            required_operating_cash: term.required_operating_cash,
            surplus_unrestricted_cash: term.surplus_unrestricted_cash,
            realized_surplus_cash: term.realized_surplus_cash,
            realized_non_operating_investments: term.realized_non_operating_investments,
            total_prior_claims: term.total_prior_claims,
            enterprise_implied_terminal_equity: term.enterprise_implied_terminal_equity,
            adjusted_terminal_liquidating_value: term.adjusted_terminal_liquidating_value,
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
    pub const fn normalized_operating_margin(self) -> Option<Decimal> {
        self.normalized_operating_margin
    }

    #[must_use]
    pub const fn terminal_to_normalized_margin_ratio(self) -> Option<Decimal> {
        self.terminal_to_normalized_margin_ratio
    }

    #[must_use]
    pub const fn normalized_operating_earning_power(self) -> Option<Money> {
        self.normalized_operating_earning_power
    }

    #[must_use]
    pub const fn post_rent_operating_earning_power(self) -> Option<Money> {
        self.post_rent_operating_earning_power
    }

    #[must_use]
    pub const fn operating_enterprise_value(self) -> Option<NonNegativeMoney> {
        self.operating_enterprise_value
    }

    #[must_use]
    pub const fn realized_owned_real_estate(self) -> NonNegativeMoney {
        self.realized_owned_real_estate
    }

    #[must_use]
    pub const fn required_operating_cash(self) -> NonNegativeMoney {
        self.required_operating_cash
    }

    #[must_use]
    pub const fn surplus_unrestricted_cash(self) -> NonNegativeMoney {
        self.surplus_unrestricted_cash
    }

    #[must_use]
    pub const fn realized_surplus_cash(self) -> NonNegativeMoney {
        self.realized_surplus_cash
    }

    #[must_use]
    pub const fn realized_non_operating_investments(self) -> NonNegativeMoney {
        self.realized_non_operating_investments
    }

    #[must_use]
    pub const fn total_prior_claims(self) -> Option<NonNegativeMoney> {
        self.total_prior_claims
    }

    #[must_use]
    pub const fn enterprise_implied_terminal_equity(self) -> Option<NonNegativeMoney> {
        self.enterprise_implied_terminal_equity
    }

    #[must_use]
    pub const fn adjusted_terminal_liquidating_value(self) -> Money {
        self.adjusted_terminal_liquidating_value
    }

    #[must_use]
    pub const fn intrinsic_equity_value(self) -> NonNegativeMoney {
        self.intrinsic_equity_value
    }
}

struct NormalizedTerminalComponents {
    realized_owned_real_estate: NonNegativeMoney,
    required_operating_cash: NonNegativeMoney,
    surplus_unrestricted_cash: NonNegativeMoney,
    realized_surplus_cash: NonNegativeMoney,
    realized_non_operating_investments: NonNegativeMoney,
    total_prior_claims: Option<NonNegativeMoney>,
    enterprise_implied_terminal_equity: Option<NonNegativeMoney>,
    enterprise_implied_terminal_equity_rat: Option<ExactRational>,
    adjusted_liq_rat: ExactRational,
    adjusted_terminal_liquidating_value: Money,
}

fn rational_to_money(value: &ExactRational, currency: Currency) -> Result<Money, MoneyError> {
    Ok(Money::new(
        value
            .to_rounded_decimal()
            .ok_or(MoneyError::Overflow { currency })?,
        currency,
    ))
}

fn rational_to_non_negative_money(
    value: &ExactRational,
    currency: Currency,
) -> Result<NonNegativeMoney, MoneyError> {
    Ok(clamp_non_negative(rational_to_money(value, currency)?))
}

#[allow(clippy::too_many_arguments)]
fn compute_normalized_terminal_components(
    trajectory: &FundamentalTrajectory,
    lens: NormalizedMarginEnterpriseLens,
    adj: TerminalStructureAdjustments,
    re: OwnedRealEstateSeparation,
    unrestricted_cash_rat: &ExactRational,
    other_non_current_claims_rat: &ExactRational,
    operating_ev_rat: Option<&ExactRational>,
    currency: Currency,
) -> Result<NormalizedTerminalComponents, GannonValuationError> {
    let zero_nn = NonNegativeMoney::zero(currency);
    let terminal_revenue = trajectory
        .transitions()
        .last()
        .map_or(zero_nn, |step| step.proposal().revenue);
    let req_cash_rat = ExactRational::from_decimal(terminal_revenue.amount()).mul(
        &ExactRational::from_decimal(lens.operating_cash_to_revenue_ratio.get()),
    );
    let surplus_cash_rat = unrestricted_cash_rat
        .sub(&req_cash_rat)
        .clamp_non_negative();
    let realized_surplus_rat = surplus_cash_rat.mul(&ExactRational::from_decimal(
        lens.surplus_cash_agency_haircut.get(),
    ));
    let realized_non_op_rat = ExactRational::from_decimal(adj.non_operating_investments().amount())
        .mul(&ExactRational::from_decimal(
            lens.non_operating_investment_realization.get(),
        ));
    let realized_re_rat = ExactRational::from_decimal(re.appraised_real_estate_value.amount()).mul(
        &ExactRational::from_decimal(re.real_estate_realization.get()),
    );

    let incremental_prior_rat =
        ExactRational::from_decimal(adj.off_balance_sheet_lease_liabilities().amount())
            .add(&ExactRational::from_decimal(
                adj.off_balance_sheet_pension_liability().amount(),
            ))
            .add(&ExactRational::from_decimal(
                adj.cumulative_preferred_arrears().amount(),
            ));

    let (
        total_prior_claims,
        enterprise_implied_terminal_equity,
        enterprise_implied_terminal_equity_rat,
    ) = compute_enterprise_equity_claims(
        trajectory,
        other_non_current_claims_rat,
        &incremental_prior_rat,
        &realized_re_rat,
        &realized_surplus_rat,
        &realized_non_op_rat,
        operating_ev_rat,
        currency,
    )?;

    let adjusted_liq_rat = compute_exact_adjusted_liquidation(
        trajectory,
        lens.liquidation_schedule,
        adj,
        re,
        &realized_non_op_rat,
        &realized_re_rat,
        &incremental_prior_rat,
    );

    Ok(NormalizedTerminalComponents {
        realized_owned_real_estate: rational_to_non_negative_money(&realized_re_rat, currency)?,
        required_operating_cash: rational_to_non_negative_money(&req_cash_rat, currency)?,
        surplus_unrestricted_cash: rational_to_non_negative_money(&surplus_cash_rat, currency)?,
        realized_surplus_cash: rational_to_non_negative_money(&realized_surplus_rat, currency)?,
        realized_non_operating_investments: rational_to_non_negative_money(
            &realized_non_op_rat,
            currency,
        )?,
        total_prior_claims,
        enterprise_implied_terminal_equity,
        enterprise_implied_terminal_equity_rat,
        adjusted_terminal_liquidating_value: rational_to_money(&adjusted_liq_rat, currency)?,
        adjusted_liq_rat,
    })
}

fn compute_exact_adjusted_liquidation(
    trajectory: &FundamentalTrajectory,
    sched: LiquidationRealizationSchedule,
    adj: TerminalStructureAdjustments,
    re: OwnedRealEstateSeparation,
    realized_non_op_rat: &ExactRational,
    realized_re_rat: &ExactRational,
    incremental_prior_rat: &ExactRational,
) -> ExactRational {
    let floors = trajectory.terminal_state().asset_floors();
    let effective_cash_rat = if matches!(trajectory.status(), TrajectoryStatus::GoingConcern) {
        ExactRational::from_decimal(floors.cash_assets().amount()).sub(
            &ExactRational::from_decimal(adj.restricted_cash_encumbrance().amount()),
        )
    } else {
        ExactRational::from_decimal(floors.cash_assets().amount())
    };
    // Subtract separated real-estate carrying value before multiplying by the
    // PP&E realization factor so large equal/near-equal carrying values never
    // lose residual liquidation value to independent product rounding.
    let remaining_ppe_rat =
        ExactRational::from_decimal(floors.net_fixed_and_misc_tangible_assets().amount()).sub(
            &ExactRational::from_decimal(re.book_carrying_value_in_net_fixed_assets.amount()),
        );
    let weighted = |amt: NonNegativeMoney, factor: RealizationFactor| {
        ExactRational::from_decimal(amt.amount()).mul(&ExactRational::from_decimal(factor.get()))
    };
    effective_cash_rat
        .mul(&ExactRational::from_decimal(sched.cash_assets.get()))
        .add(&weighted(floors.receivables(), sched.receivables))
        .add(&weighted(floors.inventories(), sched.inventories))
        .add(&weighted(
            floors.other_current_assets(),
            sched.other_current_assets,
        ))
        .add(&remaining_ppe_rat.mul(&ExactRational::from_decimal(
            sched.net_fixed_and_misc_tangible_assets.get(),
        )))
        .add(&weighted(
            floors.intangible_assets(),
            sched.intangible_assets,
        ))
        .sub(&ExactRational::from_decimal(
            floors.total_prior_claims().amount(),
        ))
        .add(realized_non_op_rat)
        .add(realized_re_rat)
        .sub(incremental_prior_rat)
}

type EnterpriseEquityClaims = (
    Option<NonNegativeMoney>,
    Option<NonNegativeMoney>,
    Option<ExactRational>,
);

#[allow(clippy::too_many_arguments)]
fn compute_enterprise_equity_claims(
    trajectory: &FundamentalTrajectory,
    other_non_current_claims_rat: &ExactRational,
    incremental_prior_rat: &ExactRational,
    realized_re_rat: &ExactRational,
    realized_surplus_rat: &ExactRational,
    realized_non_op_rat: &ExactRational,
    operating_ev_rat: Option<&ExactRational>,
    currency: Currency,
) -> Result<EnterpriseEquityClaims, MoneyError> {
    let Some(op_ev_rat) = operating_ev_rat else {
        return Ok((None, None, None));
    };
    let terminal_state = trajectory.terminal_state();
    let total_prior_rat = ExactRational::from_decimal(terminal_state.short_term_debt().amount())
        .add(&ExactRational::from_decimal(
            terminal_state.long_term_debt().amount(),
        ))
        .add(&ExactRational::from_decimal(
            terminal_state.prior_equity_claims().amount(),
        ))
        .add(other_non_current_claims_rat)
        .add(incremental_prior_rat);
    let total_prior = rational_to_non_negative_money(&total_prior_rat, currency)?;
    let implied_rat = op_ev_rat
        .add(realized_re_rat)
        .add(realized_surplus_rat)
        .add(realized_non_op_rat)
        .sub(&total_prior_rat)
        .clamp_non_negative();
    let implied = rational_to_non_negative_money(&implied_rat, currency)?;
    Ok((Some(total_prior), Some(implied), Some(implied_rat)))
}

fn validate_terminal_claim_placements_exact(
    trajectory: &FundamentalTrajectory,
    adj: TerminalStructureAdjustments,
    currency: Currency,
) -> Result<(ExactRational, ExactRational), EnterpriseValuationError> {
    let terminal_state = trajectory.terminal_state();
    let is_going_concern = matches!(trajectory.status(), TrajectoryStatus::GoingConcern);

    let pre_settlement_debt_rat = match trajectory.status() {
        TrajectoryStatus::GoingConcern => {
            ExactRational::from_decimal(terminal_state.short_term_debt().amount()).add(
                &ExactRational::from_decimal(terminal_state.long_term_debt().amount()),
            )
        }
        TrajectoryStatus::LiquidityInsolvency { cash_shortfall, .. } => {
            ExactRational::from_decimal(terminal_state.short_term_debt().amount())
                .add(&ExactRational::from_decimal(
                    terminal_state.long_term_debt().amount(),
                ))
                .sub(&ExactRational::from_decimal(cash_shortfall.amount()))
                .clamp_non_negative()
        }
    };
    let claimed_financial_debt_rat =
        ExactRational::from_decimal(adj.covered_financial_debt().amount()).add(
            &ExactRational::from_decimal(adj.financial_debt_lease_liabilities().amount()),
        );
    if claimed_financial_debt_rat > pre_settlement_debt_rat {
        return Err(EnterpriseValuationError::FinancialDebtClaimsExceedBalance {
            claimed: rational_to_non_negative_money(&claimed_financial_debt_rat, currency)?,
            financial_debt: rational_to_non_negative_money(&pre_settlement_debt_rat, currency)?,
        });
    }

    if adj.covered_prior_equity_claims().amount() > terminal_state.prior_equity_claims().amount() {
        return Err(EnterpriseValuationError::PriorEquityClaimsExceedBalance {
            claimed: adj.covered_prior_equity_claims(),
            prior_equity_claims: terminal_state.prior_equity_claims(),
        });
    }

    let other_nc_claims_rat =
        ExactRational::from_decimal(adj.other_non_current_lease_liabilities().amount()).add(
            &ExactRational::from_decimal(adj.other_non_current_pension_liability().amount()),
        );
    if other_nc_claims_rat
        > ExactRational::from_decimal(terminal_state.other_non_current_liabilities().amount())
    {
        return Err(
            EnterpriseValuationError::OtherNonCurrentClaimsExceedBalance {
                claimed: rational_to_non_negative_money(&other_nc_claims_rat, currency)?,
                other_non_current_liabilities: terminal_state.other_non_current_liabilities(),
            },
        );
    }

    let unrestricted_cash_rat = if is_going_concern {
        if adj.restricted_cash_encumbrance().amount() > terminal_state.cash_assets().amount() {
            return Err(EnterpriseValuationError::RestrictedCashExceedsTotalCash {
                restricted: adj.restricted_cash_encumbrance(),
                total_cash: terminal_state.cash_assets(),
            });
        }
        ExactRational::from_decimal(terminal_state.cash_assets().amount()).sub(
            &ExactRational::from_decimal(adj.restricted_cash_encumbrance().amount()),
        )
    } else if adj.restricted_cash_encumbrance().amount() > Decimal::ZERO {
        return Err(
            EnterpriseValuationError::RestrictedCashIncompatibleWithInsolvencySettlement {
                restricted: adj.restricted_cash_encumbrance(),
            },
        );
    } else {
        ExactRational::zero()
    };

    Ok((unrestricted_cash_rat, other_nc_claims_rat))
}

fn validate_annual_terminal_period_for_rent(
    trajectory: &FundamentalTrajectory,
) -> Result<(), GannonValuationError> {
    let Some(last) = trajectory.transitions().last() else {
        return Err(GannonValuationError::MissingAnnualPeriodForImputedRent);
    };
    if let Err(CapitalDisciplineError::NonAnnualPeriod {
        period,
        duration_days,
    }) = validate_annual_period(last.period())
    {
        return Err(GannonValuationError::NonAnnualPeriodForImputedRent {
            period,
            duration_days,
        });
    }
    Ok(())
}

fn validate_owned_real_estate(
    trajectory: &FundamentalTrajectory,
    real_estate: Option<OwnedRealEstateSeparation>,
    currency: Currency,
) -> Result<OwnedRealEstateSeparation, GannonValuationError> {
    let zero_nn = NonNegativeMoney::zero(currency);
    match real_estate {
        None => Ok(OwnedRealEstateSeparation {
            appraised_real_estate_value: zero_nn,
            book_carrying_value_in_net_fixed_assets: zero_nn,
            imputed_annual_rent: zero_nn,
            real_estate_realization: RealizationFactor::ZERO,
        }),
        Some(re) => {
            ensure_same_currency(currency, re.currency())?;
            let net_ppe = trajectory.terminal_state().net_fixed_assets();
            if re.book_carrying_value_in_net_fixed_assets.amount() > net_ppe.amount() {
                return Err(
                    GannonValuationError::RealEstateBookValueExceedsNetFixedAssets {
                        book_value: re.book_carrying_value_in_net_fixed_assets,
                        net_fixed_assets: net_ppe,
                    },
                );
            }
            Ok(re)
        }
    }
}

fn accumulate_discounted_distributions(
    trajectory: &FundamentalTrajectory,
    discount_factor: Decimal,
) -> (ExactRational, ExactRational) {
    let step_rat = ExactRational::from_decimal(discount_factor);
    let mut discount_rat = ExactRational::one();
    let mut pv_dist_rat = ExactRational::zero();
    for transition in trajectory.transitions() {
        discount_rat = discount_rat.mul(&step_rat);
        let dist_rat =
            ExactRational::from_decimal(transition.net_common_cash_distribution().amount());
        pv_dist_rat = pv_dist_rat.add(&dist_rat.mul(&discount_rat));
    }
    (pv_dist_rat, discount_rat)
}

struct NormalizedEarningPowerValues {
    normalized_margin: Option<Decimal>,
    terminal_to_normalized_ratio: Option<Decimal>,
    normalized_power: Money,
    post_rent_power: Money,
    operating_ev: NonNegativeMoney,
    operating_ev_rat: ExactRational,
}

fn compute_normalized_earning_power(
    trajectory: &FundamentalTrajectory,
    lens: NormalizedMarginEnterpriseLens,
    re: OwnedRealEstateSeparation,
    currency: Currency,
) -> Result<NormalizedEarningPowerValues, MoneyError> {
    let transitions = trajectory.transitions();
    let terminal_revenue = transitions.last().map_or_else(
        || NonNegativeMoney::zero(currency),
        |s| s.proposal().revenue,
    );

    let (margin_rat_opt, comparison_metric) = match lens.margin_source {
        NormalizedMarginSource::TrajectoryMedianMargin { metric } => {
            let mut margins = Vec::with_capacity(transitions.len());
            for step in transitions {
                let rev = step.proposal().revenue.amount();
                if rev > Decimal::ZERO {
                    let flow = metric.select(step)?.amount();
                    if let Some(r) = ExactRational::from_decimal_ratio(flow, rev) {
                        margins.push(r);
                    }
                }
            }
            (
                exact_median(&margins),
                Some(lens.terminal_comparison_metric.unwrap_or(metric)),
            )
        }
        NormalizedMarginSource::ExplicitNormalizedMargin { margin } => (
            Some(ExactRational::from_decimal(margin)),
            lens.terminal_comparison_metric,
        ),
    };

    let (normalized_margin, normalized_power_rat, terminal_to_normalized_ratio) =
        if let Some(m_rat) = margin_rat_opt {
            let m_dec = m_rat
                .to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })?;
            let power_rat = ExactRational::from_decimal(terminal_revenue.amount()).mul(&m_rat);
            let overearning = if m_rat.is_positive() && terminal_revenue.amount() > Decimal::ZERO {
                if let (Some(metric), Some(last_step)) = (comparison_metric, transitions.last()) {
                    let term_flow = metric.select(last_step)?.amount();
                    let term_margin =
                        ExactRational::from_decimal_ratio(term_flow, terminal_revenue.amount())
                            .ok_or(MoneyError::Overflow { currency })?;
                    Some(
                        term_margin
                            .div(&m_rat)
                            .and_then(|r| r.to_rounded_decimal())
                            .ok_or(MoneyError::Overflow { currency })?,
                    )
                } else {
                    None
                }
            } else {
                None
            };
            (Some(m_dec), power_rat, overearning)
        } else {
            (None, ExactRational::zero(), None)
        };

    let normalized_power = rational_to_money(&normalized_power_rat, currency)?;
    let post_rent_rat = normalized_power_rat.sub(&ExactRational::from_decimal(
        re.imputed_annual_rent.amount(),
    ));
    let post_rent_power = rational_to_money(&post_rent_rat, currency)?;
    let operating_ev_rat = if post_rent_rat.is_positive() {
        post_rent_rat.mul(&ExactRational::from_decimal(lens.enterprise_multiplier))
    } else {
        ExactRational::zero()
    };
    let operating_ev = rational_to_non_negative_money(&operating_ev_rat, currency)?;

    Ok(NormalizedEarningPowerValues {
        normalized_margin,
        terminal_to_normalized_ratio,
        normalized_power,
        post_rent_power,
        operating_ev,
        operating_ev_rat,
    })
}

/// Named-field specification for [`BankFranchiseValuationLens`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BankFranchiseValuationLensSpec {
    pub rate_regime: BankRateRegimeSpec,
    #[serde(deserialize_with = "deserialize_bounded_tax_rate")]
    pub effective_tax_rate: StatutoryTaxRate,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub franchise_earnings_multiple: Decimal,
    /// Required tangible-common-equity-to-tangible-assets ratio (`0..=1`).
    /// Capital above this target is credited at `excess_capital_realization`;
    /// any deficit below this target is deducted at 100% dollar-for-dollar.
    #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
    pub target_tce_to_tangible_assets: RealizationFactor,
    #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
    pub excess_capital_realization: RealizationFactor,
}

/// Geoff Gannon bank-franchise intrinsic valuation lens (Frost / Commerce
/// Bancshares framework): cyclically adjusted deposit-franchise after-tax
/// earning power plus agency-discounted excess capital (or 100% deduction for
/// regulatory capital deficits).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BankFranchiseValuationLens {
    rate_regime: BankRateRegimeSpec,
    effective_tax_rate: StatutoryTaxRate,
    #[serde(with = "crate::exact_decimal")]
    franchise_earnings_multiple: Decimal,
    target_tce_to_tangible_assets: RealizationFactor,
    excess_capital_realization: RealizationFactor,
}

impl BankFranchiseValuationLens {
    /// Construct a validated bank-franchise valuation lens.
    ///
    /// # Errors
    /// Returns [`crate::InvalidValuationLens::NonPositiveMultiplier`] if
    /// `franchise_earnings_multiple <= 0`.
    pub fn try_new(
        spec: BankFranchiseValuationLensSpec,
    ) -> Result<Self, crate::InvalidValuationLens> {
        if spec.franchise_earnings_multiple <= Decimal::ZERO {
            return Err(crate::InvalidValuationLens::NonPositiveMultiplier);
        }
        Ok(Self {
            rate_regime: spec.rate_regime,
            effective_tax_rate: spec.effective_tax_rate,
            franchise_earnings_multiple: spec.franchise_earnings_multiple.normalize(),
            target_tce_to_tangible_assets: spec.target_tce_to_tangible_assets,
            excess_capital_realization: spec.excess_capital_realization,
        })
    }

    #[must_use]
    pub const fn rate_regime(self) -> BankRateRegimeSpec {
        self.rate_regime
    }

    #[must_use]
    pub const fn effective_tax_rate(self) -> StatutoryTaxRate {
        self.effective_tax_rate
    }

    #[must_use]
    pub const fn franchise_earnings_multiple(self) -> Decimal {
        self.franchise_earnings_multiple
    }

    #[must_use]
    pub const fn target_tce_to_tangible_assets(self) -> RealizationFactor {
        self.target_tce_to_tangible_assets
    }

    #[must_use]
    pub const fn excess_capital_realization(self) -> RealizationFactor {
        self.excess_capital_realization
    }
}

impl<'de> Deserialize<'de> for BankFranchiseValuationLens {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let spec = BankFranchiseValuationLensSpec::deserialize(deserializer)?;
        Self::try_new(spec).map_err(D::Error::custom)
    }
}

/// Price-free bank-franchise intrinsic valuation produced by
/// [`BankFranchiseValuationLens`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BankFranchiseValuation {
    currency: Currency,
    normalized_earning_power: BankNormalizedEarningPower,
    normalized_after_tax_earnings: Money,
    required_tangible_equity: NonNegativeMoney,
    capital_surplus_or_deficit: Money,
    capital_adjustment: Money,
    franchise_earning_power_value: NonNegativeMoney,
    intrinsic_equity_value: NonNegativeMoney,
}

impl BankFranchiseValuation {
    /// Appraise `snapshot` and `earning_base` under `lens`.
    ///
    /// Positive pre-tax earnings are taxed at `effective_tax_rate`; non-positive
    /// pre-tax earnings receive zero franchise value without fabricating a
    /// phantom tax credit.
    ///
    /// # Errors
    /// Returns [`InvalidBankNormalizedEarningPower`] if the bank earning base
    /// violates snapshot invariants or arithmetic overflows.
    pub fn evaluate(
        snapshot: &BankFundamentalSnapshot,
        earning_base: BankBalanceSheetEarningBase,
        lens: BankFranchiseValuationLens,
    ) -> Result<Self, InvalidBankNormalizedEarningPower> {
        let currency = snapshot.currency();
        let norm = BankNormalizedEarningPower::try_new(snapshot, earning_base, lens.rate_regime)?;
        let pre_tax_rat = ExactRational::from_decimal(norm.normalized_pre_tax_earnings().amount());
        let after_tax_rat = if pre_tax_rat.is_positive() {
            let retention = ExactRational::one()
                .sub(&ExactRational::from_decimal(lens.effective_tax_rate.get()));
            pre_tax_rat.mul(&retention)
        } else {
            pre_tax_rat
        };
        let franchise_rat = if after_tax_rat.is_positive() {
            after_tax_rat.mul(&ExactRational::from_decimal(
                lens.franchise_earnings_multiple,
            ))
        } else {
            ExactRational::zero()
        };

        let required_tce_rat = ExactRational::from_decimal(snapshot.tangible_assets().amount())
            .mul(&ExactRational::from_decimal(
                lens.target_tce_to_tangible_assets.get(),
            ));
        let surplus_rat = ExactRational::from_decimal(snapshot.tangible_common_equity().amount())
            .sub(&required_tce_rat);
        let capital_adj_rat = if surplus_rat.is_positive() {
            surplus_rat.mul(&ExactRational::from_decimal(
                lens.excess_capital_realization.get(),
            ))
        } else {
            surplus_rat.clone()
        };
        let intrinsic_rat = franchise_rat.add(&capital_adj_rat);

        let normalized_after_tax_earnings = Money::new(
            after_tax_rat
                .to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })?,
            currency,
        );
        let required_tangible_equity = clamp_non_negative(Money::new(
            required_tce_rat
                .to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })?,
            currency,
        ));
        let capital_surplus_or_deficit = Money::new(
            surplus_rat
                .to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })?,
            currency,
        );
        let capital_adjustment = Money::new(
            capital_adj_rat
                .to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })?,
            currency,
        );
        let franchise_earning_power_value = clamp_non_negative(Money::new(
            franchise_rat
                .to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })?,
            currency,
        ));
        let intrinsic_equity_value = clamp_non_negative(Money::new(
            intrinsic_rat
                .to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })?,
            currency,
        ));

        Ok(Self {
            currency,
            normalized_earning_power: norm,
            normalized_after_tax_earnings,
            required_tangible_equity,
            capital_surplus_or_deficit,
            capital_adjustment,
            franchise_earning_power_value,
            intrinsic_equity_value,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn normalized_earning_power(self) -> BankNormalizedEarningPower {
        self.normalized_earning_power
    }

    #[must_use]
    pub const fn normalized_after_tax_earnings(self) -> Money {
        self.normalized_after_tax_earnings
    }

    #[must_use]
    pub const fn required_tangible_equity(self) -> NonNegativeMoney {
        self.required_tangible_equity
    }

    #[must_use]
    pub const fn capital_surplus_or_deficit(self) -> Money {
        self.capital_surplus_or_deficit
    }

    #[must_use]
    pub const fn capital_adjustment(self) -> Money {
        self.capital_adjustment
    }

    #[must_use]
    pub const fn franchise_earning_power_value(self) -> NonNegativeMoney {
        self.franchise_earning_power_value
    }

    #[must_use]
    pub const fn intrinsic_equity_value(self) -> NonNegativeMoney {
        self.intrinsic_equity_value
    }
}

/// Named-field specification for [`InsurerTwoBucketValuationLens`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct InsurerTwoBucketValuationLensSpec {
    pub two_bucket: InsurerTwoBucketSpec,
    #[serde(deserialize_with = "deserialize_bounded_tax_rate")]
    pub effective_tax_rate: StatutoryTaxRate,
    #[serde(
        serialize_with = "crate::exact_decimal::serialize",
        deserialize_with = "deserialize_bounded_exact_decimal"
    )]
    pub earnings_multiple: Decimal,
    #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
    pub tangible_equity_floor_weight: RealizationFactor,
    pub terminal_floor_policy: TerminalFloorPolicy,
}

/// Geoff Gannon two-bucket insurer valuation lens (Gainsco / Berkshire
/// framework) combining normalized underwriting and float-investment earning
/// power with a tangible-equity floor while surfacing accident-year vs.
/// calendar-year combined ratios.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct InsurerTwoBucketValuationLens {
    two_bucket: InsurerTwoBucketSpec,
    effective_tax_rate: StatutoryTaxRate,
    #[serde(with = "crate::exact_decimal")]
    earnings_multiple: Decimal,
    tangible_equity_floor_weight: RealizationFactor,
    terminal_floor_policy: TerminalFloorPolicy,
}

impl InsurerTwoBucketValuationLens {
    /// Construct a validated two-bucket insurer valuation lens.
    ///
    /// # Errors
    /// Returns [`crate::InvalidValuationLens::NonPositiveMultiplier`] if
    /// `earnings_multiple <= 0`.
    pub fn try_new(
        spec: InsurerTwoBucketValuationLensSpec,
    ) -> Result<Self, crate::InvalidValuationLens> {
        if spec.earnings_multiple <= Decimal::ZERO {
            return Err(crate::InvalidValuationLens::NonPositiveMultiplier);
        }
        Ok(Self {
            two_bucket: spec.two_bucket,
            effective_tax_rate: spec.effective_tax_rate,
            earnings_multiple: spec.earnings_multiple.normalize(),
            tangible_equity_floor_weight: spec.tangible_equity_floor_weight,
            terminal_floor_policy: spec.terminal_floor_policy,
        })
    }

    #[must_use]
    pub const fn two_bucket(self) -> InsurerTwoBucketSpec {
        self.two_bucket
    }

    #[must_use]
    pub const fn effective_tax_rate(self) -> StatutoryTaxRate {
        self.effective_tax_rate
    }

    #[must_use]
    pub const fn earnings_multiple(self) -> Decimal {
        self.earnings_multiple
    }

    #[must_use]
    pub const fn tangible_equity_floor_weight(self) -> RealizationFactor {
        self.tangible_equity_floor_weight
    }

    #[must_use]
    pub const fn terminal_floor_policy(self) -> TerminalFloorPolicy {
        self.terminal_floor_policy
    }
}

impl<'de> Deserialize<'de> for InsurerTwoBucketValuationLens {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let spec = InsurerTwoBucketValuationLensSpec::deserialize(deserializer)?;
        Self::try_new(spec).map_err(D::Error::custom)
    }
}

/// Price-free two-bucket insurer intrinsic valuation produced by
/// [`InsurerTwoBucketValuationLens`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct InsurerTwoBucketValuation {
    currency: Currency,
    calendar_combined_ratio: Option<Decimal>,
    accident_year_combined_ratio: Option<Decimal>,
    normalized_earning_power: Option<InsurerNormalizedEarningPower>,
    normalized_after_tax_earnings: Option<Money>,
    earning_power_equity_value: Option<NonNegativeMoney>,
    tangible_equity_floor: NonNegativeMoney,
    intrinsic_equity_value: NonNegativeMoney,
}

impl InsurerTwoBucketValuation {
    /// Appraise `snapshot` and `tangible_common_equity` under `lens`.
    ///
    /// Earning-power normalization and multiple capitalization are skipped
    /// when `terminal_floor_policy` is [`TerminalFloorPolicy::LiquidationFloorOnly`].
    ///
    /// # Errors
    /// Returns [`InvalidInsurerNormalizedEarningPower`] on currency mismatch or
    /// arithmetic overflow/inexactness.
    pub fn evaluate(
        snapshot: &InsurerFundamentalSnapshot,
        tangible_common_equity: Money,
        lens: InsurerTwoBucketValuationLens,
    ) -> Result<Self, InvalidInsurerNormalizedEarningPower> {
        let currency = snapshot.currency();
        ensure_same_currency(currency, tangible_common_equity.currency())?;
        let calendar_combined_ratio = if snapshot.earned_premiums().amount().is_zero() {
            None
        } else {
            Some(
                ExactRational::from_decimal_ratio(
                    snapshot.total_underwriting_outflow().amount(),
                    snapshot.earned_premiums().amount(),
                )
                .and_then(|r| r.to_rounded_decimal())
                .ok_or(MoneyError::Overflow { currency })?,
            )
        };
        let accident_year_combined_ratio = snapshot.accident_year_combined_ratio()?;

        let floor_rat = if tangible_common_equity.amount() > Decimal::ZERO {
            ExactRational::from_decimal(tangible_common_equity.amount()).mul(
                &ExactRational::from_decimal(lens.tangible_equity_floor_weight.get()),
            )
        } else {
            ExactRational::zero()
        };
        let tangible_equity_floor = clamp_non_negative(Money::new(
            floor_rat
                .to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })?,
            currency,
        ));

        let (normalized_earning_power, normalized_after_tax_earnings, earning_power_equity_value) =
            if matches!(
                lens.terminal_floor_policy,
                TerminalFloorPolicy::LiquidationFloorOnly
            ) {
                (None, None, None)
            } else {
                let norm = InsurerNormalizedEarningPower::try_new(
                    snapshot,
                    tangible_common_equity,
                    lens.two_bucket,
                )?;
                let pre_tax_rat =
                    ExactRational::from_decimal(norm.normalized_pre_tax_earnings().amount());
                let after_tax_rat = if pre_tax_rat.is_positive() {
                    let retention = ExactRational::one()
                        .sub(&ExactRational::from_decimal(lens.effective_tax_rate.get()));
                    pre_tax_rat.mul(&retention)
                } else {
                    pre_tax_rat
                };
                let ep_rat = if after_tax_rat.is_positive() {
                    after_tax_rat.mul(&ExactRational::from_decimal(lens.earnings_multiple))
                } else {
                    ExactRational::zero()
                };
                let after_tax_money = Money::new(
                    after_tax_rat
                        .to_rounded_decimal()
                        .ok_or(MoneyError::Overflow { currency })?,
                    currency,
                );
                let ep_val = clamp_non_negative(Money::new(
                    ep_rat
                        .to_rounded_decimal()
                        .ok_or(MoneyError::Overflow { currency })?,
                    currency,
                ));
                (Some(norm), Some(after_tax_money), Some(ep_val))
            };

        let intrinsic_equity_value = match (lens.terminal_floor_policy, earning_power_equity_value)
        {
            (TerminalFloorPolicy::LiquidationFloorOnly, _) | (_, None) => tangible_equity_floor,
            (TerminalFloorPolicy::EarningPowerOnly, Some(ep_val)) => ep_val,
            (TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation, Some(ep_val)) => {
                if ep_val.amount() >= tangible_equity_floor.amount() {
                    ep_val
                } else {
                    tangible_equity_floor
                }
            }
        };

        Ok(Self {
            currency,
            calendar_combined_ratio,
            accident_year_combined_ratio,
            normalized_earning_power,
            normalized_after_tax_earnings,
            earning_power_equity_value,
            tangible_equity_floor,
            intrinsic_equity_value,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn calendar_combined_ratio(self) -> Option<Decimal> {
        self.calendar_combined_ratio
    }

    #[must_use]
    pub const fn accident_year_combined_ratio(self) -> Option<Decimal> {
        self.accident_year_combined_ratio
    }

    #[must_use]
    pub const fn normalized_earning_power(self) -> Option<InsurerNormalizedEarningPower> {
        self.normalized_earning_power
    }

    #[must_use]
    pub const fn normalized_after_tax_earnings(self) -> Option<Money> {
        self.normalized_after_tax_earnings
    }

    #[must_use]
    pub const fn earning_power_equity_value(self) -> Option<NonNegativeMoney> {
        self.earning_power_equity_value
    }

    #[must_use]
    pub const fn tangible_equity_floor(self) -> NonNegativeMoney {
        self.tangible_equity_floor
    }

    #[must_use]
    pub const fn intrinsic_equity_value(self) -> NonNegativeMoney {
        self.intrinsic_equity_value
    }
}

/// Why annual capital-allocation or cannibalism diagnostics failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum CapitalAllocationError {
    #[error(
        "capital-allocation summary requires first period to immediately follow initial state ({initial_as_of} vs {first_period:?})"
    )]
    InitialStateGap {
        initial_as_of: CivilDate,
        first_period: FiscalPeriod,
    },
    #[error(
        "capital-allocation summary requires contiguous annual periods without missing years ({previous:?} vs {next:?})"
    )]
    NonContiguousPeriods {
        previous: FiscalPeriod,
        next: FiscalPeriod,
    },
    #[error(transparent)]
    Discipline(#[from] CapitalDisciplineError),
    #[error(transparent)]
    NetNet(#[from] InvalidNetNetAssessment),
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

/// Geoff Gannon share-count cannibalism, cash-conversion, payout-discipline,
/// and terminal net-net burn-runway summary for one contiguous annual
/// [`FundamentalTrajectory`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct TrajectoryCapitalAllocationSummary {
    status: TrajectoryStatus,
    completed_periods: usize,
    share_observation_periods: usize,
    currency: Currency,
    cumulative_recurring_ebit: Money,
    cumulative_organic_fcf: Money,
    completed_common_capital_returned: Money,
    cumulative_common_capital_returned: Money,
    is_net_cannibal: bool,
    cumulative_share_count_change_ratio: Option<Decimal>,
    share_shrinking_periods: usize,
    share_shrinking_consistency: Option<Decimal>,
    terminal_ncav: Money,
    terminal_burn_runway: Option<NetNetBurnRunway>,
}

impl TrajectoryCapitalAllocationSummary {
    /// Summarize share cannibalism, cash conversion, capital return, and
    /// terminal net-net burn runway over a contiguous annual `trajectory`.
    ///
    /// Share-count diagnostics (`share_observation_periods`,
    /// `share_shrinking_periods`, `share_shrinking_consistency`,
    /// `is_net_cannibal`, `cumulative_share_count_change_ratio`) and
    /// `cumulative_common_capital_returned` span the full trajectory window
    /// from `initial_state()` through `terminal_state()`, including any
    /// executed insolvency settlement distribution and share movement so
    /// consistent cannibalism always implies net cannibalism.
    ///
    /// # Errors
    /// Returns [`CapitalAllocationError`] if the first period does not
    /// immediately follow `initial_state().as_of()`, if any completed or failed
    /// period is non-annual or non-contiguous, or if exact cumulative arithmetic
    /// overflows.
    pub fn from_trajectory(
        trajectory: &FundamentalTrajectory,
    ) -> Result<Self, CapitalAllocationError> {
        let currency = trajectory.initial_state().currency();
        let transitions = trajectory.transitions();
        validate_contiguous_annual_trajectory(trajectory)?;

        let mut ebit_terms = Vec::with_capacity(transitions.len());
        let mut organic_fcf_terms = Vec::with_capacity(transitions.len() * 2);
        let mut completed_cap_return_terms = Vec::with_capacity(transitions.len() * 2);
        let mut share_shrinking_periods = 0_usize;

        for step in transitions {
            if step.ending().outstanding_shares().quantity().amount()
                < step.beginning().outstanding_shares().quantity().amount()
            {
                share_shrinking_periods += 1;
            }
            ebit_terms.push(step.recurring_ebit().amount());
            organic_fcf_terms.push(step.cash_bridge().operating().amount());
            organic_fcf_terms.push(-step.proposal().capital_expenditures.amount());
            completed_cap_return_terms.push(step.proposal().common_dividends_paid.amount());
            completed_cap_return_terms.push(-step.proposal().net_common_equity_issuance.amount());
        }

        let is_insolvent = matches!(
            trajectory.status(),
            TrajectoryStatus::LiquidityInsolvency { .. }
        );
        let share_observation_periods = transitions.len() + usize::from(is_insolvent);

        let init_shares = trajectory
            .initial_state()
            .outstanding_shares()
            .quantity()
            .amount();
        let term_shares = trajectory
            .terminal_state()
            .outstanding_shares()
            .quantity()
            .amount();
        if is_insolvent {
            let pre_settlement_shares = transitions
                .last()
                .map_or(trajectory.initial_state(), |t| t.ending())
                .outstanding_shares()
                .quantity()
                .amount();
            if term_shares < pre_settlement_shares {
                share_shrinking_periods += 1;
            }
        }

        let cumulative_recurring_ebit = sum_decimals_money(&ebit_terms, currency)?;
        let cumulative_organic_fcf = sum_decimals_money(&organic_fcf_terms, currency)?;
        let completed_common_capital_returned =
            sum_decimals_money(&completed_cap_return_terms, currency)?;
        if let Some(settlement_flow) = trajectory.settlement_net_common_cash_distribution() {
            completed_cap_return_terms.push(settlement_flow.amount());
        }
        let cumulative_common_capital_returned =
            sum_decimals_money(&completed_cap_return_terms, currency)?;

        let is_net_cannibal = term_shares < init_shares;
        let cumulative_share_count_change_ratio = if init_shares.is_zero() {
            None
        } else {
            let diff = ExactRational::from_decimal(term_shares)
                .sub(&ExactRational::from_decimal(init_shares));
            Some(
                diff.div(&ExactRational::from_decimal(init_shares))
                    .and_then(|r| r.to_rounded_decimal())
                    .ok_or(MoneyError::Overflow { currency })?,
            )
        };

        let share_shrinking_consistency = if share_observation_periods == 0 {
            None
        } else {
            Some(
                ExactRational::new_reduced(
                    BigInt::from(share_shrinking_periods),
                    BigInt::from(share_observation_periods),
                )
                .to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })?,
            )
        };

        let terminal_ncav = trajectory
            .terminal_state()
            .asset_floors()
            .net_current_asset_value();
        let terminal_burn_runway = compute_terminal_burn_runway(trajectory, currency)?;

        Ok(Self {
            status: trajectory.status(),
            completed_periods: transitions.len(),
            share_observation_periods,
            currency,
            cumulative_recurring_ebit,
            cumulative_organic_fcf,
            completed_common_capital_returned,
            cumulative_common_capital_returned,
            is_net_cannibal,
            cumulative_share_count_change_ratio,
            share_shrinking_periods,
            share_shrinking_consistency,
            terminal_ncav,
            terminal_burn_runway,
        })
    }

    #[must_use]
    pub const fn status(self) -> TrajectoryStatus {
        self.status
    }

    #[must_use]
    pub const fn completed_periods(self) -> usize {
        self.completed_periods
    }

    /// Number of periods included in share-count consistency (`completed_periods`
    /// for going-concern trajectories, or `completed_periods + 1` when an
    /// insolvency settlement period occurred).
    #[must_use]
    pub const fn share_observation_periods(self) -> usize {
        self.share_observation_periods
    }

    #[must_use]
    pub const fn cumulative_recurring_ebit(self) -> Money {
        self.cumulative_recurring_ebit
    }

    #[must_use]
    pub const fn cumulative_organic_fcf(self) -> Money {
        self.cumulative_organic_fcf
    }

    #[must_use]
    pub const fn cumulative_common_capital_returned(self) -> Money {
        self.cumulative_common_capital_returned
    }

    /// Whether terminal shares outstanding are strictly below initial shares
    /// outstanding (exact comparison prior to ratio rounding).
    #[must_use]
    pub const fn is_net_cannibal(self) -> bool {
        self.is_net_cannibal
    }

    #[must_use]
    pub const fn cumulative_share_count_change_ratio(self) -> Option<Decimal> {
        self.cumulative_share_count_change_ratio
    }

    #[must_use]
    pub const fn share_shrinking_periods(self) -> usize {
        self.share_shrinking_periods
    }

    #[must_use]
    pub const fn share_shrinking_consistency(self) -> Option<Decimal> {
        self.share_shrinking_consistency
    }

    #[must_use]
    pub const fn terminal_ncav(self) -> Money {
        self.terminal_ncav
    }

    #[must_use]
    pub const fn terminal_burn_runway(self) -> Option<NetNetBurnRunway> {
        self.terminal_burn_runway
    }

    /// Multi-year organic FCF conversion (`cumulative_organic_fcf / cumulative_recurring_ebit`).
    ///
    /// Returns `Ok(None)` when `cumulative_recurring_ebit <= 0`.
    ///
    /// # Errors
    /// Returns [`MoneyError::Overflow`] if the ratio exceeds `Decimal::MAX`.
    pub fn organic_fcf_to_ebit(self) -> Result<Option<Decimal>, MoneyError> {
        if self.cumulative_recurring_ebit.amount() <= Decimal::ZERO {
            return Ok(None);
        }
        ExactRational::from_decimal_ratio(
            self.cumulative_organic_fcf.amount(),
            self.cumulative_recurring_ebit.amount(),
        )
        .and_then(|r| r.to_rounded_decimal())
        .map(Some)
        .ok_or(MoneyError::Overflow {
            currency: self.currency,
        })
    }

    /// Share of completed-period cumulative organic FCF returned to common
    /// owners via completed-period dividends and net repurchases (`Ok(None)`
    /// when `cumulative_organic_fcf <= 0`).
    ///
    /// # Errors
    /// Returns [`MoneyError::Overflow`] if the ratio exceeds `Decimal::MAX`.
    pub fn capital_return_to_fcf(self) -> Result<Option<Decimal>, MoneyError> {
        if self.cumulative_organic_fcf.amount() <= Decimal::ZERO {
            return Ok(None);
        }
        ExactRational::from_decimal_ratio(
            self.completed_common_capital_returned.amount(),
            self.cumulative_organic_fcf.amount(),
        )
        .and_then(|r| r.to_rounded_decimal())
        .map(Some)
        .ok_or(MoneyError::Overflow {
            currency: self.currency,
        })
    }
}

/// Distributional Geoff Gannon capital-allocation, share-cannibalism, and
/// net-net burn-runway summary across a [`TrajectoryEnsemble`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EnsembleCapitalAllocationDistribution {
    firm: FirmId,
    cutoff: KnowledgeTime,
    currency: Currency,
    basis: Basis,
    sample_count: usize,
    net_cannibal_count: usize,
    consistent_cannibal_count: usize,
    self_funding_net_net_count: usize,
    eroding_net_net_count: usize,
    median_cumulative_share_count_change_ratio: Option<Decimal>,
    median_cumulative_organic_fcf: Money,
    median_cumulative_common_capital_returned: Money,
}

impl EnsembleCapitalAllocationDistribution {
    /// Summarize share cannibalism, cash conversion, capital return, and
    /// net-net survival incidence across a contiguous annual `ensemble`.
    ///
    /// # Errors
    /// Returns [`CapitalAllocationError`] if any trajectory contains non-annual
    /// or non-contiguous periods or overflows exact cumulative arithmetic.
    pub fn from_ensemble(ensemble: &TrajectoryEnsemble) -> Result<Self, CapitalAllocationError> {
        let n = ensemble.trajectories().len();
        let mut fcfs = Vec::with_capacity(n);
        let mut cap_returns = Vec::with_capacity(n);
        let mut share_changes = Vec::with_capacity(n);
        let mut net_cannibal_count = 0_usize;
        let mut consistent_cannibal_count = 0_usize;
        let mut self_funding_net_net_count = 0_usize;
        let mut eroding_net_net_count = 0_usize;

        for trajectory in ensemble.trajectories() {
            let summary = TrajectoryCapitalAllocationSummary::from_trajectory(trajectory)?;
            if summary.is_net_cannibal() {
                net_cannibal_count += 1;
            }
            if let Some(change) = summary.cumulative_share_count_change_ratio() {
                share_changes.push(change);
            }
            if summary.share_observation_periods() > 0
                && summary.share_shrinking_periods() == summary.share_observation_periods()
            {
                consistent_cannibal_count += 1;
            }
            match summary.terminal_burn_runway() {
                Some(NetNetBurnRunway::SelfFunding { .. }) => self_funding_net_net_count += 1,
                Some(NetNetBurnRunway::Eroding { .. }) => eroding_net_net_count += 1,
                _ => {}
            }
            fcfs.push(summary.cumulative_organic_fcf());
            cap_returns.push(summary.cumulative_common_capital_returned());
        }

        fcfs.sort_by_key(|v| v.amount());
        cap_returns.sort_by_key(|v| v.amount());
        share_changes.sort();
        let median_cumulative_share_count_change_ratio = if share_changes.is_empty() {
            None
        } else {
            Some(nearest_rank(&share_changes, 50))
        };

        Ok(Self {
            firm: ensemble.firm().clone(),
            cutoff: ensemble.cutoff(),
            currency: ensemble.currency(),
            basis: ensemble.basis(),
            sample_count: n,
            net_cannibal_count,
            consistent_cannibal_count,
            self_funding_net_net_count,
            eroding_net_net_count,
            median_cumulative_share_count_change_ratio,
            median_cumulative_organic_fcf: nearest_rank(&fcfs, 50),
            median_cumulative_common_capital_returned: nearest_rank(&cap_returns, 50),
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
    pub const fn net_cannibal_count(&self) -> usize {
        self.net_cannibal_count
    }

    #[must_use]
    pub const fn consistent_cannibal_count(&self) -> usize {
        self.consistent_cannibal_count
    }

    #[must_use]
    pub const fn self_funding_net_net_count(&self) -> usize {
        self.self_funding_net_net_count
    }

    #[must_use]
    pub const fn eroding_net_net_count(&self) -> usize {
        self.eroding_net_net_count
    }

    #[must_use]
    pub const fn median_cumulative_share_count_change_ratio(&self) -> Option<Decimal> {
        self.median_cumulative_share_count_change_ratio
    }

    #[must_use]
    pub const fn median_cumulative_organic_fcf(&self) -> Money {
        self.median_cumulative_organic_fcf
    }

    #[must_use]
    pub const fn median_cumulative_common_capital_returned(&self) -> Money {
        self.median_cumulative_common_capital_returned
    }
}

impl TrajectoryEnsemble {
    /// Summarize Geoff Gannon share-count cannibalism, organic cash conversion,
    /// capital return discipline, and terminal net-net burn runway across this
    /// contiguous annual ensemble.
    ///
    /// # Errors
    /// Returns [`CapitalAllocationError`] if any trajectory has non-annual or
    /// non-contiguous periods or overflows exact arithmetic.
    pub fn capital_allocation_distribution(
        &self,
    ) -> Result<EnsembleCapitalAllocationDistribution, CapitalAllocationError> {
        EnsembleCapitalAllocationDistribution::from_ensemble(self)
    }

    /// Summarize Geoff Gannon per-share compounding, share-cannibalism
    /// tailwind, retained-earnings EBIT yield, and operating durability across
    /// this contiguous annual ensemble.
    ///
    /// # Errors
    /// Returns [`CapitalAllocationError`] if any trajectory has non-annual or
    /// non-contiguous periods or overflows exact arithmetic.
    pub fn compounding_distribution(
        &self,
    ) -> Result<EnsembleCompoundingDistribution, CapitalAllocationError> {
        EnsembleCompoundingDistribution::from_ensemble(self)
    }
}

/// Geoff Gannon per-share compounding decomposition, share-cannibalism
/// tailwind, retained-earnings value-creation test, and operating-durability
/// audit over one contiguous annual [`FundamentalTrajectory`] (or
/// [`CorporateDynamicsTrajectory`]).
///
/// * Per-share EBIT growth and `share_count_tailwind_on_ebit_growth` compare
///   the first and last completed annual periods (`transitions.first()` vs
///   `transitions.last()`), requiring at least two completed periods and
///   strictly positive first-period recurring EBIT.
/// * `unbroken_operating_profitability` requires a `GoingConcern` trajectory
///   with at least one completed period and strictly positive recurring EBIT in
///   every completed period.
/// * `cumulative_growth_customer_acquisition_opex` and
///   `cumulative_steady_state_ebit` are populated when constructed from a
///   [`CorporateDynamicsTrajectory`] and remain `None` on raw trajectories.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct TrajectoryCompoundingAudit {
    status: TrajectoryStatus,
    completed_periods: usize,
    currency: Currency,
    opening_tangible_book_per_share: Option<Decimal>,
    terminal_tangible_book_per_share: Option<Decimal>,
    tangible_book_per_share_change_ratio: Option<Decimal>,
    first_period_ebit_per_share: Option<Decimal>,
    last_period_ebit_per_share: Option<Decimal>,
    aggregate_ebit_change_ratio: Option<Decimal>,
    ebit_per_share_change_ratio: Option<Decimal>,
    share_count_tailwind_on_ebit_growth: Option<Decimal>,
    cumulative_common_distributions_per_opening_share: Option<Decimal>,
    cumulative_net_income: Money,
    cumulative_retained_earnings: Money,
    delta_recurring_ebit: Option<Money>,
    ebit_yield_on_retained_earnings: Option<Decimal>,
    operating_profitable_periods: usize,
    unbroken_operating_profitability: bool,
    max_peak_to_trough_revenue_drawdown: Decimal,
    cumulative_growth_customer_acquisition_opex: Option<NonNegativeMoney>,
    cumulative_steady_state_ebit: Option<Money>,
}

struct PerShareCompoundingMetrics {
    opening_tbps: Option<Decimal>,
    terminal_tbps: Option<Decimal>,
    tbps_change: Option<Decimal>,
    first_ebit_ps: Option<Decimal>,
    last_ebit_ps: Option<Decimal>,
    agg_ebit_change: Option<Decimal>,
    ebit_ps_change: Option<Decimal>,
    share_tailwind: Option<Decimal>,
    cum_dist_per_opening_share: Option<Decimal>,
}

type EbitPerShareMetrics = (
    Option<Decimal>,
    Option<Decimal>,
    Option<Decimal>,
    Option<Decimal>,
    Option<Decimal>,
);

fn compute_ebit_per_share_tailwind(
    transitions: &[crate::AdmissiblePeriodTransition],
    currency: Currency,
) -> Result<EbitPerShareMetrics, MoneyError> {
    let first_ebit_ps_rat = transitions.first().and_then(|s| {
        ExactRational::from_decimal_ratio(
            s.recurring_ebit().amount(),
            s.ending().outstanding_shares().quantity().amount(),
        )
    });
    let last_ebit_ps_rat = transitions.last().and_then(|s| {
        ExactRational::from_decimal_ratio(
            s.recurring_ebit().amount(),
            s.ending().outstanding_shares().quantity().amount(),
        )
    });
    let first_ebit_ps = first_ebit_ps_rat
        .as_ref()
        .map(|r| {
            r.to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })
        })
        .transpose()?;
    let last_ebit_ps = last_ebit_ps_rat
        .as_ref()
        .map(|r| {
            r.to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })
        })
        .transpose()?;

    if transitions.len() < 2 {
        return Ok((first_ebit_ps, last_ebit_ps, None, None, None));
    }
    let f_ebit = ExactRational::from_decimal(transitions[0].recurring_ebit().amount());
    let l_ebit =
        ExactRational::from_decimal(transitions[transitions.len() - 1].recurring_ebit().amount());
    if !f_ebit.is_positive() {
        return Ok((first_ebit_ps, last_ebit_ps, None, None, None));
    }

    let agg_rat = l_ebit
        .sub(&f_ebit)
        .div(&f_ebit)
        .ok_or(MoneyError::Overflow { currency })?;
    let agg_dec = agg_rat
        .to_rounded_decimal()
        .ok_or(MoneyError::Overflow { currency })?;
    match (&first_ebit_ps_rat, &last_ebit_ps_rat) {
        (Some(f_ps), Some(l_ps)) if f_ps.is_positive() => {
            let ps_rat = l_ps
                .sub(f_ps)
                .div(f_ps)
                .ok_or(MoneyError::Overflow { currency })?;
            let tailwind_rat = ps_rat.sub(&agg_rat);
            Ok((
                first_ebit_ps,
                last_ebit_ps,
                Some(agg_dec),
                Some(
                    ps_rat
                        .to_rounded_decimal()
                        .ok_or(MoneyError::Overflow { currency })?,
                ),
                Some(
                    tailwind_rat
                        .to_rounded_decimal()
                        .ok_or(MoneyError::Overflow { currency })?,
                ),
            ))
        }
        _ => Ok((first_ebit_ps, last_ebit_ps, Some(agg_dec), None, None)),
    }
}

fn compute_per_share_compounding(
    trajectory: &FundamentalTrajectory,
    cumulative_common_returned: Decimal,
    currency: Currency,
) -> Result<PerShareCompoundingMetrics, MoneyError> {
    let init_shares = trajectory
        .initial_state()
        .outstanding_shares()
        .quantity()
        .amount();
    let term_shares = trajectory
        .terminal_state()
        .outstanding_shares()
        .quantity()
        .amount();
    let init_tb = trajectory
        .initial_state()
        .asset_floors()
        .net_tangible_asset_value()
        .amount();
    let term_tb = trajectory
        .terminal_state()
        .asset_floors()
        .net_tangible_asset_value()
        .amount();

    let opening_tbps_rat = ExactRational::from_decimal_ratio(init_tb, init_shares);
    let terminal_tbps_rat = ExactRational::from_decimal_ratio(term_tb, term_shares);
    let opening_tbps = opening_tbps_rat
        .as_ref()
        .map(|r| {
            r.to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })
        })
        .transpose()?;
    let terminal_tbps = terminal_tbps_rat
        .as_ref()
        .map(|r| {
            r.to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })
        })
        .transpose()?;
    let tbps_change = match (&opening_tbps_rat, &terminal_tbps_rat) {
        (Some(open), Some(term)) if open.is_positive() => Some(
            term.sub(open)
                .div(open)
                .and_then(|r| r.to_rounded_decimal())
                .ok_or(MoneyError::Overflow { currency })?,
        ),
        _ => None,
    };

    let cum_dist_per_opening_share = if init_shares > Decimal::ZERO {
        Some(
            ExactRational::from_decimal_ratio(cumulative_common_returned, init_shares)
                .and_then(|r| r.to_rounded_decimal())
                .ok_or(MoneyError::Overflow { currency })?,
        )
    } else {
        None
    };

    let (first_ebit_ps, last_ebit_ps, agg_ebit_change, ebit_ps_change, share_tailwind) =
        compute_ebit_per_share_tailwind(trajectory.transitions(), currency)?;

    Ok(PerShareCompoundingMetrics {
        opening_tbps,
        terminal_tbps,
        tbps_change,
        first_ebit_ps,
        last_ebit_ps,
        agg_ebit_change,
        ebit_ps_change,
        share_tailwind,
        cum_dist_per_opening_share,
    })
}

fn compute_max_revenue_drawdown(
    transitions: &[crate::AdmissiblePeriodTransition],
    currency: Currency,
) -> Result<Decimal, MoneyError> {
    let mut running_peak_rev: Option<ExactRational> = None;
    let mut worst_drawdown = ExactRational::zero();
    for step in transitions {
        let rev_rat = ExactRational::from_decimal(step.proposal().revenue.amount());
        match &running_peak_rev {
            None => {
                if rev_rat.is_positive() {
                    running_peak_rev = Some(rev_rat);
                }
            }
            Some(peak) => {
                if rev_rat >= *peak {
                    running_peak_rev = Some(rev_rat);
                } else {
                    let dd = rev_rat
                        .sub(peak)
                        .div(peak)
                        .ok_or(MoneyError::Overflow { currency })?;
                    if dd < worst_drawdown {
                        worst_drawdown = dd;
                    }
                }
            }
        }
    }
    worst_drawdown
        .to_rounded_decimal()
        .ok_or(MoneyError::Overflow { currency })
}

fn compute_steady_state_ebit_bridge(
    transitions: &[crate::AdmissiblePeriodTransition],
    step_diagnostics: Option<&[crate::CorporateDynamicsStepDiagnostics]>,
    currency: Currency,
) -> Result<(Option<NonNegativeMoney>, Option<Money>), MoneyError> {
    let Some(diags) = step_diagnostics else {
        return Ok((None, None));
    };
    let completed = transitions.len().min(diags.len());
    let completed_diags = &diags[..completed];
    let acq_terms: Vec<Decimal> = completed_diags
        .iter()
        .map(|d| d.growth_customer_acquisition_opex().amount())
        .collect();
    let acq_sum = sum_decimals_money(&acq_terms, currency)?;
    let acq_nn =
        NonNegativeMoney::try_from(acq_sum).map_err(|_| MoneyError::Overflow { currency })?;
    let mut steady_terms = Vec::with_capacity(completed * 2);
    for (step, diag) in transitions.iter().zip(completed_diags.iter()) {
        steady_terms.push(step.recurring_ebit().amount());
        steady_terms.push(diag.growth_customer_acquisition_opex().amount());
    }
    let steady_ebit = sum_decimals_money(&steady_terms, currency)?;
    Ok((Some(acq_nn), Some(steady_ebit)))
}

impl TrajectoryCompoundingAudit {
    /// Audit per-share compounding, cannibalism tailwind, retained-earnings
    /// EBIT yield, and operating durability over a contiguous annual
    /// `trajectory`.
    ///
    /// # Errors
    /// Returns [`CapitalAllocationError`] if periods are non-annual,
    /// non-contiguous, or gapped from `initial_state().as_of()`, or if exact
    /// arithmetic overflows.
    pub fn from_trajectory(
        trajectory: &FundamentalTrajectory,
    ) -> Result<Self, CapitalAllocationError> {
        Self::build(trajectory, None)
    }

    /// Audit per-share compounding and steady-state zero-growth EBIT
    /// (adding back expensed `growth_customer_acquisition_opex` across
    /// completed periods) for a [`CorporateDynamicsTrajectory`].
    ///
    /// # Errors
    /// Returns [`CapitalAllocationError`] if periods are non-annual,
    /// non-contiguous, or gapped from `initial_state().as_of()`, or if exact
    /// arithmetic overflows.
    pub fn from_dynamics_trajectory(
        trajectory: &CorporateDynamicsTrajectory,
    ) -> Result<Self, CapitalAllocationError> {
        Self::build(trajectory.trajectory(), Some(trajectory.step_diagnostics()))
    }

    fn build(
        trajectory: &FundamentalTrajectory,
        step_diagnostics: Option<&[crate::CorporateDynamicsStepDiagnostics]>,
    ) -> Result<Self, CapitalAllocationError> {
        let currency = trajectory.initial_state().currency();
        validate_contiguous_annual_trajectory(trajectory)?;
        let transitions = trajectory.transitions();

        let mut net_income_terms = Vec::with_capacity(transitions.len());
        let mut retained_terms = Vec::with_capacity(transitions.len() * 2);
        let mut cap_return_terms = Vec::with_capacity(transitions.len() * 2 + 1);
        let mut operating_profitable_periods = 0_usize;

        for step in transitions {
            net_income_terms.push(step.net_income().amount());
            retained_terms.push(step.balance_for_common().amount());
            retained_terms.push(-step.proposal().common_dividends_paid.amount());
            cap_return_terms.push(step.proposal().common_dividends_paid.amount());
            cap_return_terms.push(-step.proposal().net_common_equity_issuance.amount());

            if step.recurring_ebit().amount() > Decimal::ZERO {
                operating_profitable_periods += 1;
            }
        }
        if let Some(settlement_flow) = trajectory.settlement_net_common_cash_distribution() {
            cap_return_terms.push(settlement_flow.amount());
        }
        let max_peak_to_trough_revenue_drawdown =
            compute_max_revenue_drawdown(transitions, currency)?;

        let cumulative_net_income = sum_decimals_money(&net_income_terms, currency)?;
        let cumulative_retained_earnings = sum_decimals_money(&retained_terms, currency)?;
        let cumulative_common_returned = sum_decimals_money(&cap_return_terms, currency)?;

        let delta_recurring_ebit = if transitions.len() >= 2 {
            Some(sum_decimals_money(
                &[
                    transitions[transitions.len() - 1].recurring_ebit().amount(),
                    -transitions[0].recurring_ebit().amount(),
                ],
                currency,
            )?)
        } else {
            None
        };
        let ebit_yield_on_retained_earnings = match delta_recurring_ebit {
            Some(delta) if cumulative_retained_earnings.amount() > Decimal::ZERO => Some(
                ExactRational::from_decimal_ratio(
                    delta.amount(),
                    cumulative_retained_earnings.amount(),
                )
                .and_then(|r| r.to_rounded_decimal())
                .ok_or(MoneyError::Overflow { currency })?,
            ),
            _ => None,
        };

        let ps = compute_per_share_compounding(
            trajectory,
            cumulative_common_returned.amount(),
            currency,
        )?;
        let completed_periods = transitions.len();
        let unbroken_operating_profitability =
            matches!(trajectory.status(), TrajectoryStatus::GoingConcern)
                && completed_periods > 0
                && operating_profitable_periods == completed_periods;

        let (cumulative_growth_customer_acquisition_opex, cumulative_steady_state_ebit) =
            compute_steady_state_ebit_bridge(transitions, step_diagnostics, currency)?;

        Ok(Self {
            status: trajectory.status(),
            completed_periods,
            currency,
            opening_tangible_book_per_share: ps.opening_tbps,
            terminal_tangible_book_per_share: ps.terminal_tbps,
            tangible_book_per_share_change_ratio: ps.tbps_change,
            first_period_ebit_per_share: ps.first_ebit_ps,
            last_period_ebit_per_share: ps.last_ebit_ps,
            aggregate_ebit_change_ratio: ps.agg_ebit_change,
            ebit_per_share_change_ratio: ps.ebit_ps_change,
            share_count_tailwind_on_ebit_growth: ps.share_tailwind,
            cumulative_common_distributions_per_opening_share: ps.cum_dist_per_opening_share,
            cumulative_net_income,
            cumulative_retained_earnings,
            delta_recurring_ebit,
            ebit_yield_on_retained_earnings,
            operating_profitable_periods,
            unbroken_operating_profitability,
            max_peak_to_trough_revenue_drawdown,
            cumulative_growth_customer_acquisition_opex,
            cumulative_steady_state_ebit,
        })
    }

    #[must_use]
    pub const fn status(self) -> TrajectoryStatus {
        self.status
    }

    #[must_use]
    pub const fn completed_periods(self) -> usize {
        self.completed_periods
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn opening_tangible_book_per_share(self) -> Option<Decimal> {
        self.opening_tangible_book_per_share
    }

    #[must_use]
    pub const fn terminal_tangible_book_per_share(self) -> Option<Decimal> {
        self.terminal_tangible_book_per_share
    }

    #[must_use]
    pub const fn tangible_book_per_share_change_ratio(self) -> Option<Decimal> {
        self.tangible_book_per_share_change_ratio
    }

    #[must_use]
    pub const fn first_period_ebit_per_share(self) -> Option<Decimal> {
        self.first_period_ebit_per_share
    }

    #[must_use]
    pub const fn last_period_ebit_per_share(self) -> Option<Decimal> {
        self.last_period_ebit_per_share
    }

    #[must_use]
    pub const fn aggregate_ebit_change_ratio(self) -> Option<Decimal> {
        self.aggregate_ebit_change_ratio
    }

    #[must_use]
    pub const fn ebit_per_share_change_ratio(self) -> Option<Decimal> {
        self.ebit_per_share_change_ratio
    }

    /// Exact difference `ebit_per_share_change_ratio - aggregate_ebit_change_ratio`.
    /// Positive when net share retirement accelerated per-share EBIT growth;
    /// negative when share dilution eroded per-share EBIT growth (or when
    /// shrinking shares magnified operating losses).
    #[must_use]
    pub const fn share_count_tailwind_on_ebit_growth(self) -> Option<Decimal> {
        self.share_count_tailwind_on_ebit_growth
    }

    #[must_use]
    pub const fn cumulative_common_distributions_per_opening_share(self) -> Option<Decimal> {
        self.cumulative_common_distributions_per_opening_share
    }

    #[must_use]
    pub const fn cumulative_net_income(self) -> Money {
        self.cumulative_net_income
    }

    #[must_use]
    pub const fn cumulative_retained_earnings(self) -> Money {
        self.cumulative_retained_earnings
    }

    #[must_use]
    pub const fn delta_recurring_ebit(self) -> Option<Money> {
        self.delta_recurring_ebit
    }

    #[must_use]
    pub const fn ebit_yield_on_retained_earnings(self) -> Option<Decimal> {
        self.ebit_yield_on_retained_earnings
    }

    #[must_use]
    pub const fn operating_profitable_periods(self) -> usize {
        self.operating_profitable_periods
    }

    #[must_use]
    pub const fn unbroken_operating_profitability(self) -> bool {
        self.unbroken_operating_profitability
    }

    #[must_use]
    pub const fn max_peak_to_trough_revenue_drawdown(self) -> Decimal {
        self.max_peak_to_trough_revenue_drawdown
    }

    #[must_use]
    pub const fn cumulative_growth_customer_acquisition_opex(self) -> Option<NonNegativeMoney> {
        self.cumulative_growth_customer_acquisition_opex
    }

    #[must_use]
    pub const fn cumulative_steady_state_ebit(self) -> Option<Money> {
        self.cumulative_steady_state_ebit
    }
}

impl FundamentalTrajectory {
    /// Audit per-share compounding, cannibalism tailwind, retained-earnings
    /// EBIT yield, and operating durability over this contiguous annual
    /// trajectory.
    ///
    /// # Errors
    /// Returns [`CapitalAllocationError`] if periods are non-annual or
    /// non-contiguous, or if exact arithmetic overflows.
    pub fn compounding_audit(&self) -> Result<TrajectoryCompoundingAudit, CapitalAllocationError> {
        TrajectoryCompoundingAudit::from_trajectory(self)
    }
}

impl CorporateDynamicsTrajectory {
    /// Audit per-share compounding, cannibalism tailwind, retained-earnings
    /// EBIT yield, operating durability, and steady-state zero-growth EBIT
    /// (adding back expensed growth customer-acquisition spend) over this
    /// trajectory.
    ///
    /// # Errors
    /// Returns [`CapitalAllocationError`] if periods are non-annual or
    /// non-contiguous, or if exact arithmetic overflows.
    pub fn compounding_audit(&self) -> Result<TrajectoryCompoundingAudit, CapitalAllocationError> {
        TrajectoryCompoundingAudit::from_dynamics_trajectory(self)
    }
}

/// Distributional Geoff Gannon per-share compounding, cannibalism tailwind,
/// retained-earnings yield, and operating-durability summary across a
/// [`TrajectoryEnsemble`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EnsembleCompoundingDistribution {
    firm: FirmId,
    cutoff: KnowledgeTime,
    currency: Currency,
    basis: Basis,
    sample_count: usize,
    unbroken_operating_profitability_count: usize,
    unbroken_operating_profitability_fraction: Decimal,
    positive_cannibalism_tailwind_count: usize,
    dilutive_share_drag_count: usize,
    p10_ebit_per_share_change_ratio: Option<Decimal>,
    median_ebit_per_share_change_ratio: Option<Decimal>,
    p90_ebit_per_share_change_ratio: Option<Decimal>,
    median_share_count_tailwind: Option<Decimal>,
    median_ebit_yield_on_retained_earnings: Option<Decimal>,
    median_max_revenue_drawdown: Decimal,
}

impl EnsembleCompoundingDistribution {
    /// Summarize per-share compounding, cannibalism tailwind, retained-earnings
    /// yield, and revenue drawdown across a contiguous annual `ensemble`.
    ///
    /// # Errors
    /// Returns [`CapitalAllocationError`] if any trajectory contains non-annual
    /// or non-contiguous periods or overflows exact arithmetic.
    pub fn from_ensemble(ensemble: &TrajectoryEnsemble) -> Result<Self, CapitalAllocationError> {
        let n = ensemble.trajectories().len();
        let currency = ensemble.currency();
        let mut unbroken_count = 0_usize;
        let mut positive_tailwind_count = 0_usize;
        let mut dilutive_drag_count = 0_usize;
        let mut ebit_ps_changes = Vec::with_capacity(n);
        let mut tailwinds = Vec::with_capacity(n);
        let mut retained_yields = Vec::with_capacity(n);
        let mut drawdowns = Vec::with_capacity(n);

        for trajectory in ensemble.trajectories() {
            let audit = TrajectoryCompoundingAudit::from_trajectory(trajectory)?;
            if audit.unbroken_operating_profitability() {
                unbroken_count += 1;
            }
            if let Some(ebit_ps) = audit.ebit_per_share_change_ratio() {
                ebit_ps_changes.push(ebit_ps);
            }
            if let Some(tw) = audit.share_count_tailwind_on_ebit_growth() {
                let transitions = trajectory.transitions();
                if transitions.len() >= 2 {
                    let first_shares = transitions[0]
                        .ending()
                        .outstanding_shares()
                        .quantity()
                        .amount();
                    let last_shares = transitions[transitions.len() - 1]
                        .ending()
                        .outstanding_shares()
                        .quantity()
                        .amount();
                    if last_shares < first_shares && tw > Decimal::ZERO {
                        positive_tailwind_count += 1;
                    } else if last_shares > first_shares && tw < Decimal::ZERO {
                        dilutive_drag_count += 1;
                    }
                }
                tailwinds.push(tw);
            }
            if let Some(ry) = audit.ebit_yield_on_retained_earnings() {
                retained_yields.push(ry);
            }
            drawdowns.push(audit.max_peak_to_trough_revenue_drawdown());
        }

        ebit_ps_changes.sort();
        tailwinds.sort();
        retained_yields.sort();
        drawdowns.sort();

        let unbroken_fraction =
            ExactRational::new_reduced(BigInt::from(unbroken_count), BigInt::from(n))
                .to_rounded_decimal()
                .ok_or(MoneyError::Overflow { currency })?;

        let (p10_ebit_ps, med_ebit_ps, p90_ebit_ps) = if ebit_ps_changes.is_empty() {
            (None, None, None)
        } else {
            (
                Some(nearest_rank(&ebit_ps_changes, 10)),
                Some(nearest_rank(&ebit_ps_changes, 50)),
                Some(nearest_rank(&ebit_ps_changes, 90)),
            )
        };
        let median_share_count_tailwind = if tailwinds.is_empty() {
            None
        } else {
            Some(nearest_rank(&tailwinds, 50))
        };
        let median_ebit_yield_on_retained_earnings = if retained_yields.is_empty() {
            None
        } else {
            Some(nearest_rank(&retained_yields, 50))
        };

        Ok(Self {
            firm: ensemble.firm().clone(),
            cutoff: ensemble.cutoff(),
            currency,
            basis: ensemble.basis(),
            sample_count: n,
            unbroken_operating_profitability_count: unbroken_count,
            unbroken_operating_profitability_fraction: unbroken_fraction,
            positive_cannibalism_tailwind_count: positive_tailwind_count,
            dilutive_share_drag_count: dilutive_drag_count,
            p10_ebit_per_share_change_ratio: p10_ebit_ps,
            median_ebit_per_share_change_ratio: med_ebit_ps,
            p90_ebit_per_share_change_ratio: p90_ebit_ps,
            median_share_count_tailwind,
            median_ebit_yield_on_retained_earnings,
            median_max_revenue_drawdown: nearest_rank(&drawdowns, 50),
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
    pub const fn unbroken_operating_profitability_count(&self) -> usize {
        self.unbroken_operating_profitability_count
    }

    #[must_use]
    pub const fn unbroken_operating_profitability_fraction(&self) -> Decimal {
        self.unbroken_operating_profitability_fraction
    }

    /// Count of paths where ending share count decreased from the first to the
    /// last completed period AND `share_count_tailwind_on_ebit_growth > 0`
    /// (excludes loss-spreading share issuance).
    #[must_use]
    pub const fn positive_cannibalism_tailwind_count(&self) -> usize {
        self.positive_cannibalism_tailwind_count
    }

    /// Count of paths where ending share count increased from the first to the
    /// last completed period AND `share_count_tailwind_on_ebit_growth < 0`
    /// (excludes loss-magnifying share retirement).
    #[must_use]
    pub const fn dilutive_share_drag_count(&self) -> usize {
        self.dilutive_share_drag_count
    }

    #[must_use]
    pub const fn p10_ebit_per_share_change_ratio(&self) -> Option<Decimal> {
        self.p10_ebit_per_share_change_ratio
    }

    #[must_use]
    pub const fn median_ebit_per_share_change_ratio(&self) -> Option<Decimal> {
        self.median_ebit_per_share_change_ratio
    }

    #[must_use]
    pub const fn p90_ebit_per_share_change_ratio(&self) -> Option<Decimal> {
        self.p90_ebit_per_share_change_ratio
    }

    #[must_use]
    pub const fn median_share_count_tailwind(&self) -> Option<Decimal> {
        self.median_share_count_tailwind
    }

    #[must_use]
    pub const fn median_ebit_yield_on_retained_earnings(&self) -> Option<Decimal> {
        self.median_ebit_yield_on_retained_earnings
    }

    #[must_use]
    pub const fn median_max_revenue_drawdown(&self) -> Decimal {
        self.median_max_revenue_drawdown
    }
}

fn validate_contiguous_annual_trajectory(
    trajectory: &FundamentalTrajectory,
) -> Result<(), CapitalAllocationError> {
    let transitions = trajectory.transitions();
    let first_period = transitions
        .first()
        .map(crate::AdmissiblePeriodTransition::period)
        .or_else(|| {
            if let TrajectoryStatus::LiquidityInsolvency { failed_period, .. } = trajectory.status()
            {
                Some(failed_period)
            } else {
                None
            }
        });
    if let Some(first_period) = first_period {
        let initial_as_of = trajectory.initial_state().as_of();
        if initial_as_of.next_day() != Some(first_period.start()) {
            return Err(CapitalAllocationError::InitialStateGap {
                initial_as_of,
                first_period,
            });
        }
    }
    for (idx, step) in transitions.iter().enumerate() {
        let period = step.period();
        validate_annual_period(period)?;
        if idx > 0 {
            let prev = transitions[idx - 1].period();
            if prev.end().next_day() != Some(period.start()) {
                return Err(CapitalAllocationError::NonContiguousPeriods {
                    previous: prev,
                    next: period,
                });
            }
        }
    }
    if let TrajectoryStatus::LiquidityInsolvency { failed_period, .. } = trajectory.status() {
        validate_annual_period(failed_period)?;
        if let Some(last) = transitions.last()
            && last.period().end().next_day() != Some(failed_period.start())
        {
            return Err(CapitalAllocationError::NonContiguousPeriods {
                previous: last.period(),
                next: failed_period,
            });
        }
    }
    Ok(())
}

fn compute_terminal_burn_runway(
    trajectory: &FundamentalTrajectory,
    currency: Currency,
) -> Result<Option<NetNetBurnRunway>, CapitalAllocationError> {
    // Only classify ongoing net-net burn runway on going-concern paths
    // with at least one completed annual period; insolvent settlement states
    // have already terminated and should not reuse a pre-failure period's FCF.
    if !matches!(trajectory.status(), TrajectoryStatus::GoingConcern) {
        return Ok(None);
    }
    let Some(last) = trajectory.transitions().last() else {
        return Ok(None);
    };
    let last_fcf = sum_decimals_money(
        &[
            last.cash_bridge().operating().amount(),
            -last.proposal().capital_expenditures.amount(),
        ],
        currency,
    )?;
    let net_net = NetNetSurvivalAssessment::try_new(
        trajectory.terminal_state().asset_floors(),
        NetNetClaimAdjustments::zero(currency),
        last_fcf,
        None,
    )?;
    Ok(Some(net_net.burn_runway()))
}

#[cfg(test)]
#[path = "gannon_tests.rs"]
mod tests;
