//! Multi-period fixed-charge coverage, pro-forma debt-growth audit, and
//! Graham and Dodd margin of safety (*Security Analysis*, Ch. 8 and Ch. 15,
//! pp. 179-185, 192-198; Ch. 37, pp. 472-481).

use std::cmp::Ordering;
use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::bond_coverage::{
    KernelCoveragePeriod, KernelMarginOfSafety,
    MAX_COVERAGE_PERIODS as KERNEL_MAX_COVERAGE_PERIODS, evaluate_multi_year_coverage,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use super::senior_waterfall::{CoverageOutcome, classify_coverage, kernel_outcome_to_scuro};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum annual periods admitted in one [`MultiYearCoverageAudit`].
pub const MAX_COVERAGE_PERIODS: usize = KERNEL_MAX_COVERAGE_PERIODS;

fn deserialize_exact_money<'de, D>(deserializer: D) -> Result<Money, D::Error>
where
    D: Deserializer<'de>,
{
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct RawMoney {
        #[serde(deserialize_with = "deserialize_exact_decimal")]
        amount: Decimal,
        currency: Currency,
    }
    let raw = RawMoney::deserialize(deserializer)?;
    Ok(Money::new(raw.amount, raw.currency))
}

fn deserialize_exact_non_negative_money<'de, D>(
    deserializer: D,
) -> Result<NonNegativeMoney, D::Error>
where
    D: Deserializer<'de>,
{
    let money = deserialize_exact_money(deserializer)?;
    NonNegativeMoney::try_from(money).map_err(D::Error::custom)
}

fn serialize_exact_rational<S>(value: &ExactRational, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_str(&value.to_ratio_string())
}

/// Caller-supplied single-period earnings and historical fixed charges.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CoveragePeriodSpec {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub earnings_before_charges: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub fixed_charges: NonNegativeMoney,
}

fn deserialize_bounded_periods<'de, D>(deserializer: D) -> Result<Vec<CoveragePeriodSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct PeriodsVisitor;

    impl<'de> Visitor<'de> for PeriodsVisitor {
        type Value = Vec<CoveragePeriodSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a non-empty sequence of at most {MAX_COVERAGE_PERIODS} coverage periods"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut periods = Vec::new();
            while let Some(period) = seq.next_element::<CoveragePeriodSpec>()? {
                if periods.len() >= MAX_COVERAGE_PERIODS {
                    return Err(A::Error::custom(format!(
                        "multi-year coverage audit exceeds maximum of {MAX_COVERAGE_PERIODS} periods"
                    )));
                }
                periods.push(period);
            }
            Ok(periods)
        }
    }

    deserializer.deserialize_seq(PeriodsVisitor)
}

/// Input bundle for [`MultiYearCoverageAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MultiYearCoverageInput {
    #[serde(deserialize_with = "deserialize_bounded_periods")]
    pub periods: Vec<CoveragePeriodSpec>,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub current_fixed_charges: NonNegativeMoney,
}

#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum MarginOfSafetyKind {
    PositiveEarnings {
        #[serde(serialize_with = "serialize_exact_rational")]
        ratio: ExactRational,
    },
    NonPositiveEarnings {
        earnings: Money,
        charges: NonNegativeMoney,
    },
}

/// Exact Graham and Dodd margin of safety `(E - C) / E` when `E > 0`, or
/// qualitative non-positive earnings state when `E <= 0`.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct MarginOfSafetyOutcome(MarginOfSafetyKind);

impl MarginOfSafetyOutcome {
    #[must_use]
    pub const fn is_positive_earnings(&self) -> bool {
        matches!(self.0, MarginOfSafetyKind::PositiveEarnings { .. })
    }

    #[must_use]
    pub fn ratio_string(&self) -> Option<String> {
        match &self.0 {
            MarginOfSafetyKind::PositiveEarnings { ratio } => Some(ratio.to_ratio_string()),
            MarginOfSafetyKind::NonPositiveEarnings { .. } => None,
        }
    }

    #[must_use]
    pub fn is_positive(&self) -> Option<bool> {
        match &self.0 {
            MarginOfSafetyKind::PositiveEarnings { ratio } => Some(ratio.is_positive()),
            MarginOfSafetyKind::NonPositiveEarnings { .. } => None,
        }
    }

    #[must_use]
    pub fn cmp_ratio(&self, other: &Self) -> Option<Ordering> {
        match (&self.0, &other.0) {
            (
                MarginOfSafetyKind::PositiveEarnings { ratio: a },
                MarginOfSafetyKind::PositiveEarnings { ratio: b },
            ) => Some(a.cmp(b)),
            _ => None,
        }
    }

    #[must_use]
    pub const fn non_positive_details(&self) -> Option<(Money, NonNegativeMoney)> {
        match self.0 {
            MarginOfSafetyKind::PositiveEarnings { .. } => None,
            MarginOfSafetyKind::NonPositiveEarnings { earnings, charges } => {
                Some((earnings, charges))
            }
        }
    }
}

/// Multi-year historical vs. pro-forma current-charge coverage audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MultiYearCoverageAudit {
    currency: Currency,
    period_count: usize,
    total_earnings: Money,
    total_historical_charges: NonNegativeMoney,
    current_fixed_charges: NonNegativeMoney,
    total_pro_forma_charges: NonNegativeMoney,
    deficit_period_count: usize,
    min_earnings: Money,
    min_earnings_period_index: usize,
    historical_average_coverage: CoverageOutcome,
    historical_min_year_coverage: CoverageOutcome,
    historical_min_year_index: usize,
    historical_max_year_coverage: CoverageOutcome,
    historical_max_year_index: usize,
    pro_forma_average_coverage: CoverageOutcome,
    pro_forma_min_year_coverage: CoverageOutcome,
    historical_margin_of_safety: MarginOfSafetyOutcome,
    pro_forma_margin_of_safety: MarginOfSafetyOutcome,
}

/// Why a [`MultiYearCoverageAudit`] could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidMultiYearCoverageAudit {
    #[error("multi-year coverage audit requires at least one period")]
    EmptyPeriods,
    #[error("multi-year coverage audit exceeds maximum of {limit} periods")]
    TooManyPeriods { limit: usize },
    #[error("multi-year coverage audit monetary inputs must share one currency")]
    CurrencyMismatch(#[from] MoneyError),
    #[error("multi-year coverage aggregation overflowed exact Decimal arithmetic")]
    ArithmeticOverflow,
}

impl MultiYearCoverageAudit {
    /// Audit multi-year historical and pro-forma fixed-charge coverage and
    /// margins of safety.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::bond_coverage` and falls
    /// back to exact `Money`/`ExactRational` aggregation when common-scale
    /// `u128`/`i128` conversion overflows.
    ///
    /// # Errors
    /// Returns [`InvalidMultiYearCoverageAudit`] on empty/excess periods,
    /// currency mismatch, or `Decimal` overflow.
    pub fn try_new(input: &MultiYearCoverageInput) -> Result<Self, InvalidMultiYearCoverageAudit> {
        validate_input(input)?;
        if let Some(via_kernel) = try_audit_via_kernel(input) {
            return Ok(via_kernel);
        }
        evaluate_audit_fallback(input)
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn period_count(&self) -> usize {
        self.period_count
    }

    #[must_use]
    pub const fn total_earnings(&self) -> Money {
        self.total_earnings
    }

    #[must_use]
    pub const fn total_historical_charges(&self) -> NonNegativeMoney {
        self.total_historical_charges
    }

    #[must_use]
    pub const fn current_fixed_charges(&self) -> NonNegativeMoney {
        self.current_fixed_charges
    }

    #[must_use]
    pub const fn total_pro_forma_charges(&self) -> NonNegativeMoney {
        self.total_pro_forma_charges
    }

    #[must_use]
    pub const fn deficit_period_count(&self) -> usize {
        self.deficit_period_count
    }

    #[must_use]
    pub const fn min_earnings(&self) -> Money {
        self.min_earnings
    }

    #[must_use]
    pub const fn min_earnings_period_index(&self) -> usize {
        self.min_earnings_period_index
    }

    #[must_use]
    pub const fn historical_average_coverage(&self) -> CoverageOutcome {
        self.historical_average_coverage
    }

    #[must_use]
    pub const fn historical_min_year_coverage(&self) -> CoverageOutcome {
        self.historical_min_year_coverage
    }

    #[must_use]
    pub const fn historical_min_year_index(&self) -> usize {
        self.historical_min_year_index
    }

    #[must_use]
    pub const fn historical_max_year_coverage(&self) -> CoverageOutcome {
        self.historical_max_year_coverage
    }

    #[must_use]
    pub const fn historical_max_year_index(&self) -> usize {
        self.historical_max_year_index
    }

    #[must_use]
    pub const fn pro_forma_average_coverage(&self) -> CoverageOutcome {
        self.pro_forma_average_coverage
    }

    #[must_use]
    pub const fn pro_forma_min_year_coverage(&self) -> CoverageOutcome {
        self.pro_forma_min_year_coverage
    }

    #[must_use]
    pub const fn historical_margin_of_safety(&self) -> &MarginOfSafetyOutcome {
        &self.historical_margin_of_safety
    }

    #[must_use]
    pub const fn pro_forma_margin_of_safety(&self) -> &MarginOfSafetyOutcome {
        &self.pro_forma_margin_of_safety
    }
}

fn validate_input(input: &MultiYearCoverageInput) -> Result<(), InvalidMultiYearCoverageAudit> {
    if input.periods.is_empty() {
        return Err(InvalidMultiYearCoverageAudit::EmptyPeriods);
    }
    if input.periods.len() > MAX_COVERAGE_PERIODS {
        return Err(InvalidMultiYearCoverageAudit::TooManyPeriods {
            limit: MAX_COVERAGE_PERIODS,
        });
    }
    let currency = input.current_fixed_charges.currency();
    for period in &input.periods {
        Money::zero(currency)
            .checked_add(Money::zero(period.earnings_before_charges.currency()))?;
        Money::zero(currency).checked_add(Money::zero(period.fixed_charges.currency()))?;
    }
    Ok(())
}

fn kernel_mos_to_scuro(
    mos: KernelMarginOfSafety,
    earnings: Money,
    charges: NonNegativeMoney,
) -> MarginOfSafetyOutcome {
    match mos {
        KernelMarginOfSafety::PositiveEarnings(r) => {
            MarginOfSafetyOutcome(MarginOfSafetyKind::PositiveEarnings {
                ratio: ExactRational::new_reduced(BigInt::from(r.num), BigInt::from(r.den)),
            })
        }
        KernelMarginOfSafety::NonPositiveEarnings { .. } => {
            MarginOfSafetyOutcome(MarginOfSafetyKind::NonPositiveEarnings { earnings, charges })
        }
    }
}

pub(crate) fn try_audit_via_kernel(
    input: &MultiYearCoverageInput,
) -> Option<MultiYearCoverageAudit> {
    let mut scale = input.current_fixed_charges.amount().scale();
    for period in &input.periods {
        scale = scale
            .max(period.earnings_before_charges.amount().scale())
            .max(period.fixed_charges.amount().scale());
    }

    let current_charges_k = decimal_to_scaled_u128(input.current_fixed_charges.amount(), scale)?;
    let mut kernel_periods = Vec::with_capacity(input.periods.len());
    for period in &input.periods {
        kernel_periods.push(KernelCoveragePeriod {
            earnings_before_charges: decimal_to_scaled_i128(
                period.earnings_before_charges.amount(),
                scale,
            )?,
            fixed_charges: decimal_to_scaled_u128(period.fixed_charges.amount(), scale)?,
        });
    }

    let k = evaluate_multi_year_coverage(&kernel_periods, current_charges_k).ok()?;
    let currency = input.current_fixed_charges.currency();

    let total_earnings = Money::new(
        scaled_i128_to_normalized_decimal(k.total_earnings, scale)?,
        currency,
    );
    let total_historical_charges = NonNegativeMoney::new(
        scaled_u128_to_normalized_decimal(k.total_historical_charges, scale)?,
        currency,
    )
    .ok()?;
    let total_pro_forma_charges = NonNegativeMoney::new(
        scaled_u128_to_normalized_decimal(k.total_pro_forma_charges, scale)?,
        currency,
    )
    .ok()?;
    let min_earnings = input.periods[k.min_earnings_period_index].earnings_before_charges;
    let min_year = input.periods[k.historical_min_year_index];
    let max_year = input.periods[k.historical_max_year_index];

    let historical_average_coverage = kernel_outcome_to_scuro(
        k.historical_average_coverage,
        total_earnings,
        total_historical_charges,
        scale,
    )?;
    let historical_min_year_coverage = kernel_outcome_to_scuro(
        k.historical_min_year_coverage,
        min_year.earnings_before_charges,
        min_year.fixed_charges,
        scale,
    )?;
    let historical_max_year_coverage = kernel_outcome_to_scuro(
        k.historical_max_year_coverage,
        max_year.earnings_before_charges,
        max_year.fixed_charges,
        scale,
    )?;
    let pro_forma_average_coverage = kernel_outcome_to_scuro(
        k.pro_forma_average_coverage,
        total_earnings,
        total_pro_forma_charges,
        scale,
    )?;
    let pro_forma_min_year_coverage = kernel_outcome_to_scuro(
        k.pro_forma_min_year_coverage,
        min_earnings,
        input.current_fixed_charges,
        scale,
    )?;

    Some(MultiYearCoverageAudit {
        currency,
        period_count: k.period_count,
        total_earnings,
        total_historical_charges,
        current_fixed_charges: input.current_fixed_charges,
        total_pro_forma_charges,
        deficit_period_count: k.deficit_period_count,
        min_earnings,
        min_earnings_period_index: k.min_earnings_period_index,
        historical_average_coverage,
        historical_min_year_coverage,
        historical_min_year_index: k.historical_min_year_index,
        historical_max_year_coverage,
        historical_max_year_index: k.historical_max_year_index,
        pro_forma_average_coverage,
        pro_forma_min_year_coverage,
        historical_margin_of_safety: kernel_mos_to_scuro(
            k.historical_margin_of_safety,
            total_earnings,
            total_historical_charges,
        ),
        pro_forma_margin_of_safety: kernel_mos_to_scuro(
            k.pro_forma_margin_of_safety,
            total_earnings,
            total_pro_forma_charges,
        ),
    })
}

fn coverage_rank(c: CoverageOutcome) -> u8 {
    match c {
        CoverageOutcome::OperatingDeficit { .. } => 0,
        CoverageOutcome::NoPriorCharges { earnings } => {
            if earnings.amount() < Decimal::ZERO {
                1
            } else {
                3
            }
        }
        CoverageOutcome::NonNegativeEarnings(_) => 2,
    }
}

fn scuro_coverage_lt(a: CoverageOutcome, b: CoverageOutcome) -> bool {
    let ra = coverage_rank(a);
    let rb = coverage_rank(b);
    if ra != rb {
        return ra < rb;
    }
    match (a, b) {
        (
            CoverageOutcome::OperatingDeficit { shortfall: sa, .. },
            CoverageOutcome::OperatingDeficit { shortfall: sb, .. },
        ) => sa.amount() > sb.amount(),
        (
            CoverageOutcome::NoPriorCharges { earnings: ea },
            CoverageOutcome::NoPriorCharges { earnings: eb },
        ) => ea.amount() < eb.amount(),
        (
            CoverageOutcome::NonNegativeEarnings(left_cov),
            CoverageOutcome::NonNegativeEarnings(right_cov),
        ) => left_cov.cmp_multiple(right_cov) == Ordering::Less,
        _ => false,
    }
}

fn exact_margin_of_safety(earnings: Money, charges: NonNegativeMoney) -> MarginOfSafetyOutcome {
    if earnings.amount() <= Decimal::ZERO {
        return MarginOfSafetyOutcome(MarginOfSafetyKind::NonPositiveEarnings {
            earnings,
            charges,
        });
    }
    let e = ExactRational::from_decimal(earnings.amount());
    let c = ExactRational::from_decimal(charges.amount());
    let ratio = e.sub(&c).div(&e).unwrap_or_else(ExactRational::zero);
    MarginOfSafetyOutcome(MarginOfSafetyKind::PositiveEarnings { ratio })
}

pub(crate) fn evaluate_audit_fallback(
    input: &MultiYearCoverageInput,
) -> Result<MultiYearCoverageAudit, InvalidMultiYearCoverageAudit> {
    let currency = input.current_fixed_charges.currency();
    let total_earnings = Money::checked_sum(
        Money::zero(currency),
        input.periods.iter().map(|p| p.earnings_before_charges),
    )
    .map_err(|_| InvalidMultiYearCoverageAudit::ArithmeticOverflow)?;
    let total_hist_money = Money::checked_sum(
        Money::zero(currency),
        input.periods.iter().map(|p| p.fixed_charges.money()),
    )
    .map_err(|_| InvalidMultiYearCoverageAudit::ArithmeticOverflow)?;
    let total_historical_charges = NonNegativeMoney::try_from(total_hist_money)
        .map_err(|_| InvalidMultiYearCoverageAudit::ArithmeticOverflow)?;
    let total_pf_money = Money::checked_sum(
        Money::zero(currency),
        (0..input.periods.len()).map(|_| input.current_fixed_charges.money()),
    )
    .map_err(|_| InvalidMultiYearCoverageAudit::ArithmeticOverflow)?;
    let total_pro_forma_charges = NonNegativeMoney::try_from(total_pf_money)
        .map_err(|_| InvalidMultiYearCoverageAudit::ArithmeticOverflow)?;

    let first = input.periods[0];
    let first_cov = classify_coverage(first.earnings_before_charges, first.fixed_charges)
        .map_err(|_| InvalidMultiYearCoverageAudit::ArithmeticOverflow)?;

    let mut deficit_period_count = 0usize;
    let mut min_earnings = first.earnings_before_charges;
    let mut min_earnings_period_index = 0usize;
    let mut min_cov = first_cov;
    let mut min_cov_index = 0usize;
    let mut max_cov = first_cov;
    let mut max_cov_index = 0usize;

    for (idx, period) in input.periods.iter().enumerate() {
        if period.earnings_before_charges.amount() < Decimal::ZERO {
            deficit_period_count += 1;
        }
        if period.earnings_before_charges.amount() < min_earnings.amount() {
            min_earnings = period.earnings_before_charges;
            min_earnings_period_index = idx;
        }
        let cov = classify_coverage(period.earnings_before_charges, period.fixed_charges)
            .map_err(|_| InvalidMultiYearCoverageAudit::ArithmeticOverflow)?;
        if scuro_coverage_lt(cov, min_cov) {
            min_cov = cov;
            min_cov_index = idx;
        }
        if scuro_coverage_lt(max_cov, cov) {
            max_cov = cov;
            max_cov_index = idx;
        }
    }

    let historical_average_coverage =
        classify_coverage(total_earnings, total_historical_charges)
            .map_err(|_| InvalidMultiYearCoverageAudit::ArithmeticOverflow)?;
    let pro_forma_average_coverage = classify_coverage(total_earnings, total_pro_forma_charges)
        .map_err(|_| InvalidMultiYearCoverageAudit::ArithmeticOverflow)?;
    let pro_forma_min_year_coverage = classify_coverage(min_earnings, input.current_fixed_charges)
        .map_err(|_| InvalidMultiYearCoverageAudit::ArithmeticOverflow)?;

    Ok(MultiYearCoverageAudit {
        currency,
        period_count: input.periods.len(),
        total_earnings,
        total_historical_charges,
        current_fixed_charges: input.current_fixed_charges,
        total_pro_forma_charges,
        deficit_period_count,
        min_earnings,
        min_earnings_period_index,
        historical_average_coverage,
        historical_min_year_coverage: min_cov,
        historical_min_year_index: min_cov_index,
        historical_max_year_coverage: max_cov,
        historical_max_year_index: max_cov_index,
        pro_forma_average_coverage,
        pro_forma_min_year_coverage,
        historical_margin_of_safety: exact_margin_of_safety(
            total_earnings,
            total_historical_charges,
        ),
        pro_forma_margin_of_safety: exact_margin_of_safety(total_earnings, total_pro_forma_charges),
    })
}
