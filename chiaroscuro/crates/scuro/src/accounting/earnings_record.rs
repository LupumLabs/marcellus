//! Multi-year earning-power record, modal stability vs. dispersion,
//! peak-to-trough earnings drawdown, and deficit incidence (Graham and Dodd,
//! *Security Analysis*, Ch. 37, pp. 472-481: S. H. Kress vs. Hudson Motors
//! and J. I. Case, Continental Baking vs. American Laundry Machinery, and the
//! qualitative deficit rule).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::earnings_record::{
    EarningsRecordKernelError, KernelEarningsPeriod,
    MAX_EARNINGS_RECORD_PERIODS as KERNEL_MAX_EARNINGS_RECORD_PERIODS, evaluate_earnings_record,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, scaled_i128_to_normalized_decimal, scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum chronological periods admitted in one Ch. 37 earnings-record audit.
pub const MAX_EARNINGS_RECORD_PERIODS: usize = KERNEL_MAX_EARNINGS_RECORD_PERIODS;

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

fn serialize_exact_rational<S>(value: &ExactRational, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_str(&value.to_ratio_string())
}

#[allow(clippy::ref_option)] // Required by serde `serialize_with` on `Option<T>` fields.
fn serialize_opt_exact_rational<S>(
    value: &Option<ExactRational>,
    serializer: S,
) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    match value {
        Some(v) => serializer.serialize_some(&v.to_ratio_string()),
        None => serializer.serialize_none(),
    }
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn kernel_u128_ratio_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_scaled_u128_ratio_to_exact(value: RationalU128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
}

fn kernel_scaled_i128_ratio_to_exact(value: RationalI128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
}

fn canonical_decimal(value: Decimal) -> Decimal {
    let normalized = value.normalize();
    if normalized.is_zero() {
        Decimal::ZERO
    } else {
        normalized
    }
}

fn canonical_money(amount: Decimal, currency: Currency) -> Money {
    Money::new(canonical_decimal(amount), currency)
}

fn canonical_non_negative_money(
    amount: Decimal,
    currency: Currency,
) -> Result<NonNegativeMoney, InvalidEarningsRecordAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidEarningsRecordAudit::Monetary(MoneyError::Overflow { currency }))
}

/// One chronological adjusted earnings observation (total net income or
/// split-adjusted earnings per share in a consistent currency).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EarningsRecordPeriodSpec {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub earnings: Money,
}

fn deserialize_bounded_periods<'de, D>(
    deserializer: D,
) -> Result<Vec<EarningsRecordPeriodSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct PeriodsVisitor;

    impl<'de> Visitor<'de> for PeriodsVisitor {
        type Value = Vec<EarningsRecordPeriodSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a sequence of at most {MAX_EARNINGS_RECORD_PERIODS} earnings periods"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element::<EarningsRecordPeriodSpec>()? {
                if items.len() >= MAX_EARNINGS_RECORD_PERIODS {
                    return Err(A::Error::custom(format!(
                        "earnings record audit exceeds maximum of {MAX_EARNINGS_RECORD_PERIODS} periods"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(PeriodsVisitor)
}

/// Input bundle for [`EarningsRecordAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EarningsRecordInput {
    #[serde(deserialize_with = "deserialize_bounded_periods")]
    pub periods: Vec<EarningsRecordPeriodSpec>,
}

/// Exact Ch. 37 multi-year earning-power stability, dispersion, drawdown, and
/// deficit-incidence audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct EarningsRecordAudit {
    currency: Currency,
    period_count: usize,
    cumulative_earnings: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    average_earnings: ExactRational,
    min_earnings: Money,
    max_earnings: Money,
    min_period_index: usize,
    max_period_index: usize,
    earnings_range: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    mean_absolute_deviation: ExactRational,
    peak_to_trough_drawdown: NonNegativeMoney,
    deficit_period_count: usize,
    non_positive_period_count: usize,
    positive_period_count: usize,
    longest_positive_streak: usize,
    all_periods_positive: bool,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    first_half_average: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    second_half_average: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    range_to_average_ratio: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    mad_to_average_ratio: Option<ExactRational>,
}

/// Validation or arithmetic failure when constructing [`EarningsRecordAudit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEarningsRecordAudit {
    #[error("earnings record audit requires at least one period")]
    EmptyPeriods,
    #[error("earnings record audit has {count} periods, exceeding maximum {max}")]
    TooManyPeriods { count: usize, max: usize },
    #[error("monetary error in earnings record audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn validate_input(input: &EarningsRecordInput) -> Result<Currency, InvalidEarningsRecordAudit> {
    if input.periods.is_empty() {
        return Err(InvalidEarningsRecordAudit::EmptyPeriods);
    }
    if input.periods.len() > MAX_EARNINGS_RECORD_PERIODS {
        return Err(InvalidEarningsRecordAudit::TooManyPeriods {
            count: input.periods.len(),
            max: MAX_EARNINGS_RECORD_PERIODS,
        });
    }
    let currency = input.periods[0].earnings.currency();
    for p in &input.periods {
        let _ = Money::zero(currency).checked_add(Money::zero(p.earnings.currency()))?;
    }
    Ok(currency)
}

impl EarningsRecordAudit {
    /// Evaluate Ch. 37 multi-year earning-power stability, exact rational mean
    /// absolute deviation, chronological peak-to-trough drawdown, half-period
    /// averages, and deficit incidence.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::earnings_record` and
    /// transparently falls back to exact arbitrary-precision `BigInt` rational
    /// arithmetic when fixed-width `u128`/`i128` intermediates overflow.
    ///
    /// # Errors
    /// Returns [`InvalidEarningsRecordAudit`] on empty or over-limit periods,
    /// currency mismatch, or `MoneyError::Inexact` / `MoneyError::Overflow` in
    /// a returned summary field.
    pub fn try_new(input: &EarningsRecordInput) -> Result<Self, InvalidEarningsRecordAudit> {
        let currency = validate_input(input)?;
        if let Some(via_kernel) = try_audit_via_kernel(input, currency)? {
            return Ok(via_kernel);
        }
        evaluate_audit_bigint(input, currency)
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
    pub const fn cumulative_earnings(&self) -> Money {
        self.cumulative_earnings
    }

    #[must_use]
    pub fn average_earnings_ratio_string(&self) -> String {
        self.average_earnings.to_ratio_string()
    }

    #[must_use]
    pub const fn min_earnings(&self) -> Money {
        self.min_earnings
    }

    #[must_use]
    pub const fn max_earnings(&self) -> Money {
        self.max_earnings
    }

    #[must_use]
    pub const fn min_period_index(&self) -> usize {
        self.min_period_index
    }

    #[must_use]
    pub const fn max_period_index(&self) -> usize {
        self.max_period_index
    }

    #[must_use]
    pub const fn earnings_range(&self) -> NonNegativeMoney {
        self.earnings_range
    }

    #[must_use]
    pub fn mean_absolute_deviation_ratio_string(&self) -> String {
        self.mean_absolute_deviation.to_ratio_string()
    }

    #[must_use]
    pub const fn peak_to_trough_drawdown(&self) -> NonNegativeMoney {
        self.peak_to_trough_drawdown
    }

    #[must_use]
    pub const fn deficit_period_count(&self) -> usize {
        self.deficit_period_count
    }

    #[must_use]
    pub const fn non_positive_period_count(&self) -> usize {
        self.non_positive_period_count
    }

    #[must_use]
    pub const fn positive_period_count(&self) -> usize {
        self.positive_period_count
    }

    #[must_use]
    pub const fn longest_positive_streak(&self) -> usize {
        self.longest_positive_streak
    }

    #[must_use]
    pub const fn all_periods_positive(&self) -> bool {
        self.all_periods_positive
    }

    #[must_use]
    pub fn first_half_average_ratio_string(&self) -> Option<String> {
        self.first_half_average
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn second_half_average_ratio_string(&self) -> Option<String> {
        self.second_half_average
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn range_to_average_ratio_string(&self) -> Option<String> {
        self.range_to_average_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn mad_to_average_ratio_string(&self) -> Option<String> {
        self.mad_to_average_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }
}

fn try_audit_via_kernel(
    input: &EarningsRecordInput,
    currency: Currency,
) -> Result<Option<EarningsRecordAudit>, InvalidEarningsRecordAudit> {
    let mut money_scale: u32 = 0;
    for p in &input.periods {
        money_scale = money_scale.max(canonical_decimal(p.earnings.amount()).scale());
    }

    let mut kernel_periods = Vec::with_capacity(input.periods.len());
    for p in &input.periods {
        let Some(earnings) =
            decimal_to_scaled_i128(canonical_decimal(p.earnings.amount()), money_scale)
        else {
            return Ok(None);
        };
        kernel_periods.push(KernelEarningsPeriod { earnings });
    }

    let k = match evaluate_earnings_record(&kernel_periods) {
        Ok(audit) => audit,
        Err(EarningsRecordKernelError::Overflow) => return Ok(None),
        Err(EarningsRecordKernelError::EmptyPeriods) => {
            return Err(InvalidEarningsRecordAudit::EmptyPeriods);
        }
        Err(EarningsRecordKernelError::TooManyPeriods) => {
            return Err(InvalidEarningsRecordAudit::TooManyPeriods {
                count: input.periods.len(),
                max: MAX_EARNINGS_RECORD_PERIODS,
            });
        }
    };

    let to_money = |scaled: i128| -> Option<Money> {
        let dec = scaled_i128_to_normalized_decimal(scaled, money_scale)?;
        Some(canonical_money(dec, currency))
    };
    let to_nn = |scaled: u128| -> Option<NonNegativeMoney> {
        let dec = scaled_u128_to_normalized_decimal(scaled, money_scale)?;
        NonNegativeMoney::new(canonical_decimal(dec), currency).ok()
    };

    let (
        Some(cumulative_earnings),
        Some(min_earnings),
        Some(max_earnings),
        Some(earnings_range),
        Some(peak_to_trough_drawdown),
    ) = (
        to_money(k.cumulative_earnings),
        to_money(k.min_earnings),
        to_money(k.max_earnings),
        to_nn(k.earnings_range),
        to_nn(k.peak_to_trough_drawdown),
    )
    else {
        return Ok(None);
    };

    Ok(Some(EarningsRecordAudit {
        currency,
        period_count: k.period_count,
        cumulative_earnings,
        average_earnings: kernel_scaled_i128_ratio_to_exact(k.average_earnings, money_scale),
        min_earnings,
        max_earnings,
        min_period_index: k.min_period_index,
        max_period_index: k.max_period_index,
        earnings_range,
        mean_absolute_deviation: kernel_scaled_u128_ratio_to_exact(
            k.mean_absolute_deviation,
            money_scale,
        ),
        peak_to_trough_drawdown,
        deficit_period_count: k.deficit_period_count,
        non_positive_period_count: k.non_positive_period_count,
        positive_period_count: k.positive_period_count,
        longest_positive_streak: k.longest_positive_streak,
        all_periods_positive: k.all_periods_positive,
        first_half_average: k
            .first_half_average
            .map(|r| kernel_scaled_i128_ratio_to_exact(r, money_scale)),
        second_half_average: k
            .second_half_average
            .map(|r| kernel_scaled_i128_ratio_to_exact(r, money_scale)),
        range_to_average_ratio: k.range_to_average_ratio.map(kernel_u128_ratio_to_exact),
        mad_to_average_ratio: k.mad_to_average_ratio.map(kernel_u128_ratio_to_exact),
    }))
}

struct BigIntScan {
    sum: ExactRational,
    fh_sum: ExactRational,
    sh_sum: ExactRational,
    min_val: ExactRational,
    max_val: ExactRational,
    min_idx: usize,
    max_idx: usize,
    max_dd: ExactRational,
    deficit_count: usize,
    non_positive_count: usize,
    positive_count: usize,
    longest_streak: usize,
}

fn scan_periods_bigint(vals: &[ExactRational], first_half_len: usize) -> BigIntScan {
    let mut sum = ExactRational::zero();
    let mut fh_sum = ExactRational::zero();
    let mut sh_sum = ExactRational::zero();
    let mut min_val = vals[0].clone();
    let mut max_val = vals[0].clone();
    let mut min_idx: usize = 0;
    let mut max_idx: usize = 0;
    let mut running_peak = vals[0].clone();
    let mut max_dd = ExactRational::zero();
    let mut deficit_count: usize = 0;
    let mut non_positive_count: usize = 0;
    let mut positive_count: usize = 0;
    let mut cur_streak: usize = 0;
    let mut longest_streak: usize = 0;

    for (idx, v) in vals.iter().enumerate() {
        sum = sum.add(v);
        if idx < first_half_len {
            fh_sum = fh_sum.add(v);
        } else {
            sh_sum = sh_sum.add(v);
        }
        if v.sub(&min_val).is_negative() {
            min_val = v.clone();
            min_idx = idx;
        }
        if max_val.sub(v).is_negative() {
            max_val = v.clone();
            max_idx = idx;
        }
        if running_peak.sub(v).is_negative() {
            running_peak = v.clone();
        } else {
            let dd = running_peak.sub(v);
            if max_dd.sub(&dd).is_negative() {
                max_dd = dd;
            }
        }
        if v.is_negative() {
            deficit_count += 1;
        }
        if v.is_positive() {
            positive_count += 1;
            cur_streak += 1;
            if cur_streak > longest_streak {
                longest_streak = cur_streak;
            }
        } else {
            non_positive_count += 1;
            cur_streak = 0;
        }
    }

    BigIntScan {
        sum,
        fh_sum,
        sh_sum,
        min_val,
        max_val,
        min_idx,
        max_idx,
        max_dd,
        deficit_count,
        non_positive_count,
        positive_count,
        longest_streak,
    }
}

fn evaluate_audit_bigint(
    input: &EarningsRecordInput,
    currency: Currency,
) -> Result<EarningsRecordAudit, InvalidEarningsRecordAudit> {
    let n = input.periods.len();
    let first_half_len = n / 2;
    let vals: Vec<ExactRational> = input
        .periods
        .iter()
        .map(|p| ExactRational::from_decimal(canonical_decimal(p.earnings.amount())))
        .collect();
    let s = scan_periods_bigint(&vals, first_half_len);

    let n_rat = ExactRational::new_reduced(BigInt::from(n), BigInt::from(1u8));
    let avg = s
        .sum
        .div(&n_rat)
        .ok_or(InvalidEarningsRecordAudit::EmptyPeriods)?;
    let range = s.max_val.sub(&s.min_val);

    let mut abs_dev_sum = ExactRational::zero();
    for v in &vals {
        abs_dev_sum = abs_dev_sum.add(&v.sub(&avg).abs());
    }
    let mad = abs_dev_sum
        .div(&n_rat)
        .ok_or(InvalidEarningsRecordAudit::EmptyPeriods)?;

    let (first_half_average, second_half_average) = if n >= 2 {
        let fh_n = ExactRational::new_reduced(BigInt::from(first_half_len), BigInt::from(1u8));
        let sh_n = ExactRational::new_reduced(BigInt::from(n - first_half_len), BigInt::from(1u8));
        (s.fh_sum.div(&fh_n), s.sh_sum.div(&sh_n))
    } else {
        (None, None)
    };

    let (range_to_average_ratio, mad_to_average_ratio) = if s.sum.is_positive() {
        (range.div(&avg), mad.div(&avg))
    } else {
        (None, None)
    };

    let to_money = |r: &ExactRational| -> Result<Money, InvalidEarningsRecordAudit> {
        Ok(canonical_money(r.to_exact_decimal(currency)?, currency))
    };
    let to_nn = |r: &ExactRational| -> Result<NonNegativeMoney, InvalidEarningsRecordAudit> {
        canonical_non_negative_money(r.to_exact_decimal(currency)?, currency)
    };

    Ok(EarningsRecordAudit {
        currency,
        period_count: n,
        cumulative_earnings: to_money(&s.sum)?,
        average_earnings: avg,
        min_earnings: to_money(&s.min_val)?,
        max_earnings: to_money(&s.max_val)?,
        min_period_index: s.min_idx,
        max_period_index: s.max_idx,
        earnings_range: to_nn(&range)?,
        mean_absolute_deviation: mad,
        peak_to_trough_drawdown: to_nn(&s.max_dd)?,
        deficit_period_count: s.deficit_count,
        non_positive_period_count: s.non_positive_count,
        positive_period_count: s.positive_count,
        longest_positive_streak: s.longest_streak,
        all_periods_positive: s.non_positive_count == 0,
        first_half_average,
        second_half_average,
        range_to_average_ratio,
        mad_to_average_ratio,
    })
}

#[cfg(test)]
pub(super) fn try_earnings_record_via_kernel_for_test(
    input: &EarningsRecordInput,
) -> Result<Option<EarningsRecordAudit>, InvalidEarningsRecordAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(super) fn evaluate_earnings_record_fallback_for_test(
    input: &EarningsRecordInput,
) -> Result<EarningsRecordAudit, InvalidEarningsRecordAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
