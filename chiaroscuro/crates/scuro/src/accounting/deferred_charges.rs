//! Ch. 32 (pp. 431-433): Multi-period deferred charges, balance-sheet
//! roll-forward conservation, Kraft Cheese / International Telephone &
//! Telegraph surplus write-off artifice, and immediate cash-expensing
//! restatement.

use std::fmt;

use num_bigint::BigInt;
use num_traits::Zero as _;
use rust_decimal::Decimal;
use scuro_kernel::deferred_charges::{
    DeferredChargeKernelError, KernelDeferredChargePeriod,
    MAX_DEFERRED_CHARGE_PERIODS as KERNEL_MAX_DEFERRED_CHARGE_PERIODS, evaluate_deferred_charges,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{decimal_to_scaled_i128, decimal_to_scaled_u128};
use crate::{Currency, Money, NonNegativeMoney};

/// Maximum number of reporting periods admitted in one deferred-charge audit.
pub const MAX_DEFERRED_CHARGE_PERIODS: usize = KERNEL_MAX_DEFERRED_CHARGE_PERIODS;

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

fn deserialize_bounded_periods<'de, D>(
    deserializer: D,
) -> Result<Vec<DeferredChargePeriodSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedPeriodsVisitor;

    impl<'de> Visitor<'de> for BoundedPeriodsVisitor {
        type Value = Vec<DeferredChargePeriodSpec>;

        fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                formatter,
                "a sequence of at most {MAX_DEFERRED_CHARGE_PERIODS} deferred-charge periods"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let cap = seq
                .size_hint()
                .unwrap_or(0)
                .min(MAX_DEFERRED_CHARGE_PERIODS);
            let mut items = Vec::with_capacity(cap);
            while let Some(item) = seq.next_element::<DeferredChargePeriodSpec>()? {
                if items.len() == MAX_DEFERRED_CHARGE_PERIODS {
                    return Err(A::Error::custom(format!(
                        "deferred charges accepts at most {MAX_DEFERRED_CHARGE_PERIODS} periods"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(BoundedPeriodsVisitor)
}

fn canonical_decimal(value: Decimal) -> Decimal {
    let normalized = value.normalize();
    if normalized.is_zero() {
        Decimal::ZERO
    } else {
        normalized
    }
}

fn serialize_exact_rational<S>(value: &ExactRational, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_str(&value.to_ratio_string())
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn decimal_to_bigint_scaled(value: Decimal, target_scale: u32) -> BigInt {
    let norm = value.normalize();
    let scale = norm.scale();
    let mantissa = BigInt::from(norm.mantissa());
    if target_scale >= scale {
        mantissa * pow10_bigint(target_scale - scale)
    } else {
        mantissa / pow10_bigint(scale - target_scale)
    }
}

fn scaled_u128_to_exact(value: u128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

fn scaled_i128_to_exact(value: i128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

/// One reporting period's deferred-charge outlays, amortization, and surplus write-offs.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeferredChargePeriodSpec {
    /// Net earnings reported in the income account for the period.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_earnings: Money,
    /// Total cash outlay incurred on deferrable items.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_outlay_incurred: NonNegativeMoney,
    /// Portion of `cash_outlay_incurred` charged directly to the period's income account.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub expensed_to_income: NonNegativeMoney,
    /// Amortization of deferred charges deducted in the period's income account.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub amortized_to_income: NonNegativeMoney,
    /// Write-off of deferred charges deducted directly from surplus (bypassing income).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub written_off_to_surplus: NonNegativeMoney,
}

/// Inputs for a Ch. 32 multi-period deferred-charge roll-forward audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DeferredChargesInput {
    /// Balance-sheet deferred-charge asset at the start of the window.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_deferred_balance: NonNegativeMoney,
    /// Ordered reporting periods (`1..=MAX_DEFERRED_CHARGE_PERIODS`).
    #[serde(deserialize_with = "deserialize_bounded_periods")]
    pub periods: Vec<DeferredChargePeriodSpec>,
}

/// Rejection reasons for [`DeferredChargesAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidDeferredChargesAudit {
    EmptyPeriods,
    TooManyPeriods {
        max: usize,
        actual: usize,
    },
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    ExpensedExceedsOutlay(usize),
    DeferredBalanceOverdraft(usize),
}

impl fmt::Display for InvalidDeferredChargesAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::EmptyPeriods => write!(f, "at least one deferred-charge period is required"),
            Self::TooManyPeriods { max, actual } => {
                write!(
                    f,
                    "too many deferred-charge periods: max {max}, got {actual}"
                )
            }
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::ExpensedExceedsOutlay(idx) => write!(
                f,
                "deferred-charge period {idx} expensed_to_income exceeds cash_outlay_incurred"
            ),
            Self::DeferredBalanceOverdraft(idx) => write!(
                f,
                "deferred-charge period {idx} reduces the deferred balance below zero"
            ),
        }
    }
}

impl std::error::Error for InvalidDeferredChargesAudit {}

/// Validated Ch. 32 multi-period deferred-charge audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DeferredChargesAudit {
    currency: Currency,
    period_count: usize,
    #[serde(serialize_with = "serialize_exact_rational")]
    opening_deferred_balance: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_deferred_balance: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_deferred_balance_change: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_cash_outlays: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_expensed_to_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_capitalized_additions: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_amortized_to_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_written_off_to_surplus: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_reported_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_surplus_restored_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_cash_expensed_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_overstatement_vs_cash_expensing: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_abs_period_deferral_distortion: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    max_abs_period_deferral_distortion: ExactRational,
    peak_distortion_period_index: usize,
    surplus_bypass_detected: bool,
    reported_overstates_cash_expensing: bool,
    deferral_cycle_self_canceled: bool,
}

impl DeferredChargesAudit {
    /// Validate inputs and evaluate the Ch. 32 deferred-charge audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::deferred_charges` and
    /// falls back to exact `BigInt` arithmetic whenever fixed-width scaling
    /// overflows.
    ///
    /// # Errors
    ///
    /// Returns [`InvalidDeferredChargesAudit`] on empty/excess periods,
    /// currency mismatch, period expensed amount exceeding cash outlay, or
    /// deferred-balance overdraft.
    pub fn try_new(input: &DeferredChargesInput) -> Result<Self, InvalidDeferredChargesAudit> {
        let currency = validate_input(input)?;
        if let Some(audit) = try_kernel_fast_path(input, currency) {
            return Ok(audit);
        }
        Ok(evaluate_bigint_fallback(input, currency))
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
    pub fn opening_deferred_balance_ratio_string(&self) -> String {
        self.opening_deferred_balance.to_ratio_string()
    }

    #[must_use]
    pub fn ending_deferred_balance_ratio_string(&self) -> String {
        self.ending_deferred_balance.to_ratio_string()
    }

    #[must_use]
    pub fn net_deferred_balance_change_ratio_string(&self) -> String {
        self.net_deferred_balance_change.to_ratio_string()
    }

    #[must_use]
    pub fn total_cash_outlays_ratio_string(&self) -> String {
        self.total_cash_outlays.to_ratio_string()
    }

    #[must_use]
    pub fn total_expensed_to_income_ratio_string(&self) -> String {
        self.total_expensed_to_income.to_ratio_string()
    }

    #[must_use]
    pub fn total_capitalized_additions_ratio_string(&self) -> String {
        self.total_capitalized_additions.to_ratio_string()
    }

    #[must_use]
    pub fn total_amortized_to_income_ratio_string(&self) -> String {
        self.total_amortized_to_income.to_ratio_string()
    }

    #[must_use]
    pub fn total_written_off_to_surplus_ratio_string(&self) -> String {
        self.total_written_off_to_surplus.to_ratio_string()
    }

    #[must_use]
    pub fn total_reported_earnings_ratio_string(&self) -> String {
        self.total_reported_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn total_surplus_restored_earnings_ratio_string(&self) -> String {
        self.total_surplus_restored_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn total_cash_expensed_earnings_ratio_string(&self) -> String {
        self.total_cash_expensed_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn cumulative_overstatement_vs_cash_expensing_ratio_string(&self) -> String {
        self.cumulative_overstatement_vs_cash_expensing
            .to_ratio_string()
    }

    #[must_use]
    pub fn total_abs_period_deferral_distortion_ratio_string(&self) -> String {
        self.total_abs_period_deferral_distortion.to_ratio_string()
    }

    #[must_use]
    pub fn max_abs_period_deferral_distortion_ratio_string(&self) -> String {
        self.max_abs_period_deferral_distortion.to_ratio_string()
    }

    #[must_use]
    pub const fn peak_distortion_period_index(&self) -> usize {
        self.peak_distortion_period_index
    }

    #[must_use]
    pub const fn surplus_bypass_detected(&self) -> bool {
        self.surplus_bypass_detected
    }

    #[must_use]
    pub const fn reported_overstates_cash_expensing(&self) -> bool {
        self.reported_overstates_cash_expensing
    }

    #[must_use]
    pub const fn deferral_cycle_self_canceled(&self) -> bool {
        self.deferral_cycle_self_canceled
    }
}

fn check_currency(expected: Currency, actual: Currency) -> Result<(), InvalidDeferredChargesAudit> {
    if actual != expected {
        return Err(InvalidDeferredChargesAudit::CurrencyMismatch { expected, actual });
    }
    Ok(())
}

fn monetary_scale(input: &DeferredChargesInput) -> u32 {
    let mut max_scale = input.opening_deferred_balance.amount().normalize().scale();
    for p in &input.periods {
        for d in [
            p.reported_earnings.amount(),
            p.cash_outlay_incurred.amount(),
            p.expensed_to_income.amount(),
            p.amortized_to_income.amount(),
            p.written_off_to_surplus.amount(),
        ] {
            max_scale = max_scale.max(d.normalize().scale());
        }
    }
    max_scale
}

fn validate_input(input: &DeferredChargesInput) -> Result<Currency, InvalidDeferredChargesAudit> {
    if input.periods.is_empty() {
        return Err(InvalidDeferredChargesAudit::EmptyPeriods);
    }
    if input.periods.len() > MAX_DEFERRED_CHARGE_PERIODS {
        return Err(InvalidDeferredChargesAudit::TooManyPeriods {
            max: MAX_DEFERRED_CHARGE_PERIODS,
            actual: input.periods.len(),
        });
    }

    let currency = input.opening_deferred_balance.currency();
    for p in &input.periods {
        check_currency(currency, p.reported_earnings.currency())?;
        check_currency(currency, p.cash_outlay_incurred.currency())?;
        check_currency(currency, p.expensed_to_income.currency())?;
        check_currency(currency, p.amortized_to_income.currency())?;
        check_currency(currency, p.written_off_to_surplus.currency())?;
    }

    for (idx, p) in input.periods.iter().enumerate() {
        if p.expensed_to_income.amount() > p.cash_outlay_incurred.amount() {
            return Err(InvalidDeferredChargesAudit::ExpensedExceedsOutlay(idx));
        }
    }

    let m_scale = monetary_scale(input);
    let mut bal = decimal_to_bigint_scaled(input.opening_deferred_balance.amount(), m_scale);
    for (idx, p) in input.periods.iter().enumerate() {
        let outlay = decimal_to_bigint_scaled(p.cash_outlay_incurred.amount(), m_scale);
        let expensed = decimal_to_bigint_scaled(p.expensed_to_income.amount(), m_scale);
        let amort = decimal_to_bigint_scaled(p.amortized_to_income.amount(), m_scale);
        let surplus = decimal_to_bigint_scaled(p.written_off_to_surplus.amount(), m_scale);
        let cap_add = outlay - expensed;
        let avail = &bal + &cap_add;
        let draw = &amort + &surplus;
        if avail < draw {
            return Err(InvalidDeferredChargesAudit::DeferredBalanceOverdraft(idx));
        }
        bal = avail - draw;
    }

    Ok(currency)
}

fn try_kernel_fast_path(
    input: &DeferredChargesInput,
    currency: Currency,
) -> Option<DeferredChargesAudit> {
    let m_scale = monetary_scale(input);
    let opening = decimal_to_scaled_u128(
        canonical_decimal(input.opening_deferred_balance.amount()),
        m_scale,
    )?;

    let mut periods = Vec::with_capacity(input.periods.len());
    for p in &input.periods {
        periods.push(KernelDeferredChargePeriod {
            reported_earnings: decimal_to_scaled_i128(
                canonical_decimal(p.reported_earnings.amount()),
                m_scale,
            )?,
            cash_outlay_incurred: decimal_to_scaled_u128(
                canonical_decimal(p.cash_outlay_incurred.amount()),
                m_scale,
            )?,
            expensed_to_income: decimal_to_scaled_u128(
                canonical_decimal(p.expensed_to_income.amount()),
                m_scale,
            )?,
            amortized_to_income: decimal_to_scaled_u128(
                canonical_decimal(p.amortized_to_income.amount()),
                m_scale,
            )?,
            written_off_to_surplus: decimal_to_scaled_u128(
                canonical_decimal(p.written_off_to_surplus.amount()),
                m_scale,
            )?,
        });
    }

    let audit = match evaluate_deferred_charges(opening, &periods) {
        Ok(audit) => audit,
        Err(DeferredChargeKernelError::Overflow) => return None,
        Err(_) => unreachable!("validated inputs cannot trigger kernel validation errors"),
    };

    Some(DeferredChargesAudit {
        currency,
        period_count: audit.period_count,
        opening_deferred_balance: scaled_u128_to_exact(audit.opening_deferred_balance, m_scale),
        ending_deferred_balance: scaled_u128_to_exact(audit.ending_deferred_balance, m_scale),
        net_deferred_balance_change: scaled_i128_to_exact(
            audit.net_deferred_balance_change,
            m_scale,
        ),
        total_cash_outlays: scaled_u128_to_exact(audit.total_cash_outlays, m_scale),
        total_expensed_to_income: scaled_u128_to_exact(audit.total_expensed_to_income, m_scale),
        total_capitalized_additions: scaled_u128_to_exact(
            audit.total_capitalized_additions,
            m_scale,
        ),
        total_amortized_to_income: scaled_u128_to_exact(audit.total_amortized_to_income, m_scale),
        total_written_off_to_surplus: scaled_u128_to_exact(
            audit.total_written_off_to_surplus,
            m_scale,
        ),
        total_reported_earnings: scaled_i128_to_exact(audit.total_reported_earnings, m_scale),
        total_surplus_restored_earnings: scaled_i128_to_exact(
            audit.total_surplus_restored_earnings,
            m_scale,
        ),
        total_cash_expensed_earnings: scaled_i128_to_exact(
            audit.total_cash_expensed_earnings,
            m_scale,
        ),
        cumulative_overstatement_vs_cash_expensing: scaled_i128_to_exact(
            audit.cumulative_overstatement_vs_cash_expensing,
            m_scale,
        ),
        total_abs_period_deferral_distortion: scaled_u128_to_exact(
            audit.total_abs_period_deferral_distortion,
            m_scale,
        ),
        max_abs_period_deferral_distortion: scaled_u128_to_exact(
            audit.max_abs_period_deferral_distortion,
            m_scale,
        ),
        peak_distortion_period_index: audit.peak_distortion_period_index,
        surplus_bypass_detected: audit.surplus_bypass_detected,
        reported_overstates_cash_expensing: audit.reported_overstates_cash_expensing,
        deferral_cycle_self_canceled: audit.deferral_cycle_self_canceled,
    })
}

fn evaluate_bigint_fallback(
    input: &DeferredChargesInput,
    currency: Currency,
) -> DeferredChargesAudit {
    let m_scale = monetary_scale(input);
    let m_den = pow10_bigint(m_scale);

    let opening = decimal_to_bigint_scaled(input.opening_deferred_balance.amount(), m_scale);
    let mut bal = opening.clone();
    let mut total_outlays = BigInt::zero();
    let mut total_expensed = BigInt::zero();
    let mut total_cap = BigInt::zero();
    let mut total_amort = BigInt::zero();
    let mut total_surplus = BigInt::zero();
    let mut total_reported = BigInt::zero();
    let mut total_cash_expensed = BigInt::zero();
    let mut total_abs_dist = BigInt::zero();
    let mut max_abs_dist = BigInt::zero();
    let mut peak_idx = 0usize;

    for (idx, p) in input.periods.iter().enumerate() {
        let rep = decimal_to_bigint_scaled(p.reported_earnings.amount(), m_scale);
        let outlay = decimal_to_bigint_scaled(p.cash_outlay_incurred.amount(), m_scale);
        let expensed = decimal_to_bigint_scaled(p.expensed_to_income.amount(), m_scale);
        let amort = decimal_to_bigint_scaled(p.amortized_to_income.amount(), m_scale);
        let surplus = decimal_to_bigint_scaled(p.written_off_to_surplus.amount(), m_scale);
        let cap = &outlay - &expensed;
        bal = &bal + &cap - &amort - &surplus;

        total_outlays += &outlay;
        total_expensed += &expensed;
        total_cap += &cap;
        total_amort += &amort;
        total_surplus += &surplus;
        total_reported += &rep;
        total_cash_expensed += &rep + &amort - &cap;

        let abs_dist = if cap >= amort {
            &cap - &amort
        } else {
            &amort - &cap
        };
        total_abs_dist += &abs_dist;
        if idx == 0 || abs_dist > max_abs_dist {
            max_abs_dist = abs_dist;
            peak_idx = idx;
        }
    }

    let net_change = &bal - &opening;
    let surplus_restored = &total_reported - &total_surplus;
    let overstatement = &total_reported - &total_cash_expensed;
    let surplus_bypass_detected = total_surplus > BigInt::zero();
    let reported_overstates_cash_expensing = overstatement > BigInt::zero();
    let deferral_cycle_self_canceled = overstatement.is_zero();

    let to_r = |v: BigInt| ExactRational::new_reduced(v, m_den.clone());
    DeferredChargesAudit {
        currency,
        period_count: input.periods.len(),
        opening_deferred_balance: to_r(opening),
        ending_deferred_balance: to_r(bal),
        net_deferred_balance_change: to_r(net_change),
        total_cash_outlays: to_r(total_outlays),
        total_expensed_to_income: to_r(total_expensed),
        total_capitalized_additions: to_r(total_cap),
        total_amortized_to_income: to_r(total_amort),
        total_written_off_to_surplus: to_r(total_surplus),
        total_reported_earnings: to_r(total_reported),
        total_surplus_restored_earnings: to_r(surplus_restored),
        total_cash_expensed_earnings: to_r(total_cash_expensed),
        cumulative_overstatement_vs_cash_expensing: to_r(overstatement),
        total_abs_period_deferral_distortion: to_r(total_abs_dist),
        max_abs_period_deferral_distortion: to_r(max_abs_dist),
        peak_distortion_period_index: peak_idx,
        surplus_bypass_detected,
        reported_overstates_cash_expensing,
        deferral_cycle_self_canceled,
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    use super::*;

    fn usd_signed(amount: Decimal) -> Money {
        Money::new(amount, Currency::USD)
    }

    fn usd(amount: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::try_from(Money::new(amount, Currency::USD)).expect("non-negative USD")
    }

    #[test]
    fn deferred_charges_fast_path_and_trailing_zeros() {
        let input = DeferredChargesInput {
            opening_deferred_balance: usd(Decimal::from_str_exact("0.00").unwrap()),
            periods: vec![
                DeferredChargePeriodSpec {
                    reported_earnings: usd_signed(Decimal::from_str_exact("2000000.00").unwrap()),
                    cash_outlay_incurred: usd(Decimal::from_str_exact("1000000.00").unwrap()),
                    expensed_to_income: usd(Decimal::from_str_exact("200000.00").unwrap()),
                    amortized_to_income: usd(Decimal::from_str_exact("100000.00").unwrap()),
                    written_off_to_surplus: usd(Decimal::from_str_exact("0.00").unwrap()),
                },
                DeferredChargePeriodSpec {
                    reported_earnings: usd_signed(Decimal::from_str_exact("1500000.00").unwrap()),
                    cash_outlay_incurred: usd(Decimal::from_str_exact("300000.00").unwrap()),
                    expensed_to_income: usd(Decimal::from_str_exact("300000.00").unwrap()),
                    amortized_to_income: usd(Decimal::from_str_exact("100000.00").unwrap()),
                    written_off_to_surplus: usd(Decimal::from_str_exact("600000.00").unwrap()),
                },
            ],
        };

        let fast = try_kernel_fast_path(&input, Currency::USD).expect("kernel fast path");
        let fallback = evaluate_bigint_fallback(&input, Currency::USD);
        let audit = DeferredChargesAudit::try_new(&input).unwrap();
        assert_eq!(audit, fast);
        assert_eq!(audit, fallback);
        assert_eq!(
            audit.cumulative_overstatement_vs_cash_expensing_ratio_string(),
            "600000"
        );
        assert!(audit.surplus_bypass_detected());
        assert!(audit.reported_overstates_cash_expensing());
        assert!(!audit.deferral_cycle_self_canceled());
    }

    #[test]
    fn deferred_charges_serde_bounds_and_overprecision_rejected() {
        let period = r#"{"reported_earnings":{"amount":"0","currency":"USD"},"cash_outlay_incurred":{"amount":"0","currency":"USD"},"expensed_to_income":{"amount":"0","currency":"USD"},"amortized_to_income":{"amount":"0","currency":"USD"},"written_off_to_surplus":{"amount":"0","currency":"USD"}}"#;
        let too_many = vec![period; MAX_DEFERRED_CHARGE_PERIODS + 1].join(",");
        let json = format!(
            r#"{{"opening_deferred_balance":{{"amount":"0","currency":"USD"}},"periods":[{too_many}]}}"#
        );
        assert!(serde_json::from_str::<DeferredChargesInput>(&json).is_err());

        let overprecise = r#"{"opening_deferred_balance":{"amount":"0.000000000000000000000000000001","currency":"USD"},"periods":[]}"#;
        assert!(serde_json::from_str::<DeferredChargesInput>(overprecise).is_err());
    }

    #[test]
    fn deferred_charges_bigint_fallback_handles_extreme_scale() {
        let huge = Decimal::MAX;
        let tiny = Decimal::new(1, 28);
        let input = DeferredChargesInput {
            opening_deferred_balance: usd(huge),
            periods: vec![DeferredChargePeriodSpec {
                reported_earnings: usd_signed(huge),
                cash_outlay_incurred: usd(tiny),
                expensed_to_income: usd(Decimal::ZERO),
                amortized_to_income: usd(Decimal::ZERO),
                written_off_to_surplus: usd(tiny),
            }],
        };
        assert!(try_kernel_fast_path(&input, Currency::USD).is_none());
        let audit = DeferredChargesAudit::try_new(&input).unwrap();
        assert!(audit.surplus_bypass_detected());
        assert!(audit.reported_overstates_cash_expensing());
    }

    proptest! {
        #[test]
        fn prop_deferred_charges_kernel_matches_bigint(
            opening in 0i64..=100_000,
            m_scale in 0u32..=4,
            rep0 in -100_000i64..=100_000,
            outlay0 in 0i64..=50_000,
            exp_frac0 in 0u32..=100,
            draw_frac0 in 0u32..=100,
            surplus_frac0 in 0u32..=100,
            rep1 in -100_000i64..=100_000,
            outlay1 in 0i64..=50_000,
            exp_frac1 in 0u32..=100,
            draw_frac1 in 0u32..=100,
            surplus_frac1 in 0u32..=100,
        ) {
            let exp0 = (i128::from(outlay0) * i128::from(exp_frac0)) / 100;
            let cap0 = i128::from(outlay0) - exp0;
            let avail0 = i128::from(opening) + cap0;
            let draw0 = (avail0 * i128::from(draw_frac0)) / 100;
            let sur0 = (draw0 * i128::from(surplus_frac0)) / 100;
            let am0 = draw0 - sur0;
            let bal1 = avail0 - draw0;

            let exp1 = (i128::from(outlay1) * i128::from(exp_frac1)) / 100;
            let cap1 = i128::from(outlay1) - exp1;
            let avail1 = bal1 + cap1;
            let draw1 = (avail1 * i128::from(draw_frac1)) / 100;
            let sur1 = (draw1 * i128::from(surplus_frac1)) / 100;
            let am1 = draw1 - sur1;

            let d = |v: i128| Decimal::from_i128_with_scale(v, m_scale);
            let input = DeferredChargesInput {
                opening_deferred_balance: usd(d(i128::from(opening))),
                periods: vec![
                    DeferredChargePeriodSpec {
                        reported_earnings: usd_signed(d(i128::from(rep0))),
                        cash_outlay_incurred: usd(d(i128::from(outlay0))),
                        expensed_to_income: usd(d(exp0)),
                        amortized_to_income: usd(d(am0)),
                        written_off_to_surplus: usd(d(sur0)),
                    },
                    DeferredChargePeriodSpec {
                        reported_earnings: usd_signed(d(i128::from(rep1))),
                        cash_outlay_incurred: usd(d(i128::from(outlay1))),
                        expensed_to_income: usd(d(exp1)),
                        amortized_to_income: usd(d(am1)),
                        written_off_to_surplus: usd(d(sur1)),
                    },
                ],
            };

            let fast = try_kernel_fast_path(&input, Currency::USD).expect("kernel fast path");
            let fallback = evaluate_bigint_fallback(&input, Currency::USD);
            prop_assert_eq!(fast, fallback);
        }
    }
}
