//! Multi-period sinking-fund principal retirement, realized below-par discount
//! acceleration, fixed-charge coverage amplification, and call-cleanup
//! extinguishment savings (Graham and Dodd, *Security Analysis*, Ch. 18-19 and
//! Ch. 26, p. 328: Francis H. Leggett 7% Preferred, Century Ribbon Mills
//! Preferred, Lawrence Portland Cement Debenture 5.5s, and Belding, Heminway 6s).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::sinking_fund_retirement::{
    KernelSinkingFundInput, KernelSinkingFundPeriod,
    MAX_SINKING_FUND_PERIODS as KERNEL_MAX_SINKING_FUND_PERIODS, SinkingFundKernelError,
    evaluate_sinking_fund_retirement,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum number of retirement periods admitted in one sinking-fund audit.
pub const MAX_SINKING_FUND_PERIODS: usize = KERNEL_MAX_SINKING_FUND_PERIODS;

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

fn kernel_i128_ratio_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_scaled_u128_ratio_to_exact(value: RationalU128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_scaled_i128_ratio_to_exact(value: RationalI128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(m_scale),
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
) -> Result<NonNegativeMoney, InvalidSinkingFundAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidSinkingFundAudit::Monetary(MoneyError::Overflow { currency }))
}

fn check_currency(expected: Currency, actual: Currency) -> Result<(), InvalidSinkingFundAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

/// One realized historical period of sinking-fund or voluntary senior-issue retirement.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SinkingFundPeriodSpec {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_applied: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub principal_retired: NonNegativeMoney,
}

fn deserialize_bounded_periods<'de, D>(
    deserializer: D,
) -> Result<Vec<SinkingFundPeriodSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct PeriodsVisitor;

    impl<'de> Visitor<'de> for PeriodsVisitor {
        type Value = Vec<SinkingFundPeriodSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a sequence of at most {MAX_SINKING_FUND_PERIODS} retirement periods"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element::<SinkingFundPeriodSpec>()? {
                if items.len() >= MAX_SINKING_FUND_PERIODS {
                    return Err(A::Error::custom(format!(
                        "sinking-fund audit exceeds maximum of {MAX_SINKING_FUND_PERIODS} periods"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(PeriodsVisitor)
}

/// Input bundle for [`SinkingFundAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SinkingFundInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_principal: NonNegativeMoney,
    /// Annual coupon or preferred-dividend rate in `[0, 1]`.
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub coupon_rate: Decimal,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub normalized_ebit: Money,
    /// Contractual call-redemption price per dollar of par (`>= 1`, e.g., `1.01`
    /// for Belding, Heminway 6s called at 101 or `1.10` for Leggett at 110).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub call_price_to_par: Decimal,
    #[serde(deserialize_with = "deserialize_bounded_periods")]
    pub periods: Vec<SinkingFundPeriodSpec>,
}

/// Exact Ch. 18-19 and Ch. 26 sinking-fund retirement audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct SinkingFundAudit {
    currency: Currency,
    period_count: usize,
    total_cash_applied: NonNegativeMoney,
    total_principal_retired: NonNegativeMoney,
    ending_principal: NonNegativeMoney,
    net_retirement_discount_gain: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    cumulative_retirement_fraction: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    remaining_principal_fraction: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    average_retirement_price_to_par: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    opening_annual_charge: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_annual_charge: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    annual_charge_saved: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    opening_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    ending_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    call_payoff_remaining: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_cash_to_extinguish: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    opening_full_call_cost: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    extinguishment_savings_vs_full_call: ExactRational,
    retired_at_net_discount: bool,
    fully_retired: bool,
}

/// Validation or arithmetic failure when constructing [`SinkingFundAudit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSinkingFundAudit {
    #[error("sinking-fund audit requires at least one period")]
    EmptyPeriods,
    #[error("period count {count} exceeds maximum {max}")]
    TooManyPeriods { count: usize, max: usize },
    #[error("opening principal must be strictly positive")]
    ZeroOpeningPrincipal,
    #[error("coupon rate must lie within [0, 1]")]
    InvalidCouponRate,
    #[error("call price to par must be at least 1")]
    InvalidCallPrice,
    #[error("cumulative principal retired exceeds opening principal")]
    RetirementExceedsPrincipal,
    #[error("monetary error in sinking-fund audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn validate_input(input: &SinkingFundInput) -> Result<Currency, InvalidSinkingFundAudit> {
    if input.periods.is_empty() {
        return Err(InvalidSinkingFundAudit::EmptyPeriods);
    }
    if input.periods.len() > MAX_SINKING_FUND_PERIODS {
        return Err(InvalidSinkingFundAudit::TooManyPeriods {
            count: input.periods.len(),
            max: MAX_SINKING_FUND_PERIODS,
        });
    }
    let currency = input.opening_principal.currency();
    check_currency(currency, input.normalized_ebit.currency())?;
    for p in &input.periods {
        check_currency(currency, p.cash_applied.currency())?;
        check_currency(currency, p.principal_retired.currency())?;
    }
    if input.opening_principal.amount().is_zero() {
        return Err(InvalidSinkingFundAudit::ZeroOpeningPrincipal);
    }
    if input.coupon_rate < Decimal::ZERO || input.coupon_rate > Decimal::ONE {
        return Err(InvalidSinkingFundAudit::InvalidCouponRate);
    }
    if input.call_price_to_par < Decimal::ONE {
        return Err(InvalidSinkingFundAudit::InvalidCallPrice);
    }
    let opening_q =
        ExactRational::from_decimal(canonical_decimal(input.opening_principal.amount()));
    let mut retired_q = ExactRational::zero();
    for p in &input.periods {
        retired_q = retired_q.add(&ExactRational::from_decimal(canonical_decimal(
            p.principal_retired.amount(),
        )));
    }
    if opening_q < retired_q {
        return Err(InvalidSinkingFundAudit::RetirementExceedsPrincipal);
    }
    Ok(currency)
}

struct ScaledSinkingFundInputs {
    m_scale: u32,
    kernel_input: KernelSinkingFundInput,
    periods: Vec<KernelSinkingFundPeriod>,
}

fn build_kernel_input(input: &SinkingFundInput) -> Option<ScaledSinkingFundInputs> {
    let mut m_scale = canonical_decimal(input.opening_principal.amount())
        .scale()
        .max(canonical_decimal(input.normalized_ebit.amount()).scale());
    for p in &input.periods {
        m_scale = m_scale
            .max(canonical_decimal(p.cash_applied.amount()).scale())
            .max(canonical_decimal(p.principal_retired.amount()).scale());
    }

    let coupon_norm = canonical_decimal(input.coupon_rate);
    let c_scale = coupon_norm.scale();
    let coupon_rate_num = decimal_to_scaled_u128(coupon_norm, c_scale)?;
    let coupon_rate_den = 10u128.checked_pow(c_scale)?;

    let call_norm = canonical_decimal(input.call_price_to_par);
    let k_scale = call_norm.scale();
    let call_price_num = decimal_to_scaled_u128(call_norm, k_scale)?;
    let call_price_den = 10u128.checked_pow(k_scale)?;

    let kernel_input = KernelSinkingFundInput {
        opening_principal: decimal_to_scaled_u128(
            canonical_decimal(input.opening_principal.amount()),
            m_scale,
        )?,
        coupon_rate_num,
        coupon_rate_den,
        normalized_ebit: decimal_to_scaled_i128(
            canonical_decimal(input.normalized_ebit.amount()),
            m_scale,
        )?,
        call_price_num,
        call_price_den,
    };

    let mut periods = Vec::with_capacity(input.periods.len());
    for p in &input.periods {
        periods.push(KernelSinkingFundPeriod {
            cash_applied: decimal_to_scaled_u128(
                canonical_decimal(p.cash_applied.amount()),
                m_scale,
            )?,
            principal_retired: decimal_to_scaled_u128(
                canonical_decimal(p.principal_retired.amount()),
                m_scale,
            )?,
        });
    }

    Some(ScaledSinkingFundInputs {
        m_scale,
        kernel_input,
        periods,
    })
}

fn try_audit_via_kernel(
    input: &SinkingFundInput,
    currency: Currency,
) -> Result<Option<SinkingFundAudit>, InvalidSinkingFundAudit> {
    let Some(scaled) = build_kernel_input(input) else {
        return Ok(None);
    };
    let k_out = match evaluate_sinking_fund_retirement(scaled.kernel_input, &scaled.periods) {
        Ok(out) => out,
        Err(SinkingFundKernelError::Overflow) => return Ok(None),
        Err(
            SinkingFundKernelError::EmptyPeriods
            | SinkingFundKernelError::TooManyPeriods
            | SinkingFundKernelError::ZeroOpeningPrincipal
            | SinkingFundKernelError::InvalidCouponRate
            | SinkingFundKernelError::InvalidCallPrice
            | SinkingFundKernelError::RetirementExceedsPrincipal,
        ) => unreachable!("validated before invoking kernel"),
    };

    let m = scaled.m_scale;
    let Some(tot_cash) = scaled_u128_to_normalized_decimal(k_out.total_cash_applied, m) else {
        return Ok(None);
    };
    let Some(tot_ret) = scaled_u128_to_normalized_decimal(k_out.total_principal_retired, m) else {
        return Ok(None);
    };
    let Some(end_p) = scaled_u128_to_normalized_decimal(k_out.ending_principal, m) else {
        return Ok(None);
    };
    let Some(disc_gain) = scaled_i128_to_normalized_decimal(k_out.net_retirement_discount_gain, m)
    else {
        return Ok(None);
    };

    Ok(Some(SinkingFundAudit {
        currency,
        period_count: k_out.period_count,
        total_cash_applied: canonical_non_negative_money(tot_cash, currency)?,
        total_principal_retired: canonical_non_negative_money(tot_ret, currency)?,
        ending_principal: canonical_non_negative_money(end_p, currency)?,
        net_retirement_discount_gain: canonical_money(disc_gain, currency),
        cumulative_retirement_fraction: kernel_u128_ratio_to_exact(
            k_out.cumulative_retirement_fraction,
        ),
        remaining_principal_fraction: kernel_u128_ratio_to_exact(
            k_out.remaining_principal_fraction,
        ),
        average_retirement_price_to_par: k_out
            .average_retirement_price_to_par
            .map(kernel_u128_ratio_to_exact),
        opening_annual_charge: kernel_scaled_u128_ratio_to_exact(k_out.opening_annual_charge, m),
        ending_annual_charge: kernel_scaled_u128_ratio_to_exact(k_out.ending_annual_charge, m),
        annual_charge_saved: kernel_scaled_u128_ratio_to_exact(k_out.annual_charge_saved, m),
        opening_coverage: k_out.opening_coverage.map(kernel_i128_ratio_to_exact),
        ending_coverage: k_out.ending_coverage.map(kernel_i128_ratio_to_exact),
        call_payoff_remaining: kernel_scaled_u128_ratio_to_exact(k_out.call_payoff_remaining, m),
        total_cash_to_extinguish: kernel_scaled_u128_ratio_to_exact(
            k_out.total_cash_to_extinguish,
            m,
        ),
        opening_full_call_cost: kernel_scaled_u128_ratio_to_exact(k_out.opening_full_call_cost, m),
        extinguishment_savings_vs_full_call: kernel_scaled_i128_ratio_to_exact(
            k_out.extinguishment_savings_vs_full_call,
            m,
        ),
        retired_at_net_discount: k_out.retired_at_net_discount,
        fully_retired: k_out.fully_retired,
    }))
}

fn evaluate_audit_bigint(
    input: &SinkingFundInput,
    currency: Currency,
) -> Result<SinkingFundAudit, InvalidSinkingFundAudit> {
    let q = |d: Decimal| ExactRational::from_decimal(canonical_decimal(d));
    let opening = q(input.opening_principal.amount());
    let coupon = q(input.coupon_rate);
    let ebit = q(input.normalized_ebit.amount());
    let call_px = q(input.call_price_to_par);

    let mut total_cash = ExactRational::zero();
    let mut total_retired = ExactRational::zero();
    for p in &input.periods {
        total_cash = total_cash.add(&q(p.cash_applied.amount()));
        total_retired = total_retired.add(&q(p.principal_retired.amount()));
    }
    let ending = opening.sub(&total_retired);
    let discount_gain = total_retired.sub(&total_cash);

    let cum_frac = total_retired
        .div(&opening)
        .ok_or(InvalidSinkingFundAudit::ZeroOpeningPrincipal)?;
    let rem_frac = ending
        .div(&opening)
        .ok_or(InvalidSinkingFundAudit::ZeroOpeningPrincipal)?;
    let avg_px = if total_retired.is_zero() {
        None
    } else {
        total_cash.div(&total_retired)
    };

    let open_chg = opening.mul(&coupon);
    let end_chg = ending.mul(&coupon);
    let saved_chg = total_retired.mul(&coupon);
    let open_cov = if open_chg.is_zero() {
        None
    } else {
        ebit.div(&open_chg)
    };
    let end_cov = if end_chg.is_zero() {
        None
    } else {
        ebit.div(&end_chg)
    };

    let call_rem = ending.mul(&call_px);
    let total_ext = total_cash.add(&call_rem);
    let full_call = opening.mul(&call_px);
    let savings = full_call.sub(&total_ext);
    let retired_at_net_discount = discount_gain.is_positive();
    let fully_retired = ending.is_zero();

    Ok(SinkingFundAudit {
        currency,
        period_count: input.periods.len(),
        total_cash_applied: canonical_non_negative_money(
            total_cash.to_exact_decimal(currency)?,
            currency,
        )?,
        total_principal_retired: canonical_non_negative_money(
            total_retired.to_exact_decimal(currency)?,
            currency,
        )?,
        ending_principal: canonical_non_negative_money(
            ending.to_exact_decimal(currency)?,
            currency,
        )?,
        net_retirement_discount_gain: canonical_money(
            discount_gain.to_exact_decimal(currency)?,
            currency,
        ),
        cumulative_retirement_fraction: cum_frac,
        remaining_principal_fraction: rem_frac,
        average_retirement_price_to_par: avg_px,
        opening_annual_charge: open_chg,
        ending_annual_charge: end_chg,
        annual_charge_saved: saved_chg,
        opening_coverage: open_cov,
        ending_coverage: end_cov,
        call_payoff_remaining: call_rem,
        total_cash_to_extinguish: total_ext,
        opening_full_call_cost: full_call,
        extinguishment_savings_vs_full_call: savings,
        retired_at_net_discount,
        fully_retired,
    })
}

impl SinkingFundAudit {
    /// Construct a validated Ch. 18-19 and Ch. 26 sinking-fund retirement audit.
    ///
    /// # Errors
    /// Returns [`InvalidSinkingFundAudit`] on currency mismatch, empty or
    /// oversized period list, zero opening principal, invalid coupon or call
    /// price, excess cumulative retirement, or exact `Decimal` overflow.
    pub fn try_new(input: &SinkingFundInput) -> Result<Self, InvalidSinkingFundAudit> {
        let currency = validate_input(input)?;
        if let Some(audit) = try_audit_via_kernel(input, currency)? {
            return Ok(audit);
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
    pub const fn total_cash_applied(&self) -> NonNegativeMoney {
        self.total_cash_applied
    }

    #[must_use]
    pub const fn total_principal_retired(&self) -> NonNegativeMoney {
        self.total_principal_retired
    }

    #[must_use]
    pub const fn ending_principal(&self) -> NonNegativeMoney {
        self.ending_principal
    }

    #[must_use]
    pub const fn net_retirement_discount_gain(&self) -> Money {
        self.net_retirement_discount_gain
    }

    #[must_use]
    pub fn cumulative_retirement_fraction_ratio_string(&self) -> String {
        self.cumulative_retirement_fraction.to_ratio_string()
    }

    #[must_use]
    pub fn remaining_principal_fraction_ratio_string(&self) -> String {
        self.remaining_principal_fraction.to_ratio_string()
    }

    #[must_use]
    pub fn average_retirement_price_to_par_ratio_string(&self) -> Option<String> {
        self.average_retirement_price_to_par
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn opening_annual_charge_ratio_string(&self) -> String {
        self.opening_annual_charge.to_ratio_string()
    }

    #[must_use]
    pub fn ending_annual_charge_ratio_string(&self) -> String {
        self.ending_annual_charge.to_ratio_string()
    }

    #[must_use]
    pub fn annual_charge_saved_ratio_string(&self) -> String {
        self.annual_charge_saved.to_ratio_string()
    }

    #[must_use]
    pub fn opening_coverage_ratio_string(&self) -> Option<String> {
        self.opening_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn ending_coverage_ratio_string(&self) -> Option<String> {
        self.ending_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn call_payoff_remaining_ratio_string(&self) -> String {
        self.call_payoff_remaining.to_ratio_string()
    }

    #[must_use]
    pub fn total_cash_to_extinguish_ratio_string(&self) -> String {
        self.total_cash_to_extinguish.to_ratio_string()
    }

    #[must_use]
    pub fn opening_full_call_cost_ratio_string(&self) -> String {
        self.opening_full_call_cost.to_ratio_string()
    }

    #[must_use]
    pub fn extinguishment_savings_vs_full_call_ratio_string(&self) -> String {
        self.extinguishment_savings_vs_full_call.to_ratio_string()
    }

    #[must_use]
    pub const fn retired_at_net_discount(&self) -> bool {
        self.retired_at_net_discount
    }

    #[must_use]
    pub const fn fully_retired(&self) -> bool {
        self.fully_retired
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn usd(v: Decimal) -> Money {
        Money::new(v, Currency::USD)
    }

    fn nn_usd(v: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::new(v, Currency::USD).unwrap()
    }

    #[test]
    fn belding_heminway_and_leggett_cases() {
        // Belding, Heminway 6s (Ch. 26, p. 329): 80% retired below par, 20% called at 101.
        let input = SinkingFundInput {
            opening_principal: nn_usd(Decimal::from_str_exact("1000000").unwrap()),
            coupon_rate: Decimal::from_str_exact("0.06").unwrap(),
            normalized_ebit: usd(Decimal::from_str_exact("120000").unwrap()),
            call_price_to_par: Decimal::from_str_exact("1.01").unwrap(),
            periods: vec![
                SinkingFundPeriodSpec {
                    cash_applied: nn_usd(Decimal::from_str_exact("280000").unwrap()),
                    principal_retired: nn_usd(Decimal::from_str_exact("400000").unwrap()),
                },
                SinkingFundPeriodSpec {
                    cash_applied: nn_usd(Decimal::from_str_exact("320000").unwrap()),
                    principal_retired: nn_usd(Decimal::from_str_exact("400000").unwrap()),
                },
            ],
        };
        let audit = SinkingFundAudit::try_new(&input).unwrap();
        assert_eq!(audit.cumulative_retirement_fraction_ratio_string(), "4/5");
        assert_eq!(audit.remaining_principal_fraction_ratio_string(), "1/5");
        assert_eq!(
            audit
                .average_retirement_price_to_par_ratio_string()
                .as_deref(),
            Some("3/4")
        );
        assert_eq!(audit.opening_coverage_ratio_string().as_deref(), Some("2"));
        assert_eq!(audit.ending_coverage_ratio_string().as_deref(), Some("10"));
        assert_eq!(
            audit.extinguishment_savings_vs_full_call_ratio_string(),
            "208000"
        );
        assert!(audit.retired_at_net_discount());
        assert!(!audit.fully_retired());
        assert_eq!(audit, evaluate_audit_bigint(&input, Currency::USD).unwrap());

        // Extreme monetary scale forces kernel None and exercises BigInt fallback cleanly.
        let huge = SinkingFundInput {
            opening_principal: nn_usd(
                Decimal::from_str_exact("1000000000000000000000000000").unwrap(),
            ),
            coupon_rate: Decimal::from_str_exact("0.07").unwrap(),
            normalized_ebit: usd(Decimal::from_str_exact("0.00000000000000000001").unwrap()),
            call_price_to_par: Decimal::from_str_exact("1.10").unwrap(),
            periods: vec![SinkingFundPeriodSpec {
                cash_applied: nn_usd(Decimal::from_str_exact("100").unwrap()),
                principal_retired: nn_usd(Decimal::from_str_exact("200").unwrap()),
            }],
        };
        assert!(
            try_audit_via_kernel(&huge, Currency::USD)
                .unwrap()
                .is_none()
        );
        let fallback = SinkingFundAudit::try_new(&huge).unwrap();
        assert!(fallback.retired_at_net_discount());
        assert!(!fallback.fully_retired());
    }

    #[test]
    fn rejects_invalid_and_oversized_sinking_fund_inputs() {
        let p = SinkingFundPeriodSpec {
            cash_applied: nn_usd(Decimal::from_str_exact("80").unwrap()),
            principal_retired: nn_usd(Decimal::from_str_exact("100").unwrap()),
        };
        let base = SinkingFundInput {
            opening_principal: nn_usd(Decimal::from_str_exact("1000").unwrap()),
            coupon_rate: Decimal::from_str_exact("0.05").unwrap(),
            normalized_ebit: usd(Decimal::from_str_exact("100").unwrap()),
            call_price_to_par: Decimal::from_str_exact("1.05").unwrap(),
            periods: vec![p],
        };
        assert!(matches!(
            SinkingFundAudit::try_new(&SinkingFundInput {
                periods: vec![],
                ..base.clone()
            }),
            Err(InvalidSinkingFundAudit::EmptyPeriods)
        ));
        assert!(matches!(
            SinkingFundAudit::try_new(&SinkingFundInput {
                periods: vec![p; MAX_SINKING_FUND_PERIODS + 1],
                ..base.clone()
            }),
            Err(InvalidSinkingFundAudit::TooManyPeriods { .. })
        ));
        assert!(matches!(
            SinkingFundAudit::try_new(&SinkingFundInput {
                opening_principal: nn_usd(Decimal::ZERO),
                ..base.clone()
            }),
            Err(InvalidSinkingFundAudit::ZeroOpeningPrincipal)
        ));
        assert!(matches!(
            SinkingFundAudit::try_new(&SinkingFundInput {
                coupon_rate: Decimal::from_str_exact("1.01").unwrap(),
                ..base.clone()
            }),
            Err(InvalidSinkingFundAudit::InvalidCouponRate)
        ));
        assert!(matches!(
            SinkingFundAudit::try_new(&SinkingFundInput {
                call_price_to_par: Decimal::from_str_exact("0.99").unwrap(),
                ..base.clone()
            }),
            Err(InvalidSinkingFundAudit::InvalidCallPrice)
        ));
        assert!(matches!(
            SinkingFundAudit::try_new(&SinkingFundInput {
                periods: vec![SinkingFundPeriodSpec {
                    cash_applied: nn_usd(Decimal::from_str_exact("500").unwrap()),
                    principal_retired: nn_usd(Decimal::from_str_exact("1001").unwrap()),
                }],
                ..base
            }),
            Err(InvalidSinkingFundAudit::RetirementExceedsPrincipal)
        ));
        // Bounded JSON deserialization rejects > MAX_SINKING_FUND_PERIODS before allocating.
        let oversized_json = serde_json::json!({
            "opening_principal": {"amount": "1000", "currency": "USD"},
            "coupon_rate": "0.05",
            "normalized_ebit": {"amount": "100", "currency": "USD"},
            "call_price_to_par": "1.05",
            "periods": vec![serde_json::json!({
                "cash_applied": {"amount": "10", "currency": "USD"},
                "principal_retired": {"amount": "10", "currency": "USD"}
            }); MAX_SINKING_FUND_PERIODS + 1]
        });
        assert!(serde_json::from_value::<SinkingFundInput>(oversized_json).is_err());
    }

    proptest! {
        #[test]
        fn prop_kernel_matches_bigint_and_coverage_amplifies(
            opening in 100_i64..=500_000,
            ret1_frac in 0_i64..=50,
            ret2_frac in 0_i64..=50,
            cash1 in 0_i64..=300_000,
            cash2 in 0_i64..=300_000,
            coupon_bps in 0_i64..=2_000,
            ebit in -100_000_i64..=200_000,
            call_bps in 10_000_i64..=12_000,
        ) {
            let r1 = (opening * ret1_frac) / 100;
            let r2 = ((opening - r1) * ret2_frac) / 100;
            let input = SinkingFundInput {
                opening_principal: nn_usd(Decimal::new(opening, 2)),
                coupon_rate: Decimal::new(coupon_bps, 4),
                normalized_ebit: usd(Decimal::new(ebit, 2)),
                call_price_to_par: Decimal::new(call_bps, 4),
                periods: vec![
                    SinkingFundPeriodSpec {
                        cash_applied: nn_usd(Decimal::new(cash1, 2)),
                        principal_retired: nn_usd(Decimal::new(r1, 2)),
                    },
                    SinkingFundPeriodSpec {
                        cash_applied: nn_usd(Decimal::new(cash2, 2)),
                        principal_retired: nn_usd(Decimal::new(r2, 2)),
                    },
                ],
            };
            let fast = try_audit_via_kernel(&input, Currency::USD).unwrap().unwrap();
            let slow = evaluate_audit_bigint(&input, Currency::USD).unwrap();
            prop_assert_eq!(&fast, &slow);
            prop_assert_eq!(SinkingFundAudit::try_new(&input).unwrap(), fast);

            // Conservation: total_cash_to_extinguish + extinguishment_savings = opening_full_call_cost.
            prop_assert_eq!(
                &slow.total_cash_to_extinguish
                    .add(&slow.extinguishment_savings_vs_full_call),
                &slow.opening_full_call_cost
            );
            // Coverage amplification when ebit > 0 and partially retired with positive coupon.
            if ebit > 0 && coupon_bps > 0 && r1 + r2 > 0 && !slow.fully_retired() {
                prop_assert!(
                    slow.opening_coverage.as_ref().unwrap()
                        < slow.ending_coverage.as_ref().unwrap()
                );
            }
        }
    }
}
