//! Capitalization structure, leverage crossover, and earnings amplification
//! analysis (Graham and Dodd, *Security Analysis*, Ch. 40, pp. 507-519:
//! Company A/B/C capitalization structure and p. 508 sensitivity table).

use std::cmp::Ordering;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::capitalization::{
    KernelCapitalizationInput, evaluate_capitalization_leverage, evaluate_leverage_sensitivity,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use super::senior_waterfall::{CoverageOutcome, classify_coverage, kernel_outcome_to_scuro};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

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

fn kernel_u128_ratio_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_i128_ratio_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn canonical_money(amount: Decimal, currency: Currency) -> Money {
    let mut normalized = amount.normalize();
    if normalized.is_zero() {
        normalized = Decimal::ZERO;
    }
    Money::new(normalized, currency)
}

fn canonical_non_negative_money(
    amount: Decimal,
    currency: Currency,
) -> Result<NonNegativeMoney, InvalidCapitalizationAnalysis> {
    let mut normalized = amount.normalize();
    if normalized.is_zero() {
        normalized = Decimal::ZERO;
    }
    NonNegativeMoney::new(normalized, currency)
        .map_err(|_| InvalidCapitalizationAnalysis::ArithmeticOverflow)
}

/// Price-free book capitalization and operating-earnings input for
/// [`CapitalizationLeverageAnalysis::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CapitalizationLeverageInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub senior_capital: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub common_capital: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub senior_charges: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub operating_earnings: Money,
}

/// Exact capitalization leverage decomposition, senior coverage, and earnings
/// amplification summary.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct CapitalizationLeverageAnalysis {
    currency: Currency,
    total_capital: NonNegativeMoney,
    common_earnings: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    roic: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    roe_common: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    senior_cost_rate: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    leverage_ratio: ExactRational,
    senior_coverage: CoverageOutcome,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    earnings_amplification_factor: Option<ExactRational>,
}

/// Input bundle for [`LeverageSensitivityAnalysis::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeverageSensitivityInput {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub base_operating_earnings: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub shifted_operating_earnings: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub senior_charges: NonNegativeMoney,
}

/// Comparative operating vs. common earnings percentage sensitivity between a
/// base scenario and a shifted operating-earnings scenario (Ch. 40, p. 508).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LeverageSensitivityAnalysis {
    currency: Currency,
    base_operating_earnings: Money,
    shifted_operating_earnings: Money,
    senior_charges: NonNegativeMoney,
    base_common_earnings: Money,
    shifted_common_earnings: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    amplification_factor: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    operating_change_pct: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    common_change_pct: ExactRational,
}

/// Rejection reasons for [`CapitalizationLeverageAnalysis::try_new`] and
/// [`LeverageSensitivityAnalysis::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCapitalizationAnalysis {
    #[error("common capital must be strictly positive")]
    ZeroCommonCapital,
    #[error("senior charges cannot be positive when senior capital is zero")]
    SeniorChargesWithoutSeniorCapital,
    #[error("base operating earnings must strictly exceed senior charges")]
    NonPositiveBaseCommonEarnings,
    #[error("currency mismatch in capitalization analysis input: {0}")]
    CurrencyMismatch(#[from] MoneyError),
    #[error("arithmetic overflow while computing capitalization analysis")]
    ArithmeticOverflow,
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidCapitalizationAnalysis> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

impl CapitalizationLeverageAnalysis {
    /// Construct a capitalization leverage decomposition.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::capitalization` and
    /// falls back to exact `BigInt` rational arithmetic if scaled integers
    /// exceed `u128`/`i128`.
    ///
    /// # Errors
    /// Returns [`InvalidCapitalizationAnalysis`] on zero common capital,
    /// senior charges without senior capital, currency mismatch, or monetary
    /// total overflow.
    pub fn try_new(
        input: &CapitalizationLeverageInput,
    ) -> Result<Self, InvalidCapitalizationAnalysis> {
        let currency = input.common_capital.currency();
        check_currency(currency, input.senior_capital.currency())?;
        check_currency(currency, input.senior_charges.currency())?;
        check_currency(currency, input.operating_earnings.currency())?;
        if input.common_capital.amount().is_zero() {
            return Err(InvalidCapitalizationAnalysis::ZeroCommonCapital);
        }
        if input.senior_capital.amount().is_zero() && !input.senior_charges.amount().is_zero() {
            return Err(InvalidCapitalizationAnalysis::SeniorChargesWithoutSeniorCapital);
        }
        if let Some(via_kernel) = try_capitalization_via_kernel(input, currency)? {
            return Ok(via_kernel);
        }
        evaluate_capitalization_bigint(input, currency)
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn total_capital(&self) -> NonNegativeMoney {
        self.total_capital
    }

    #[must_use]
    pub const fn common_earnings(&self) -> Money {
        self.common_earnings
    }

    #[must_use]
    pub const fn senior_coverage(&self) -> CoverageOutcome {
        self.senior_coverage
    }

    #[must_use]
    pub fn roic_ratio_string(&self) -> String {
        self.roic.to_ratio_string()
    }

    #[must_use]
    pub fn roe_common_ratio_string(&self) -> String {
        self.roe_common.to_ratio_string()
    }

    #[must_use]
    pub fn senior_cost_rate_ratio_string(&self) -> Option<String> {
        self.senior_cost_rate
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn leverage_ratio_string(&self) -> String {
        self.leverage_ratio.to_ratio_string()
    }

    #[must_use]
    pub fn earnings_amplification_factor_ratio_string(&self) -> Option<String> {
        self.earnings_amplification_factor
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    /// Exact comparison of `ROE_common` against `ROIC`.
    #[must_use]
    pub fn cmp_roe_to_roic(&self) -> Ordering {
        self.roe_common.cmp(&self.roic)
    }

    /// Returns `Some(true)` when levered and `ROIC > senior_cost_rate`
    /// (accretive leverage), `Some(false)` when levered and
    /// `ROIC <= senior_cost_rate`, and `None` when unlevered.
    #[must_use]
    pub fn is_leverage_accretive(&self) -> Option<bool> {
        self.senior_cost_rate
            .as_ref()
            .map(|cost| self.roic.cmp(cost) == Ordering::Greater)
    }
}

impl LeverageSensitivityAnalysis {
    /// Construct a comparative leverage sensitivity analysis (Ch. 40, p. 508).
    ///
    /// # Errors
    /// Returns [`InvalidCapitalizationAnalysis`] on non-positive base common
    /// earnings, currency mismatch, or monetary overflow.
    pub fn try_new(
        input: &LeverageSensitivityInput,
    ) -> Result<Self, InvalidCapitalizationAnalysis> {
        let currency = input.base_operating_earnings.currency();
        check_currency(currency, input.shifted_operating_earnings.currency())?;
        check_currency(currency, input.senior_charges.currency())?;
        if input.base_operating_earnings.amount() <= input.senior_charges.amount() {
            return Err(InvalidCapitalizationAnalysis::NonPositiveBaseCommonEarnings);
        }
        if let Some(via_kernel) = try_sensitivity_via_kernel(input, currency) {
            return Ok(via_kernel);
        }
        evaluate_sensitivity_bigint(input, currency)
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn base_common_earnings(&self) -> Money {
        self.base_common_earnings
    }

    #[must_use]
    pub const fn shifted_common_earnings(&self) -> Money {
        self.shifted_common_earnings
    }

    #[must_use]
    pub fn amplification_factor_ratio_string(&self) -> String {
        self.amplification_factor.to_ratio_string()
    }

    #[must_use]
    pub fn operating_change_pct_ratio_string(&self) -> String {
        self.operating_change_pct.to_ratio_string()
    }

    #[must_use]
    pub fn common_change_pct_ratio_string(&self) -> String {
        self.common_change_pct.to_ratio_string()
    }
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn decimal_to_scaled_bigint(value: Decimal, scale: u32) -> BigInt {
    let norm = value.normalize();
    let shift = scale - norm.scale();
    BigInt::from(norm.mantissa()) * pow10_bigint(shift)
}

fn bigint_to_decimal(value: &BigInt, scale: u32) -> Result<Decimal, InvalidCapitalizationAnalysis> {
    let ten = BigInt::from(10u8);
    let zero = BigInt::from(0u8);
    let mut reduced = value.clone();
    let mut reduced_scale = scale;
    while reduced_scale > 0 && &reduced % &ten == zero {
        reduced /= &ten;
        reduced_scale -= 1;
    }
    let mantissa =
        i128::try_from(&reduced).map_err(|_| InvalidCapitalizationAnalysis::ArithmeticOverflow)?;
    let mut dec = Decimal::try_from_i128_with_scale(mantissa, reduced_scale)
        .map_err(|_| InvalidCapitalizationAnalysis::ArithmeticOverflow)?
        .normalize();
    if dec.is_zero() {
        dec = Decimal::ZERO;
    }
    Ok(dec)
}

fn try_capitalization_via_kernel(
    input: &CapitalizationLeverageInput,
    currency: Currency,
) -> Result<Option<CapitalizationLeverageAnalysis>, InvalidCapitalizationAnalysis> {
    let scale = [
        input.senior_capital.amount(),
        input.common_capital.amount(),
        input.senior_charges.amount(),
        input.operating_earnings.amount(),
    ]
    .into_iter()
    .map(|d| d.normalize().scale())
    .max()
    .unwrap_or(0);

    let Some(senior_capital) =
        decimal_to_scaled_u128(input.senior_capital.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(common_capital) =
        decimal_to_scaled_u128(input.common_capital.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(senior_charges) =
        decimal_to_scaled_u128(input.senior_charges.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(operating_earnings) =
        decimal_to_scaled_i128(input.operating_earnings.amount().normalize(), scale)
    else {
        return Ok(None);
    };

    let Ok(out) = evaluate_capitalization_leverage(KernelCapitalizationInput {
        senior_capital,
        common_capital,
        senior_charges,
        operating_earnings,
    }) else {
        return Ok(None);
    };

    let Some(tot_cap_dec) = scaled_u128_to_normalized_decimal(out.total_capital, scale) else {
        return Ok(None);
    };
    let Some(comm_e_dec) = scaled_i128_to_normalized_decimal(out.common_earnings, scale) else {
        return Ok(None);
    };
    let Some(senior_coverage) = kernel_outcome_to_scuro(
        out.senior_coverage,
        canonical_money(input.operating_earnings.amount(), currency),
        canonical_non_negative_money(input.senior_charges.amount(), currency)?,
        scale,
    ) else {
        return Ok(None);
    };

    Ok(Some(CapitalizationLeverageAnalysis {
        currency,
        total_capital: canonical_non_negative_money(tot_cap_dec, currency)?,
        common_earnings: canonical_money(comm_e_dec, currency),
        roic: kernel_i128_ratio_to_exact(out.roic),
        roe_common: kernel_i128_ratio_to_exact(out.roe_common),
        senior_cost_rate: out.senior_cost_rate.map(kernel_u128_ratio_to_exact),
        leverage_ratio: kernel_u128_ratio_to_exact(out.leverage_ratio),
        senior_coverage,
        earnings_amplification_factor: out
            .earnings_amplification_factor
            .map(kernel_u128_ratio_to_exact),
    }))
}

fn evaluate_capitalization_bigint(
    input: &CapitalizationLeverageInput,
    currency: Currency,
) -> Result<CapitalizationLeverageAnalysis, InvalidCapitalizationAnalysis> {
    let scale = [
        input.senior_capital.amount(),
        input.common_capital.amount(),
        input.senior_charges.amount(),
        input.operating_earnings.amount(),
    ]
    .into_iter()
    .map(|d| d.normalize().scale())
    .max()
    .unwrap_or(0);

    let sc = decimal_to_scaled_bigint(input.senior_capital.amount(), scale);
    let cc = decimal_to_scaled_bigint(input.common_capital.amount(), scale);
    let ch = decimal_to_scaled_bigint(input.senior_charges.amount(), scale);
    let op = decimal_to_scaled_bigint(input.operating_earnings.amount(), scale);

    let total_cap = &sc + &cc;
    let common_e = &op - &ch;

    let roic = ExactRational::new_reduced(op.clone(), total_cap.clone());
    let roe_common = ExactRational::new_reduced(common_e.clone(), cc.clone());
    let senior_cost_rate = if sc > BigInt::from(0) {
        Some(ExactRational::new_reduced(ch, sc.clone()))
    } else {
        None
    };
    let leverage_ratio = ExactRational::new_reduced(sc, cc);
    let senior_coverage = classify_coverage(
        canonical_money(input.operating_earnings.amount(), currency),
        canonical_non_negative_money(input.senior_charges.amount(), currency)?,
    )
    .map_err(|_| InvalidCapitalizationAnalysis::ArithmeticOverflow)?;
    let earnings_amplification_factor = if common_e > BigInt::from(0) {
        Some(ExactRational::new_reduced(op, common_e.clone()))
    } else {
        None
    };

    Ok(CapitalizationLeverageAnalysis {
        currency,
        total_capital: canonical_non_negative_money(
            bigint_to_decimal(&total_cap, scale)?,
            currency,
        )?,
        common_earnings: canonical_money(bigint_to_decimal(&common_e, scale)?, currency),
        roic,
        roe_common,
        senior_cost_rate,
        leverage_ratio,
        senior_coverage,
        earnings_amplification_factor,
    })
}

fn try_sensitivity_via_kernel(
    input: &LeverageSensitivityInput,
    currency: Currency,
) -> Option<LeverageSensitivityAnalysis> {
    let scale = [
        input.base_operating_earnings.amount(),
        input.shifted_operating_earnings.amount(),
        input.senior_charges.amount(),
    ]
    .into_iter()
    .map(|d| d.normalize().scale())
    .max()
    .unwrap_or(0);

    let base_op =
        decimal_to_scaled_i128(input.base_operating_earnings.amount().normalize(), scale)?;
    let shifted_op =
        decimal_to_scaled_i128(input.shifted_operating_earnings.amount().normalize(), scale)?;
    let charges = decimal_to_scaled_u128(input.senior_charges.amount().normalize(), scale)?;

    let out = evaluate_leverage_sensitivity(base_op, shifted_op, charges).ok()?;
    let base_comm_dec = scaled_i128_to_normalized_decimal(out.base_common_earnings, scale)?;
    let shifted_comm_dec = scaled_i128_to_normalized_decimal(out.shifted_common_earnings, scale)?;

    Some(LeverageSensitivityAnalysis {
        currency,
        base_operating_earnings: canonical_money(input.base_operating_earnings.amount(), currency),
        shifted_operating_earnings: canonical_money(
            input.shifted_operating_earnings.amount(),
            currency,
        ),
        senior_charges: canonical_non_negative_money(input.senior_charges.amount(), currency)
            .ok()?,
        base_common_earnings: canonical_money(base_comm_dec, currency),
        shifted_common_earnings: canonical_money(shifted_comm_dec, currency),
        amplification_factor: kernel_u128_ratio_to_exact(out.amplification_factor),
        operating_change_pct: kernel_i128_ratio_to_exact(out.operating_change_pct),
        common_change_pct: kernel_i128_ratio_to_exact(out.common_change_pct),
    })
}

fn evaluate_sensitivity_bigint(
    input: &LeverageSensitivityInput,
    currency: Currency,
) -> Result<LeverageSensitivityAnalysis, InvalidCapitalizationAnalysis> {
    let scale = [
        input.base_operating_earnings.amount(),
        input.shifted_operating_earnings.amount(),
        input.senior_charges.amount(),
    ]
    .into_iter()
    .map(|d| d.normalize().scale())
    .max()
    .unwrap_or(0);

    let base_op = decimal_to_scaled_bigint(input.base_operating_earnings.amount(), scale);
    let shifted_op = decimal_to_scaled_bigint(input.shifted_operating_earnings.amount(), scale);
    let charges = decimal_to_scaled_bigint(input.senior_charges.amount(), scale);

    let base_comm = &base_op - &charges;
    let shifted_comm = &shifted_op - &charges;
    let delta = &shifted_op - &base_op;

    Ok(LeverageSensitivityAnalysis {
        currency,
        base_operating_earnings: canonical_money(input.base_operating_earnings.amount(), currency),
        shifted_operating_earnings: canonical_money(
            input.shifted_operating_earnings.amount(),
            currency,
        ),
        senior_charges: canonical_non_negative_money(input.senior_charges.amount(), currency)?,
        base_common_earnings: canonical_money(bigint_to_decimal(&base_comm, scale)?, currency),
        shifted_common_earnings: canonical_money(
            bigint_to_decimal(&shifted_comm, scale)?,
            currency,
        ),
        amplification_factor: ExactRational::new_reduced(base_op.clone(), base_comm.clone()),
        operating_change_pct: ExactRational::new_reduced(delta.clone(), base_op),
        common_change_pct: ExactRational::new_reduced(delta, base_comm),
    })
}

#[cfg(test)]
pub(crate) fn try_capitalization_via_kernel_for_test(
    input: &CapitalizationLeverageInput,
) -> Result<Option<CapitalizationLeverageAnalysis>, InvalidCapitalizationAnalysis> {
    let currency = input.common_capital.currency();
    check_currency(currency, input.senior_capital.currency())?;
    check_currency(currency, input.senior_charges.currency())?;
    check_currency(currency, input.operating_earnings.currency())?;
    if input.common_capital.amount().is_zero() {
        return Err(InvalidCapitalizationAnalysis::ZeroCommonCapital);
    }
    if input.senior_capital.amount().is_zero() && !input.senior_charges.amount().is_zero() {
        return Err(InvalidCapitalizationAnalysis::SeniorChargesWithoutSeniorCapital);
    }
    try_capitalization_via_kernel(input, currency)
}

#[cfg(test)]
pub(crate) fn evaluate_capitalization_fallback_for_test(
    input: &CapitalizationLeverageInput,
) -> Result<CapitalizationLeverageAnalysis, InvalidCapitalizationAnalysis> {
    let currency = input.common_capital.currency();
    check_currency(currency, input.senior_capital.currency())?;
    check_currency(currency, input.senior_charges.currency())?;
    check_currency(currency, input.operating_earnings.currency())?;
    if input.common_capital.amount().is_zero() {
        return Err(InvalidCapitalizationAnalysis::ZeroCommonCapital);
    }
    if input.senior_capital.amount().is_zero() && !input.senior_charges.amount().is_zero() {
        return Err(InvalidCapitalizationAnalysis::SeniorChargesWithoutSeniorCapital);
    }
    evaluate_capitalization_bigint(input, currency)
}

#[cfg(test)]
pub(crate) fn try_sensitivity_via_kernel_for_test(
    input: &LeverageSensitivityInput,
) -> Result<Option<LeverageSensitivityAnalysis>, InvalidCapitalizationAnalysis> {
    let currency = input.base_operating_earnings.currency();
    check_currency(currency, input.shifted_operating_earnings.currency())?;
    check_currency(currency, input.senior_charges.currency())?;
    if input.base_operating_earnings.amount() <= input.senior_charges.amount() {
        return Err(InvalidCapitalizationAnalysis::NonPositiveBaseCommonEarnings);
    }
    Ok(try_sensitivity_via_kernel(input, currency))
}

#[cfg(test)]
pub(crate) fn evaluate_sensitivity_fallback_for_test(
    input: &LeverageSensitivityInput,
) -> Result<LeverageSensitivityAnalysis, InvalidCapitalizationAnalysis> {
    let currency = input.base_operating_earnings.currency();
    check_currency(currency, input.shifted_operating_earnings.currency())?;
    check_currency(currency, input.senior_charges.currency())?;
    if input.base_operating_earnings.amount() <= input.senior_charges.amount() {
        return Err(InvalidCapitalizationAnalysis::NonPositiveBaseCommonEarnings);
    }
    evaluate_sensitivity_bigint(input, currency)
}
