//! Operating ratio, fixed-charge ratio, net-to-gross margin of safety, high
//! operating-ratio illusion at equal coverage, and gross-revenue decline
//! breakeven stress analysis (Graham and Dodd, *Security Analysis*, Ch. 15,
//! pp. 190-201, and Ch. 49 Form I & II, pp. 655-659: Union Pacific vs.
//! Rock Island).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::operating_ratio_safety::{
    KernelOperatingRatioInput, OperatingRatioKernelError, evaluate_operating_ratio_safety,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::decimal_to_scaled_u128;
use crate::{Currency, Money, NonNegativeMoney};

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
    NonNegativeMoney::try_from(money).map_err(serde::de::Error::custom)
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

fn canonical_decimal(value: Decimal) -> Decimal {
    let normalized = value.normalize();
    if normalized.is_zero() {
        Decimal::ZERO
    } else {
        normalized
    }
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

fn kernel_u128_ratio_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_i128_ratio_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_scaled_i128_ratio_to_exact(value: RationalI128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

/// Inputs for an operating-ratio, margin-of-safety, and revenue-decline stress audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OperatingRatioSafetyInput {
    /// Gross operating revenues (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub gross_revenues: NonNegativeMoney,
    /// Total operating expenses and operating taxes before fixed charges.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub operating_expenses: NonNegativeMoney,
    /// Annual fixed charges (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub fixed_charges: NonNegativeMoney,
    /// Annual preferred dividend requirements (`0` if no preferred stock).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub preferred_dividends: NonNegativeMoney,
    /// Caller-supplied gross-revenue decline fraction in `[0, 1)`.
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub revenue_decline_fraction: Decimal,
    /// Share of operating expenses that varies proportionally with gross revenues in `[0, 1]`.
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub variable_expense_share: Decimal,
}

/// Rejection reasons for [`OperatingRatioSafetyAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidOperatingRatioSafetyAudit {
    ZeroGrossRevenues,
    ZeroFixedCharges,
    InvalidRevenueDecline,
    InvalidVariableExpenseShare,
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
}

impl fmt::Display for InvalidOperatingRatioSafetyAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroGrossRevenues => write!(f, "gross revenues must be strictly positive"),
            Self::ZeroFixedCharges => write!(f, "fixed charges must be strictly positive"),
            Self::InvalidRevenueDecline => {
                write!(f, "revenue decline fraction must lie in [0, 1)")
            }
            Self::InvalidVariableExpenseShare => {
                write!(f, "variable expense share must lie in [0, 1]")
            }
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
        }
    }
}

impl std::error::Error for InvalidOperatingRatioSafetyAudit {}

/// Validated Form I operating-ratio, margin-of-safety, and revenue-shock audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct OperatingRatioSafetyAudit {
    currency: Currency,
    #[serde(serialize_with = "serialize_exact_rational")]
    operating_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_after_fixed_charges: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    balance_for_common: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    operating_ratio: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    operating_income_ratio: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    fixed_charge_ratio: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    preferred_dividend_ratio: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_to_gross_margin_of_safety: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    common_balance_to_gross: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    fixed_charge_coverage: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    overall_senior_coverage: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    shocked_operating_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    shocked_fixed_charge_coverage: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    breakeven_revenue_decline: Option<ExactRational>,
    shocked_covers_fixed_charges: bool,
}

impl OperatingRatioSafetyAudit {
    /// Validate inputs and evaluate the Form I operating-ratio and margin-of-safety audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::operating_ratio_safety`
    /// and falls back to exact `BigInt` arithmetic whenever fixed-width scaling
    /// overflows.
    ///
    /// # Errors
    ///
    /// Returns [`InvalidOperatingRatioSafetyAudit`] on currency mismatch, zero
    /// gross revenues, zero fixed charges, or out-of-range shock/cost shares.
    pub fn try_new(
        input: &OperatingRatioSafetyInput,
    ) -> Result<Self, InvalidOperatingRatioSafetyAudit> {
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
    pub fn operating_income_ratio_value_string(&self) -> String {
        self.operating_income.to_ratio_string()
    }

    #[must_use]
    pub fn net_after_fixed_charges_ratio_string(&self) -> String {
        self.net_after_fixed_charges.to_ratio_string()
    }

    #[must_use]
    pub fn balance_for_common_ratio_string(&self) -> String {
        self.balance_for_common.to_ratio_string()
    }

    #[must_use]
    pub fn operating_ratio_string(&self) -> String {
        self.operating_ratio.to_ratio_string()
    }

    #[must_use]
    pub fn operating_income_to_gross_ratio_string(&self) -> String {
        self.operating_income_ratio.to_ratio_string()
    }

    #[must_use]
    pub fn fixed_charge_ratio_string(&self) -> String {
        self.fixed_charge_ratio.to_ratio_string()
    }

    #[must_use]
    pub fn preferred_dividend_ratio_string(&self) -> String {
        self.preferred_dividend_ratio.to_ratio_string()
    }

    #[must_use]
    pub fn net_to_gross_margin_of_safety_ratio_string(&self) -> String {
        self.net_to_gross_margin_of_safety.to_ratio_string()
    }

    #[must_use]
    pub fn common_balance_to_gross_ratio_string(&self) -> String {
        self.common_balance_to_gross.to_ratio_string()
    }

    #[must_use]
    pub fn fixed_charge_coverage_ratio_string(&self) -> String {
        self.fixed_charge_coverage.to_ratio_string()
    }

    #[must_use]
    pub fn overall_senior_coverage_ratio_string(&self) -> String {
        self.overall_senior_coverage.to_ratio_string()
    }

    #[must_use]
    pub fn shocked_operating_income_ratio_string(&self) -> String {
        self.shocked_operating_income.to_ratio_string()
    }

    #[must_use]
    pub fn shocked_fixed_charge_coverage_ratio_string(&self) -> String {
        self.shocked_fixed_charge_coverage.to_ratio_string()
    }

    #[must_use]
    pub fn breakeven_revenue_decline_ratio_string(&self) -> Option<String> {
        self.breakeven_revenue_decline
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub const fn shocked_covers_fixed_charges(&self) -> bool {
        self.shocked_covers_fixed_charges
    }
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidOperatingRatioSafetyAudit> {
    if actual != expected {
        return Err(InvalidOperatingRatioSafetyAudit::CurrencyMismatch { expected, actual });
    }
    Ok(())
}

fn validate_input(
    input: &OperatingRatioSafetyInput,
) -> Result<Currency, InvalidOperatingRatioSafetyAudit> {
    let currency = input.gross_revenues.currency();
    check_currency(currency, input.operating_expenses.currency())?;
    check_currency(currency, input.fixed_charges.currency())?;
    check_currency(currency, input.preferred_dividends.currency())?;

    if input.gross_revenues.amount().is_zero() {
        return Err(InvalidOperatingRatioSafetyAudit::ZeroGrossRevenues);
    }
    if input.fixed_charges.amount().is_zero() {
        return Err(InvalidOperatingRatioSafetyAudit::ZeroFixedCharges);
    }
    if input.revenue_decline_fraction < Decimal::ZERO
        || input.revenue_decline_fraction >= Decimal::ONE
    {
        return Err(InvalidOperatingRatioSafetyAudit::InvalidRevenueDecline);
    }
    if input.variable_expense_share < Decimal::ZERO || input.variable_expense_share > Decimal::ONE {
        return Err(InvalidOperatingRatioSafetyAudit::InvalidVariableExpenseShare);
    }
    Ok(currency)
}

fn monetary_scale(input: &OperatingRatioSafetyInput) -> u32 {
    [
        input.gross_revenues.amount(),
        input.operating_expenses.amount(),
        input.fixed_charges.amount(),
        input.preferred_dividends.amount(),
    ]
    .into_iter()
    .map(|d| d.normalize().scale())
    .max()
    .unwrap_or(0)
}

fn try_kernel_fast_path(
    input: &OperatingRatioSafetyInput,
    currency: Currency,
) -> Option<OperatingRatioSafetyAudit> {
    let m_scale = monetary_scale(input);
    let d_scale = input.revenue_decline_fraction.normalize().scale();
    let v_scale = input.variable_expense_share.normalize().scale();

    let d_den = 10u128.checked_pow(d_scale)?;
    let v_den = 10u128.checked_pow(v_scale)?;

    let kernel_input = KernelOperatingRatioInput {
        gross_revenues: decimal_to_scaled_u128(
            canonical_decimal(input.gross_revenues.amount()),
            m_scale,
        )?,
        operating_expenses: decimal_to_scaled_u128(
            canonical_decimal(input.operating_expenses.amount()),
            m_scale,
        )?,
        fixed_charges: decimal_to_scaled_u128(
            canonical_decimal(input.fixed_charges.amount()),
            m_scale,
        )?,
        preferred_dividends: decimal_to_scaled_u128(
            canonical_decimal(input.preferred_dividends.amount()),
            m_scale,
        )?,
        revenue_decline_num: decimal_to_scaled_u128(
            canonical_decimal(input.revenue_decline_fraction),
            d_scale,
        )?,
        revenue_decline_den: d_den,
        variable_expense_share_num: decimal_to_scaled_u128(
            canonical_decimal(input.variable_expense_share),
            v_scale,
        )?,
        variable_expense_share_den: v_den,
    };

    let audit = match evaluate_operating_ratio_safety(kernel_input) {
        Ok(audit) => audit,
        Err(OperatingRatioKernelError::Overflow) => return None,
        Err(_) => unreachable!("validated inputs cannot trigger kernel validation errors"),
    };

    let m_den = pow10_bigint(m_scale);
    Some(OperatingRatioSafetyAudit {
        currency,
        operating_income: ExactRational::new_reduced(
            BigInt::from(audit.operating_income),
            m_den.clone(),
        ),
        net_after_fixed_charges: ExactRational::new_reduced(
            BigInt::from(audit.net_after_fixed_charges),
            m_den.clone(),
        ),
        balance_for_common: ExactRational::new_reduced(
            BigInt::from(audit.balance_for_common),
            m_den,
        ),
        operating_ratio: kernel_u128_ratio_to_exact(audit.operating_ratio),
        operating_income_ratio: kernel_i128_ratio_to_exact(audit.operating_income_ratio),
        fixed_charge_ratio: kernel_u128_ratio_to_exact(audit.fixed_charge_ratio),
        preferred_dividend_ratio: kernel_u128_ratio_to_exact(audit.preferred_dividend_ratio),
        net_to_gross_margin_of_safety: kernel_i128_ratio_to_exact(
            audit.net_to_gross_margin_of_safety,
        ),
        common_balance_to_gross: kernel_i128_ratio_to_exact(audit.common_balance_to_gross),
        fixed_charge_coverage: kernel_i128_ratio_to_exact(audit.fixed_charge_coverage),
        overall_senior_coverage: kernel_i128_ratio_to_exact(audit.overall_senior_coverage),
        shocked_operating_income: kernel_scaled_i128_ratio_to_exact(
            audit.shocked_operating_income,
            m_scale,
        ),
        shocked_fixed_charge_coverage: kernel_i128_ratio_to_exact(
            audit.shocked_fixed_charge_coverage,
        ),
        breakeven_revenue_decline: audit
            .breakeven_revenue_decline
            .map(kernel_i128_ratio_to_exact),
        shocked_covers_fixed_charges: audit.shocked_covers_fixed_charges,
    })
}

fn evaluate_bigint_fallback(
    input: &OperatingRatioSafetyInput,
    currency: Currency,
) -> OperatingRatioSafetyAudit {
    let m_scale = monetary_scale(input);
    let d_scale = input.revenue_decline_fraction.normalize().scale();
    let v_scale = input.variable_expense_share.normalize().scale();
    let m_den = pow10_bigint(m_scale);

    let gross = decimal_to_bigint_scaled(input.gross_revenues.amount(), m_scale);
    let opex = decimal_to_bigint_scaled(input.operating_expenses.amount(), m_scale);
    let fc = decimal_to_bigint_scaled(input.fixed_charges.amount(), m_scale);
    let pref = decimal_to_bigint_scaled(input.preferred_dividends.amount(), m_scale);
    let d_num = decimal_to_bigint_scaled(input.revenue_decline_fraction, d_scale);
    let d_den = pow10_bigint(d_scale);
    let v_num = decimal_to_bigint_scaled(input.variable_expense_share, v_scale);
    let v_den = pow10_bigint(v_scale);

    let ebit = &gross - &opex;
    let net_after_fc = &ebit - &fc;
    let common_bal = &net_after_fc - &pref;
    let total_senior = &fc + &pref;

    let combined_den = &d_den * &v_den;
    let shocked_num =
        &gross * (&d_den - &d_num) * &v_den - &opex * (&combined_den - &d_num * &v_num);
    let shocked_covers_fixed_charges = shocked_num >= &fc * &combined_den;

    let cm_scaled = &gross * &v_den - &opex * &v_num;
    let breakeven_revenue_decline = if cm_scaled > BigInt::from(0u8) {
        Some(ExactRational::new_reduced(
            &net_after_fc * &v_den,
            cm_scaled,
        ))
    } else {
        None
    };

    OperatingRatioSafetyAudit {
        currency,
        operating_income: ExactRational::new_reduced(ebit.clone(), m_den.clone()),
        net_after_fixed_charges: ExactRational::new_reduced(net_after_fc.clone(), m_den.clone()),
        balance_for_common: ExactRational::new_reduced(common_bal.clone(), m_den.clone()),
        operating_ratio: ExactRational::new_reduced(opex, gross.clone()),
        operating_income_ratio: ExactRational::new_reduced(ebit.clone(), gross.clone()),
        fixed_charge_ratio: ExactRational::new_reduced(fc.clone(), gross.clone()),
        preferred_dividend_ratio: ExactRational::new_reduced(pref, gross.clone()),
        net_to_gross_margin_of_safety: ExactRational::new_reduced(net_after_fc, gross.clone()),
        common_balance_to_gross: ExactRational::new_reduced(common_bal, gross),
        fixed_charge_coverage: ExactRational::new_reduced(ebit.clone(), fc.clone()),
        overall_senior_coverage: ExactRational::new_reduced(ebit, total_senior),
        shocked_operating_income: ExactRational::new_reduced(
            shocked_num.clone(),
            &combined_den * &m_den,
        ),
        shocked_fixed_charge_coverage: ExactRational::new_reduced(shocked_num, &fc * &combined_den),
        breakeven_revenue_decline,
        shocked_covers_fixed_charges,
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn d(s: &str) -> Decimal {
        Decimal::from_str_exact(s).unwrap()
    }

    fn nn_usd(amount: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::new(amount, Currency::USD).unwrap()
    }

    #[test]
    fn equal_coverage_high_operating_ratio_illusion_and_form_i_partition() {
        let low_op = OperatingRatioSafetyInput {
            gross_revenues: nn_usd(d("1000.00")),
            operating_expenses: nn_usd(d("600.00")),
            fixed_charges: nn_usd(d("200.00")),
            preferred_dividends: nn_usd(d("50.00")),
            revenue_decline_fraction: d("0.10"),
            variable_expense_share: d("0"),
        };
        let high_op = OperatingRatioSafetyInput {
            gross_revenues: nn_usd(d("1000.00")),
            operating_expenses: nn_usd(d("900.00")),
            fixed_charges: nn_usd(d("50.00")),
            preferred_dividends: nn_usd(d("0")),
            revenue_decline_fraction: d("0.10"),
            variable_expense_share: d("0"),
        };
        let a_fast = try_kernel_fast_path(&low_op, Currency::USD)
            .expect("trailing-zero low_op fixture hits kernel");
        let b_fast = try_kernel_fast_path(&high_op, Currency::USD)
            .expect("trailing-zero high_op fixture hits kernel");
        let a = OperatingRatioSafetyAudit::try_new(&low_op).unwrap();
        let b = OperatingRatioSafetyAudit::try_new(&high_op).unwrap();
        assert_eq!(a_fast, a);
        assert_eq!(b_fast, b);
        assert_eq!(a, evaluate_bigint_fallback(&low_op, Currency::USD));
        assert_eq!(b, evaluate_bigint_fallback(&high_op, Currency::USD));
        assert_eq!(
            a.fixed_charge_coverage_ratio_string(),
            b.fixed_charge_coverage_ratio_string()
        );
        assert_eq!(a.net_to_gross_margin_of_safety_ratio_string(), "1/5");
        assert_eq!(b.net_to_gross_margin_of_safety_ratio_string(), "1/20");
        assert!(a.shocked_covers_fixed_charges());
        assert!(!b.shocked_covers_fixed_charges());
    }

    #[test]
    fn rejects_invalid_inputs_and_canonicalizes_negative_zero_fractions() {
        let neg_zero = OperatingRatioSafetyInput {
            gross_revenues: nn_usd(d("1000")),
            operating_expenses: nn_usd(d("700")),
            fixed_charges: nn_usd(d("100")),
            preferred_dividends: nn_usd(d("0")),
            revenue_decline_fraction: d("-0.0"),
            variable_expense_share: d("-0.0"),
        };
        let audit = OperatingRatioSafetyAudit::try_new(&neg_zero).unwrap();
        assert_eq!(audit.shocked_fixed_charge_coverage_ratio_string(), "3");
        assert!(audit.shocked_covers_fixed_charges());

        let decline_one = OperatingRatioSafetyInput {
            revenue_decline_fraction: d("1.0"),
            ..neg_zero.clone()
        };
        assert_eq!(
            OperatingRatioSafetyAudit::try_new(&decline_one),
            Err(InvalidOperatingRatioSafetyAudit::InvalidRevenueDecline)
        );

        let eur_fc = NonNegativeMoney::new(d("100"), Currency::EUR).unwrap();
        let bad_cur = OperatingRatioSafetyInput {
            fixed_charges: eur_fc,
            ..neg_zero
        };
        assert_eq!(
            OperatingRatioSafetyAudit::try_new(&bad_cur),
            Err(InvalidOperatingRatioSafetyAudit::CurrencyMismatch {
                expected: Currency::USD,
                actual: Currency::EUR,
            })
        );
    }

    proptest! {
        #[test]
        fn kernel_fast_path_matches_bigint_fallback(
            gross in 1u64..100_000,
            opex in 0u64..120_000,
            fc in 1u64..50_000,
            pref in 0u64..50_000,
            d_bps in 0u64..9_999,
            v_bps in 0u64..10_000,
        ) {
            let input = OperatingRatioSafetyInput {
                gross_revenues: nn_usd(Decimal::new(i64::try_from(gross).unwrap(), 2)),
                operating_expenses: nn_usd(Decimal::new(i64::try_from(opex).unwrap(), 2)),
                fixed_charges: nn_usd(Decimal::new(i64::try_from(fc).unwrap(), 2)),
                preferred_dividends: nn_usd(Decimal::new(i64::try_from(pref).unwrap(), 2)),
                revenue_decline_fraction: Decimal::new(i64::try_from(d_bps).unwrap(), 4),
                variable_expense_share: Decimal::new(i64::try_from(v_bps).unwrap(), 4),
            };
            let fast = try_kernel_fast_path(&input, Currency::USD)
                .expect("bounded proptest input fits kernel");
            let slow = evaluate_bigint_fallback(&input, Currency::USD);
            prop_assert_eq!(fast, slow);
        }
    }
}
