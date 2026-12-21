//! Multi-period depreciation normalization and plant write-down artifice audit
//! (Graham and Dodd, *Security Analysis*, Ch. 34, pp. 453-471: American
//! Locomotive surplus write-down artifice and Hall Printing surplus-charged
//! depreciation bypass).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::depreciation::{
    DepreciationKernelError, KernelDepreciationPeriod,
    MAX_DEPRECIATION_PERIODS as KERNEL_MAX_DEPRECIATION_PERIODS,
    evaluate_depreciation_normalization,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, non_negative_decimal_to_u128_rational,
    scaled_i128_to_normalized_decimal, scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum periods admitted in one [`DepreciationNormalizationAudit`].
pub const MAX_DEPRECIATION_PERIODS: usize = KERNEL_MAX_DEPRECIATION_PERIODS;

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

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn kernel_u128_rational_to_exact(value: RationalU128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
}

fn kernel_i128_rational_to_exact(value: RationalI128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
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
) -> Result<NonNegativeMoney, InvalidDepreciationNormalizationAudit> {
    let mut normalized = amount.normalize();
    if normalized.is_zero() {
        normalized = Decimal::ZERO;
    }
    NonNegativeMoney::new(normalized, currency)
        .map_err(|_| InvalidDepreciationNormalizationAudit::ArithmeticOverflow)
}

/// Single-period historical plant base and depreciation charges.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DepreciationPeriodSpec {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_earnings: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub gross_plant_original_cost: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub surplus_plant_writedown: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub reported_income_depreciation: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub surplus_charged_depreciation: NonNegativeMoney,
}

fn deserialize_bounded_periods<'de, D>(
    deserializer: D,
) -> Result<Vec<DepreciationPeriodSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct PeriodsVisitor;

    impl<'de> Visitor<'de> for PeriodsVisitor {
        type Value = Vec<DepreciationPeriodSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a non-empty sequence of at most {MAX_DEPRECIATION_PERIODS} depreciation periods"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut periods = Vec::new();
            while let Some(period) = seq.next_element::<DepreciationPeriodSpec>()? {
                if periods.len() >= MAX_DEPRECIATION_PERIODS {
                    return Err(A::Error::custom(format!(
                        "depreciation normalization audit exceeds maximum of {MAX_DEPRECIATION_PERIODS} periods"
                    )));
                }
                periods.push(period);
            }
            Ok(periods)
        }
    }

    deserializer.deserialize_seq(PeriodsVisitor)
}

/// Input bundle for [`DepreciationNormalizationAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DepreciationNormalizationInput {
    #[serde(deserialize_with = "deserialize_bounded_periods")]
    pub periods: Vec<DepreciationPeriodSpec>,
    /// Caller-supplied analyst straight-line depreciation rate in `(0, 1]`.
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub normalized_rate: Decimal,
}

/// Multi-period depreciation normalization and three-way distortion audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DepreciationNormalizationAudit {
    currency: Currency,
    period_count: usize,
    normalized_rate: Decimal,
    total_reported_earnings: Money,
    total_gross_plant_original_cost: NonNegativeMoney,
    total_surplus_plant_writedown: NonNegativeMoney,
    total_carrying_plant_base: NonNegativeMoney,
    total_reported_income_depreciation: NonNegativeMoney,
    total_surplus_charged_depreciation: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_normalized_depreciation: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_writedown_relief: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_residual_rate_deficiency: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_earnings_overstatement: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_normalized_earnings: ExactRational,
    any_writedown_artifice: bool,
    any_surplus_depreciation_bypass: bool,
}

/// Rejection reasons for [`DepreciationNormalizationAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidDepreciationNormalizationAudit {
    #[error("depreciation normalization audit requires at least one period")]
    EmptyPeriods,
    #[error("depreciation normalization audit has {count} periods, exceeding maximum {max}")]
    TooManyPeriods { count: usize, max: usize },
    #[error("normalized depreciation rate must lie in (0, 1], got {rate}")]
    InvalidNormalizedRate { rate: Decimal },
    #[error("currency mismatch in depreciation normalization input: {0}")]
    CurrencyMismatch(#[from] MoneyError),
    #[error("surplus plant write-down exceeds original cost in period {period_index}")]
    WritedownExceedsOriginalCost { period_index: usize },
    #[error("arithmetic overflow while computing depreciation normalization audit")]
    ArithmeticOverflow,
}

impl DepreciationNormalizationAudit {
    /// Construct a multi-period depreciation normalization audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::depreciation` and falls
    /// back to exact `BigInt` rational arithmetic if intermediate integer
    /// values exceed `u128`/`i128`.
    ///
    /// # Errors
    /// Returns [`InvalidDepreciationNormalizationAudit`] on empty or oversized
    /// period slices, invalid rate outside `(0, 1]`, currency mismatch,
    /// write-down exceeding original cost, or arithmetic overflow of a
    /// returned monetary total.
    pub fn try_new(
        input: &DepreciationNormalizationInput,
    ) -> Result<Self, InvalidDepreciationNormalizationAudit> {
        let (currency, rate) = validate_input(input)?;
        if let Some(via_kernel) = try_audit_via_kernel(input, currency, rate)? {
            return Ok(via_kernel);
        }
        evaluate_audit_bigint(input, currency, rate)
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
    pub const fn normalized_rate(&self) -> Decimal {
        self.normalized_rate
    }

    #[must_use]
    pub const fn total_reported_earnings(&self) -> Money {
        self.total_reported_earnings
    }

    #[must_use]
    pub const fn total_gross_plant_original_cost(&self) -> NonNegativeMoney {
        self.total_gross_plant_original_cost
    }

    #[must_use]
    pub const fn total_surplus_plant_writedown(&self) -> NonNegativeMoney {
        self.total_surplus_plant_writedown
    }

    #[must_use]
    pub const fn total_carrying_plant_base(&self) -> NonNegativeMoney {
        self.total_carrying_plant_base
    }

    #[must_use]
    pub const fn total_reported_income_depreciation(&self) -> NonNegativeMoney {
        self.total_reported_income_depreciation
    }

    #[must_use]
    pub const fn total_surplus_charged_depreciation(&self) -> NonNegativeMoney {
        self.total_surplus_charged_depreciation
    }

    #[must_use]
    pub const fn has_writedown_artifice(&self) -> bool {
        self.any_writedown_artifice
    }

    #[must_use]
    pub const fn has_surplus_depreciation_bypass(&self) -> bool {
        self.any_surplus_depreciation_bypass
    }

    #[must_use]
    pub fn total_normalized_depreciation_ratio_string(&self) -> String {
        self.total_normalized_depreciation.to_ratio_string()
    }

    #[must_use]
    pub fn total_writedown_relief_ratio_string(&self) -> String {
        self.total_writedown_relief.to_ratio_string()
    }

    #[must_use]
    pub fn total_residual_rate_deficiency_ratio_string(&self) -> String {
        self.total_residual_rate_deficiency.to_ratio_string()
    }

    #[must_use]
    pub fn total_earnings_overstatement_ratio_string(&self) -> String {
        self.total_earnings_overstatement.to_ratio_string()
    }

    #[must_use]
    pub fn total_normalized_earnings_ratio_string(&self) -> String {
        self.total_normalized_earnings.to_ratio_string()
    }
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidDepreciationNormalizationAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

fn validate_input(
    input: &DepreciationNormalizationInput,
) -> Result<(Currency, Decimal), InvalidDepreciationNormalizationAudit> {
    if input.periods.is_empty() {
        return Err(InvalidDepreciationNormalizationAudit::EmptyPeriods);
    }
    if input.periods.len() > MAX_DEPRECIATION_PERIODS {
        return Err(InvalidDepreciationNormalizationAudit::TooManyPeriods {
            count: input.periods.len(),
            max: MAX_DEPRECIATION_PERIODS,
        });
    }
    let mut rate = input.normalized_rate.normalize();
    if rate.is_zero() {
        rate = Decimal::ZERO;
    }
    if rate <= Decimal::ZERO || rate > Decimal::ONE {
        return Err(InvalidDepreciationNormalizationAudit::InvalidNormalizedRate { rate });
    }
    let currency = input.periods[0].reported_earnings.currency();
    for (idx, p) in input.periods.iter().enumerate() {
        check_currency(currency, p.reported_earnings.currency())?;
        check_currency(currency, p.gross_plant_original_cost.currency())?;
        check_currency(currency, p.surplus_plant_writedown.currency())?;
        check_currency(currency, p.reported_income_depreciation.currency())?;
        check_currency(currency, p.surplus_charged_depreciation.currency())?;
        if p.surplus_plant_writedown.amount() > p.gross_plant_original_cost.amount() {
            return Err(
                InvalidDepreciationNormalizationAudit::WritedownExceedsOriginalCost {
                    period_index: idx,
                },
            );
        }
    }
    Ok((currency, rate))
}

fn common_scale(input: &DepreciationNormalizationInput) -> u32 {
    let mut scale = 0u32;
    for p in &input.periods {
        for d in [
            p.reported_earnings.amount(),
            p.gross_plant_original_cost.amount(),
            p.surplus_plant_writedown.amount(),
            p.reported_income_depreciation.amount(),
            p.surplus_charged_depreciation.amount(),
        ] {
            scale = scale.max(d.normalize().scale());
        }
    }
    scale
}

fn scale_depreciation_periods(
    input: &DepreciationNormalizationInput,
    scale: u32,
) -> Option<Vec<KernelDepreciationPeriod>> {
    let mut kernel_periods = Vec::with_capacity(input.periods.len());
    for p in &input.periods {
        kernel_periods.push(KernelDepreciationPeriod {
            reported_earnings: decimal_to_scaled_i128(
                p.reported_earnings.amount().normalize(),
                scale,
            )?,
            gross_plant_original_cost: decimal_to_scaled_u128(
                p.gross_plant_original_cost.amount().normalize(),
                scale,
            )?,
            surplus_plant_writedown: decimal_to_scaled_u128(
                p.surplus_plant_writedown.amount().normalize(),
                scale,
            )?,
            reported_income_depreciation: decimal_to_scaled_u128(
                p.reported_income_depreciation.amount().normalize(),
                scale,
            )?,
            surplus_charged_depreciation: decimal_to_scaled_u128(
                p.surplus_charged_depreciation.amount().normalize(),
                scale,
            )?,
        });
    }
    Some(kernel_periods)
}

fn try_audit_via_kernel(
    input: &DepreciationNormalizationInput,
    currency: Currency,
    rate: Decimal,
) -> Result<Option<DepreciationNormalizationAudit>, InvalidDepreciationNormalizationAudit> {
    let scale = common_scale(input);
    let Some((rate_num, rate_den)) = non_negative_decimal_to_u128_rational(rate) else {
        return Ok(None);
    };
    let Some(kernel_periods) = scale_depreciation_periods(input, scale) else {
        return Ok(None);
    };

    let audit = match evaluate_depreciation_normalization(&kernel_periods, rate_num, rate_den) {
        Ok(audit) => audit,
        Err(DepreciationKernelError::WritedownExceedsOriginalCost(period_index)) => {
            return Err(
                InvalidDepreciationNormalizationAudit::WritedownExceedsOriginalCost {
                    period_index,
                },
            );
        }
        Err(_) => return Ok(None),
    };

    let Some(reported_earnings_dec) =
        scaled_i128_to_normalized_decimal(audit.total_reported_earnings, scale)
    else {
        return Ok(None);
    };
    let Some(gross_plant_dec) =
        scaled_u128_to_normalized_decimal(audit.total_gross_plant_original_cost, scale)
    else {
        return Ok(None);
    };
    let Some(writedown_dec) =
        scaled_u128_to_normalized_decimal(audit.total_surplus_plant_writedown, scale)
    else {
        return Ok(None);
    };
    let Some(carrying_base_dec) =
        scaled_u128_to_normalized_decimal(audit.total_carrying_plant_base, scale)
    else {
        return Ok(None);
    };
    let Some(income_dep_dec) =
        scaled_u128_to_normalized_decimal(audit.total_reported_income_depreciation, scale)
    else {
        return Ok(None);
    };
    let Some(surplus_dep_dec) =
        scaled_u128_to_normalized_decimal(audit.total_surplus_charged_depreciation, scale)
    else {
        return Ok(None);
    };

    Ok(Some(DepreciationNormalizationAudit {
        currency,
        period_count: audit.period_count,
        normalized_rate: rate,
        total_reported_earnings: canonical_money(reported_earnings_dec, currency),
        total_gross_plant_original_cost: canonical_non_negative_money(gross_plant_dec, currency)?,
        total_surplus_plant_writedown: canonical_non_negative_money(writedown_dec, currency)?,
        total_carrying_plant_base: canonical_non_negative_money(carrying_base_dec, currency)?,
        total_reported_income_depreciation: canonical_non_negative_money(income_dep_dec, currency)?,
        total_surplus_charged_depreciation: canonical_non_negative_money(
            surplus_dep_dec,
            currency,
        )?,
        total_normalized_depreciation: kernel_u128_rational_to_exact(
            audit.total_normalized_depreciation,
            scale,
        ),
        total_writedown_relief: kernel_u128_rational_to_exact(audit.total_writedown_relief, scale),
        total_residual_rate_deficiency: kernel_i128_rational_to_exact(
            audit.total_residual_rate_deficiency,
            scale,
        ),
        total_earnings_overstatement: kernel_i128_rational_to_exact(
            audit.total_earnings_overstatement,
            scale,
        ),
        total_normalized_earnings: kernel_i128_rational_to_exact(
            audit.total_normalized_earnings,
            scale,
        ),
        any_writedown_artifice: audit.any_writedown_artifice,
        any_surplus_depreciation_bypass: audit.any_surplus_depreciation_bypass,
    }))
}

fn decimal_to_scaled_bigint(value: Decimal, scale: u32) -> BigInt {
    let norm = value.normalize();
    let shift = scale - norm.scale();
    BigInt::from(norm.mantissa()) * pow10_bigint(shift)
}

fn bigint_to_decimal(
    value: &BigInt,
    mut scale: u32,
) -> Result<Decimal, InvalidDepreciationNormalizationAudit> {
    let zero = BigInt::from(0);
    if value == &zero {
        return Ok(Decimal::ZERO);
    }
    let ten = BigInt::from(10u8);
    let mut reduced = value.clone();
    while scale > 0 && (&reduced % &ten == zero) {
        reduced /= &ten;
        scale -= 1;
    }
    let mantissa = i128::try_from(&reduced)
        .map_err(|_| InvalidDepreciationNormalizationAudit::ArithmeticOverflow)?;
    let mut dec = Decimal::try_from_i128_with_scale(mantissa, scale)
        .map_err(|_| InvalidDepreciationNormalizationAudit::ArithmeticOverflow)?
        .normalize();
    if dec.is_zero() {
        dec = Decimal::ZERO;
    }
    Ok(dec)
}

fn evaluate_audit_bigint(
    input: &DepreciationNormalizationInput,
    currency: Currency,
    rate: Decimal,
) -> Result<DepreciationNormalizationAudit, InvalidDepreciationNormalizationAudit> {
    let scale = common_scale(input);
    let rate_num = BigInt::from(rate.mantissa());
    let rate_den = pow10_bigint(rate.scale());
    let money_den = pow10_bigint(scale);
    let prod_den = &rate_den * &money_den;

    let mut sum_reported = BigInt::from(0);
    let mut sum_gross_plant = BigInt::from(0);
    let mut sum_writedown = BigInt::from(0);
    let mut sum_income_dep = BigInt::from(0);
    let mut sum_surplus_dep = BigInt::from(0);

    for p in &input.periods {
        sum_reported += decimal_to_scaled_bigint(p.reported_earnings.amount(), scale);
        sum_gross_plant += decimal_to_scaled_bigint(p.gross_plant_original_cost.amount(), scale);
        sum_writedown += decimal_to_scaled_bigint(p.surplus_plant_writedown.amount(), scale);
        sum_income_dep += decimal_to_scaled_bigint(p.reported_income_depreciation.amount(), scale);
        sum_surplus_dep += decimal_to_scaled_bigint(p.surplus_charged_depreciation.amount(), scale);
    }

    let sum_carrying = &sum_gross_plant - &sum_writedown;
    let norm_dep = ExactRational::new_reduced(&sum_gross_plant * &rate_num, prod_den.clone());
    let wd_relief = ExactRational::new_reduced(&sum_writedown * &rate_num, prod_den.clone());
    let residual = ExactRational::new_reduced(
        &sum_carrying * &rate_num - (&sum_income_dep + &sum_surplus_dep) * &rate_den,
        prod_den.clone(),
    );
    let overstatement = ExactRational::new_reduced(
        &sum_gross_plant * &rate_num - &sum_income_dep * &rate_den,
        prod_den.clone(),
    );
    let norm_earnings = ExactRational::new_reduced(
        (&sum_reported + &sum_income_dep) * &rate_den - &sum_gross_plant * &rate_num,
        prod_den,
    );

    Ok(DepreciationNormalizationAudit {
        currency,
        period_count: input.periods.len(),
        normalized_rate: rate,
        total_reported_earnings: canonical_money(
            bigint_to_decimal(&sum_reported, scale)?,
            currency,
        ),
        total_gross_plant_original_cost: canonical_non_negative_money(
            bigint_to_decimal(&sum_gross_plant, scale)?,
            currency,
        )?,
        total_surplus_plant_writedown: canonical_non_negative_money(
            bigint_to_decimal(&sum_writedown, scale)?,
            currency,
        )?,
        total_carrying_plant_base: canonical_non_negative_money(
            bigint_to_decimal(&sum_carrying, scale)?,
            currency,
        )?,
        total_reported_income_depreciation: canonical_non_negative_money(
            bigint_to_decimal(&sum_income_dep, scale)?,
            currency,
        )?,
        total_surplus_charged_depreciation: canonical_non_negative_money(
            bigint_to_decimal(&sum_surplus_dep, scale)?,
            currency,
        )?,
        total_normalized_depreciation: norm_dep,
        total_writedown_relief: wd_relief,
        total_residual_rate_deficiency: residual,
        total_earnings_overstatement: overstatement,
        total_normalized_earnings: norm_earnings,
        any_writedown_artifice: sum_writedown > BigInt::from(0),
        any_surplus_depreciation_bypass: sum_surplus_dep > BigInt::from(0),
    })
}

#[cfg(test)]
pub(crate) fn try_depreciation_via_kernel_for_test(
    input: &DepreciationNormalizationInput,
) -> Result<Option<DepreciationNormalizationAudit>, InvalidDepreciationNormalizationAudit> {
    let (currency, rate) = validate_input(input)?;
    try_audit_via_kernel(input, currency, rate)
}

#[cfg(test)]
pub(crate) fn evaluate_depreciation_fallback_for_test(
    input: &DepreciationNormalizationInput,
) -> Result<DepreciationNormalizationAudit, InvalidDepreciationNormalizationAudit> {
    let (currency, rate) = validate_input(input)?;
    evaluate_audit_bigint(input, currency, rate)
}
