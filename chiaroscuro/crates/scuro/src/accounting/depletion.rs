//! Wasting-asset depletion, intangible drilling/development capitalization,
//! reserve life, and return-of-capital dividend decomposition (Graham and Dodd,
//! *Security Analysis*, Ch. 34, pp. 464-471: Anaconda Copper Mining, Kennecott
//! Copper, Texas Gulf Sulphur, and Marland Oil 1925-1927).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::depletion::{
    DepletionKernelError, KernelDepletionInput, KernelDepletionPeriod,
    MAX_DEPLETION_PERIODS as KERNEL_MAX_DEPLETION_PERIODS, evaluate_wasting_asset_depletion,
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

/// Maximum extraction periods admitted in one Ch. 34 wasting-asset depletion audit.
pub const MAX_DEPLETION_PERIODS: usize = KERNEL_MAX_DEPLETION_PERIODS;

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

fn kernel_per_unit_u128_to_exact(
    value: RationalU128,
    money_scale: u32,
    unit_scale: u32,
) -> ExactRational {
    if money_scale >= unit_scale {
        ExactRational::new_reduced(
            BigInt::from(value.num),
            BigInt::from(value.den) * pow10_bigint(money_scale - unit_scale),
        )
    } else {
        ExactRational::new_reduced(
            BigInt::from(value.num) * pow10_bigint(unit_scale - money_scale),
            BigInt::from(value.den),
        )
    }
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
) -> Result<NonNegativeMoney, InvalidWastingAssetDepletionAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidWastingAssetDepletionAudit::Monetary(MoneyError::Overflow { currency }))
}

/// One extraction and reporting period for a wasting-asset enterprise (mine,
/// oilfield, timberland, or sulphur deposit).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DepletionPeriodSpec {
    /// Physical reserve units extracted during this period (`>= 0`).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub units_extracted: Decimal,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_net_income: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub reported_depletion_in_income: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub capitalized_development_costs: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub amortized_development_in_income: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_dividends_paid: NonNegativeMoney,
}

fn deserialize_bounded_periods<'de, D>(
    deserializer: D,
) -> Result<Vec<DepletionPeriodSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct PeriodsVisitor;

    impl<'de> Visitor<'de> for PeriodsVisitor {
        type Value = Vec<DepletionPeriodSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a sequence of at most {MAX_DEPLETION_PERIODS} depletion periods"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element::<DepletionPeriodSpec>()? {
                if items.len() >= MAX_DEPLETION_PERIODS {
                    return Err(A::Error::custom(format!(
                        "depletion audit exceeds maximum of {MAX_DEPLETION_PERIODS} periods"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(PeriodsVisitor)
}

/// Input bundle for [`WastingAssetDepletionAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WastingAssetDepletionInput {
    /// Opening recoverable physical reserve units (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub opening_recoverable_units: Decimal,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub depletable_cost_base: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_bounded_periods")]
    pub periods: Vec<DepletionPeriodSpec>,
}

/// Exact Ch. 34 wasting-asset depletion, intangible drilling/development
/// capitalization normalization, dividend return-of-capital decomposition, and
/// implied remaining reserve life audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct WastingAssetDepletionAudit {
    currency: Currency,
    period_count: usize,
    total_units_extracted: Decimal,
    remaining_recoverable_units: Decimal,
    #[serde(serialize_with = "serialize_exact_rational")]
    unit_depletion_cost: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_true_depletion: ExactRational,
    total_reported_depletion: NonNegativeMoney,
    total_capitalized_development: NonNegativeMoney,
    total_amortized_development: NonNegativeMoney,
    net_capitalized_development: Money,
    total_reported_net_income: Money,
    total_cash_dividends: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    depletion_understatement: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_earnings_overstatement: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    restated_net_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    true_earnings_funded_dividends: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    capital_return_dividends: ExactRational,
    dividend_contains_return_of_capital: bool,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    remaining_reserve_life_periods: Option<ExactRational>,
}

/// Rejection reasons for [`WastingAssetDepletionAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidWastingAssetDepletionAudit {
    #[error("opening recoverable reserve units must be strictly positive")]
    ZeroOrNegativeRecoverableReserves,
    #[error("extracted reserve units must be non-negative at period {period_index}")]
    NegativeUnitsExtracted { period_index: usize },
    #[error("wasting-asset depletion audit requires at least one period")]
    EmptyPeriods,
    #[error("wasting-asset depletion audit has {count} periods, exceeding maximum {max}")]
    TooManyPeriods { count: usize, max: usize },
    #[error("cumulative units extracted exceed opening recoverable reserves")]
    ReservesOverdrawn,
    #[error("reserve unit total cannot be represented without rounding in Decimal")]
    ReserveUnitInexact,
    #[error("reserve unit total overflows Decimal range")]
    ReserveUnitOverflow,
    #[error("monetary error in wasting-asset depletion audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidWastingAssetDepletionAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

fn validate_input(
    input: &WastingAssetDepletionInput,
) -> Result<Currency, InvalidWastingAssetDepletionAudit> {
    let currency = input.depletable_cost_base.currency();
    if input.opening_recoverable_units <= Decimal::ZERO {
        return Err(InvalidWastingAssetDepletionAudit::ZeroOrNegativeRecoverableReserves);
    }
    if input.periods.is_empty() {
        return Err(InvalidWastingAssetDepletionAudit::EmptyPeriods);
    }
    if input.periods.len() > MAX_DEPLETION_PERIODS {
        return Err(InvalidWastingAssetDepletionAudit::TooManyPeriods {
            count: input.periods.len(),
            max: MAX_DEPLETION_PERIODS,
        });
    }

    let opening_rat = ExactRational::from_decimal(input.opening_recoverable_units);
    let mut extracted_rat = ExactRational::zero();

    for (period_index, p) in input.periods.iter().enumerate() {
        check_currency(currency, p.reported_net_income.currency())?;
        check_currency(currency, p.reported_depletion_in_income.currency())?;
        check_currency(currency, p.capitalized_development_costs.currency())?;
        check_currency(currency, p.amortized_development_in_income.currency())?;
        check_currency(currency, p.cash_dividends_paid.currency())?;
        if p.units_extracted < Decimal::ZERO {
            return Err(InvalidWastingAssetDepletionAudit::NegativeUnitsExtracted { period_index });
        }
        extracted_rat = extracted_rat.add(&ExactRational::from_decimal(p.units_extracted));
        if opening_rat.sub(&extracted_rat).is_negative() {
            return Err(InvalidWastingAssetDepletionAudit::ReservesOverdrawn);
        }
    }

    Ok(currency)
}

impl WastingAssetDepletionAudit {
    /// Evaluate Ch. 34 wasting-asset depletion, intangible drilling/development
    /// capitalization restatement, dividend return-of-capital decomposition,
    /// and implied remaining reserve life.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::depletion` and
    /// transparently falls back to exact arbitrary-precision `BigInt` rational
    /// arithmetic when fixed-width `u128`/`i128` intermediates overflow.
    ///
    /// # Errors
    /// Returns [`InvalidWastingAssetDepletionAudit`] on non-positive opening
    /// reserves, negative period extraction, empty or over-limit periods,
    /// cumulative extraction exceeding reserves, currency mismatch, or
    /// `Decimal` overflow/inexactness in a returned summary field.
    pub fn try_new(
        input: &WastingAssetDepletionInput,
    ) -> Result<Self, InvalidWastingAssetDepletionAudit> {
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
    pub const fn total_units_extracted(&self) -> Decimal {
        self.total_units_extracted
    }

    #[must_use]
    pub const fn remaining_recoverable_units(&self) -> Decimal {
        self.remaining_recoverable_units
    }

    #[must_use]
    pub fn unit_depletion_cost_ratio_string(&self) -> String {
        self.unit_depletion_cost.to_ratio_string()
    }

    #[must_use]
    pub fn total_true_depletion_ratio_string(&self) -> String {
        self.total_true_depletion.to_ratio_string()
    }

    #[must_use]
    pub const fn total_reported_depletion(&self) -> NonNegativeMoney {
        self.total_reported_depletion
    }

    #[must_use]
    pub const fn total_capitalized_development(&self) -> NonNegativeMoney {
        self.total_capitalized_development
    }

    #[must_use]
    pub const fn total_amortized_development(&self) -> NonNegativeMoney {
        self.total_amortized_development
    }

    #[must_use]
    pub const fn net_capitalized_development(&self) -> Money {
        self.net_capitalized_development
    }

    #[must_use]
    pub const fn total_reported_net_income(&self) -> Money {
        self.total_reported_net_income
    }

    #[must_use]
    pub const fn total_cash_dividends(&self) -> NonNegativeMoney {
        self.total_cash_dividends
    }

    #[must_use]
    pub fn depletion_understatement_ratio_string(&self) -> String {
        self.depletion_understatement.to_ratio_string()
    }

    #[must_use]
    pub fn total_earnings_overstatement_ratio_string(&self) -> String {
        self.total_earnings_overstatement.to_ratio_string()
    }

    #[must_use]
    pub fn restated_net_income_ratio_string(&self) -> String {
        self.restated_net_income.to_ratio_string()
    }

    #[must_use]
    pub fn true_earnings_funded_dividends_ratio_string(&self) -> String {
        self.true_earnings_funded_dividends.to_ratio_string()
    }

    #[must_use]
    pub fn capital_return_dividends_ratio_string(&self) -> String {
        self.capital_return_dividends.to_ratio_string()
    }

    #[must_use]
    pub const fn dividend_contains_return_of_capital(&self) -> bool {
        self.dividend_contains_return_of_capital
    }

    #[must_use]
    pub fn remaining_reserve_life_periods_ratio_string(&self) -> Option<String> {
        self.remaining_reserve_life_periods
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }
}

fn common_scales(input: &WastingAssetDepletionInput) -> (u32, u32) {
    let mut unit_scale = input.opening_recoverable_units.normalize().scale();
    let mut money_scale = input.depletable_cost_base.amount().normalize().scale();
    for p in &input.periods {
        unit_scale = unit_scale.max(p.units_extracted.normalize().scale());
        money_scale = money_scale
            .max(p.reported_net_income.amount().normalize().scale())
            .max(p.reported_depletion_in_income.amount().normalize().scale())
            .max(p.capitalized_development_costs.amount().normalize().scale())
            .max(
                p.amortized_development_in_income
                    .amount()
                    .normalize()
                    .scale(),
            )
            .max(p.cash_dividends_paid.amount().normalize().scale());
    }
    (money_scale, unit_scale)
}

fn kernel_audit_to_scuro(
    audit: &scuro_kernel::depletion::KernelDepletionAudit,
    money_scale: u32,
    unit_scale: u32,
    currency: Currency,
) -> Result<Option<WastingAssetDepletionAudit>, InvalidWastingAssetDepletionAudit> {
    let Some(ext_d) = scaled_u128_to_normalized_decimal(audit.total_units_extracted, unit_scale)
    else {
        return Ok(None);
    };
    let Some(rem_d) =
        scaled_u128_to_normalized_decimal(audit.remaining_recoverable_units, unit_scale)
    else {
        return Ok(None);
    };
    let Some(rep_dep_d) =
        scaled_u128_to_normalized_decimal(audit.total_reported_depletion, money_scale)
    else {
        return Ok(None);
    };
    let Some(cap_dev_d) =
        scaled_u128_to_normalized_decimal(audit.total_capitalized_development, money_scale)
    else {
        return Ok(None);
    };
    let Some(amort_dev_d) =
        scaled_u128_to_normalized_decimal(audit.total_amortized_development, money_scale)
    else {
        return Ok(None);
    };
    let Some(net_dev_d) =
        scaled_i128_to_normalized_decimal(audit.net_capitalized_development, money_scale)
    else {
        return Ok(None);
    };
    let Some(rep_ni_d) =
        scaled_i128_to_normalized_decimal(audit.total_reported_net_income, money_scale)
    else {
        return Ok(None);
    };
    let Some(div_d) = scaled_u128_to_normalized_decimal(audit.total_cash_dividends, money_scale)
    else {
        return Ok(None);
    };

    Ok(Some(WastingAssetDepletionAudit {
        currency,
        period_count: audit.period_count,
        total_units_extracted: canonical_decimal(ext_d),
        remaining_recoverable_units: canonical_decimal(rem_d),
        unit_depletion_cost: kernel_per_unit_u128_to_exact(
            audit.unit_depletion_cost,
            money_scale,
            unit_scale,
        ),
        total_true_depletion: kernel_scaled_u128_ratio_to_exact(
            audit.total_true_depletion,
            money_scale,
        ),
        total_reported_depletion: canonical_non_negative_money(rep_dep_d, currency)?,
        total_capitalized_development: canonical_non_negative_money(cap_dev_d, currency)?,
        total_amortized_development: canonical_non_negative_money(amort_dev_d, currency)?,
        net_capitalized_development: canonical_money(net_dev_d, currency),
        total_reported_net_income: canonical_money(rep_ni_d, currency),
        total_cash_dividends: canonical_non_negative_money(div_d, currency)?,
        depletion_understatement: kernel_scaled_i128_ratio_to_exact(
            audit.depletion_understatement,
            money_scale,
        ),
        total_earnings_overstatement: kernel_scaled_i128_ratio_to_exact(
            audit.total_earnings_overstatement,
            money_scale,
        ),
        restated_net_income: kernel_scaled_i128_ratio_to_exact(
            audit.restated_net_income,
            money_scale,
        ),
        true_earnings_funded_dividends: kernel_scaled_u128_ratio_to_exact(
            audit.true_earnings_funded_dividends,
            money_scale,
        ),
        capital_return_dividends: kernel_scaled_u128_ratio_to_exact(
            audit.capital_return_dividends,
            money_scale,
        ),
        dividend_contains_return_of_capital: audit.dividend_contains_return_of_capital,
        remaining_reserve_life_periods: audit
            .remaining_reserve_life_periods
            .map(kernel_u128_ratio_to_exact),
    }))
}

fn try_audit_via_kernel(
    input: &WastingAssetDepletionInput,
    currency: Currency,
) -> Result<Option<WastingAssetDepletionAudit>, InvalidWastingAssetDepletionAudit> {
    let (money_scale, unit_scale) = common_scales(input);
    let Some(opening_recoverable_units) =
        decimal_to_scaled_u128(input.opening_recoverable_units.normalize(), unit_scale)
    else {
        return Ok(None);
    };
    let Some(depletable_cost_base) =
        decimal_to_scaled_u128(input.depletable_cost_base.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };

    let mut kernel_periods = Vec::with_capacity(input.periods.len());
    for p in &input.periods {
        let Some(units_extracted) =
            decimal_to_scaled_u128(canonical_decimal(p.units_extracted), unit_scale)
        else {
            return Ok(None);
        };
        let Some(reported_net_income) =
            decimal_to_scaled_i128(p.reported_net_income.amount().normalize(), money_scale)
        else {
            return Ok(None);
        };
        let Some(reported_depletion_in_income) = decimal_to_scaled_u128(
            p.reported_depletion_in_income.amount().normalize(),
            money_scale,
        ) else {
            return Ok(None);
        };
        let Some(capitalized_development_costs) = decimal_to_scaled_u128(
            p.capitalized_development_costs.amount().normalize(),
            money_scale,
        ) else {
            return Ok(None);
        };
        let Some(amortized_development_in_income) = decimal_to_scaled_u128(
            p.amortized_development_in_income.amount().normalize(),
            money_scale,
        ) else {
            return Ok(None);
        };
        let Some(cash_dividends_paid) =
            decimal_to_scaled_u128(p.cash_dividends_paid.amount().normalize(), money_scale)
        else {
            return Ok(None);
        };
        kernel_periods.push(KernelDepletionPeriod {
            units_extracted,
            reported_net_income,
            reported_depletion_in_income,
            capitalized_development_costs,
            amortized_development_in_income,
            cash_dividends_paid,
        });
    }

    let audit = match evaluate_wasting_asset_depletion(
        KernelDepletionInput {
            opening_recoverable_units,
            depletable_cost_base,
        },
        &kernel_periods,
    ) {
        Ok(audit) => audit,
        Err(DepletionKernelError::ReservesOverdrawn) => {
            return Err(InvalidWastingAssetDepletionAudit::ReservesOverdrawn);
        }
        Err(
            DepletionKernelError::ZeroRecoverableReserves
            | DepletionKernelError::EmptyPeriods
            | DepletionKernelError::TooManyPeriods
            | DepletionKernelError::Overflow,
        ) => return Ok(None),
    };

    kernel_audit_to_scuro(&audit, money_scale, unit_scale, currency)
}

fn rational_to_unit_decimal(
    value: &ExactRational,
    currency: Currency,
) -> Result<Decimal, InvalidWastingAssetDepletionAudit> {
    value.to_exact_decimal(currency).map_err(|err| match err {
        MoneyError::Inexact { .. } => InvalidWastingAssetDepletionAudit::ReserveUnitInexact,
        MoneyError::Overflow { .. } | MoneyError::CurrencyMismatch(_) => {
            InvalidWastingAssetDepletionAudit::ReserveUnitOverflow
        }
    })
}

fn evaluate_audit_bigint(
    input: &WastingAssetDepletionInput,
    currency: Currency,
) -> Result<WastingAssetDepletionAudit, InvalidWastingAssetDepletionAudit> {
    let opening_units = ExactRational::from_decimal(input.opening_recoverable_units);
    let cost_base = ExactRational::from_decimal(input.depletable_cost_base.amount());

    let mut total_extracted = ExactRational::zero();
    let mut total_rep_ni = ExactRational::zero();
    let mut total_rep_dep = ExactRational::zero();
    let mut total_cap_dev = ExactRational::zero();
    let mut total_amort_dev = ExactRational::zero();
    let mut total_div = ExactRational::zero();

    for p in &input.periods {
        total_extracted = total_extracted.add(&ExactRational::from_decimal(p.units_extracted));
        total_rep_ni =
            total_rep_ni.add(&ExactRational::from_decimal(p.reported_net_income.amount()));
        total_rep_dep = total_rep_dep.add(&ExactRational::from_decimal(
            p.reported_depletion_in_income.amount(),
        ));
        total_cap_dev = total_cap_dev.add(&ExactRational::from_decimal(
            p.capitalized_development_costs.amount(),
        ));
        total_amort_dev = total_amort_dev.add(&ExactRational::from_decimal(
            p.amortized_development_in_income.amount(),
        ));
        total_div = total_div.add(&ExactRational::from_decimal(p.cash_dividends_paid.amount()));
    }

    let remaining_units = opening_units.sub(&total_extracted);
    if remaining_units.is_negative() {
        return Err(InvalidWastingAssetDepletionAudit::ReservesOverdrawn);
    }

    let unit_depletion_cost = cost_base
        .div(&opening_units)
        .ok_or(InvalidWastingAssetDepletionAudit::ZeroOrNegativeRecoverableReserves)?;
    let total_true_depletion = total_extracted.mul(&unit_depletion_cost);
    let net_cap_dev = total_cap_dev.sub(&total_amort_dev);
    let depletion_understatement = total_true_depletion.sub(&total_rep_dep);
    let total_earnings_overstatement = depletion_understatement.add(&net_cap_dev);
    let restated_net_income = total_rep_ni.sub(&total_earnings_overstatement);

    let (true_earnings_funded_dividends, capital_return_dividends) =
        if !restated_net_income.is_positive() {
            (ExactRational::zero(), total_div.clone())
        } else if total_div.sub(&restated_net_income).is_positive() {
            (
                restated_net_income.clone(),
                total_div.sub(&restated_net_income),
            )
        } else {
            (total_div.clone(), ExactRational::zero())
        };

    let remaining_reserve_life_periods = if total_extracted.is_positive() {
        let p_count =
            ExactRational::new_reduced(BigInt::from(input.periods.len()), BigInt::from(1u8));
        remaining_units.mul(&p_count).div(&total_extracted)
    } else {
        None
    };

    let total_units_extracted = rational_to_unit_decimal(&total_extracted, currency)?;
    let remaining_recoverable_units = rational_to_unit_decimal(&remaining_units, currency)?;

    Ok(WastingAssetDepletionAudit {
        currency,
        period_count: input.periods.len(),
        total_units_extracted: canonical_decimal(total_units_extracted),
        remaining_recoverable_units: canonical_decimal(remaining_recoverable_units),
        unit_depletion_cost,
        total_true_depletion,
        total_reported_depletion: canonical_non_negative_money(
            total_rep_dep.to_exact_decimal(currency)?,
            currency,
        )?,
        total_capitalized_development: canonical_non_negative_money(
            total_cap_dev.to_exact_decimal(currency)?,
            currency,
        )?,
        total_amortized_development: canonical_non_negative_money(
            total_amort_dev.to_exact_decimal(currency)?,
            currency,
        )?,
        net_capitalized_development: canonical_money(
            net_cap_dev.to_exact_decimal(currency)?,
            currency,
        ),
        total_reported_net_income: canonical_money(
            total_rep_ni.to_exact_decimal(currency)?,
            currency,
        ),
        total_cash_dividends: canonical_non_negative_money(
            total_div.to_exact_decimal(currency)?,
            currency,
        )?,
        depletion_understatement,
        total_earnings_overstatement,
        restated_net_income,
        dividend_contains_return_of_capital: capital_return_dividends.is_positive(),
        true_earnings_funded_dividends,
        capital_return_dividends,
        remaining_reserve_life_periods,
    })
}

#[cfg(test)]
pub(crate) fn try_depletion_via_kernel_for_test(
    input: &WastingAssetDepletionInput,
) -> Result<Option<WastingAssetDepletionAudit>, InvalidWastingAssetDepletionAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(crate) fn evaluate_depletion_fallback_for_test(
    input: &WastingAssetDepletionInput,
) -> Result<WastingAssetDepletionAudit, InvalidWastingAssetDepletionAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
