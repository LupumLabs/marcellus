//! Leasehold and guaranteed-rental fixed-charge coverage and capitalized debt
//! equivalence (Graham and Dodd, *Security Analysis*, Ch. 17, pp. 219-227:
//! Swift & Co., Loew's Inc., chain-store leaseholds, and Woolworth vs.
//! J. C. Penney).
//!
//! All policy parameters (rental inclusion fraction and rental capitalization
//! rate) are explicit caller-supplied exact rationals; no ambient defaults are
//! embedded.

use std::cmp::Ordering;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::lease_coverage::{
    KernelLeaseCoverageInput, LeaseCoverageKernelError, evaluate_lease_coverage,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{decimal_to_scaled_i128, decimal_to_scaled_u128};
use super::senior_waterfall::{CoverageOutcome, classify_coverage, kernel_outcome_to_scuro};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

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

fn kernel_u128_money_rational_to_exact(value: RationalU128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
}

fn kernel_i128_money_rational_to_exact(value: RationalI128, scale: u32) -> ExactRational {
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
) -> Result<NonNegativeMoney, InvalidLeaseholdCoverageAudit> {
    let mut normalized = amount.normalize();
    if normalized.is_zero() {
        normalized = Decimal::ZERO;
    }
    NonNegativeMoney::new(normalized, currency)
        .map_err(|_| InvalidLeaseholdCoverageAudit::Monetary(MoneyError::Overflow { currency }))
}

/// Caller-supplied exact fraction of annual rentals included in fixed charges
/// and capitalized debt (`0 < numerator <= denominator`, stored in lowest terms).
///
/// Exact rational representation supports Graham and Dodd's exact fractions
/// such as `1/3` (Loew's Inc., Ch. 17, p. 224) and `1/1` (Swift & Co., p. 224)
/// without decimal rounding.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct RentalInclusionFraction {
    numerator: u64,
    denominator: u64,
}

impl RentalInclusionFraction {
    /// Construct a validated rental inclusion fraction in `(0, 1]`, reduced to
    /// lowest terms.
    ///
    /// # Errors
    /// Returns [`InvalidRentalInclusionFraction`] when `numerator == 0`,
    /// `denominator == 0`, or `numerator > denominator`.
    pub fn try_new(
        numerator: u64,
        denominator: u64,
    ) -> Result<Self, InvalidRentalInclusionFraction> {
        if numerator == 0 || denominator == 0 || numerator > denominator {
            return Err(InvalidRentalInclusionFraction);
        }
        let g = gcd_u64(numerator, denominator);
        Ok(Self {
            numerator: numerator / g,
            denominator: denominator / g,
        })
    }

    /// Construct a rental inclusion fraction from an exact `Decimal` in `(0, 1]`.
    ///
    /// # Errors
    /// Returns [`InvalidRentalInclusionFraction`] when `value <= 0`,
    /// `value > 1`, or the reduced numerator/denominator exceed `u64::MAX`.
    pub fn try_from_decimal(value: Decimal) -> Result<Self, InvalidRentalInclusionFraction> {
        let norm = value.normalize();
        if norm <= Decimal::ZERO || norm > Decimal::ONE {
            return Err(InvalidRentalInclusionFraction);
        }
        let num_u128 =
            u128::try_from(norm.mantissa()).map_err(|_| InvalidRentalInclusionFraction)?;
        let den_u128 = 10_u128
            .checked_pow(norm.scale())
            .ok_or(InvalidRentalInclusionFraction)?;
        let g = gcd_u128(num_u128, den_u128);
        let num = u64::try_from(num_u128 / g).map_err(|_| InvalidRentalInclusionFraction)?;
        let den = u64::try_from(den_u128 / g).map_err(|_| InvalidRentalInclusionFraction)?;
        Self::try_new(num, den)
    }

    #[must_use]
    pub const fn numerator(self) -> u64 {
        self.numerator
    }

    #[must_use]
    pub const fn denominator(self) -> u64 {
        self.denominator
    }
}

impl<'de> Deserialize<'de> for RentalInclusionFraction {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawFraction {
            numerator: u64,
            denominator: u64,
        }
        let raw = RawFraction::deserialize(deserializer)?;
        Self::try_new(raw.numerator, raw.denominator).map_err(D::Error::custom)
    }
}

/// A rental inclusion fraction fell outside `(0, 1]` or could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("rental inclusion fraction must satisfy 0 < numerator <= denominator")]
pub struct InvalidRentalInclusionFraction;

/// Caller-supplied strictly positive capitalization rate (`numerator / denominator > 0`,
/// stored in lowest terms) used to convert included annual rentals into a debt
/// equivalent `(alpha * R) / c`.
///
/// Supports both percentage rates such as `5/100` (`5%`, 20x multiplier) and
/// exact reciprocal multipliers such as `1/15` (15x multiplier) without decimal
/// rounding.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct RentalCapitalizationRate {
    numerator: u64,
    denominator: u64,
}

impl RentalCapitalizationRate {
    /// Construct a validated strictly positive capitalization rate, reduced to
    /// lowest terms.
    ///
    /// # Errors
    /// Returns [`InvalidRentalCapitalizationRate`] when `numerator == 0` or
    /// `denominator == 0`.
    pub fn try_new(
        numerator: u64,
        denominator: u64,
    ) -> Result<Self, InvalidRentalCapitalizationRate> {
        if numerator == 0 || denominator == 0 {
            return Err(InvalidRentalCapitalizationRate);
        }
        let g = gcd_u64(numerator, denominator);
        Ok(Self {
            numerator: numerator / g,
            denominator: denominator / g,
        })
    }

    /// Construct a rental capitalization rate from a strictly positive `Decimal`.
    ///
    /// # Errors
    /// Returns [`InvalidRentalCapitalizationRate`] when `value <= 0` or the
    /// reduced numerator/denominator exceed `u64::MAX`.
    pub fn try_from_decimal(value: Decimal) -> Result<Self, InvalidRentalCapitalizationRate> {
        let norm = value.normalize();
        if norm <= Decimal::ZERO {
            return Err(InvalidRentalCapitalizationRate);
        }
        let num_u128 =
            u128::try_from(norm.mantissa()).map_err(|_| InvalidRentalCapitalizationRate)?;
        let den_u128 = 10_u128
            .checked_pow(norm.scale())
            .ok_or(InvalidRentalCapitalizationRate)?;
        let g = gcd_u128(num_u128, den_u128);
        let num = u64::try_from(num_u128 / g).map_err(|_| InvalidRentalCapitalizationRate)?;
        let den = u64::try_from(den_u128 / g).map_err(|_| InvalidRentalCapitalizationRate)?;
        Self::try_new(num, den)
    }

    #[must_use]
    pub const fn numerator(self) -> u64 {
        self.numerator
    }

    #[must_use]
    pub const fn denominator(self) -> u64 {
        self.denominator
    }
}

impl<'de> Deserialize<'de> for RentalCapitalizationRate {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawRate {
            numerator: u64,
            denominator: u64,
        }
        let raw = RawRate::deserialize(deserializer)?;
        Self::try_new(raw.numerator, raw.denominator).map_err(D::Error::custom)
    }
}

/// A rental capitalization rate was non-positive or could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("rental capitalization rate must have strictly positive numerator and denominator")]
pub struct InvalidRentalCapitalizationRate;

/// Input bundle for [`LeaseholdCoverageAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct LeaseholdCoverageInput {
    /// Operating earnings after full rentals and before direct fixed charges.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub earnings_after_rentals_before_charges: Money,
    /// Direct fixed interest and prior senior charges.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub direct_fixed_charges: NonNegativeMoney,
    /// Full contractual annual lease rentals.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub annual_rentals: NonNegativeMoney,
    /// Caller-supplied fraction of rentals treated as fixed charges (`(0, 1]`).
    pub rental_inclusion_fraction: RentalInclusionFraction,
    /// Reported funded debt on the balance sheet.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub reported_funded_debt: NonNegativeMoney,
    /// Common book equity (must be strictly positive).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub common_book_equity: NonNegativeMoney,
    /// Caller-supplied capitalization rate converting included rentals into debt.
    pub rental_capitalization_rate: RentalCapitalizationRate,
}

/// Exact leasehold fixed-charge coverage and capitalized-lease leverage audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct LeaseholdCoverageAudit {
    currency: Currency,
    rental_inclusion_fraction: RentalInclusionFraction,
    rental_capitalization_rate: RentalCapitalizationRate,
    #[serde(serialize_with = "serialize_exact_rational")]
    included_rental_charge: ExactRational,
    unadjusted_coverage: CoverageOutcome,
    #[serde(serialize_with = "serialize_exact_rational")]
    lease_adjusted_available: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    lease_adjusted_charges: ExactRational,
    lease_adjusted_deficit: bool,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    lease_adjusted_coverage_ratio: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    capitalized_lease_liability: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    effective_total_debt: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_debt_to_equity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    effective_debt_to_equity: ExactRational,
}

/// Rejection reasons for [`LeaseholdCoverageAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidLeaseholdCoverageAudit {
    #[error("common book equity must be strictly positive")]
    ZeroCommonBookEquity,
    #[error("monetary error in leasehold coverage audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidLeaseholdCoverageAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

impl LeaseholdCoverageAudit {
    /// Construct a Ch. 17 leasehold coverage and capitalized-lease leverage audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::lease_coverage` and
    /// falls back to exact `BigInt` rational arithmetic if intermediate integers
    /// exceed `u128`/`i128`.
    ///
    /// # Errors
    /// Returns [`InvalidLeaseholdCoverageAudit::ZeroCommonBookEquity`] on zero
    /// common book equity, or [`InvalidLeaseholdCoverageAudit::Monetary`] on
    /// currency mismatch across monetary fields or when the unadjusted deficit
    /// shortfall (`direct_fixed_charges - earnings_after_rentals_before_charges`)
    /// overflows or exceeds `Decimal`'s exact precision.
    pub fn try_new(input: &LeaseholdCoverageInput) -> Result<Self, InvalidLeaseholdCoverageAudit> {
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
    pub const fn rental_inclusion_fraction(&self) -> RentalInclusionFraction {
        self.rental_inclusion_fraction
    }

    #[must_use]
    pub const fn rental_capitalization_rate(&self) -> RentalCapitalizationRate {
        self.rental_capitalization_rate
    }

    #[must_use]
    pub fn included_rental_charge_ratio_string(&self) -> String {
        self.included_rental_charge.to_ratio_string()
    }

    #[must_use]
    pub const fn unadjusted_coverage(&self) -> CoverageOutcome {
        self.unadjusted_coverage
    }

    #[must_use]
    pub fn lease_adjusted_available_ratio_string(&self) -> String {
        self.lease_adjusted_available.to_ratio_string()
    }

    #[must_use]
    pub fn lease_adjusted_charges_ratio_string(&self) -> String {
        self.lease_adjusted_charges.to_ratio_string()
    }

    #[must_use]
    pub const fn lease_adjusted_deficit(&self) -> bool {
        self.lease_adjusted_deficit
    }

    #[must_use]
    pub fn lease_adjusted_coverage_ratio_string(&self) -> Option<String> {
        self.lease_adjusted_coverage_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn capitalized_lease_liability_ratio_string(&self) -> String {
        self.capitalized_lease_liability.to_ratio_string()
    }

    #[must_use]
    pub fn effective_total_debt_ratio_string(&self) -> String {
        self.effective_total_debt.to_ratio_string()
    }

    #[must_use]
    pub fn reported_debt_to_equity_ratio_string(&self) -> String {
        self.reported_debt_to_equity.to_ratio_string()
    }

    #[must_use]
    pub fn effective_debt_to_equity_ratio_string(&self) -> String {
        self.effective_debt_to_equity.to_ratio_string()
    }

    /// Exact comparison of `effective_debt_to_equity` against
    /// `reported_debt_to_equity` (always `Greater` when `annual_rentals > 0`,
    /// `Equal` when `annual_rentals == 0`).
    #[must_use]
    pub fn cmp_effective_to_reported_leverage(&self) -> Ordering {
        self.effective_debt_to_equity
            .cmp(&self.reported_debt_to_equity)
    }
}

fn validate_input(
    input: &LeaseholdCoverageInput,
) -> Result<Currency, InvalidLeaseholdCoverageAudit> {
    let currency = input.common_book_equity.currency();
    check_currency(
        currency,
        input.earnings_after_rentals_before_charges.currency(),
    )?;
    check_currency(currency, input.direct_fixed_charges.currency())?;
    check_currency(currency, input.annual_rentals.currency())?;
    check_currency(currency, input.reported_funded_debt.currency())?;
    if input.common_book_equity.amount().is_zero() {
        return Err(InvalidLeaseholdCoverageAudit::ZeroCommonBookEquity);
    }
    Ok(currency)
}

fn common_scale(input: &LeaseholdCoverageInput) -> u32 {
    [
        input.earnings_after_rentals_before_charges.amount(),
        input.direct_fixed_charges.amount(),
        input.annual_rentals.amount(),
        input.reported_funded_debt.amount(),
        input.common_book_equity.amount(),
    ]
    .into_iter()
    .map(|d| d.normalize().scale())
    .max()
    .unwrap_or(0)
}

fn try_audit_via_kernel(
    input: &LeaseholdCoverageInput,
    currency: Currency,
) -> Result<Option<LeaseholdCoverageAudit>, InvalidLeaseholdCoverageAudit> {
    let scale = common_scale(input);
    let Some(ebit) = decimal_to_scaled_i128(
        input
            .earnings_after_rentals_before_charges
            .amount()
            .normalize(),
        scale,
    ) else {
        return Ok(None);
    };
    let Some(charges) =
        decimal_to_scaled_u128(input.direct_fixed_charges.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(rentals) = decimal_to_scaled_u128(input.annual_rentals.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(debt) = decimal_to_scaled_u128(input.reported_funded_debt.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let Some(equity) = decimal_to_scaled_u128(input.common_book_equity.amount().normalize(), scale)
    else {
        return Ok(None);
    };

    let kernel_input = KernelLeaseCoverageInput {
        earnings_after_rentals_before_charges: ebit,
        direct_fixed_charges: charges,
        annual_rentals: rentals,
        rental_inclusion_num: u128::from(input.rental_inclusion_fraction.numerator()),
        rental_inclusion_den: u128::from(input.rental_inclusion_fraction.denominator()),
        reported_funded_debt: debt,
        common_book_equity: equity,
        rental_cap_rate_num: u128::from(input.rental_capitalization_rate.numerator()),
        rental_cap_rate_den: u128::from(input.rental_capitalization_rate.denominator()),
    };

    let audit = match evaluate_lease_coverage(kernel_input) {
        Ok(audit) => audit,
        Err(
            LeaseCoverageKernelError::Overflow
            | LeaseCoverageKernelError::ZeroCommonEquity
            | LeaseCoverageKernelError::InvalidRentalInclusionFraction
            | LeaseCoverageKernelError::InvalidCapitalizationRate,
        ) => return Ok(None),
    };

    let Some(unadjusted_coverage) = kernel_outcome_to_scuro(
        audit.unadjusted_coverage,
        canonical_money(
            input.earnings_after_rentals_before_charges.amount(),
            currency,
        ),
        canonical_non_negative_money(input.direct_fixed_charges.amount(), currency)?,
        scale,
    ) else {
        return Ok(None);
    };

    Ok(Some(LeaseholdCoverageAudit {
        currency,
        rental_inclusion_fraction: input.rental_inclusion_fraction,
        rental_capitalization_rate: input.rental_capitalization_rate,
        included_rental_charge: kernel_u128_money_rational_to_exact(
            audit.included_rental_charge,
            scale,
        ),
        unadjusted_coverage,
        lease_adjusted_available: kernel_i128_money_rational_to_exact(
            audit.lease_adjusted_available,
            scale,
        ),
        lease_adjusted_charges: kernel_u128_money_rational_to_exact(
            audit.lease_adjusted_charges,
            scale,
        ),
        lease_adjusted_deficit: audit.lease_adjusted_deficit,
        lease_adjusted_coverage_ratio: audit
            .lease_adjusted_coverage_ratio
            .map(kernel_u128_ratio_to_exact),
        capitalized_lease_liability: kernel_u128_money_rational_to_exact(
            audit.capitalized_lease_liability,
            scale,
        ),
        effective_total_debt: kernel_u128_money_rational_to_exact(
            audit.effective_total_debt,
            scale,
        ),
        reported_debt_to_equity: kernel_u128_ratio_to_exact(audit.reported_debt_to_equity),
        effective_debt_to_equity: kernel_u128_ratio_to_exact(audit.effective_debt_to_equity),
    }))
}

fn decimal_to_scaled_bigint(value: Decimal, scale: u32) -> BigInt {
    let norm = value.normalize();
    let shift = scale - norm.scale();
    BigInt::from(norm.mantissa()) * pow10_bigint(shift)
}

fn evaluate_audit_bigint(
    input: &LeaseholdCoverageInput,
    currency: Currency,
) -> Result<LeaseholdCoverageAudit, InvalidLeaseholdCoverageAudit> {
    let scale = common_scale(input);
    let scale_pow = pow10_bigint(scale);
    let ebit =
        decimal_to_scaled_bigint(input.earnings_after_rentals_before_charges.amount(), scale);
    let charges = decimal_to_scaled_bigint(input.direct_fixed_charges.amount(), scale);
    let rentals = decimal_to_scaled_bigint(input.annual_rentals.amount(), scale);
    let debt = decimal_to_scaled_bigint(input.reported_funded_debt.amount(), scale);
    let equity = decimal_to_scaled_bigint(input.common_book_equity.amount(), scale);

    let alpha_num = BigInt::from(input.rental_inclusion_fraction.numerator());
    let alpha_den = BigInt::from(input.rental_inclusion_fraction.denominator());
    let cap_num = BigInt::from(input.rental_capitalization_rate.numerator());
    let cap_den = BigInt::from(input.rental_capitalization_rate.denominator());

    // Scaled included rental = (rentals * alpha_num) / alpha_den
    let inc_num = &rentals * &alpha_num;
    let included_rental_charge =
        ExactRational::new_reduced(inc_num.clone(), &alpha_den * &scale_pow);

    let unadjusted_coverage = classify_coverage(
        canonical_money(
            input.earnings_after_rentals_before_charges.amount(),
            currency,
        ),
        canonical_non_negative_money(input.direct_fixed_charges.amount(), currency)?,
    )?;

    // Adjusted available (scaled) = (ebit * alpha_den + inc_num) / alpha_den
    let avail_num = &ebit * &alpha_den + &inc_num;
    let lease_adjusted_available =
        ExactRational::new_reduced(avail_num.clone(), &alpha_den * &scale_pow);

    // Adjusted charges (scaled) = (charges * alpha_den + inc_num) / alpha_den
    let chg_num = &charges * &alpha_den + &inc_num;
    let lease_adjusted_charges =
        ExactRational::new_reduced(chg_num.clone(), &alpha_den * &scale_pow);

    let zero = BigInt::from(0u8);
    let lease_adjusted_deficit = avail_num < zero;
    let lease_adjusted_coverage_ratio = if chg_num == zero || lease_adjusted_deficit {
        None
    } else {
        Some(ExactRational::new_reduced(avail_num, chg_num))
    };

    // Capitalized lease liability (scaled) = (rentals * alpha_num * cap_den) / (alpha_den * cap_num)
    let lease_debt_num = &inc_num * &cap_den;
    let lease_debt_den = &alpha_den * &cap_num;
    let capitalized_lease_liability =
        ExactRational::new_reduced(lease_debt_num.clone(), &lease_debt_den * &scale_pow);

    // Effective total debt (scaled) = (debt * lease_debt_den + lease_debt_num) / lease_debt_den
    let eff_debt_num = &debt * &lease_debt_den + &lease_debt_num;
    let effective_total_debt =
        ExactRational::new_reduced(eff_debt_num.clone(), &lease_debt_den * &scale_pow);

    let reported_debt_to_equity = ExactRational::new_reduced(debt, equity.clone());
    let effective_debt_to_equity =
        ExactRational::new_reduced(eff_debt_num, &lease_debt_den * &equity);

    Ok(LeaseholdCoverageAudit {
        currency,
        rental_inclusion_fraction: input.rental_inclusion_fraction,
        rental_capitalization_rate: input.rental_capitalization_rate,
        included_rental_charge,
        unadjusted_coverage,
        lease_adjusted_available,
        lease_adjusted_charges,
        lease_adjusted_deficit,
        lease_adjusted_coverage_ratio,
        capitalized_lease_liability,
        effective_total_debt,
        reported_debt_to_equity,
        effective_debt_to_equity,
    })
}

#[cfg(test)]
pub(crate) fn try_lease_coverage_via_kernel_for_test(
    input: &LeaseholdCoverageInput,
) -> Result<Option<LeaseholdCoverageAudit>, InvalidLeaseholdCoverageAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(crate) fn evaluate_lease_coverage_fallback_for_test(
    input: &LeaseholdCoverageInput,
) -> Result<LeaseholdCoverageAudit, InvalidLeaseholdCoverageAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
