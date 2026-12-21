//! Open-end mortgage additional-bonds issuance capacity and covenant safeguards
//! (Graham and Dodd, *Security Analysis*, Ch. 19, pp. 243-244: New York Edison,
//! Wheeling Steel, Youngstown Sheet & Tube, Pere Marquette Railway, Baltimore
//! & Ohio, and Northern Pacific).

use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed as _, Zero as _};
use rust_decimal::Decimal;
use scuro_kernel::additional_bonds_capacity::{
    AdditionalBondsConstraint as KernelAdditionalBondsConstraint, AdditionalBondsKernelError,
    KernelAdditionalBondsInput, evaluate_additional_bonds_capacity,
};
use scuro_kernel::antidilution::RationalU128;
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

fn decimal_to_scaled_i128(value: Decimal, target_scale: u32) -> Option<i128> {
    let norm = value.normalize();
    let scale = norm.scale();
    if scale > target_scale {
        return None;
    }
    let factor = 10i128.checked_pow(target_scale - scale)?;
    norm.mantissa().checked_mul(factor)
}

fn decimal_to_positive_ratio_u128(value: Decimal) -> Option<(u128, u128)> {
    let norm = canonical_decimal(value);
    if norm <= Decimal::ZERO {
        return None;
    }
    let num = u128::try_from(norm.mantissa()).ok()?;
    let den = 10u128.checked_pow(norm.scale())?;
    Some((num, den))
}

fn decimal_to_positive_ratio_bigint(value: Decimal) -> (BigInt, BigInt) {
    let norm = canonical_decimal(value);
    (BigInt::from(norm.mantissa()), pow10_bigint(norm.scale()))
}

fn kernel_scaled_u128_to_exact(value: u128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

fn kernel_scaled_u128_ratio_to_exact(value: RationalU128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_i128_ratio_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

/// Which of the three open-end mortgage indenture ceilings binds issuance capacity.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
pub enum AdditionalBondsConstraint {
    /// Advance-rate ceiling on lower-of-cost-or-fair-value net property additions.
    PropertyAdditions,
    /// Minimum pro-forma interest-coverage ceiling on recent consolidated earnings.
    EarningsCoverage,
    /// Maximum funded-debt-to-capital-stock ratio ceiling.
    DebtToStockRatio,
}

impl From<KernelAdditionalBondsConstraint> for AdditionalBondsConstraint {
    fn from(value: KernelAdditionalBondsConstraint) -> Self {
        match value {
            KernelAdditionalBondsConstraint::PropertyAdditions => Self::PropertyAdditions,
            KernelAdditionalBondsConstraint::EarningsCoverage => Self::EarningsCoverage,
            KernelAdditionalBondsConstraint::DebtToStockRatio => Self::DebtToStockRatio,
        }
    }
}

/// Strictly price-free inputs for [`AdditionalBondsCapacityAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AdditionalBondsCapacityInput {
    /// Recent 12-month consolidated net earnings available for bond interest.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub consolidated_net_earnings: Money,
    /// Existing aggregate funded debt principal prior to the proposed issue.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub existing_funded_debt: NonNegativeMoney,
    /// Existing annual interest charges on aggregate funded debt.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub existing_annual_interest: NonNegativeMoney,
    /// Capital stock / equity base governing the debt-to-stock ceiling.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub capital_stock_base: NonNegativeMoney,
    /// Historical cost of eligible net property additions.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub property_additions_cost: NonNegativeMoney,
    /// Appraised fair value of eligible net property additions.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub property_additions_fair_value: NonNegativeMoney,
    /// Contractual annual coupon rate on the proposed new bonds (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub new_bond_coupon_rate: Decimal,
    /// Contractual advance rate on net property additions in `(0, 1]`.
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub property_advance_rate: Decimal,
    /// Contractual minimum pro-forma interest coverage floor (`>= 1`).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub min_interest_coverage: Decimal,
    /// Contractual maximum funded-debt-to-capital-stock ratio (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub max_debt_to_stock_ratio: Decimal,
    /// Proposed new-money bond principal to test against the indenture ceilings.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub proposed_new_bonds: NonNegativeMoney,
}

/// Rejection reasons for [`AdditionalBondsCapacityAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidAdditionalBondsCapacityAudit {
    /// Monetary inputs carried mismatched currencies.
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    /// Proposed bond coupon rate must be strictly positive.
    InvalidNewBondCoupon,
    /// Property advance rate must lie in `(0, 1]`.
    InvalidPropertyAdvanceRate,
    /// Minimum pro-forma interest coverage floor must be at least `1`.
    InvalidMinCoverage,
    /// Maximum debt-to-stock ratio must be strictly positive.
    InvalidMaxDebtToStock,
}

impl fmt::Display for InvalidAdditionalBondsCapacityAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::InvalidNewBondCoupon => {
                write!(f, "new bond coupon rate must be strictly positive")
            }
            Self::InvalidPropertyAdvanceRate => {
                write!(f, "property advance rate must lie in (0, 1]")
            }
            Self::InvalidMinCoverage => {
                write!(f, "minimum interest coverage floor must be at least 1")
            }
            Self::InvalidMaxDebtToStock => {
                write!(f, "maximum debt-to-stock ratio must be strictly positive")
            }
        }
    }
}

impl std::error::Error for InvalidAdditionalBondsCapacityAudit {}

/// Verified open-end mortgage additional-bonds capacity audit.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AdditionalBondsCapacityAudit {
    currency: Currency,
    #[serde(serialize_with = "serialize_exact_rational")]
    eligible_property_base: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    property_additions_capacity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    earnings_coverage_capacity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    debt_to_stock_capacity: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    effective_issuance_capacity: ExactRational,
    binding_constraint: AdditionalBondsConstraint,
    #[serde(serialize_with = "serialize_exact_rational")]
    pro_forma_funded_debt: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    pro_forma_annual_interest: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    pro_forma_interest_coverage: Option<ExactRational>,
    proposed_passes_property_test: bool,
    proposed_passes_earnings_test: bool,
    proposed_passes_debt_to_stock_test: bool,
    proposed_issuance_permitted: bool,
    issuance_completely_blocked: bool,
}

impl AdditionalBondsCapacityAudit {
    /// Evaluates open-end mortgage additional-bonds issuance capacity,
    /// delegating to `scuro_kernel::additional_bonds_capacity` on the exact
    /// fixed-width fast path and falling back to arbitrary-precision `BigInt`
    /// rational arithmetic if `u128`/`i128` limits are exceeded.
    ///
    /// # Errors
    ///
    /// Returns [`InvalidAdditionalBondsCapacityAudit`] if monetary currencies
    /// disagree or any contractual rate parameter violates its domain bounds.
    pub fn try_new(
        input: &AdditionalBondsCapacityInput,
    ) -> Result<Self, InvalidAdditionalBondsCapacityAudit> {
        let currency = input.consolidated_net_earnings.currency();
        for other in [
            input.existing_funded_debt.currency(),
            input.existing_annual_interest.currency(),
            input.capital_stock_base.currency(),
            input.property_additions_cost.currency(),
            input.property_additions_fair_value.currency(),
            input.proposed_new_bonds.currency(),
        ] {
            if other != currency {
                return Err(InvalidAdditionalBondsCapacityAudit::CurrencyMismatch {
                    expected: currency,
                    actual: other,
                });
            }
        }

        let coupon = canonical_decimal(input.new_bond_coupon_rate);
        if coupon <= Decimal::ZERO {
            return Err(InvalidAdditionalBondsCapacityAudit::InvalidNewBondCoupon);
        }
        let advance = canonical_decimal(input.property_advance_rate);
        if advance <= Decimal::ZERO || advance > Decimal::ONE {
            return Err(InvalidAdditionalBondsCapacityAudit::InvalidPropertyAdvanceRate);
        }
        let min_cov = canonical_decimal(input.min_interest_coverage);
        if min_cov < Decimal::ONE {
            return Err(InvalidAdditionalBondsCapacityAudit::InvalidMinCoverage);
        }
        let max_dts = canonical_decimal(input.max_debt_to_stock_ratio);
        if max_dts <= Decimal::ZERO {
            return Err(InvalidAdditionalBondsCapacityAudit::InvalidMaxDebtToStock);
        }

        if let Some(audit) =
            Self::try_kernel_fast_path(input, currency, coupon, advance, min_cov, max_dts)?
        {
            return Ok(audit);
        }
        Ok(Self::evaluate_bigint(
            input, currency, coupon, advance, min_cov, max_dts,
        ))
    }

    #[allow(clippy::too_many_lines)]
    fn try_kernel_fast_path(
        input: &AdditionalBondsCapacityInput,
        currency: Currency,
        coupon: Decimal,
        advance: Decimal,
        min_cov: Decimal,
        max_dts: Decimal,
    ) -> Result<Option<Self>, InvalidAdditionalBondsCapacityAudit> {
        let m_scale = [
            input.consolidated_net_earnings.amount().normalize().scale(),
            input.existing_funded_debt.amount().normalize().scale(),
            input.existing_annual_interest.amount().normalize().scale(),
            input.capital_stock_base.amount().normalize().scale(),
            input.property_additions_cost.amount().normalize().scale(),
            input
                .property_additions_fair_value
                .amount()
                .normalize()
                .scale(),
            input.proposed_new_bonds.amount().normalize().scale(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0);

        let (
            Some(consolidated_net_earnings),
            Some(existing_funded_debt),
            Some(existing_annual_interest),
            Some(capital_stock_base),
            Some(property_additions_cost),
            Some(property_additions_fair_value),
            Some(proposed_new_bonds),
            Some((new_bond_coupon_num, new_bond_coupon_den)),
            Some((property_advance_num, property_advance_den)),
            Some((min_coverage_num, min_coverage_den)),
            Some((max_debt_to_stock_num, max_debt_to_stock_den)),
        ) = (
            decimal_to_scaled_i128(
                input.consolidated_net_earnings.amount().normalize(),
                m_scale,
            ),
            decimal_to_scaled_u128(input.existing_funded_debt.amount().normalize(), m_scale),
            decimal_to_scaled_u128(input.existing_annual_interest.amount().normalize(), m_scale),
            decimal_to_scaled_u128(input.capital_stock_base.amount().normalize(), m_scale),
            decimal_to_scaled_u128(input.property_additions_cost.amount().normalize(), m_scale),
            decimal_to_scaled_u128(
                input.property_additions_fair_value.amount().normalize(),
                m_scale,
            ),
            decimal_to_scaled_u128(input.proposed_new_bonds.amount().normalize(), m_scale),
            decimal_to_positive_ratio_u128(coupon),
            decimal_to_positive_ratio_u128(advance),
            decimal_to_positive_ratio_u128(min_cov),
            decimal_to_positive_ratio_u128(max_dts),
        )
        else {
            return Ok(None);
        };

        let kernel_input = KernelAdditionalBondsInput {
            consolidated_net_earnings,
            existing_funded_debt,
            existing_annual_interest,
            capital_stock_base,
            property_additions_cost,
            property_additions_fair_value,
            new_bond_coupon_num,
            new_bond_coupon_den,
            property_advance_num,
            property_advance_den,
            min_coverage_num,
            min_coverage_den,
            max_debt_to_stock_num,
            max_debt_to_stock_den,
            proposed_new_bonds,
        };

        match evaluate_additional_bonds_capacity(kernel_input) {
            Ok(k) => Ok(Some(Self {
                currency,
                eligible_property_base: kernel_scaled_u128_to_exact(
                    k.eligible_property_base,
                    m_scale,
                ),
                property_additions_capacity: kernel_scaled_u128_ratio_to_exact(
                    k.property_additions_capacity,
                    m_scale,
                ),
                earnings_coverage_capacity: kernel_scaled_u128_ratio_to_exact(
                    k.earnings_coverage_capacity,
                    m_scale,
                ),
                debt_to_stock_capacity: kernel_scaled_u128_ratio_to_exact(
                    k.debt_to_stock_capacity,
                    m_scale,
                ),
                effective_issuance_capacity: kernel_scaled_u128_ratio_to_exact(
                    k.effective_issuance_capacity,
                    m_scale,
                ),
                binding_constraint: k.binding_constraint.into(),
                pro_forma_funded_debt: kernel_scaled_u128_to_exact(
                    k.pro_forma_funded_debt,
                    m_scale,
                ),
                pro_forma_annual_interest: kernel_scaled_u128_ratio_to_exact(
                    k.pro_forma_annual_interest,
                    m_scale,
                ),
                pro_forma_interest_coverage: k
                    .pro_forma_interest_coverage
                    .map(kernel_i128_ratio_to_exact),
                proposed_passes_property_test: k.proposed_passes_property_test,
                proposed_passes_earnings_test: k.proposed_passes_earnings_test,
                proposed_passes_debt_to_stock_test: k.proposed_passes_debt_to_stock_test,
                proposed_issuance_permitted: k.proposed_issuance_permitted,
                issuance_completely_blocked: k.issuance_completely_blocked,
            })),
            Err(AdditionalBondsKernelError::Overflow) => Ok(None),
            Err(AdditionalBondsKernelError::InvalidNewBondCoupon) => {
                Err(InvalidAdditionalBondsCapacityAudit::InvalidNewBondCoupon)
            }
            Err(AdditionalBondsKernelError::InvalidPropertyAdvanceRate) => {
                Err(InvalidAdditionalBondsCapacityAudit::InvalidPropertyAdvanceRate)
            }
            Err(AdditionalBondsKernelError::InvalidMinCoverage) => {
                Err(InvalidAdditionalBondsCapacityAudit::InvalidMinCoverage)
            }
            Err(AdditionalBondsKernelError::InvalidMaxDebtToStock) => {
                Err(InvalidAdditionalBondsCapacityAudit::InvalidMaxDebtToStock)
            }
        }
    }

    #[allow(clippy::too_many_lines)]
    fn evaluate_bigint(
        input: &AdditionalBondsCapacityInput,
        currency: Currency,
        coupon: Decimal,
        advance: Decimal,
        min_cov: Decimal,
        max_dts: Decimal,
    ) -> Self {
        let m_scale = [
            input.consolidated_net_earnings.amount().normalize().scale(),
            input.existing_funded_debt.amount().normalize().scale(),
            input.existing_annual_interest.amount().normalize().scale(),
            input.capital_stock_base.amount().normalize().scale(),
            input.property_additions_cost.amount().normalize().scale(),
            input
                .property_additions_fair_value
                .amount()
                .normalize()
                .scale(),
            input.proposed_new_bonds.amount().normalize().scale(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0);
        let m_den = pow10_bigint(m_scale);

        let e = decimal_to_bigint_scaled(input.consolidated_net_earnings.amount(), m_scale);
        let exist_debt = decimal_to_bigint_scaled(input.existing_funded_debt.amount(), m_scale);
        let exist_int = decimal_to_bigint_scaled(input.existing_annual_interest.amount(), m_scale);
        let stock_base = decimal_to_bigint_scaled(input.capital_stock_base.amount(), m_scale);
        let prop_cost = decimal_to_bigint_scaled(input.property_additions_cost.amount(), m_scale);
        let prop_fv =
            decimal_to_bigint_scaled(input.property_additions_fair_value.amount(), m_scale);
        let proposed = decimal_to_bigint_scaled(input.proposed_new_bonds.amount(), m_scale);

        let (c_num, c_den) = decimal_to_positive_ratio_bigint(coupon);
        let (a_num, a_den) = decimal_to_positive_ratio_bigint(advance);
        let (cov_num, cov_den) = decimal_to_positive_ratio_bigint(min_cov);
        let (dts_num, dts_den) = decimal_to_positive_ratio_bigint(max_dts);

        let elig_base = if prop_cost <= prop_fv {
            prop_cost
        } else {
            prop_fv
        };
        let prop_cap = ExactRational::new_reduced(&elig_base * &a_num, &a_den * &m_den);

        let earn_cap = if e.is_positive() {
            let headroom = &e * &cov_den - &exist_int * &cov_num;
            if headroom.is_positive() {
                ExactRational::new_reduced(headroom * &c_den, &cov_num * &c_num * &m_den)
            } else {
                ExactRational::zero()
            }
        } else {
            ExactRational::zero()
        };

        let max_debt_scaled = &stock_base * &dts_num;
        let dts_diff = &max_debt_scaled - &exist_debt * &dts_den;
        let dts_cap = if dts_diff.is_positive() {
            ExactRational::new_reduced(dts_diff, &dts_den * &m_den)
        } else {
            ExactRational::zero()
        };

        let (min_pe, bind_pe) = if earn_cap < prop_cap {
            (
                earn_cap.clone(),
                AdditionalBondsConstraint::EarningsCoverage,
            )
        } else {
            (
                prop_cap.clone(),
                AdditionalBondsConstraint::PropertyAdditions,
            )
        };
        let (eff_cap, binding_constraint) = if dts_cap < min_pe {
            (dts_cap.clone(), AdditionalBondsConstraint::DebtToStockRatio)
        } else {
            (min_pe, bind_pe)
        };

        let pf_debt = &exist_debt + &proposed;
        let pf_int_num_scaled = &exist_int * &c_den + &proposed * &c_num;
        let pro_forma_annual_interest =
            ExactRational::new_reduced(pf_int_num_scaled.clone(), &c_den * &m_den);
        let pro_forma_interest_coverage = if pf_int_num_scaled.is_zero() {
            None
        } else {
            Some(ExactRational::new_reduced(
                &e * &c_den,
                pf_int_num_scaled.clone(),
            ))
        };

        let proposed_exact = ExactRational::new_reduced(proposed, m_den.clone());
        let proposed_passes_property_test = proposed_exact <= prop_cap;
        let proposed_passes_earnings_test =
            !e.is_negative() && (&pf_int_num_scaled * &cov_num <= &e * &cov_den * &c_den);
        let proposed_passes_debt_to_stock_test = &pf_debt * &dts_den <= max_debt_scaled;
        let proposed_issuance_permitted = proposed_passes_property_test
            && proposed_passes_earnings_test
            && proposed_passes_debt_to_stock_test;
        let issuance_completely_blocked = eff_cap.is_zero();

        Self {
            currency,
            eligible_property_base: ExactRational::new_reduced(elig_base, m_den.clone()),
            property_additions_capacity: prop_cap,
            earnings_coverage_capacity: earn_cap,
            debt_to_stock_capacity: dts_cap,
            effective_issuance_capacity: eff_cap,
            binding_constraint,
            pro_forma_funded_debt: ExactRational::new_reduced(pf_debt, m_den),
            pro_forma_annual_interest,
            pro_forma_interest_coverage,
            proposed_passes_property_test,
            proposed_passes_earnings_test,
            proposed_passes_debt_to_stock_test,
            proposed_issuance_permitted,
            issuance_completely_blocked,
        }
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub fn eligible_property_base_ratio_string(&self) -> String {
        self.eligible_property_base.to_ratio_string()
    }

    #[must_use]
    pub fn property_additions_capacity_ratio_string(&self) -> String {
        self.property_additions_capacity.to_ratio_string()
    }

    #[must_use]
    pub fn earnings_coverage_capacity_ratio_string(&self) -> String {
        self.earnings_coverage_capacity.to_ratio_string()
    }

    #[must_use]
    pub fn debt_to_stock_capacity_ratio_string(&self) -> String {
        self.debt_to_stock_capacity.to_ratio_string()
    }

    #[must_use]
    pub fn effective_issuance_capacity_ratio_string(&self) -> String {
        self.effective_issuance_capacity.to_ratio_string()
    }

    #[must_use]
    pub const fn binding_constraint(&self) -> AdditionalBondsConstraint {
        self.binding_constraint
    }

    #[must_use]
    pub fn pro_forma_funded_debt_ratio_string(&self) -> String {
        self.pro_forma_funded_debt.to_ratio_string()
    }

    #[must_use]
    pub fn pro_forma_annual_interest_ratio_string(&self) -> String {
        self.pro_forma_annual_interest.to_ratio_string()
    }

    #[must_use]
    pub fn pro_forma_interest_coverage_ratio_string(&self) -> Option<String> {
        self.pro_forma_interest_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub const fn proposed_passes_property_test(&self) -> bool {
        self.proposed_passes_property_test
    }

    #[must_use]
    pub const fn proposed_passes_earnings_test(&self) -> bool {
        self.proposed_passes_earnings_test
    }

    #[must_use]
    pub const fn proposed_passes_debt_to_stock_test(&self) -> bool {
        self.proposed_passes_debt_to_stock_test
    }

    #[must_use]
    pub const fn proposed_issuance_permitted(&self) -> bool {
        self.proposed_issuance_permitted
    }

    #[must_use]
    pub const fn issuance_completely_blocked(&self) -> bool {
        self.issuance_completely_blocked
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn dec(s: &str) -> Decimal {
        Decimal::from_str_exact(s).expect("valid decimal literal")
    }

    fn usd(v: Decimal) -> Money {
        Money::new(v, Currency::USD)
    }

    fn nn_usd(v: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::try_from(usd(v)).expect("non-negative USD")
    }

    #[test]
    fn ny_edison_and_pere_marquette_capacity_audit() {
        let input = AdditionalBondsCapacityInput {
            consolidated_net_earnings: usd(dec("10500.00")),
            existing_funded_debt: nn_usd(dec("80000.00")),
            existing_annual_interest: nn_usd(dec("4000.00")),
            capital_stock_base: nn_usd(dec("100000.00")),
            property_additions_cost: nn_usd(dec("50000.00")),
            property_additions_fair_value: nn_usd(dec("40000.00")),
            new_bond_coupon_rate: dec("0.05"),
            property_advance_rate: dec("0.75"),
            min_interest_coverage: dec("1.75"),
            max_debt_to_stock_ratio: dec("3.0"),
            proposed_new_bonds: nn_usd(dec("30000.00")),
        };
        let audit = AdditionalBondsCapacityAudit::try_new(&input).expect("valid audit");
        assert_eq!(audit.eligible_property_base_ratio_string(), "40000");
        assert_eq!(audit.property_additions_capacity_ratio_string(), "30000");
        assert_eq!(audit.earnings_coverage_capacity_ratio_string(), "40000");
        assert_eq!(audit.debt_to_stock_capacity_ratio_string(), "220000");
        assert_eq!(audit.effective_issuance_capacity_ratio_string(), "30000");
        assert_eq!(
            audit.binding_constraint(),
            AdditionalBondsConstraint::PropertyAdditions
        );
        assert_eq!(
            audit.pro_forma_interest_coverage_ratio_string(),
            Some("21/11".to_owned())
        );
        assert!(audit.proposed_issuance_permitted());
        assert!(!audit.issuance_completely_blocked());

        let fast = AdditionalBondsCapacityAudit::try_kernel_fast_path(
            &input,
            Currency::USD,
            canonical_decimal(input.new_bond_coupon_rate),
            canonical_decimal(input.property_advance_rate),
            canonical_decimal(input.min_interest_coverage),
            canonical_decimal(input.max_debt_to_stock_ratio),
        )
        .expect("no error")
        .expect("hits kernel fast path");
        assert_eq!(fast, audit);

        let fallback_input = AdditionalBondsCapacityInput {
            consolidated_net_earnings: usd(Decimal::MAX),
            existing_funded_debt: nn_usd(dec("0.0000000000000000000000000001")),
            existing_annual_interest: nn_usd(dec("1")),
            capital_stock_base: nn_usd(Decimal::MAX),
            property_additions_cost: nn_usd(Decimal::MAX),
            property_additions_fair_value: nn_usd(Decimal::MAX),
            new_bond_coupon_rate: dec("0.05"),
            property_advance_rate: dec("0.75"),
            min_interest_coverage: dec("1.5"),
            max_debt_to_stock_ratio: dec("3"),
            proposed_new_bonds: nn_usd(dec("100")),
        };
        assert_eq!(
            AdditionalBondsCapacityAudit::try_kernel_fast_path(
                &fallback_input,
                Currency::USD,
                dec("0.05"),
                dec("0.75"),
                dec("1.5"),
                dec("3"),
            )
            .expect("no validation error"),
            None,
            "same-scale Decimal::MAX + 1e-28 must exercise BigInt fallback"
        );
        let fallback_audit =
            AdditionalBondsCapacityAudit::try_new(&fallback_input).expect("BigInt fallback");
        assert_eq!(
            fallback_audit,
            AdditionalBondsCapacityAudit::evaluate_bigint(
                &fallback_input,
                Currency::USD,
                dec("0.05"),
                dec("0.75"),
                dec("1.5"),
                dec("3"),
            )
        );
        assert!(fallback_audit.proposed_issuance_permitted());
    }

    #[test]
    fn currency_mismatch_and_exact_deserialization_guards() {
        let mut input = AdditionalBondsCapacityInput {
            consolidated_net_earnings: usd(dec("1000")),
            existing_funded_debt: nn_usd(dec("1000")),
            existing_annual_interest: nn_usd(dec("50")),
            capital_stock_base: nn_usd(dec("5000")),
            property_additions_cost: nn_usd(dec("1000")),
            property_additions_fair_value: nn_usd(dec("1000")),
            new_bond_coupon_rate: dec("0.05"),
            property_advance_rate: dec("0.75"),
            min_interest_coverage: dec("2.0"),
            max_debt_to_stock_ratio: dec("2.0"),
            proposed_new_bonds: nn_usd(dec("500")),
        };
        let json = serde_json::to_string(&input).expect("serialize");
        let rt: AdditionalBondsCapacityInput = serde_json::from_str(&json).expect("deserialize");
        assert_eq!(rt, input);
        let overprecision = json.replace("0.05", "0.123456789012345678901234567890");
        assert!(serde_json::from_str::<AdditionalBondsCapacityInput>(&overprecision).is_err());

        input.proposed_new_bonds =
            NonNegativeMoney::try_from(Money::new(dec("500"), Currency::EUR)).expect("EUR");
        assert_eq!(
            AdditionalBondsCapacityAudit::try_new(&input),
            Err(InvalidAdditionalBondsCapacityAudit::CurrencyMismatch {
                expected: Currency::USD,
                actual: Currency::EUR,
            })
        );
    }

    proptest! {
        #[test]
        fn kernel_matches_bigint_fallback(
            earnings in -1_000_000i64..=5_000_000i64,
            exist_debt in 0u64..=2_000_000u64,
            exist_int in 0u64..=200_000u64,
            stock_base in 0u64..=3_000_000u64,
            prop_cost in 0u64..=2_000_000u64,
            prop_fv in 0u64..=2_000_000u64,
            coupon_bps in 50u32..=1500u32,
            adv_pct in 1u32..=100u32,
            min_cov_bp in 100u32..=500u32,
            max_dts_bp in 25u32..=500u32,
            proposed in 0u64..=2_000_000u64,
        ) {
            let input = AdditionalBondsCapacityInput {
                consolidated_net_earnings: usd(Decimal::new(earnings, 2)),
                existing_funded_debt: nn_usd(Decimal::new(i64::try_from(exist_debt).unwrap(), 2)),
                existing_annual_interest: nn_usd(Decimal::new(i64::try_from(exist_int).unwrap(), 2)),
                capital_stock_base: nn_usd(Decimal::new(i64::try_from(stock_base).unwrap(), 2)),
                property_additions_cost: nn_usd(Decimal::new(i64::try_from(prop_cost).unwrap(), 2)),
                property_additions_fair_value: nn_usd(Decimal::new(i64::try_from(prop_fv).unwrap(), 2)),
                new_bond_coupon_rate: Decimal::new(i64::from(coupon_bps), 4),
                property_advance_rate: Decimal::new(i64::from(adv_pct), 2),
                min_interest_coverage: Decimal::new(i64::from(min_cov_bp), 2),
                max_debt_to_stock_ratio: Decimal::new(i64::from(max_dts_bp), 2),
                proposed_new_bonds: nn_usd(Decimal::new(i64::try_from(proposed).unwrap(), 2)),
            };
            let coupon = canonical_decimal(input.new_bond_coupon_rate);
            let advance = canonical_decimal(input.property_advance_rate);
            let min_cov = canonical_decimal(input.min_interest_coverage);
            let max_dts = canonical_decimal(input.max_debt_to_stock_ratio);
            let fast = AdditionalBondsCapacityAudit::try_kernel_fast_path(
                &input, Currency::USD, coupon, advance, min_cov, max_dts,
            )
            .expect("no validation error")
            .expect("bounded proptest must hit kernel fast path");
            let slow = AdditionalBondsCapacityAudit::evaluate_bigint(
                &input, Currency::USD, coupon, advance, min_cov, max_dts,
            );
            prop_assert_eq!(&fast, &slow);
            prop_assert_eq!(AdditionalBondsCapacityAudit::try_new(&input).expect("try_new"), fast);
        }
    }
}
