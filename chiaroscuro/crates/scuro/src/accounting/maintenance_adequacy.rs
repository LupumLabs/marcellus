//! Railroad (Form I) and public-utility (Form II) maintenance and depreciation
//! adequacy normalization against a caller-supplied gross-revenue standard
//! (Graham and Dodd, *Security Analysis*, Ch. 49, pp. 654-661).

use std::fmt;

use num_bigint::BigInt;
use num_traits::Signed as _;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::maintenance_adequacy::{
    KernelMaintenanceAdequacyAudit, KernelMaintenanceAdequacyInput, evaluate_maintenance_adequacy,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{decimal_to_scaled_i128, decimal_to_scaled_u128};
use crate::{Currency, Money, NonNegativeMoney, ShareQuantity};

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

fn deserialize_exact_share_quantity<'de, D>(deserializer: D) -> Result<ShareQuantity, D::Error>
where
    D: Deserializer<'de>,
{
    let raw = deserialize_exact_decimal(deserializer)?;
    ShareQuantity::new(raw).map_err(serde::de::Error::custom)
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

#[allow(clippy::ref_option)]
fn serialize_opt_exact_rational<S>(
    value: &Option<ExactRational>,
    serializer: S,
) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    match value {
        Some(r) => serializer.serialize_some(&r.to_ratio_string()),
        None => serializer.serialize_none(),
    }
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn decimal_to_bigint_scaled(value: Decimal, target_scale: u32) -> BigInt {
    let norm = canonical_decimal(value);
    let scale = norm.scale();
    let mantissa = BigInt::from(norm.mantissa());
    if target_scale >= scale {
        mantissa * pow10_bigint(target_scale - scale)
    } else {
        mantissa / pow10_bigint(scale - target_scale)
    }
}

fn decimal_ratio_u128(value: Decimal) -> Option<(u128, u128)> {
    let norm = canonical_decimal(value);
    if norm.is_sign_negative() {
        return None;
    }
    let num = u128::try_from(norm.mantissa()).ok()?;
    let den = 10u128.checked_pow(norm.scale())?;
    Some((num, den))
}

fn decimal_ratio_bigint(value: Decimal) -> (BigInt, BigInt) {
    let norm = canonical_decimal(value);
    (BigInt::from(norm.mantissa()), pow10_bigint(norm.scale()))
}

fn scaled_u128_to_exact(value: u128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
}

fn scaled_i128_to_exact(value: i128, m_scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(m_scale))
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

fn kernel_eps_i128_to_exact(value: RationalI128, m_scale: u32, s_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

/// Strictly price-free inputs for [`MaintenanceAdequacyAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MaintenanceAdequacyInput {
    /// Gross operating revenues (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub gross_revenues: NonNegativeMoney,
    /// Primary maintenance expenditure (e.g., maintenance of way and structures
    /// for railroads, or plant maintenance for utilities).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub maintenance_primary: NonNegativeMoney,
    /// Secondary maintenance expenditure (e.g., maintenance of equipment for
    /// railroads, or distribution maintenance).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub maintenance_secondary: NonNegativeMoney,
    /// Annual depreciation or retirement-reserve charge included in operating
    /// expenses.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub depreciation_charge: NonNegativeMoney,
    /// Reported railway or utility operating income (net after taxes and
    /// reported upkeep charges).
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_operating_income: Money,
    /// Annual fixed charges (bond interest, lease rentals, and subsidiary
    /// preferred dividends per Form I / Form II).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub fixed_charges: NonNegativeMoney,
    /// Annual parent preferred dividend requirements.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub preferred_dividends: NonNegativeMoney,
    /// Common shares outstanding (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub common_shares: ShareQuantity,
    /// Caller-supplied standard combined upkeep-to-gross ratio in `[0, 1]`.
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub standard_upkeep_ratio: Decimal,
}

/// Typed validation errors for [`MaintenanceAdequacyAudit`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidMaintenanceAdequacyAudit {
    /// Monetary amounts carried mismatched currencies.
    CurrencyMismatch {
        /// Currency established by `gross_revenues`.
        expected: Currency,
        /// Conflicting currency encountered on another field.
        actual: Currency,
    },
    /// Gross revenues were zero.
    ZeroGrossRevenues,
    /// Standard upkeep-to-gross ratio was outside `[0, 1]`.
    InvalidStandardUpkeepRatio {
        /// Rejected ratio value.
        value: Decimal,
    },
    /// Common share count was zero.
    ZeroCommonShares,
}

impl fmt::Display for InvalidMaintenanceAdequacyAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::ZeroGrossRevenues => {
                write!(f, "gross revenues must be strictly positive")
            }
            Self::InvalidStandardUpkeepRatio { value } => {
                write!(f, "standard upkeep ratio must lie in [0, 1], got {value}")
            }
            Self::ZeroCommonShares => {
                write!(f, "common share count must be strictly positive")
            }
        }
    }
}

impl std::error::Error for InvalidMaintenanceAdequacyAudit {}

/// Verified Ch. 49 Form I / Form II maintenance and depreciation adequacy audit.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct MaintenanceAdequacyAudit {
    currency: Currency,
    #[serde(serialize_with = "serialize_exact_rational")]
    actual_total_upkeep: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    actual_upkeep_to_gross: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    actual_operating_margin: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    standard_upkeep_required: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    maintenance_variance: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    normalized_operating_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    normalized_operating_margin: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_balance_for_common: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    normalized_balance_for_common: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    reported_common_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    normalized_common_eps: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    reported_fixed_charge_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    normalized_fixed_charge_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    reported_overall_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    normalized_overall_coverage: Option<ExactRational>,
    under_maintained: bool,
    over_maintained: bool,
    deferred_maintenance_masks_operating_deficit: bool,
    deferred_maintenance_masks_common_deficit: bool,
    deferred_maintenance_manufactures_fixed_coverage: bool,
}

impl MaintenanceAdequacyAudit {
    /// Evaluates a Ch. 49 Form I / Form II maintenance and depreciation adequacy
    /// audit using the verified `scuro-kernel` fast path with an exact `BigInt`
    /// fallback.
    ///
    /// # Errors
    /// Returns [`InvalidMaintenanceAdequacyAudit`] on currency mismatch, zero
    /// gross revenues, standard upkeep ratio outside `[0, 1]`, or zero common
    /// shares.
    pub fn try_new(
        input: &MaintenanceAdequacyInput,
    ) -> Result<Self, InvalidMaintenanceAdequacyAudit> {
        let currency = input.gross_revenues.currency();
        for other in [
            input.maintenance_primary.currency(),
            input.maintenance_secondary.currency(),
            input.depreciation_charge.currency(),
            input.reported_operating_income.currency(),
            input.fixed_charges.currency(),
            input.preferred_dividends.currency(),
        ] {
            if other != currency {
                return Err(InvalidMaintenanceAdequacyAudit::CurrencyMismatch {
                    expected: currency,
                    actual: other,
                });
            }
        }
        if input.gross_revenues.amount().is_zero() {
            return Err(InvalidMaintenanceAdequacyAudit::ZeroGrossRevenues);
        }
        let std_ratio = canonical_decimal(input.standard_upkeep_ratio);
        if std_ratio < Decimal::ZERO || std_ratio > Decimal::ONE {
            return Err(
                InvalidMaintenanceAdequacyAudit::InvalidStandardUpkeepRatio {
                    value: input.standard_upkeep_ratio,
                },
            );
        }
        if input.common_shares.amount().is_zero() {
            return Err(InvalidMaintenanceAdequacyAudit::ZeroCommonShares);
        }

        if let Some(audit) = Self::try_kernel_fast_path(input, currency) {
            return Ok(audit);
        }
        Ok(Self::evaluate_bigint_fallback(input, currency))
    }

    fn try_kernel_fast_path(input: &MaintenanceAdequacyInput, currency: Currency) -> Option<Self> {
        let gross_d = canonical_decimal(input.gross_revenues.amount());
        let primary_d = canonical_decimal(input.maintenance_primary.amount());
        let secondary_d = canonical_decimal(input.maintenance_secondary.amount());
        let dep_d = canonical_decimal(input.depreciation_charge.amount());
        let op_d = canonical_decimal(input.reported_operating_income.amount());
        let fix_d = canonical_decimal(input.fixed_charges.amount());
        let pdiv_d = canonical_decimal(input.preferred_dividends.amount());
        let m_scale = [
            gross_d.scale(),
            primary_d.scale(),
            secondary_d.scale(),
            dep_d.scale(),
            op_d.scale(),
            fix_d.scale(),
            pdiv_d.scale(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0);

        let csh_d = canonical_decimal(input.common_shares.amount());
        let s_scale = csh_d.scale();

        let (standard_ratio_num, standard_ratio_den) =
            decimal_ratio_u128(input.standard_upkeep_ratio)?;
        let kernel_input = KernelMaintenanceAdequacyInput {
            gross_revenues: decimal_to_scaled_u128(gross_d, m_scale)?,
            maintenance_primary: decimal_to_scaled_u128(primary_d, m_scale)?,
            maintenance_secondary: decimal_to_scaled_u128(secondary_d, m_scale)?,
            depreciation_charge: decimal_to_scaled_u128(dep_d, m_scale)?,
            reported_operating_income: decimal_to_scaled_i128(op_d, m_scale)?,
            fixed_charges: decimal_to_scaled_u128(fix_d, m_scale)?,
            preferred_dividends: decimal_to_scaled_u128(pdiv_d, m_scale)?,
            common_shares: decimal_to_scaled_u128(csh_d, s_scale)?,
            standard_ratio_num,
            standard_ratio_den,
        };

        let out = evaluate_maintenance_adequacy(kernel_input).ok()?;
        Some(Self::from_kernel(currency, m_scale, s_scale, &out))
    }

    fn from_kernel(
        currency: Currency,
        m_scale: u32,
        s_scale: u32,
        out: &KernelMaintenanceAdequacyAudit,
    ) -> Self {
        Self {
            currency,
            actual_total_upkeep: scaled_u128_to_exact(out.actual_total_upkeep, m_scale),
            actual_upkeep_to_gross: kernel_u128_ratio_to_exact(out.actual_upkeep_to_gross),
            actual_operating_margin: kernel_i128_ratio_to_exact(out.actual_operating_margin),
            standard_upkeep_required: kernel_scaled_u128_ratio_to_exact(
                out.standard_upkeep_required,
                m_scale,
            ),
            maintenance_variance: kernel_scaled_i128_ratio_to_exact(
                out.maintenance_variance,
                m_scale,
            ),
            normalized_operating_income: kernel_scaled_i128_ratio_to_exact(
                out.normalized_operating_income,
                m_scale,
            ),
            normalized_operating_margin: kernel_i128_ratio_to_exact(
                out.normalized_operating_margin,
            ),
            reported_balance_for_common: scaled_i128_to_exact(
                out.reported_balance_for_common,
                m_scale,
            ),
            normalized_balance_for_common: kernel_scaled_i128_ratio_to_exact(
                out.normalized_balance_for_common,
                m_scale,
            ),
            reported_common_eps: kernel_eps_i128_to_exact(
                out.reported_common_eps,
                m_scale,
                s_scale,
            ),
            normalized_common_eps: kernel_eps_i128_to_exact(
                out.normalized_common_eps,
                m_scale,
                s_scale,
            ),
            reported_fixed_charge_coverage: out
                .reported_fixed_charge_coverage
                .map(kernel_i128_ratio_to_exact),
            normalized_fixed_charge_coverage: out
                .normalized_fixed_charge_coverage
                .map(kernel_i128_ratio_to_exact),
            reported_overall_coverage: out
                .reported_overall_coverage
                .map(kernel_i128_ratio_to_exact),
            normalized_overall_coverage: out
                .normalized_overall_coverage
                .map(kernel_i128_ratio_to_exact),
            under_maintained: out.under_maintained,
            over_maintained: out.over_maintained,
            deferred_maintenance_masks_operating_deficit: out
                .deferred_maintenance_masks_operating_deficit,
            deferred_maintenance_masks_common_deficit: out
                .deferred_maintenance_masks_common_deficit,
            deferred_maintenance_manufactures_fixed_coverage: out
                .deferred_maintenance_manufactures_fixed_coverage,
        }
    }

    #[allow(clippy::too_many_lines)]
    fn evaluate_bigint_fallback(input: &MaintenanceAdequacyInput, currency: Currency) -> Self {
        let m_scale = [
            canonical_decimal(input.gross_revenues.amount()).scale(),
            canonical_decimal(input.maintenance_primary.amount()).scale(),
            canonical_decimal(input.maintenance_secondary.amount()).scale(),
            canonical_decimal(input.depreciation_charge.amount()).scale(),
            canonical_decimal(input.reported_operating_income.amount()).scale(),
            canonical_decimal(input.fixed_charges.amount()).scale(),
            canonical_decimal(input.preferred_dividends.amount()).scale(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0);
        let s_scale = canonical_decimal(input.common_shares.amount()).scale();

        let m_pow = pow10_bigint(m_scale);
        let s_pow = pow10_bigint(s_scale);
        let gross = decimal_to_bigint_scaled(input.gross_revenues.amount(), m_scale);
        let mp = decimal_to_bigint_scaled(input.maintenance_primary.amount(), m_scale);
        let ms = decimal_to_bigint_scaled(input.maintenance_secondary.amount(), m_scale);
        let dep = decimal_to_bigint_scaled(input.depreciation_charge.amount(), m_scale);
        let rep_op = decimal_to_bigint_scaled(input.reported_operating_income.amount(), m_scale);
        let fixed = decimal_to_bigint_scaled(input.fixed_charges.amount(), m_scale);
        let pdiv = decimal_to_bigint_scaled(input.preferred_dividends.amount(), m_scale);
        let csh = decimal_to_bigint_scaled(input.common_shares.amount(), s_scale);
        let (std_num, std_den) = decimal_ratio_bigint(input.standard_upkeep_ratio);

        let actual_total = &mp + &ms + &dep;
        let std_req_num = &gross * &std_num;
        let mv_num = &actual_total * &std_den - &std_req_num;
        let norm_op_num = &rep_op * &std_den + &mv_num;
        let total_prior = &fixed + &pdiv;
        let rep_com = &rep_op - &total_prior;
        let norm_com_num = &norm_op_num - &total_prior * &std_den;

        let (reported_fixed_charge_coverage, normalized_fixed_charge_coverage, manufactures_fixed) =
            if fixed.is_positive() {
                let rep_f = ExactRational::new_reduced(rep_op.clone(), fixed.clone());
                let norm_f = ExactRational::new_reduced(norm_op_num.clone(), &fixed * &std_den);
                let manufactures = rep_op >= fixed && norm_op_num < (&fixed * &std_den);
                (Some(rep_f), Some(norm_f), manufactures)
            } else {
                (None, None, false)
            };

        let (reported_overall_coverage, normalized_overall_coverage) = if total_prior.is_positive()
        {
            let rep_o = ExactRational::new_reduced(rep_op.clone(), total_prior.clone());
            let norm_o = ExactRational::new_reduced(norm_op_num.clone(), &total_prior * &std_den);
            (Some(rep_o), Some(norm_o))
        } else {
            (None, None)
        };

        let money_std_den = &std_den * &m_pow;
        Self {
            currency,
            actual_total_upkeep: ExactRational::new_reduced(actual_total.clone(), m_pow.clone()),
            actual_upkeep_to_gross: ExactRational::new_reduced(actual_total, gross.clone()),
            actual_operating_margin: ExactRational::new_reduced(rep_op.clone(), gross.clone()),
            standard_upkeep_required: ExactRational::new_reduced(
                std_req_num,
                money_std_den.clone(),
            ),
            maintenance_variance: ExactRational::new_reduced(mv_num.clone(), money_std_den.clone()),
            normalized_operating_income: ExactRational::new_reduced(
                norm_op_num.clone(),
                money_std_den.clone(),
            ),
            normalized_operating_margin: ExactRational::new_reduced(
                norm_op_num.clone(),
                &gross * &std_den,
            ),
            reported_balance_for_common: ExactRational::new_reduced(rep_com.clone(), m_pow.clone()),
            normalized_balance_for_common: ExactRational::new_reduced(
                norm_com_num.clone(),
                money_std_den,
            ),
            reported_common_eps: ExactRational::new_reduced(&rep_com * &s_pow, &csh * &m_pow),
            normalized_common_eps: ExactRational::new_reduced(
                &norm_com_num * &s_pow,
                &csh * &std_den * &m_pow,
            ),
            reported_fixed_charge_coverage,
            normalized_fixed_charge_coverage,
            reported_overall_coverage,
            normalized_overall_coverage,
            under_maintained: mv_num.is_negative(),
            over_maintained: mv_num.is_positive(),
            deferred_maintenance_masks_operating_deficit: !rep_op.is_negative()
                && norm_op_num.is_negative(),
            deferred_maintenance_masks_common_deficit: !rep_com.is_negative()
                && norm_com_num.is_negative(),
            deferred_maintenance_manufactures_fixed_coverage: manufactures_fixed,
        }
    }

    /// Reporting currency for all monetary amounts in this audit.
    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    /// Combined reported upkeep as an exact rational string.
    #[must_use]
    pub fn actual_total_upkeep_ratio_string(&self) -> String {
        self.actual_total_upkeep.to_ratio_string()
    }

    /// Actual combined upkeep-to-gross ratio as an exact rational string.
    #[must_use]
    pub fn actual_upkeep_to_gross_ratio_string(&self) -> String {
        self.actual_upkeep_to_gross.to_ratio_string()
    }

    /// Reported operating margin as an exact rational string.
    #[must_use]
    pub fn actual_operating_margin_ratio_string(&self) -> String {
        self.actual_operating_margin.to_ratio_string()
    }

    /// Required upkeep at the standard gross-revenue ratio as an exact rational string.
    #[must_use]
    pub fn standard_upkeep_required_ratio_string(&self) -> String {
        self.standard_upkeep_required.to_ratio_string()
    }

    /// Signed upkeep variance (`actual - standard`) as an exact rational string.
    #[must_use]
    pub fn maintenance_variance_ratio_string(&self) -> String {
        self.maintenance_variance.to_ratio_string()
    }

    /// Normalized operating income as an exact rational string.
    #[must_use]
    pub fn normalized_operating_income_ratio_string(&self) -> String {
        self.normalized_operating_income.to_ratio_string()
    }

    /// Normalized operating margin as an exact rational string.
    #[must_use]
    pub fn normalized_operating_margin_ratio_string(&self) -> String {
        self.normalized_operating_margin.to_ratio_string()
    }

    /// Reported balance for common as an exact rational string.
    #[must_use]
    pub fn reported_balance_for_common_ratio_string(&self) -> String {
        self.reported_balance_for_common.to_ratio_string()
    }

    /// Normalized balance for common as an exact rational string.
    #[must_use]
    pub fn normalized_balance_for_common_ratio_string(&self) -> String {
        self.normalized_balance_for_common.to_ratio_string()
    }

    /// Reported common EPS as an exact rational string.
    #[must_use]
    pub fn reported_common_eps_ratio_string(&self) -> String {
        self.reported_common_eps.to_ratio_string()
    }

    /// Normalized common EPS as an exact rational string.
    #[must_use]
    pub fn normalized_common_eps_ratio_string(&self) -> String {
        self.normalized_common_eps.to_ratio_string()
    }

    /// Reported fixed-charge coverage as an exact rational string, or `None` when fixed charges are 0.
    #[must_use]
    pub fn reported_fixed_charge_coverage_ratio_string(&self) -> Option<String> {
        self.reported_fixed_charge_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    /// Normalized fixed-charge coverage as an exact rational string, or `None` when fixed charges are 0.
    #[must_use]
    pub fn normalized_fixed_charge_coverage_ratio_string(&self) -> Option<String> {
        self.normalized_fixed_charge_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    /// Reported overall coverage as an exact rational string, or `None` when prior charges are 0.
    #[must_use]
    pub fn reported_overall_coverage_ratio_string(&self) -> Option<String> {
        self.reported_overall_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    /// Normalized overall coverage as an exact rational string, or `None` when prior charges are 0.
    #[must_use]
    pub fn normalized_overall_coverage_ratio_string(&self) -> Option<String> {
        self.normalized_overall_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    /// True iff actual total upkeep fell strictly below standard upkeep.
    #[must_use]
    pub const fn under_maintained(&self) -> bool {
        self.under_maintained
    }

    /// True iff actual total upkeep exceeded standard upkeep.
    #[must_use]
    pub const fn over_maintained(&self) -> bool {
        self.over_maintained
    }

    /// True iff reported operating income is non-negative while normalized operating income is negative.
    #[must_use]
    pub const fn deferred_maintenance_masks_operating_deficit(&self) -> bool {
        self.deferred_maintenance_masks_operating_deficit
    }

    /// True iff reported common balance is non-negative while normalized common balance is negative.
    #[must_use]
    pub const fn deferred_maintenance_masks_common_deficit(&self) -> bool {
        self.deferred_maintenance_masks_common_deficit
    }

    /// True iff reported operating income covers positive fixed charges while normalized operating income does not.
    #[must_use]
    pub const fn deferred_maintenance_manufactures_fixed_coverage(&self) -> bool {
        self.deferred_maintenance_manufactures_fixed_coverage
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    use super::*;

    fn usd(value: i64) -> Money {
        Money::new(Decimal::from(value), Currency::USD)
    }

    fn nn_usd(value: u64) -> NonNegativeMoney {
        NonNegativeMoney::try_from(Money::new(Decimal::from(value), Currency::USD)).unwrap()
    }

    fn shares(value: u64) -> ShareQuantity {
        ShareQuantity::new(Decimal::from(value)).unwrap()
    }

    #[test]
    fn railroad_form_i_under_maintenance_and_gaming_invariance() {
        let base = MaintenanceAdequacyInput {
            gross_revenues: nn_usd(100_000_000),
            maintenance_primary: nn_usd(10_000_000),
            maintenance_secondary: nn_usd(12_000_000),
            depreciation_charge: nn_usd(3_000_000),
            reported_operating_income: usd(15_000_000),
            fixed_charges: nn_usd(10_000_000),
            preferred_dividends: nn_usd(2_000_000),
            common_shares: shares(1_000_000),
            standard_upkeep_ratio: Decimal::new(33, 2),
        };
        let audit = MaintenanceAdequacyAudit::try_new(&base).unwrap();
        assert_eq!(audit.actual_total_upkeep_ratio_string(), "25000000");
        assert_eq!(audit.actual_upkeep_to_gross_ratio_string(), "1/4");
        assert_eq!(audit.actual_operating_margin_ratio_string(), "3/20");
        assert_eq!(audit.standard_upkeep_required_ratio_string(), "33000000");
        assert_eq!(audit.maintenance_variance_ratio_string(), "-8000000");
        assert_eq!(audit.normalized_operating_income_ratio_string(), "7000000");
        assert_eq!(audit.normalized_operating_margin_ratio_string(), "7/100");
        assert_eq!(audit.reported_balance_for_common_ratio_string(), "3000000");
        assert_eq!(
            audit.normalized_balance_for_common_ratio_string(),
            "-5000000"
        );
        assert_eq!(audit.reported_common_eps_ratio_string(), "3");
        assert_eq!(audit.normalized_common_eps_ratio_string(), "-5");
        assert_eq!(
            audit
                .reported_fixed_charge_coverage_ratio_string()
                .as_deref(),
            Some("3/2")
        );
        assert_eq!(
            audit
                .normalized_fixed_charge_coverage_ratio_string()
                .as_deref(),
            Some("7/10")
        );
        assert_eq!(
            audit.reported_overall_coverage_ratio_string().as_deref(),
            Some("5/4")
        );
        assert_eq!(
            audit.normalized_overall_coverage_ratio_string().as_deref(),
            Some("7/12")
        );
        assert!(audit.under_maintained());
        assert!(!audit.over_maintained());
        assert!(!audit.deferred_maintenance_masks_operating_deficit());
        assert!(audit.deferred_maintenance_masks_common_deficit());
        assert!(audit.deferred_maintenance_manufactures_fixed_coverage());

        // Cutting primary maintenance by $5M raises reported operating income by $5M,
        // but leaves all normalized outputs identically invariant.
        let mut gamed = base;
        gamed.maintenance_primary = nn_usd(5_000_000);
        gamed.reported_operating_income = usd(20_000_000);
        let gamed_audit = MaintenanceAdequacyAudit::try_new(&gamed).unwrap();
        assert_eq!(
            gamed_audit.normalized_operating_income_ratio_string(),
            audit.normalized_operating_income_ratio_string()
        );
        assert_eq!(
            gamed_audit.normalized_operating_margin_ratio_string(),
            audit.normalized_operating_margin_ratio_string()
        );
        assert_eq!(
            gamed_audit.normalized_balance_for_common_ratio_string(),
            audit.normalized_balance_for_common_ratio_string()
        );
        assert_eq!(
            gamed_audit.normalized_common_eps_ratio_string(),
            audit.normalized_common_eps_ratio_string()
        );
        assert_eq!(
            gamed_audit.normalized_fixed_charge_coverage_ratio_string(),
            audit.normalized_fixed_charge_coverage_ratio_string()
        );
        assert_eq!(
            gamed_audit.normalized_overall_coverage_ratio_string(),
            audit.normalized_overall_coverage_ratio_string()
        );
    }

    #[test]
    fn utility_form_ii_over_maintained_and_zero_prior_charges() {
        let input = MaintenanceAdequacyInput {
            gross_revenues: nn_usd(50_000_000),
            maintenance_primary: nn_usd(4_000_000),
            maintenance_secondary: nn_usd(2_000_000),
            depreciation_charge: nn_usd(5_000_000),
            reported_operating_income: usd(12_000_000),
            fixed_charges: nn_usd(0),
            preferred_dividends: nn_usd(0),
            common_shares: shares(2_000_000),
            standard_upkeep_ratio: Decimal::new(18, 2),
        };
        let audit = MaintenanceAdequacyAudit::try_new(&input).unwrap();
        assert_eq!(audit.actual_total_upkeep_ratio_string(), "11000000");
        assert_eq!(audit.standard_upkeep_required_ratio_string(), "9000000");
        assert_eq!(audit.maintenance_variance_ratio_string(), "2000000");
        assert_eq!(audit.normalized_operating_income_ratio_string(), "14000000");
        assert_eq!(audit.normalized_common_eps_ratio_string(), "7");
        assert!(!audit.under_maintained());
        assert!(audit.over_maintained());
        assert_eq!(audit.reported_fixed_charge_coverage_ratio_string(), None);
        assert_eq!(audit.normalized_fixed_charge_coverage_ratio_string(), None);
        assert_eq!(audit.reported_overall_coverage_ratio_string(), None);
        assert_eq!(audit.normalized_overall_coverage_ratio_string(), None);
    }

    #[test]
    fn json_rejects_lossy_decimal_and_unknown_fields() {
        let lossy = r#"{
            "gross_revenues": {"amount": "1000.00000000000000000000000000001", "currency": "USD"},
            "maintenance_primary": {"amount": "100", "currency": "USD"},
            "maintenance_secondary": {"amount": "100", "currency": "USD"},
            "depreciation_charge": {"amount": "50", "currency": "USD"},
            "reported_operating_income": {"amount": "200", "currency": "USD"},
            "fixed_charges": {"amount": "50", "currency": "USD"},
            "preferred_dividends": {"amount": "10", "currency": "USD"},
            "common_shares": "100",
            "standard_upkeep_ratio": "0.30"
        }"#;
        assert!(serde_json::from_str::<MaintenanceAdequacyInput>(lossy).is_err());

        let unknown = r#"{
            "gross_revenues": {"amount": "1000", "currency": "USD"},
            "maintenance_primary": {"amount": "100", "currency": "USD"},
            "maintenance_secondary": {"amount": "100", "currency": "USD"},
            "depreciation_charge": {"amount": "50", "currency": "USD"},
            "reported_operating_income": {"amount": "200", "currency": "USD"},
            "fixed_charges": {"amount": "50", "currency": "USD"},
            "preferred_dividends": {"amount": "10", "currency": "USD"},
            "common_shares": "100",
            "standard_upkeep_ratio": "0.30",
            "share_price": "42"
        }"#;
        assert!(serde_json::from_str::<MaintenanceAdequacyInput>(unknown).is_err());
    }

    #[test]
    fn mixed_scale_overflow_triggers_bigint_fallback_through_try_new() {
        let huge = NonNegativeMoney::try_from(Money::new(
            Decimal::from_str_exact("1000000000000000000000000000").unwrap(),
            Currency::USD,
        ))
        .unwrap();
        let tiny = NonNegativeMoney::try_from(Money::new(
            Decimal::from_str_exact("0.0000000000000000000000000001").unwrap(),
            Currency::USD,
        ))
        .unwrap();
        let input = MaintenanceAdequacyInput {
            gross_revenues: huge,
            maintenance_primary: nn_usd(0),
            maintenance_secondary: nn_usd(0),
            depreciation_charge: tiny,
            reported_operating_income: usd(0),
            fixed_charges: nn_usd(0),
            preferred_dividends: nn_usd(0),
            common_shares: shares(1),
            standard_upkeep_ratio: Decimal::new(1, 1),
        };
        assert!(MaintenanceAdequacyAudit::try_kernel_fast_path(&input, Currency::USD).is_none());
        let audit = MaintenanceAdequacyAudit::try_new(&input).unwrap();
        assert_eq!(
            audit.standard_upkeep_required_ratio_string(),
            "100000000000000000000000000"
        );
        assert!(audit.under_maintained());
        assert!(!audit.over_maintained());
        assert!(audit.deferred_maintenance_masks_operating_deficit());
    }

    proptest! {
        #[test]
        fn kernel_fast_path_matches_bigint_fallback(
            gross in 1u64..1_000_000_000,
            mp in 0u64..300_000_000,
            ms in 0u64..300_000_000,
            dep in 0u64..200_000_000,
            rep_op in -500_000_000i64..500_000_000,
            fixed in 0u64..200_000_000,
            pdiv in 0u64..100_000_000,
            csh in 1u64..100_000_000,
            std_bps in 0u32..=10_000u32,
        ) {
            let input = MaintenanceAdequacyInput {
                gross_revenues: nn_usd(gross),
                maintenance_primary: nn_usd(mp),
                maintenance_secondary: nn_usd(ms),
                depreciation_charge: nn_usd(dep),
                reported_operating_income: usd(rep_op),
                fixed_charges: nn_usd(fixed),
                preferred_dividends: nn_usd(pdiv),
                common_shares: shares(csh),
                standard_upkeep_ratio: Decimal::new(i64::from(std_bps), 4),
            };
            let fast = MaintenanceAdequacyAudit::try_kernel_fast_path(&input, Currency::USD)
                .expect("bounded inputs must hit verified kernel fast path");
            let fallback = MaintenanceAdequacyAudit::evaluate_bigint_fallback(&input, Currency::USD);
            prop_assert_eq!(fast, fallback);
        }
    }
}
