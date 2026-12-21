//! Contractual earnings ceilings, holding-company leverage cliffs, and
//! exhausting temporary preferential accruals (Graham and Dodd,
//! *Security Analysis*, Ch. 38, pp. 492-495: Interborough Rapid Transit Co.
//! and Interborough Consolidated Corp., 1917 and 1928).

use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed as _, Zero as _};
use rust_decimal::Decimal;
use scuro_kernel::contractual_earnings_ceiling::{
    KernelContractualCeilingAudit, KernelContractualCeilingInput,
    evaluate_contractual_earnings_ceiling,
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

/// Strictly price-free inputs for [`ContractualEarningsCeilingAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ContractualEarningsCeilingInput {
    /// Reported operating-company earnings available for its stock before
    /// applying the contractual ceiling (includes temporary preferentials).
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub operating_earnings: Money,
    /// Temporary, exhausting preferential or back-accrual revenue embedded in
    /// `operating_earnings`.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub temporary_preferential_accruals: NonNegativeMoney,
    /// Contractual maximum earnings allowed to the operating company under its
    /// franchise or profit-sharing agreement.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub contractual_operating_ceiling: Money,
    /// Holding-company ownership fraction of the operating company in `(0, 1]`.
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub ownership_fraction: Decimal,
    /// Annual fixed bond interest owed by the holding company.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub holding_bond_interest: NonNegativeMoney,
    /// Annual preferred dividend requirement of the holding company.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub holding_preferred_dividends: NonNegativeMoney,
    /// Holding-company preferred shares outstanding (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub holding_preferred_shares: ShareQuantity,
    /// Holding-company common shares outstanding (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub holding_common_shares: ShareQuantity,
}

/// Typed validation errors for [`ContractualEarningsCeilingAudit`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidContractualEarningsCeilingAudit {
    /// Monetary amounts carried mismatched currencies.
    CurrencyMismatch {
        /// Currency established by `operating_earnings`.
        expected: Currency,
        /// Conflicting currency encountered on another field.
        actual: Currency,
    },
    /// Ownership fraction was outside `(0, 1]`.
    InvalidOwnershipFraction {
        /// Rejected ownership fraction.
        value: Decimal,
    },
    /// Holding-company preferred share count was zero.
    ZeroPreferredShares,
    /// Holding-company common share count was zero.
    ZeroCommonShares,
}

impl fmt::Display for InvalidContractualEarningsCeilingAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::InvalidOwnershipFraction { value } => {
                write!(f, "ownership fraction must lie in (0, 1], got {value}")
            }
            Self::ZeroPreferredShares => {
                write!(f, "holding preferred share count must be strictly positive")
            }
            Self::ZeroCommonShares => {
                write!(f, "holding common share count must be strictly positive")
            }
        }
    }
}

impl std::error::Error for InvalidContractualEarningsCeilingAudit {}

/// Verified Ch. 38 contractual earnings ceiling, holding-company leverage
/// cliff, and back-preferential exhaustion audit.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ContractualEarningsCeilingAudit {
    currency: Currency,
    #[serde(serialize_with = "serialize_exact_rational")]
    recurring_operating_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    capped_operating_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    capped_recurring_operating_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ceiling_haircut_amount: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    actual_holding_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    actual_balance_for_preferred: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    actual_balance_for_common: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    actual_preferred_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    actual_common_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ceiling_max_holding_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ceiling_max_balance_for_preferred: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ceiling_max_balance_for_common: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ceiling_max_preferred_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ceiling_max_common_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    capped_recurring_holding_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    capped_recurring_balance_for_preferred: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    capped_recurring_balance_for_common: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    capped_recurring_preferred_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    capped_recurring_common_eps: ExactRational,
    ceiling_binding_on_actual: bool,
    ceiling_extinguishes_common_earnings: bool,
    ceiling_impairs_preferred_dividend: bool,
    ceiling_defaults_holding_bonds: bool,
    illusion_of_positive_actual_common: bool,
    preferential_exhaustion_masks_operating_deficit: bool,
}

impl ContractualEarningsCeilingAudit {
    /// Evaluates a Ch. 38 contractual earnings ceiling audit using the verified
    /// `scuro-kernel` fast path with an exact `BigInt` fallback.
    ///
    /// # Errors
    /// Returns [`InvalidContractualEarningsCeilingAudit`] on currency mismatch,
    /// ownership fraction outside `(0, 1]`, or zero holding preferred/common shares.
    pub fn try_new(
        input: &ContractualEarningsCeilingInput,
    ) -> Result<Self, InvalidContractualEarningsCeilingAudit> {
        let currency = input.operating_earnings.currency();
        for other in [
            input.temporary_preferential_accruals.currency(),
            input.contractual_operating_ceiling.currency(),
            input.holding_bond_interest.currency(),
            input.holding_preferred_dividends.currency(),
        ] {
            if other != currency {
                return Err(InvalidContractualEarningsCeilingAudit::CurrencyMismatch {
                    expected: currency,
                    actual: other,
                });
            }
        }
        let own = canonical_decimal(input.ownership_fraction);
        if own <= Decimal::ZERO || own > Decimal::ONE {
            return Err(
                InvalidContractualEarningsCeilingAudit::InvalidOwnershipFraction {
                    value: input.ownership_fraction,
                },
            );
        }
        if input.holding_preferred_shares.amount().is_zero() {
            return Err(InvalidContractualEarningsCeilingAudit::ZeroPreferredShares);
        }
        if input.holding_common_shares.amount().is_zero() {
            return Err(InvalidContractualEarningsCeilingAudit::ZeroCommonShares);
        }

        if let Some(audit) = Self::try_kernel_fast_path(input, currency) {
            return Ok(audit);
        }
        Ok(Self::evaluate_bigint_fallback(input, currency))
    }

    fn try_kernel_fast_path(
        input: &ContractualEarningsCeilingInput,
        currency: Currency,
    ) -> Option<Self> {
        let op_d = canonical_decimal(input.operating_earnings.amount());
        let pref_acc_d = canonical_decimal(input.temporary_preferential_accruals.amount());
        let ceil_d = canonical_decimal(input.contractual_operating_ceiling.amount());
        let bond_d = canonical_decimal(input.holding_bond_interest.amount());
        let pdiv_d = canonical_decimal(input.holding_preferred_dividends.amount());
        let m_scale = [
            op_d.scale(),
            pref_acc_d.scale(),
            ceil_d.scale(),
            bond_d.scale(),
            pdiv_d.scale(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0);

        let psh_d = canonical_decimal(input.holding_preferred_shares.amount());
        let csh_d = canonical_decimal(input.holding_common_shares.amount());
        let s_scale = psh_d.scale().max(csh_d.scale());

        let (ownership_num, ownership_den) = decimal_ratio_u128(input.ownership_fraction)?;
        let kernel_input = KernelContractualCeilingInput {
            operating_earnings: decimal_to_scaled_i128(op_d, m_scale)?,
            temporary_preferential_accruals: decimal_to_scaled_u128(pref_acc_d, m_scale)?,
            contractual_operating_ceiling: decimal_to_scaled_i128(ceil_d, m_scale)?,
            ownership_num,
            ownership_den,
            holding_bond_interest: decimal_to_scaled_u128(bond_d, m_scale)?,
            holding_preferred_dividends: decimal_to_scaled_u128(pdiv_d, m_scale)?,
            holding_preferred_shares: decimal_to_scaled_u128(psh_d, s_scale)?,
            holding_common_shares: decimal_to_scaled_u128(csh_d, s_scale)?,
        };

        let out = evaluate_contractual_earnings_ceiling(kernel_input).ok()?;
        Some(Self::from_kernel(currency, m_scale, s_scale, &out))
    }

    fn from_kernel(
        currency: Currency,
        m_scale: u32,
        s_scale: u32,
        out: &KernelContractualCeilingAudit,
    ) -> Self {
        Self {
            currency,
            recurring_operating_earnings: scaled_i128_to_exact(
                out.recurring_operating_earnings,
                m_scale,
            ),
            capped_operating_earnings: scaled_i128_to_exact(out.capped_operating_earnings, m_scale),
            capped_recurring_operating_earnings: scaled_i128_to_exact(
                out.capped_recurring_operating_earnings,
                m_scale,
            ),
            ceiling_haircut_amount: scaled_u128_to_exact(out.ceiling_haircut_amount, m_scale),
            actual_holding_share: kernel_scaled_i128_ratio_to_exact(
                out.actual_holding_share,
                m_scale,
            ),
            actual_balance_for_preferred: kernel_scaled_i128_ratio_to_exact(
                out.actual_balance_for_preferred,
                m_scale,
            ),
            actual_balance_for_common: kernel_scaled_i128_ratio_to_exact(
                out.actual_balance_for_common,
                m_scale,
            ),
            actual_preferred_eps: kernel_eps_i128_to_exact(
                out.actual_preferred_eps,
                m_scale,
                s_scale,
            ),
            actual_common_eps: kernel_eps_i128_to_exact(out.actual_common_eps, m_scale, s_scale),
            ceiling_max_holding_share: kernel_scaled_i128_ratio_to_exact(
                out.ceiling_max_holding_share,
                m_scale,
            ),
            ceiling_max_balance_for_preferred: kernel_scaled_i128_ratio_to_exact(
                out.ceiling_max_balance_for_preferred,
                m_scale,
            ),
            ceiling_max_balance_for_common: kernel_scaled_i128_ratio_to_exact(
                out.ceiling_max_balance_for_common,
                m_scale,
            ),
            ceiling_max_preferred_eps: kernel_eps_i128_to_exact(
                out.ceiling_max_preferred_eps,
                m_scale,
                s_scale,
            ),
            ceiling_max_common_eps: kernel_eps_i128_to_exact(
                out.ceiling_max_common_eps,
                m_scale,
                s_scale,
            ),
            capped_recurring_holding_share: kernel_scaled_i128_ratio_to_exact(
                out.capped_recurring_holding_share,
                m_scale,
            ),
            capped_recurring_balance_for_preferred: kernel_scaled_i128_ratio_to_exact(
                out.capped_recurring_balance_for_preferred,
                m_scale,
            ),
            capped_recurring_balance_for_common: kernel_scaled_i128_ratio_to_exact(
                out.capped_recurring_balance_for_common,
                m_scale,
            ),
            capped_recurring_preferred_eps: kernel_eps_i128_to_exact(
                out.capped_recurring_preferred_eps,
                m_scale,
                s_scale,
            ),
            capped_recurring_common_eps: kernel_eps_i128_to_exact(
                out.capped_recurring_common_eps,
                m_scale,
                s_scale,
            ),
            ceiling_binding_on_actual: out.ceiling_binding_on_actual,
            ceiling_extinguishes_common_earnings: out.ceiling_extinguishes_common_earnings,
            ceiling_impairs_preferred_dividend: out.ceiling_impairs_preferred_dividend,
            ceiling_defaults_holding_bonds: out.ceiling_defaults_holding_bonds,
            illusion_of_positive_actual_common: out.illusion_of_positive_actual_common,
            preferential_exhaustion_masks_operating_deficit: out
                .preferential_exhaustion_masks_operating_deficit,
        }
    }

    #[allow(clippy::too_many_lines)]
    fn evaluate_bigint_fallback(
        input: &ContractualEarningsCeilingInput,
        currency: Currency,
    ) -> Self {
        let m_scale = [
            canonical_decimal(input.operating_earnings.amount()).scale(),
            canonical_decimal(input.temporary_preferential_accruals.amount()).scale(),
            canonical_decimal(input.contractual_operating_ceiling.amount()).scale(),
            canonical_decimal(input.holding_bond_interest.amount()).scale(),
            canonical_decimal(input.holding_preferred_dividends.amount()).scale(),
        ]
        .into_iter()
        .max()
        .unwrap_or(0);
        let s_scale = canonical_decimal(input.holding_preferred_shares.amount())
            .scale()
            .max(canonical_decimal(input.holding_common_shares.amount()).scale());

        let m_pow = pow10_bigint(m_scale);
        let s_pow = pow10_bigint(s_scale);
        let op = decimal_to_bigint_scaled(input.operating_earnings.amount(), m_scale);
        let temp_pref =
            decimal_to_bigint_scaled(input.temporary_preferential_accruals.amount(), m_scale);
        let ceil = decimal_to_bigint_scaled(input.contractual_operating_ceiling.amount(), m_scale);
        let bond = decimal_to_bigint_scaled(input.holding_bond_interest.amount(), m_scale);
        let pdiv = decimal_to_bigint_scaled(input.holding_preferred_dividends.amount(), m_scale);
        let psh = decimal_to_bigint_scaled(input.holding_preferred_shares.amount(), s_scale);
        let csh = decimal_to_bigint_scaled(input.holding_common_shares.amount(), s_scale);
        let (own_num, own_den) = decimal_ratio_bigint(input.ownership_fraction);

        let rec_op = &op - &temp_pref;
        let ceiling_binding_on_actual = op > ceil;
        let capped_op = if ceiling_binding_on_actual {
            ceil.clone()
        } else {
            op.clone()
        };
        let capped_rec_op = if rec_op > ceil {
            ceil.clone()
        } else {
            rec_op.clone()
        };
        let haircut = if ceiling_binding_on_actual {
            &op - &ceil
        } else {
            BigInt::zero()
        };

        let regime = |earnings: &BigInt| {
            let share_num = earnings * &own_num;
            let pref_num = &share_num - &bond * &own_den;
            let com_num = &pref_num - &pdiv * &own_den;
            let money_den = &own_den * &m_pow;
            (
                ExactRational::new_reduced(share_num, money_den.clone()),
                ExactRational::new_reduced(pref_num.clone(), money_den.clone()),
                ExactRational::new_reduced(com_num.clone(), money_den),
                ExactRational::new_reduced(pref_num.clone() * &s_pow, &own_den * &psh * &m_pow),
                ExactRational::new_reduced(com_num.clone() * &s_pow, &own_den * &csh * &m_pow),
                pref_num,
                com_num,
            )
        };

        let (
            actual_share,
            actual_pref,
            actual_common,
            actual_pref_eps,
            actual_common_eps,
            _,
            actual_common_num,
        ) = regime(&op);
        let (
            ceil_share,
            ceil_pref,
            ceil_common,
            ceil_pref_eps,
            ceil_common_eps,
            ceil_pref_num,
            ceil_common_num,
        ) = regime(&ceil);
        let (rec_share, rec_pref, rec_common, rec_pref_eps, rec_common_eps, _, _) =
            regime(&capped_rec_op);

        let ceiling_extinguishes_common_earnings = !ceil_common_num.is_positive();
        let ceiling_impairs_preferred_dividend = ceil_common_num.is_negative();
        let ceiling_defaults_holding_bonds = ceil_pref_num.is_negative();
        let illusion_of_positive_actual_common =
            actual_common_num.is_positive() && ceiling_extinguishes_common_earnings;
        let preferential_exhaustion_masks_operating_deficit =
            !op.is_negative() && rec_op.is_negative();

        Self {
            currency,
            recurring_operating_earnings: ExactRational::new_reduced(rec_op, m_pow.clone()),
            capped_operating_earnings: ExactRational::new_reduced(capped_op, m_pow.clone()),
            capped_recurring_operating_earnings: ExactRational::new_reduced(
                capped_rec_op,
                m_pow.clone(),
            ),
            ceiling_haircut_amount: ExactRational::new_reduced(haircut, m_pow),
            actual_holding_share: actual_share,
            actual_balance_for_preferred: actual_pref,
            actual_balance_for_common: actual_common,
            actual_preferred_eps: actual_pref_eps,
            actual_common_eps,
            ceiling_max_holding_share: ceil_share,
            ceiling_max_balance_for_preferred: ceil_pref,
            ceiling_max_balance_for_common: ceil_common,
            ceiling_max_preferred_eps: ceil_pref_eps,
            ceiling_max_common_eps: ceil_common_eps,
            capped_recurring_holding_share: rec_share,
            capped_recurring_balance_for_preferred: rec_pref,
            capped_recurring_balance_for_common: rec_common,
            capped_recurring_preferred_eps: rec_pref_eps,
            capped_recurring_common_eps: rec_common_eps,
            ceiling_binding_on_actual,
            ceiling_extinguishes_common_earnings,
            ceiling_impairs_preferred_dividend,
            ceiling_defaults_holding_bonds,
            illusion_of_positive_actual_common,
            preferential_exhaustion_masks_operating_deficit,
        }
    }

    /// Common currency shared by all monetary inputs.
    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    /// Recurring operating earnings after removing temporary preferentials.
    #[must_use]
    pub fn recurring_operating_earnings_ratio_string(&self) -> String {
        self.recurring_operating_earnings.to_ratio_string()
    }

    /// Actual operating earnings capped at the contractual ceiling.
    #[must_use]
    pub fn capped_operating_earnings_ratio_string(&self) -> String {
        self.capped_operating_earnings.to_ratio_string()
    }

    /// Recurring operating earnings capped at the contractual ceiling.
    #[must_use]
    pub fn capped_recurring_operating_earnings_ratio_string(&self) -> String {
        self.capped_recurring_operating_earnings.to_ratio_string()
    }

    /// Operating earnings haircut imposed by the contractual ceiling.
    #[must_use]
    pub fn ceiling_haircut_amount_ratio_string(&self) -> String {
        self.ceiling_haircut_amount.to_ratio_string()
    }

    /// Holding company's share of actual operating earnings.
    #[must_use]
    pub fn actual_holding_share_ratio_string(&self) -> String {
        self.actual_holding_share.to_ratio_string()
    }

    /// Actual holding-company balance for preferred stock.
    #[must_use]
    pub fn actual_balance_for_preferred_ratio_string(&self) -> String {
        self.actual_balance_for_preferred.to_ratio_string()
    }

    /// Actual holding-company balance for common stock.
    #[must_use]
    pub fn actual_balance_for_common_ratio_string(&self) -> String {
        self.actual_balance_for_common.to_ratio_string()
    }

    /// Actual holding-company earnings per preferred share.
    #[must_use]
    pub fn actual_preferred_eps_ratio_string(&self) -> String {
        self.actual_preferred_eps.to_ratio_string()
    }

    /// Actual holding-company earnings per common share.
    #[must_use]
    pub fn actual_common_eps_ratio_string(&self) -> String {
        self.actual_common_eps.to_ratio_string()
    }

    /// Maximum holding-company share allowed under the contractual ceiling.
    #[must_use]
    pub fn ceiling_max_holding_share_ratio_string(&self) -> String {
        self.ceiling_max_holding_share.to_ratio_string()
    }

    /// Maximum holding-company balance for preferred stock under the ceiling.
    #[must_use]
    pub fn ceiling_max_balance_for_preferred_ratio_string(&self) -> String {
        self.ceiling_max_balance_for_preferred.to_ratio_string()
    }

    /// Maximum holding-company balance for common stock under the ceiling.
    #[must_use]
    pub fn ceiling_max_balance_for_common_ratio_string(&self) -> String {
        self.ceiling_max_balance_for_common.to_ratio_string()
    }

    /// Maximum holding-company earnings per preferred share under the ceiling.
    #[must_use]
    pub fn ceiling_max_preferred_eps_ratio_string(&self) -> String {
        self.ceiling_max_preferred_eps.to_ratio_string()
    }

    /// Maximum holding-company earnings per common share under the ceiling.
    #[must_use]
    pub fn ceiling_max_common_eps_ratio_string(&self) -> String {
        self.ceiling_max_common_eps.to_ratio_string()
    }

    /// Holding-company share of capped recurring operating earnings.
    #[must_use]
    pub fn capped_recurring_holding_share_ratio_string(&self) -> String {
        self.capped_recurring_holding_share.to_ratio_string()
    }

    /// Holding-company balance for preferred under capped recurring earnings.
    #[must_use]
    pub fn capped_recurring_balance_for_preferred_ratio_string(&self) -> String {
        self.capped_recurring_balance_for_preferred
            .to_ratio_string()
    }

    /// Holding-company balance for common under capped recurring earnings.
    #[must_use]
    pub fn capped_recurring_balance_for_common_ratio_string(&self) -> String {
        self.capped_recurring_balance_for_common.to_ratio_string()
    }

    /// Holding-company preferred EPS under capped recurring earnings.
    #[must_use]
    pub fn capped_recurring_preferred_eps_ratio_string(&self) -> String {
        self.capped_recurring_preferred_eps.to_ratio_string()
    }

    /// Holding-company common EPS under capped recurring earnings.
    #[must_use]
    pub fn capped_recurring_common_eps_ratio_string(&self) -> String {
        self.capped_recurring_common_eps.to_ratio_string()
    }

    /// Whether the contractual ceiling binds on actual operating earnings.
    #[must_use]
    pub const fn ceiling_binding_on_actual(&self) -> bool {
        self.ceiling_binding_on_actual
    }

    /// Whether the contractual ceiling extinguishes holding-company common earnings.
    #[must_use]
    pub const fn ceiling_extinguishes_common_earnings(&self) -> bool {
        self.ceiling_extinguishes_common_earnings
    }

    /// Whether the contractual ceiling impairs holding-company preferred dividends.
    #[must_use]
    pub const fn ceiling_impairs_preferred_dividend(&self) -> bool {
        self.ceiling_impairs_preferred_dividend
    }

    /// Whether the contractual ceiling leaves holding-company bond interest uncovered.
    #[must_use]
    pub const fn ceiling_defaults_holding_bonds(&self) -> bool {
        self.ceiling_defaults_holding_bonds
    }

    /// Whether positive actual holding common earnings coexist with an
    /// extinguished ceiling maximum (Interborough 1917).
    #[must_use]
    pub const fn illusion_of_positive_actual_common(&self) -> bool {
        self.illusion_of_positive_actual_common
    }

    /// Whether temporary preferentials mask an operating deficit (Interborough 1928).
    #[must_use]
    pub const fn preferential_exhaustion_masks_operating_deficit(&self) -> bool {
        self.preferential_exhaustion_masks_operating_deficit
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;
    use rust_decimal::Decimal;

    use super::*;

    fn usd(amount: Decimal) -> Money {
        Money::new(amount, Currency::USD)
    }

    fn nn_usd(amount: Decimal) -> NonNegativeMoney {
        NonNegativeMoney::try_from(usd(amount)).expect("non-negative")
    }

    fn shares(amount: Decimal) -> ShareQuantity {
        ShareQuantity::new(amount).expect("share quantity")
    }

    #[test]
    fn interborough_1917_leverage_cliff_and_1928_preferential_exhaustion() {
        let input = ContractualEarningsCeilingInput {
            operating_earnings: usd(Decimal::from(9_100_000)),
            temporary_preferential_accruals: nn_usd(Decimal::ZERO),
            contractual_operating_ceiling: usd(Decimal::from(5_200_000)),
            ownership_fraction: Decimal::new(967, 3),
            holding_bond_interest: nn_usd(Decimal::from(3_520_000)),
            holding_preferred_dividends: nn_usd(Decimal::from(2_740_000)),
            holding_preferred_shares: shares(Decimal::from(457_405)),
            holding_common_shares: shares(Decimal::from(932_627)),
        };
        let audit = ContractualEarningsCeilingAudit::try_new(&input).expect("irt 1917");
        assert!(audit.ceiling_binding_on_actual());
        assert!(audit.ceiling_extinguishes_common_earnings());
        assert!(audit.ceiling_impairs_preferred_dividend());
        assert!(!audit.ceiling_defaults_holding_bonds());
        assert!(audit.illusion_of_positive_actual_common());
        assert!(!audit.preferential_exhaustion_masks_operating_deficit());
        assert_eq!(audit.ceiling_haircut_amount_ratio_string(), "3900000");

        let irt_1928 = ContractualEarningsCeilingInput {
            operating_earnings: usd(Decimal::from(3_000_000)),
            temporary_preferential_accruals: nn_usd(Decimal::from(4_000_000)),
            contractual_operating_ceiling: usd(Decimal::from(5_200_000)),
            ownership_fraction: Decimal::ONE,
            holding_bond_interest: nn_usd(Decimal::ZERO),
            holding_preferred_dividends: nn_usd(Decimal::ZERO),
            holding_preferred_shares: shares(Decimal::ONE),
            holding_common_shares: shares(Decimal::from(350_000)),
        };
        let out28 = ContractualEarningsCeilingAudit::try_new(&irt_1928).expect("irt 1928");
        assert_eq!(
            out28.recurring_operating_earnings_ratio_string(),
            "-1000000"
        );
        assert!(out28.preferential_exhaustion_masks_operating_deficit());
        assert!(!out28.ceiling_binding_on_actual());
    }

    #[test]
    fn json_rejects_lossy_decimal_and_validates_bounds() {
        let bad_json = r#"{
            "operating_earnings": {"amount": "1.000000000000000000000000000001", "currency": "USD"},
            "temporary_preferential_accruals": {"amount": "0", "currency": "USD"},
            "contractual_operating_ceiling": {"amount": "1", "currency": "USD"},
            "ownership_fraction": "1",
            "holding_bond_interest": {"amount": "0", "currency": "USD"},
            "holding_preferred_dividends": {"amount": "0", "currency": "USD"},
            "holding_preferred_shares": "1",
            "holding_common_shares": "1"
        }"#;
        assert!(serde_json::from_str::<ContractualEarningsCeilingInput>(bad_json).is_err());

        let base = ContractualEarningsCeilingInput {
            operating_earnings: usd(Decimal::from(100)),
            temporary_preferential_accruals: nn_usd(Decimal::ZERO),
            contractual_operating_ceiling: usd(Decimal::from(80)),
            ownership_fraction: Decimal::ZERO,
            holding_bond_interest: nn_usd(Decimal::from(10)),
            holding_preferred_dividends: nn_usd(Decimal::from(10)),
            holding_preferred_shares: shares(Decimal::from(10)),
            holding_common_shares: shares(Decimal::from(10)),
        };
        assert!(matches!(
            ContractualEarningsCeilingAudit::try_new(&base),
            Err(InvalidContractualEarningsCeilingAudit::InvalidOwnershipFraction { .. })
        ));

        // Mixed-scale high-magnitude input overflows u128 scaling and exercises
        // automatic BigInt fallback through try_new.
        let huge = Decimal::from_str_exact("1000000000000000000000000000").unwrap();
        let tiny = Decimal::from_str_exact("0.0000000000000000000000000001").unwrap();
        let fb_input = ContractualEarningsCeilingInput {
            operating_earnings: usd(huge),
            temporary_preferential_accruals: nn_usd(tiny),
            contractual_operating_ceiling: usd(Decimal::from(100)),
            ownership_fraction: Decimal::ONE,
            holding_bond_interest: nn_usd(Decimal::from(60)),
            holding_preferred_dividends: nn_usd(Decimal::from(50)),
            holding_preferred_shares: shares(Decimal::from(10)),
            holding_common_shares: shares(Decimal::from(10)),
        };
        assert!(
            ContractualEarningsCeilingAudit::try_kernel_fast_path(&fb_input, Currency::USD)
                .is_none()
        );
        let fb = ContractualEarningsCeilingAudit::try_new(&fb_input).unwrap();
        assert_eq!(fb.capped_operating_earnings_ratio_string(), "100");
        assert_eq!(fb.ceiling_max_balance_for_preferred_ratio_string(), "40");
        assert_eq!(fb.ceiling_max_balance_for_common_ratio_string(), "-10");
        assert!(fb.ceiling_binding_on_actual());
        assert!(fb.illusion_of_positive_actual_common());
    }

    proptest! {
        #[test]
        fn kernel_fast_path_matches_bigint_fallback(
            op in -500_000i64..500_000i64,
            temp_pref in 0u64..200_000u64,
            ceil in -500_000i64..500_000i64,
            own_bps in 1u32..=10_000u32,
            bond in 0u64..200_000u64,
            pdiv in 0u64..200_000u64,
            psh in 1u64..100_000u64,
            csh in 1u64..100_000u64,
        ) {
            let input = ContractualEarningsCeilingInput {
                operating_earnings: usd(Decimal::new(op, 2)),
                temporary_preferential_accruals: nn_usd(Decimal::new(i64::try_from(temp_pref).unwrap(), 2)),
                contractual_operating_ceiling: usd(Decimal::new(ceil, 2)),
                ownership_fraction: Decimal::new(i64::from(own_bps), 4),
                holding_bond_interest: nn_usd(Decimal::new(i64::try_from(bond).unwrap(), 2)),
                holding_preferred_dividends: nn_usd(Decimal::new(i64::try_from(pdiv).unwrap(), 2)),
                holding_preferred_shares: shares(Decimal::new(i64::try_from(psh).unwrap(), 1)),
                holding_common_shares: shares(Decimal::new(i64::try_from(csh).unwrap(), 1)),
            };
            let fast = ContractualEarningsCeilingAudit::try_kernel_fast_path(&input, Currency::USD)
                .expect("fast path");
            let fallback = ContractualEarningsCeilingAudit::evaluate_bigint_fallback(&input, Currency::USD);
            prop_assert_eq!(fast, fallback);
        }
    }
}
