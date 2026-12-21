//! Dual-class restricted/deferred common stock dilution, dividend preference,
//! management profit-sharing contracts, and earnings-triggered release
//! schedules (Graham and Dodd, *Security Analysis*, Ch. 39, pp. 505-506:
//! Trico Products Corporation, Montana Power Company, and the General Rule).

use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed as _, Zero as _};
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::restricted_shares_dilution::{
    KernelRestrictedReleaseTranche, KernelRestrictedSharesInput,
    MAX_RELEASE_TRANCHES as KERNEL_MAX_RELEASE_TRANCHES, RestrictedSharesKernelError,
    evaluate_restricted_shares_dilution,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::decimal_to_scaled_u128;
use crate::{Currency, Money, NonNegativeMoney, ShareQuantity};

/// Maximum number of earnings-triggered restricted-share release blocks admitted.
pub const MAX_RELEASE_TRANCHES: usize = KERNEL_MAX_RELEASE_TRANCHES;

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

fn deserialize_exact_share_quantity<'de, D>(deserializer: D) -> Result<ShareQuantity, D::Error>
where
    D: Deserializer<'de>,
{
    let raw = deserialize_exact_decimal(deserializer)?;
    ShareQuantity::new(raw).map_err(D::Error::custom)
}

fn deserialize_bounded_tranches<'de, D>(
    deserializer: D,
) -> Result<Vec<RestrictedReleaseTrancheSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct BoundedTranchesVisitor;

    impl<'de> Visitor<'de> for BoundedTranchesVisitor {
        type Value = Vec<RestrictedReleaseTrancheSpec>;

        fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                formatter,
                "a sequence of at most {MAX_RELEASE_TRANCHES} release tranches"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let cap = seq.size_hint().unwrap_or(0).min(MAX_RELEASE_TRANCHES);
            let mut items = Vec::with_capacity(cap);
            while let Some(item) = seq.next_element::<RestrictedReleaseTrancheSpec>()? {
                if items.len() == MAX_RELEASE_TRANCHES {
                    return Err(A::Error::custom(format!(
                        "restricted-shares dilution accepts at most {MAX_RELEASE_TRANCHES} release tranches"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(BoundedTranchesVisitor)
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

fn kernel_scaled_u128_to_exact(value: u128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value), pow10_bigint(scale))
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

fn kernel_eps_i128_to_exact(value: RationalI128, m_scale: u32, s_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

fn kernel_eps_u128_to_exact(value: RationalU128, m_scale: u32, s_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num) * pow10_bigint(s_scale),
        BigInt::from(value.den) * pow10_bigint(m_scale),
    )
}

/// One earnings-triggered restricted-share release block.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RestrictedReleaseTrancheSpec {
    /// Minimum non-negative `earnings_for_common` required to release this block.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub earnings_threshold: NonNegativeMoney,
    /// Number of restricted shares released into unrestricted status when triggered (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub shares_released: ShareQuantity,
}

/// Strictly price-free inputs for [`RestrictedSharesDilutionAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RestrictedSharesDilutionInput {
    /// Currently unrestricted common shares (`> 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub unrestricted_shares: ShareQuantity,
    /// Currently restricted (deferred-dividend) common shares (`>= 0`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub restricted_shares: ShareQuantity,
    /// Net earnings available for common stock before management profit-sharing.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub earnings_for_common: Money,
    /// First-tier contractual dividend preference per unrestricted share (`>= 0`).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub unrestricted_preference_per_share: NonNegativeMoney,
    /// Participating management profit-sharing fraction in `[0, 1)`.
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub management_profit_share_fraction: Decimal,
    /// Optional earnings-triggered release blocks (`0..=16`).
    #[serde(deserialize_with = "deserialize_bounded_tranches")]
    pub release_tranches: Vec<RestrictedReleaseTrancheSpec>,
}

/// Rejection reasons for [`RestrictedSharesDilutionAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum InvalidRestrictedSharesDilutionAudit {
    /// Monetary inputs carried mismatched currencies.
    CurrencyMismatch {
        expected: Currency,
        actual: Currency,
    },
    /// Unrestricted share count must be strictly positive.
    ZeroUnrestrictedShares,
    /// Management profit-sharing fraction must lie in `[0, 1)`.
    InvalidManagementProfitShare,
    /// Release tranche count exceeded [`MAX_RELEASE_TRANCHES`].
    TooManyReleaseTranches { count: usize },
    /// Release tranche at `index` had zero `shares_released`.
    ZeroTrancheShares { index: usize },
    /// Aggregate `shares_released` across all tranches exceeded `restricted_shares`.
    ReleaseSharesExceedRestricted,
}

impl fmt::Display for InvalidRestrictedSharesDilutionAudit {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::CurrencyMismatch { expected, actual } => {
                write!(f, "currency mismatch: expected {expected}, got {actual}")
            }
            Self::ZeroUnrestrictedShares => {
                write!(f, "unrestricted share count must be strictly positive")
            }
            Self::InvalidManagementProfitShare => {
                write!(f, "management profit-sharing fraction must lie in [0, 1)")
            }
            Self::TooManyReleaseTranches { count } => {
                write!(
                    f,
                    "release tranche count {count} exceeds maximum {MAX_RELEASE_TRANCHES}"
                )
            }
            Self::ZeroTrancheShares { index } => {
                write!(f, "release tranche at index {index} has zero shares")
            }
            Self::ReleaseSharesExceedRestricted => {
                write!(
                    f,
                    "sum of release tranche shares exceeds currently restricted shares"
                )
            }
        }
    }
}

impl std::error::Error for InvalidRestrictedSharesDilutionAudit {}

/// Verified dual-class restricted-share dilution audit (Trico Products Columns A, B, C).
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct RestrictedSharesDilutionAudit {
    currency: Currency,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_common_shares: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    triggered_released_shares: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    post_trigger_unrestricted_shares: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    post_trigger_restricted_shares: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    management_bonus: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    distributable_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    eps_ignoring_restricted: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    eps_max_unrestricted_distribution: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    eps_restricted_current_share: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    eps_full_release_total_capitalization: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    post_trigger_eps_ignoring_restricted: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    post_trigger_eps_max_unrestricted: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    post_trigger_eps_restricted_share: ExactRational,
    excess_participation_active: bool,
    release_tranches_triggered: bool,
    all_restricted_released: bool,
}

impl RestrictedSharesDilutionAudit {
    /// Evaluates Graham and Dodd's three Trico Products EPS columns (A, B, C),
    /// management profit-sharing drag, and earnings-triggered releases.
    ///
    /// # Errors
    ///
    /// Returns [`InvalidRestrictedSharesDilutionAudit`] if currencies mismatch
    /// or any share, preference, management-share, or tranche invariant fails.
    pub fn try_new(
        input: &RestrictedSharesDilutionInput,
    ) -> Result<Self, InvalidRestrictedSharesDilutionAudit> {
        let currency = input.earnings_for_common.currency();
        if input.unrestricted_preference_per_share.currency() != currency {
            return Err(InvalidRestrictedSharesDilutionAudit::CurrencyMismatch {
                expected: currency,
                actual: input.unrestricted_preference_per_share.currency(),
            });
        }
        for t in &input.release_tranches {
            if t.earnings_threshold.currency() != currency {
                return Err(InvalidRestrictedSharesDilutionAudit::CurrencyMismatch {
                    expected: currency,
                    actual: t.earnings_threshold.currency(),
                });
            }
        }

        if input.unrestricted_shares.amount().is_zero() {
            return Err(InvalidRestrictedSharesDilutionAudit::ZeroUnrestrictedShares);
        }
        let mgmt = canonical_decimal(input.management_profit_share_fraction);
        if mgmt.is_sign_negative() || mgmt >= Decimal::ONE {
            return Err(InvalidRestrictedSharesDilutionAudit::InvalidManagementProfitShare);
        }
        if input.release_tranches.len() > MAX_RELEASE_TRANCHES {
            return Err(
                InvalidRestrictedSharesDilutionAudit::TooManyReleaseTranches {
                    count: input.release_tranches.len(),
                },
            );
        }
        for (index, t) in input.release_tranches.iter().enumerate() {
            if t.shares_released.amount().is_zero() {
                return Err(InvalidRestrictedSharesDilutionAudit::ZeroTrancheShares { index });
            }
        }

        let s_scale = std::iter::once(input.unrestricted_shares.amount().normalize().scale())
            .chain(std::iter::once(
                input.restricted_shares.amount().normalize().scale(),
            ))
            .chain(
                input
                    .release_tranches
                    .iter()
                    .map(|t| t.shares_released.amount().normalize().scale()),
            )
            .max()
            .unwrap_or(0);
        let res_bi = decimal_to_bigint_scaled(input.restricted_shares.amount(), s_scale);
        let sum_rel_bi: BigInt = input
            .release_tranches
            .iter()
            .map(|t| decimal_to_bigint_scaled(t.shares_released.amount(), s_scale))
            .sum();
        if sum_rel_bi > res_bi {
            return Err(InvalidRestrictedSharesDilutionAudit::ReleaseSharesExceedRestricted);
        }

        if let Some(audit) = Self::try_kernel_fast_path(input, currency, mgmt, s_scale)? {
            return Ok(audit);
        }
        Ok(Self::evaluate_bigint(input, currency, mgmt, s_scale))
    }

    #[allow(clippy::too_many_lines)]
    fn try_kernel_fast_path(
        input: &RestrictedSharesDilutionInput,
        currency: Currency,
        mgmt: Decimal,
        s_scale: u32,
    ) -> Result<Option<Self>, InvalidRestrictedSharesDilutionAudit> {
        let m_scale = std::iter::once(input.earnings_for_common.amount().normalize().scale())
            .chain(
                input
                    .release_tranches
                    .iter()
                    .map(|t| t.earnings_threshold.amount().normalize().scale()),
            )
            .max()
            .unwrap_or(0);

        let pref_norm = canonical_decimal(input.unrestricted_preference_per_share.amount());
        let pref_scale = pref_norm.scale();
        let pref_mant = u128::try_from(pref_norm.mantissa()).ok();
        let Some(pref_mant) = pref_mant else {
            return Ok(None);
        };
        let combined_scale = pref_scale.checked_add(s_scale);
        let Some(combined_scale) = combined_scale else {
            return Ok(None);
        };
        let (pref_num, pref_den) = if pref_mant == 0 {
            (0u128, 1u128)
        } else if m_scale >= combined_scale {
            let Some(pow) = 10u128.checked_pow(m_scale - combined_scale) else {
                return Ok(None);
            };
            let Some(num) = pref_mant.checked_mul(pow) else {
                return Ok(None);
            };
            (num, 1u128)
        } else {
            let Some(den) = 10u128.checked_pow(combined_scale - m_scale) else {
                return Ok(None);
            };
            (pref_mant, den)
        };

        let Some(mgmt_num) = u128::try_from(mgmt.mantissa()).ok() else {
            return Ok(None);
        };
        let Some(mgmt_den) = 10u128.checked_pow(mgmt.scale()) else {
            return Ok(None);
        };

        let (Some(unrestricted_shares), Some(restricted_shares), Some(earnings_for_common)) = (
            decimal_to_scaled_u128(input.unrestricted_shares.amount().normalize(), s_scale),
            decimal_to_scaled_u128(input.restricted_shares.amount().normalize(), s_scale),
            decimal_to_scaled_i128(input.earnings_for_common.amount().normalize(), m_scale),
        ) else {
            return Ok(None);
        };

        let mut kernel_tranches = Vec::with_capacity(input.release_tranches.len());
        for t in &input.release_tranches {
            let (Some(earnings_threshold), Some(shares_released)) = (
                decimal_to_scaled_u128(t.earnings_threshold.amount().normalize(), m_scale),
                decimal_to_scaled_u128(t.shares_released.amount().normalize(), s_scale),
            ) else {
                return Ok(None);
            };
            kernel_tranches.push(KernelRestrictedReleaseTranche {
                earnings_threshold,
                shares_released,
            });
        }

        let kernel_input = KernelRestrictedSharesInput {
            unrestricted_shares,
            restricted_shares,
            earnings_for_common,
            unrestricted_preference_num: pref_num,
            unrestricted_preference_den: pref_den,
            management_profit_share_num: mgmt_num,
            management_profit_share_den: mgmt_den,
        };

        match evaluate_restricted_shares_dilution(kernel_input, &kernel_tranches) {
            Ok(k) => Ok(Some(Self {
                currency,
                total_common_shares: kernel_scaled_u128_to_exact(k.total_common_shares, s_scale),
                triggered_released_shares: kernel_scaled_u128_to_exact(
                    k.triggered_released_shares,
                    s_scale,
                ),
                post_trigger_unrestricted_shares: kernel_scaled_u128_to_exact(
                    k.post_trigger_unrestricted_shares,
                    s_scale,
                ),
                post_trigger_restricted_shares: kernel_scaled_u128_to_exact(
                    k.post_trigger_restricted_shares,
                    s_scale,
                ),
                management_bonus: kernel_scaled_u128_ratio_to_exact(k.management_bonus, m_scale),
                distributable_earnings: kernel_scaled_i128_ratio_to_exact(
                    k.distributable_earnings,
                    m_scale,
                ),
                eps_ignoring_restricted: kernel_eps_i128_to_exact(
                    k.eps_ignoring_restricted,
                    m_scale,
                    s_scale,
                ),
                eps_max_unrestricted_distribution: kernel_eps_i128_to_exact(
                    k.eps_max_unrestricted_distribution,
                    m_scale,
                    s_scale,
                ),
                eps_restricted_current_share: kernel_eps_u128_to_exact(
                    k.eps_restricted_current_share,
                    m_scale,
                    s_scale,
                ),
                eps_full_release_total_capitalization: kernel_eps_i128_to_exact(
                    k.eps_full_release_total_capitalization,
                    m_scale,
                    s_scale,
                ),
                post_trigger_eps_ignoring_restricted: kernel_eps_i128_to_exact(
                    k.post_trigger_eps_ignoring_restricted,
                    m_scale,
                    s_scale,
                ),
                post_trigger_eps_max_unrestricted: kernel_eps_i128_to_exact(
                    k.post_trigger_eps_max_unrestricted,
                    m_scale,
                    s_scale,
                ),
                post_trigger_eps_restricted_share: kernel_eps_u128_to_exact(
                    k.post_trigger_eps_restricted_share,
                    m_scale,
                    s_scale,
                ),
                excess_participation_active: k.excess_participation_active,
                release_tranches_triggered: k.release_tranches_triggered,
                all_restricted_released: k.all_restricted_released,
            })),
            Err(RestrictedSharesKernelError::Overflow) => Ok(None),
            Err(RestrictedSharesKernelError::ZeroUnrestrictedShares) => {
                Err(InvalidRestrictedSharesDilutionAudit::ZeroUnrestrictedShares)
            }
            Err(
                RestrictedSharesKernelError::InvalidPreferenceRate
                | RestrictedSharesKernelError::InvalidManagementProfitShare,
            ) => Err(InvalidRestrictedSharesDilutionAudit::InvalidManagementProfitShare),
            Err(RestrictedSharesKernelError::TooManyReleaseTranches) => Err(
                InvalidRestrictedSharesDilutionAudit::TooManyReleaseTranches {
                    count: input.release_tranches.len(),
                },
            ),
            Err(RestrictedSharesKernelError::ZeroTrancheShares(index)) => {
                Err(InvalidRestrictedSharesDilutionAudit::ZeroTrancheShares { index })
            }
            Err(RestrictedSharesKernelError::ReleaseSharesExceedRestricted) => {
                Err(InvalidRestrictedSharesDilutionAudit::ReleaseSharesExceedRestricted)
            }
        }
    }

    #[allow(clippy::too_many_arguments)]
    fn compute_split_bigint(
        dist_num: &BigInt,
        dist_den: &BigInt,
        unres: &BigInt,
        res: &BigInt,
        total: &BigInt,
        pref_num: &BigInt,
        pref_den: &BigInt,
        s_den: &BigInt,
    ) -> (ExactRational, ExactRational, ExactRational, bool) {
        let col_a = ExactRational::new_reduced(dist_num * s_den, dist_den * unres);
        if dist_num.is_negative() {
            return (col_a.clone(), col_a, ExactRational::zero(), false);
        }
        // Compare dist_num / dist_den vs (unres / s_den) * (pref_num / pref_den).
        let lhs = dist_num * s_den * pref_den;
        let rhs = unres * pref_num * dist_den;
        if !res.is_zero() && lhs > rhs {
            let excess = &lhs - &rhs;
            let res_eps = ExactRational::new_reduced(excess, dist_den * pref_den * total);
            let col_b_num = &lhs + res * pref_num * dist_den;
            let col_b = ExactRational::new_reduced(col_b_num, dist_den * pref_den * total);
            (col_a, col_b, res_eps, true)
        } else {
            (col_a.clone(), col_a, ExactRational::zero(), false)
        }
    }

    fn evaluate_bigint(
        input: &RestrictedSharesDilutionInput,
        currency: Currency,
        mgmt: Decimal,
        s_scale: u32,
    ) -> Self {
        let m_scale = std::iter::once(input.earnings_for_common.amount().normalize().scale())
            .chain(
                input
                    .release_tranches
                    .iter()
                    .map(|t| t.earnings_threshold.amount().normalize().scale()),
            )
            .max()
            .unwrap_or(0);
        let m_den = pow10_bigint(m_scale);
        let s_den = pow10_bigint(s_scale);

        let unres = decimal_to_bigint_scaled(input.unrestricted_shares.amount(), s_scale);
        let res = decimal_to_bigint_scaled(input.restricted_shares.amount(), s_scale);
        let total = &unres + &res;
        let e = decimal_to_bigint_scaled(input.earnings_for_common.amount(), m_scale);

        let pref_norm = canonical_decimal(input.unrestricted_preference_per_share.amount());
        let pref_num = BigInt::from(pref_norm.mantissa());
        let pref_den = pow10_bigint(pref_norm.scale());

        let mgmt_num = BigInt::from(mgmt.mantissa());
        let mgmt_den = pow10_bigint(mgmt.scale());

        let mut released = BigInt::zero();
        if !e.is_negative() {
            for t in &input.release_tranches {
                let th = decimal_to_bigint_scaled(t.earnings_threshold.amount(), m_scale);
                if e >= th {
                    released += decimal_to_bigint_scaled(t.shares_released.amount(), s_scale);
                }
            }
        }
        let post_unres = &unres + &released;
        let post_res = &res - &released;

        let (management_bonus, dist_num, dist_den) = if e.is_negative() {
            (ExactRational::zero(), e, m_den)
        } else {
            let bonus = ExactRational::new_reduced(&e * &mgmt_num, &mgmt_den * &m_den);
            let keep = &mgmt_den - &mgmt_num;
            (bonus, &e * keep, &mgmt_den * &m_den)
        };
        let distributable_earnings = ExactRational::new_reduced(dist_num.clone(), dist_den.clone());
        let eps_full_release_total_capitalization =
            ExactRational::new_reduced(&dist_num * &s_den, &dist_den * &total);

        let (col_a, col_b, res_eps, excess_active) = Self::compute_split_bigint(
            &dist_num, &dist_den, &unres, &res, &total, &pref_num, &pref_den, &s_den,
        );
        let (post_a, post_b, post_res_eps, _) = Self::compute_split_bigint(
            &dist_num,
            &dist_den,
            &post_unres,
            &post_res,
            &total,
            &pref_num,
            &pref_den,
            &s_den,
        );

        Self {
            currency,
            total_common_shares: ExactRational::new_reduced(total, s_den.clone()),
            triggered_released_shares: ExactRational::new_reduced(released.clone(), s_den.clone()),
            post_trigger_unrestricted_shares: ExactRational::new_reduced(post_unres, s_den.clone()),
            post_trigger_restricted_shares: ExactRational::new_reduced(post_res.clone(), s_den),
            management_bonus,
            distributable_earnings,
            eps_ignoring_restricted: col_a,
            eps_max_unrestricted_distribution: col_b,
            eps_restricted_current_share: res_eps,
            eps_full_release_total_capitalization,
            post_trigger_eps_ignoring_restricted: post_a,
            post_trigger_eps_max_unrestricted: post_b,
            post_trigger_eps_restricted_share: post_res_eps,
            excess_participation_active: excess_active,
            release_tranches_triggered: !released.is_zero(),
            all_restricted_released: post_res.is_zero(),
        }
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub fn total_common_shares_ratio_string(&self) -> String {
        self.total_common_shares.to_ratio_string()
    }

    #[must_use]
    pub fn triggered_released_shares_ratio_string(&self) -> String {
        self.triggered_released_shares.to_ratio_string()
    }

    #[must_use]
    pub fn post_trigger_unrestricted_shares_ratio_string(&self) -> String {
        self.post_trigger_unrestricted_shares.to_ratio_string()
    }

    #[must_use]
    pub fn post_trigger_restricted_shares_ratio_string(&self) -> String {
        self.post_trigger_restricted_shares.to_ratio_string()
    }

    #[must_use]
    pub fn management_bonus_ratio_string(&self) -> String {
        self.management_bonus.to_ratio_string()
    }

    #[must_use]
    pub fn distributable_earnings_ratio_string(&self) -> String {
        self.distributable_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn eps_ignoring_restricted_ratio_string(&self) -> String {
        self.eps_ignoring_restricted.to_ratio_string()
    }

    #[must_use]
    pub fn eps_max_unrestricted_distribution_ratio_string(&self) -> String {
        self.eps_max_unrestricted_distribution.to_ratio_string()
    }

    #[must_use]
    pub fn eps_restricted_current_share_ratio_string(&self) -> String {
        self.eps_restricted_current_share.to_ratio_string()
    }

    #[must_use]
    pub fn eps_full_release_total_capitalization_ratio_string(&self) -> String {
        self.eps_full_release_total_capitalization.to_ratio_string()
    }

    #[must_use]
    pub fn post_trigger_eps_ignoring_restricted_ratio_string(&self) -> String {
        self.post_trigger_eps_ignoring_restricted.to_ratio_string()
    }

    #[must_use]
    pub fn post_trigger_eps_max_unrestricted_ratio_string(&self) -> String {
        self.post_trigger_eps_max_unrestricted.to_ratio_string()
    }

    #[must_use]
    pub fn post_trigger_eps_restricted_share_ratio_string(&self) -> String {
        self.post_trigger_eps_restricted_share.to_ratio_string()
    }

    #[must_use]
    pub const fn excess_participation_active(&self) -> bool {
        self.excess_participation_active
    }

    #[must_use]
    pub const fn release_tranches_triggered(&self) -> bool {
        self.release_tranches_triggered
    }

    #[must_use]
    pub const fn all_restricted_released(&self) -> bool {
        self.all_restricted_released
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

    fn sh(v: Decimal) -> ShareQuantity {
        ShareQuantity::new(v).expect("valid shares")
    }

    #[test]
    fn trico_products_1929_exact_three_columns() {
        let input = RestrictedSharesDilutionInput {
            unrestricted_shares: sh(dec("337500")),
            restricted_shares: sh(dec("337500")),
            earnings_for_common: usd(dec("2250000.00")),
            unrestricted_preference_per_share: nn_usd(dec("2.50")),
            management_profit_share_fraction: dec("0"),
            release_tranches: vec![
                RestrictedReleaseTrancheSpec {
                    earnings_threshold: nn_usd(dec("2000000")),
                    shares_released: sh(dec("112500")),
                },
                RestrictedReleaseTrancheSpec {
                    earnings_threshold: nn_usd(dec("3000000")),
                    shares_released: sh(dec("225000")),
                },
            ],
        };
        let audit = RestrictedSharesDilutionAudit::try_new(&input).expect("Trico 1929 valid");
        assert_eq!(audit.eps_ignoring_restricted_ratio_string(), "20/3");
        assert_eq!(
            audit.eps_max_unrestricted_distribution_ratio_string(),
            "55/12"
        );
        assert_eq!(
            audit.eps_full_release_total_capitalization_ratio_string(),
            "10/3"
        );
        assert_eq!(
            audit.post_trigger_eps_ignoring_restricted_ratio_string(),
            "5"
        );
        assert_eq!(
            audit.post_trigger_eps_max_unrestricted_ratio_string(),
            "25/6"
        );
        assert!(audit.excess_participation_active());
        assert!(audit.release_tranches_triggered());
        assert!(!audit.all_restricted_released());

        // Confirm normal Trico input hits kernel fast path and huge decimals fall back cleanly.
        let fast = RestrictedSharesDilutionAudit::try_kernel_fast_path(
            &input,
            Currency::USD,
            Decimal::ZERO,
            0,
        )
        .expect("no error")
        .expect("hits kernel fast path");
        assert_eq!(fast, audit);

        // Demonstrable BigInt fallback: mixing Decimal::MAX and 1e-28 in the same share
        // scale group requires > 188 bits, so try_kernel_fast_path MUST return None.
        let fallback_input = RestrictedSharesDilutionInput {
            unrestricted_shares: sh(Decimal::MAX),
            restricted_shares: sh(dec("0.0000000000000000000000000001")),
            earnings_for_common: usd(Decimal::MAX),
            unrestricted_preference_per_share: nn_usd(dec("0.50")),
            management_profit_share_fraction: dec("0.10"),
            release_tranches: vec![],
        };
        assert_eq!(
            RestrictedSharesDilutionAudit::try_kernel_fast_path(
                &fallback_input,
                Currency::USD,
                dec("0.10"),
                28,
            )
            .expect("no validation error"),
            None,
            "same-scale Decimal::MAX + 1e-28 must exercise BigInt fallback"
        );
        let fallback_audit =
            RestrictedSharesDilutionAudit::try_new(&fallback_input).expect("BigInt fallback");
        assert_eq!(
            fallback_audit,
            RestrictedSharesDilutionAudit::evaluate_bigint(
                &fallback_input,
                Currency::USD,
                dec("0.10"),
                28,
            )
        );
        assert!(fallback_audit.excess_participation_active());

        // Exact deserialization rejects overprecision and round-trips valid JSON.
        let json = serde_json::to_string(&input).expect("serialize");
        let rt: RestrictedSharesDilutionInput = serde_json::from_str(&json).expect("deserialize");
        assert_eq!(rt, input);
        let lossy = json.replace("2.50", "2.123456789012345678901234567890");
        assert!(serde_json::from_str::<RestrictedSharesDilutionInput>(&lossy).is_err());
    }

    #[test]
    fn rejects_excess_tranches_during_deserialization() {
        let tranches: Vec<_> = (0..=MAX_RELEASE_TRANCHES)
            .map(|_| {
                serde_json::json!({
                    "earnings_threshold": {"amount": "100", "currency": "USD"},
                    "shares_released": "10"
                })
            })
            .collect();
        let raw = serde_json::json!({
            "unrestricted_shares": "100",
            "restricted_shares": "500",
            "earnings_for_common": {"amount": "1000", "currency": "USD"},
            "unrestricted_preference_per_share": {"amount": "2.50", "currency": "USD"},
            "management_profit_share_fraction": "0",
            "release_tranches": tranches
        });
        assert!(serde_json::from_value::<RestrictedSharesDilutionInput>(raw).is_err());
    }

    proptest! {
        #[test]
        fn kernel_matches_bigint_fallback(
            unres in 1u64..=500_000u64,
            res in 0u64..=500_000u64,
            earnings in -2_000_000i64..=5_000_000i64,
            pref_cents in 0u32..=1000u32,
            mgmt_pct in 0u32..=40u32,
            rel_pct in 0u32..=100u32,
            th in 0u64..=3_000_000u64,
        ) {
            let rel_shares = (res * u64::from(rel_pct)) / 100;
            let release_tranches = if rel_shares > 0 {
                vec![RestrictedReleaseTrancheSpec {
                    earnings_threshold: nn_usd(Decimal::new(i64::try_from(th).unwrap(), 2)),
                    shares_released: sh(Decimal::new(i64::try_from(rel_shares).unwrap(), 2)),
                }]
            } else {
                vec![]
            };
            let input = RestrictedSharesDilutionInput {
                unrestricted_shares: sh(Decimal::new(i64::try_from(unres).unwrap(), 2)),
                restricted_shares: sh(Decimal::new(i64::try_from(res).unwrap(), 2)),
                earnings_for_common: usd(Decimal::new(earnings, 2)),
                unrestricted_preference_per_share: nn_usd(Decimal::new(i64::from(pref_cents), 2)),
                management_profit_share_fraction: Decimal::new(i64::from(mgmt_pct), 2),
                release_tranches,
            };
            let mgmt = canonical_decimal(input.management_profit_share_fraction);
            let s_scale = std::iter::once(input.unrestricted_shares.amount().normalize().scale())
                .chain(std::iter::once(input.restricted_shares.amount().normalize().scale()))
                .chain(
                    input
                        .release_tranches
                        .iter()
                        .map(|t| t.shares_released.amount().normalize().scale()),
                )
                .max()
                .unwrap_or(0);
            let fast = RestrictedSharesDilutionAudit::try_kernel_fast_path(
                &input, Currency::USD, mgmt, s_scale,
            )
            .expect("no validation error")
            .expect("bounded proptest must hit kernel fast path");
            let slow = RestrictedSharesDilutionAudit::evaluate_bigint(
                &input, Currency::USD, mgmt, s_scale,
            );
            prop_assert_eq!(&fast, &slow);
            prop_assert_eq!(RestrictedSharesDilutionAudit::try_new(&input).expect("try_new"), fast);
        }
    }
}
