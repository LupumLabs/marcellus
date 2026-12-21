//! Effective par value of preferred stock and multi-tier senior preferred
//! book-value waterfall (Graham and Dodd, *Security Analysis*, Ch. 42,
//! pp. 550-553: Island Creek Coal, Capital Administration Co., Coca-Cola
//! Class A, and Tubize Chatillon).
//!
//! Strictly price-free of market quotes: preferred stock is valued on a
//! caller-supplied uniform dividend capitalization rate (`cap_rate_num /
//! cap_rate_den`, e.g., 5% or 6%), capped at an optional contractual call
//! price per share, plus cumulative dividend arrears per share.

use alloc::vec::Vec;

use crate::antidilution::RationalU128;
use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256, cmp_u256,
    div_rem_u256_by_u128, gcd_u256_u128, mul_u128_wide, negate_u128_to_i128,
    reduce_signed_u256_over_u128, reduce_u256_over_u128, sub_u256, u128_to_non_negative_i128,
};

/// Maximum number of senior preferred tiers in one effective-par audit.
pub const MAX_PREFERRED_TIERS: usize = 16;

/// One senior preferred stock tier, ordered senior-to-junior ahead of common.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelPreferredTier {
    /// Outstanding shares in this preferred tier (strictly positive).
    pub shares: u128,
    /// Balance-sheet stated or nominal par value per share.
    pub stated_par_per_share: u128,
    /// Annual contractual preferred dividend per share.
    pub annual_dividend_per_share: u128,
    /// Optional contractual call or redemption price ceiling per share.
    pub call_price_per_share: Option<u128>,
    /// Accrued unpaid cumulative preferred dividend arrears per share.
    pub cumulative_arrears_per_share: u128,
}

/// Top-level parameters for an effective-par preferred book-value audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelEffectiveParInput {
    /// Net tangible assets available to all preferred and common equity
    /// (total tangible assets minus all debt and liabilities ahead of preferred).
    pub net_tangible_assets_before_preferred: i128,
    /// Outstanding common shares (strictly positive).
    pub common_shares: u128,
    /// Numerator of the caller-supplied uniform dividend capitalization rate (`> 0`).
    pub cap_rate_num: u128,
    /// Denominator of the caller-supplied uniform dividend capitalization rate (`> 0`).
    pub cap_rate_den: u128,
}

/// Per-tier effective-par valuation and Tubize Chatillon residual book value.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelPreferredTierValuation {
    /// Effective par per share (dividend-capitalized par capped at optional call
    /// price, plus cumulative arrears per share).
    pub effective_par_per_share: RationalU128,
    /// `true` iff the contractual call price strictly caps the dividend-capitalized par.
    pub call_cap_binding: bool,
    /// Aggregate balance-sheet stated par claim (`shares * stated_par_per_share`).
    pub stated_par_claim: u128,
    /// Aggregate effective-par claim (`shares * effective_par_per_share`).
    pub effective_par_claim: RationalU128,
    /// Residual tangible equity available to this tier after strictly senior
    /// preferred tiers (`net_tangible_assets_before_preferred - sum_{j < i} effective_claim_j`).
    pub tier_residual_tangible_equity: RationalI128,
    /// Book value per share for this preferred tier (`tier_residual_tangible_equity / shares`).
    pub tier_book_value_per_share: RationalI128,
}

/// Complete effective-par and Tubize Chatillon preferred waterfall audit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelEffectiveParAudit {
    /// Sum of balance-sheet stated par claims across all preferred tiers.
    pub total_stated_par_claims: u128,
    /// Sum of effective-par claims (including arrears) across all preferred tiers.
    pub total_effective_par_claims: RationalU128,
    /// Common tangible equity under balance-sheet stated par.
    pub stated_par_common_equity: i128,
    /// Common book value per share under balance-sheet stated par.
    pub stated_par_common_bvps: RationalI128,
    /// Common tangible equity after deducting preferred tiers at effective par.
    pub effective_par_common_equity: RationalI128,
    /// Common book value per share after deducting preferred tiers at effective par.
    pub effective_par_common_bvps: RationalI128,
    /// Book equity overstatement from arbitrary nominal preferred par
    /// (`stated_par_common_equity - effective_par_common_equity`).
    pub common_equity_overstatement: RationalI128,
    /// `true` iff stated-par common equity is strictly positive while
    /// effective-par common equity is zero or negative (Tubize Chatillon /
    /// Capital Administration wipeout illusion).
    pub nominal_equity_illusion: bool,
    /// Per-tier valuations in senior-to-junior order.
    pub tiers: Vec<KernelPreferredTierValuation>,
}

/// Rejection reasons for [`evaluate_effective_par`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum EffectiveParKernelError {
    EmptyTiers,
    TooManyTiers,
    ZeroCapRate,
    ZeroCommonShares,
    ZeroTierShares(usize),
    Overflow,
}

/// Reduce a signed 256-bit difference `(pos - neg)` over the product `d1 * d2`
/// (`d1 > 0`, `d2 > 0`) by sequentially canceling `gcd` with `d1` and `d2`.
#[allow(clippy::question_mark)]
fn reduce_signed_u256_over_product(
    pos: U256,
    neg: U256,
    d1: u128,
    d2: u128,
) -> Option<RationalI128> {
    if d1 == 0 || d2 == 0 {
        return None;
    }
    let ord = cmp_u256(pos, neg);
    let (mag, is_neg) = match ord {
        crate::wide::RatioOrdering::Equal => return Some(RationalI128 { num: 0, den: 1 }),
        crate::wide::RatioOrdering::Greater => {
            let Some(m) = sub_u256(pos, neg) else {
                return None;
            };
            (m, false)
        }
        crate::wide::RatioOrdering::Less => {
            let Some(m) = sub_u256(neg, pos) else {
                return None;
            };
            (m, true)
        }
    };
    let Some(g1) = gcd_u256_u128(mag, d1) else {
        return None;
    };
    let Some((m1, _)) = div_rem_u256_by_u128(mag, g1) else {
        return None;
    };
    let d1_red = d1 / g1;
    let Some(g2) = gcd_u256_u128(m1, d2) else {
        return None;
    };
    let Some((m2, _)) = div_rem_u256_by_u128(m1, g2) else {
        return None;
    };
    let d2_red = d2 / g2;
    if m2.hi != 0 {
        return None;
    }
    let Some(den) = d1_red.checked_mul(d2_red) else {
        return None;
    };
    let num = if is_neg {
        let Some(n) = negate_u128_to_i128(m2.lo) else {
            return None;
        };
        n
    } else {
        let Some(n) = u128_to_non_negative_i128(m2.lo) else {
            return None;
        };
        n
    };
    Some(RationalI128 { num, den })
}

/// Scale a signed `i128` value by a positive `u128` factor into a `SignedAcc256`.
fn scale_i128_to_signed_acc(value: i128, factor: u128) -> SignedAcc256 {
    let mag = abs_i128_to_u128(value);
    if value >= 0 {
        SignedAcc256 {
            pos: mul_u128_wide(mag, factor),
            neg: U256 { hi: 0, lo: 0 },
        }
    } else {
        SignedAcc256 {
            pos: U256 { hi: 0, lo: 0 },
            neg: mul_u128_wide(mag, factor),
        }
    }
}

/// Validate that all tiers have strictly positive share counts.
fn validate_preferred_tiers(tiers: &[KernelPreferredTier]) -> Result<(), EffectiveParKernelError> {
    let mut i = 0usize;
    while i < tiers.len() {
        if tiers[i].shares == 0 {
            return Err(EffectiveParKernelError::ZeroTierShares(i));
        }
        i += 1;
    }
    Ok(())
}

/// Compute scaled effective par per share (`cap_rate_num * effective_par_per_share`),
/// the reduced per-share rational, and whether the optional call cap binds.
#[allow(clippy::question_mark)]
fn compute_tier_effective_par(
    tier: &KernelPreferredTier,
    cap_rate_num: u128,
    cap_rate_den: u128,
) -> Option<(U256, RationalU128, bool)> {
    let div_scaled = mul_u128_wide(tier.annual_dividend_per_share, cap_rate_den);
    let (base_scaled, call_cap_binding) = match tier.call_price_per_share {
        None => (div_scaled, false),
        Some(call_price) => {
            let call_scaled = mul_u128_wide(call_price, cap_rate_num);
            match cmp_u256(call_scaled, div_scaled) {
                crate::wide::RatioOrdering::Less => (call_scaled, true),
                crate::wide::RatioOrdering::Equal | crate::wide::RatioOrdering::Greater => {
                    (div_scaled, false)
                }
            }
        }
    };
    let arrears_scaled = mul_u128_wide(tier.cumulative_arrears_per_share, cap_rate_num);
    let Some(eff_par_scaled) = add_u256(base_scaled, arrears_scaled) else {
        return None;
    };
    let Some((num, den)) = reduce_u256_over_u128(eff_par_scaled, cap_rate_num) else {
        return None;
    };
    Some((eff_par_scaled, RationalU128 { num, den }, call_cap_binding))
}

/// Multiply a `U256` value by a `u128` factor without overflow.
#[allow(clippy::question_mark)]
fn mul_u256_by_u128(a: U256, b: u128) -> Option<U256> {
    let lo_prod = mul_u128_wide(a.lo, b);
    let hi_prod = mul_u128_wide(a.hi, b);
    if hi_prod.hi != 0 {
        return None;
    }
    let Some(hi) = hi_prod.lo.checked_add(lo_prod.hi) else {
        return None;
    };
    Some(U256 { hi, lo: lo_prod.lo })
}

/// Running state across senior-to-junior preferred tiers.
struct EffectiveParAcc {
    total_stated_par: u128,
    total_eff_scaled: U256,
    scaled_residual: SignedAcc256,
    valuations: Vec<KernelPreferredTierValuation>,
}

/// Step one preferred tier in senior-to-junior order.
fn step_preferred_tier(
    mut acc: EffectiveParAcc,
    tier: &KernelPreferredTier,
    cap_rate_num: u128,
    cap_rate_den: u128,
) -> Result<EffectiveParAcc, EffectiveParKernelError> {
    let Some((eff_par_scaled, effective_par_per_share, call_cap_binding)) =
        compute_tier_effective_par(tier, cap_rate_num, cap_rate_den)
    else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some(stated_par_claim) = tier.shares.checked_mul(tier.stated_par_per_share) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some(eff_claim_scaled) = mul_u256_by_u128(eff_par_scaled, tier.shares) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some((eff_claim_num, eff_claim_den)) =
        reduce_u256_over_u128(eff_claim_scaled, cap_rate_num)
    else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some((res_num, res_den)) = reduce_signed_u256_over_u128(
        acc.scaled_residual.pos,
        acc.scaled_residual.neg,
        cap_rate_num,
    ) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some(tier_book_value_per_share) = reduce_signed_u256_over_product(
        acc.scaled_residual.pos,
        acc.scaled_residual.neg,
        cap_rate_num,
        tier.shares,
    ) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some(next_stated) = acc.total_stated_par.checked_add(stated_par_claim) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some(next_eff_scaled) = add_u256(acc.total_eff_scaled, eff_claim_scaled) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some(next_res_neg) = add_u256(acc.scaled_residual.neg, eff_claim_scaled) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    acc.valuations.push(KernelPreferredTierValuation {
        effective_par_per_share,
        call_cap_binding,
        stated_par_claim,
        effective_par_claim: RationalU128 {
            num: eff_claim_num,
            den: eff_claim_den,
        },
        tier_residual_tangible_equity: RationalI128 {
            num: res_num,
            den: res_den,
        },
        tier_book_value_per_share,
    });
    Ok(EffectiveParAcc {
        total_stated_par: next_stated,
        total_eff_scaled: next_eff_scaled,
        scaled_residual: SignedAcc256 {
            pos: acc.scaled_residual.pos,
            neg: next_res_neg,
        },
        valuations: acc.valuations,
    })
}

/// Accumulate all preferred tiers in senior-to-junior order.
fn accumulate_preferred_tiers(
    input: KernelEffectiveParInput,
    tiers: &[KernelPreferredTier],
) -> Result<EffectiveParAcc, EffectiveParKernelError> {
    let mut acc = EffectiveParAcc {
        total_stated_par: 0,
        total_eff_scaled: U256 { hi: 0, lo: 0 },
        scaled_residual: scale_i128_to_signed_acc(
            input.net_tangible_assets_before_preferred,
            input.cap_rate_num,
        ),
        valuations: Vec::new(),
    };
    let mut i = 0usize;
    while i < tiers.len() {
        acc = step_preferred_tier(acc, &tiers[i], input.cap_rate_num, input.cap_rate_den)?;
        i += 1;
    }
    Ok(acc)
}

/// Finalize aggregate common-equity, overstatement, and Tubize Chatillon illusion outputs.
fn finalize_effective_par_audit(
    input: KernelEffectiveParInput,
    acc: EffectiveParAcc,
) -> Result<KernelEffectiveParAudit, EffectiveParKernelError> {
    let Some((tot_eff_num, tot_eff_den)) =
        reduce_u256_over_u128(acc.total_eff_scaled, input.cap_rate_num)
    else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some(stated_acc0) = acc_add_i128(
        SignedAcc256::ZERO,
        input.net_tangible_assets_before_preferred,
    ) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some(stated_neg) = add_u256(
        stated_acc0.neg,
        U256 {
            hi: 0,
            lo: acc.total_stated_par,
        },
    ) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let stated_common_acc = SignedAcc256 {
        pos: stated_acc0.pos,
        neg: stated_neg,
    };
    let Some(stated_par_common_equity) = acc_to_i128(stated_common_acc) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some((st_bvps_n, st_bvps_d)) = reduce_signed_u256_over_u128(
        stated_common_acc.pos,
        stated_common_acc.neg,
        input.common_shares,
    ) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some((eff_eq_n, eff_eq_d)) = reduce_signed_u256_over_u128(
        acc.scaled_residual.pos,
        acc.scaled_residual.neg,
        input.cap_rate_num,
    ) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let Some(effective_par_common_bvps) = reduce_signed_u256_over_product(
        acc.scaled_residual.pos,
        acc.scaled_residual.neg,
        input.cap_rate_num,
        input.common_shares,
    ) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let total_stated_scaled = mul_u128_wide(acc.total_stated_par, input.cap_rate_num);
    let Some((over_n, over_d)) = reduce_signed_u256_over_u128(
        acc.total_eff_scaled,
        total_stated_scaled,
        input.cap_rate_num,
    ) else {
        return Err(EffectiveParKernelError::Overflow);
    };
    let nominal_equity_illusion = stated_par_common_equity > 0 && eff_eq_n <= 0;
    Ok(KernelEffectiveParAudit {
        total_stated_par_claims: acc.total_stated_par,
        total_effective_par_claims: RationalU128 {
            num: tot_eff_num,
            den: tot_eff_den,
        },
        stated_par_common_equity,
        stated_par_common_bvps: RationalI128 {
            num: st_bvps_n,
            den: st_bvps_d,
        },
        effective_par_common_equity: RationalI128 {
            num: eff_eq_n,
            den: eff_eq_d,
        },
        effective_par_common_bvps,
        common_equity_overstatement: RationalI128 {
            num: over_n,
            den: over_d,
        },
        nominal_equity_illusion,
        tiers: acc.valuations,
    })
}

/// Evaluate effective par values and Tubize Chatillon tier-by-tier book values
/// across `1..=MAX_PREFERRED_TIERS` senior preferred tiers.
pub fn evaluate_effective_par(
    input: KernelEffectiveParInput,
    tiers: &[KernelPreferredTier],
) -> Result<KernelEffectiveParAudit, EffectiveParKernelError> {
    if tiers.is_empty() {
        return Err(EffectiveParKernelError::EmptyTiers);
    }
    if tiers.len() > MAX_PREFERRED_TIERS {
        return Err(EffectiveParKernelError::TooManyTiers);
    }
    if input.cap_rate_num == 0 || input.cap_rate_den == 0 {
        return Err(EffectiveParKernelError::ZeroCapRate);
    }
    if input.common_shares == 0 {
        return Err(EffectiveParKernelError::ZeroCommonShares);
    }
    validate_preferred_tiers(tiers)?;
    let acc = accumulate_preferred_tiers(input, tiers)?;
    finalize_effective_par_audit(input, acc)
}
