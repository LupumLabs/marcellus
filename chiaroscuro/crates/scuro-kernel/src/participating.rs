//! Participating senior security two-class dividend and earnings allocation
//! waterfall (Graham and Dodd, *Security Analysis*, Ch. 23, pp. 303-306:
//! Westinghouse Electric & Manufacturing 7% Participating Preferred, White Rock
//! Mineral Springs 5% Second Preferred, Bayuk Cigars 7% Limited Preferred).

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::wide::{RatioOrdering, cmp_u256, gcd_u128, mul_u128_wide};

/// Contractual terms of a participating preferred or senior security relative
/// to common stock, in common-scale integer monetary units per share.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelParticipatingTerms {
    /// Outstanding preferred (or participating senior) share count (`> 0`).
    pub preferred_shares: u128,
    /// Outstanding common share count (`> 0`).
    pub common_shares: u128,
    /// Priority dividend per preferred share paid before common receives any
    /// distribution (e.g., `$3.50` for Westinghouse Electric Preferred).
    pub prior_dividend_per_preferred: u128,
    /// Common equalization catch-up per common share paid after preferred
    /// priority and before surplus participation begins (e.g., `$3.50` for
    /// Westinghouse Electric, `$0` for immediate participation).
    pub common_catchup_per_share: u128,
    /// Numerator of preferred's per-share participation weight relative to
    /// common (`> 0`; e.g., `1` for equal per-share participation, `5` for
    /// White Rock 5-to-1 Second Preferred).
    pub participation_ratio_num: u128,
    /// Denominator of preferred's per-share participation weight relative to
    /// common (`> 0`).
    pub participation_ratio_den: u128,
    /// Optional cap on extra participating payout per preferred share above
    /// `prior_dividend_per_preferred` (`None` = unlimited participation,
    /// `Some(0)` = straight non-participating preferred).
    pub extra_cap_per_preferred: Option<u128>,
}

/// Exact rational two-class allocation of a non-negative distributable pool.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelParticipatingAllocation {
    pub distributable_pool: u128,
    pub preferred_prior_payout: u128,
    pub common_catchup_payout: u128,
    pub surplus_pool: u128,
    pub preferred_extra_payout: RationalU128,
    pub common_extra_payout: RationalU128,
    pub total_preferred_payout: RationalU128,
    pub total_common_payout: RationalU128,
    pub preferred_per_share: RationalU128,
    pub common_per_share: RationalU128,
    pub cap_binding: bool,
}

/// Rejection reasons for [`evaluate_participating_allocation`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ParticipatingKernelError {
    ZeroPreferredShares,
    ZeroCommonShares,
    ZeroParticipationWeight,
    Overflow,
}

/// Compute `amount * (weight_num / weight_den)` (`weight_den > 0`) as an exact
/// reduced rational, cross-canceling common factors before multiplying.
pub fn scale_u128_by_ratio(
    amount: u128,
    weight_num: u128,
    weight_den: u128,
) -> Result<RationalU128, ParticipatingKernelError> {
    if weight_den == 0 {
        return Err(ParticipatingKernelError::ZeroParticipationWeight);
    }
    if amount == 0 || weight_num == 0 {
        return Ok(RationalU128 { num: 0, den: 1 });
    }
    let g1 = gcd_u128(weight_num, weight_den);
    let wn = weight_num / g1;
    let wd = weight_den / g1;

    let g2 = gcd_u128(amount, wd);
    let a_red = amount / g2;
    let d_red = wd / g2;

    let Some(num) = a_red.checked_mul(wn) else {
        return Err(ParticipatingKernelError::Overflow);
    };
    match reduce_rational_u128(num, d_red) {
        Ok(r) => Ok(r),
        Err(_) => Err(ParticipatingKernelError::Overflow),
    }
}

/// Compute exact reduced `base + r` for an integer `base` and rational `r`.
pub fn add_u128_and_rational(
    base: u128,
    r: RationalU128,
) -> Result<RationalU128, ParticipatingKernelError> {
    let Ok(r_red) = reduce_rational_u128(r.num, r.den) else {
        return Err(ParticipatingKernelError::Overflow);
    };
    if base == 0 {
        return Ok(r_red);
    }
    let Some(scaled) = base.checked_mul(r_red.den) else {
        return Err(ParticipatingKernelError::Overflow);
    };
    let Some(num) = scaled.checked_add(r_red.num) else {
        return Err(ParticipatingKernelError::Overflow);
    };
    match reduce_rational_u128(num, r_red.den) {
        Ok(v) => Ok(v),
        Err(_) => Err(ParticipatingKernelError::Overflow),
    }
}

/// Compute exact reduced `r / divisor` (`divisor > 0`), reducing `r` and
/// canceling common factors before forming the new denominator.
pub fn div_rational_by_u128(
    r: RationalU128,
    divisor: u128,
) -> Result<RationalU128, ParticipatingKernelError> {
    if divisor == 0 {
        return Err(ParticipatingKernelError::Overflow);
    }
    let Ok(r_red) = reduce_rational_u128(r.num, r.den) else {
        return Err(ParticipatingKernelError::Overflow);
    };
    if r_red.num == 0 {
        return Ok(RationalU128 { num: 0, den: 1 });
    }
    let g = gcd_u128(r_red.num, divisor);
    let num = r_red.num / g;
    let div_red = divisor / g;
    let Some(den) = r_red.den.checked_mul(div_red) else {
        return Err(ParticipatingKernelError::Overflow);
    };
    match reduce_rational_u128(num, den) {
        Ok(v) => Ok(v),
        Err(_) => Err(ParticipatingKernelError::Overflow),
    }
}

/// Evaluate the exact three-stage contractual waterfall for a participating
/// preferred issue against `distributable_pool`:
///
/// 1. Preferred priority dividend up to `preferred_shares * prior_dividend_per_preferred`.
/// 2. Common catch-up equalization up to `common_shares * common_catchup_per_share`.
/// 3. Surplus participation split in the ratio
///    `(preferred_shares * ratio_num) : (common_shares * ratio_den)`,
///    subject to `extra_cap_per_preferred` when present.
#[allow(clippy::too_many_lines)]
pub fn evaluate_participating_allocation(
    terms: KernelParticipatingTerms,
    distributable_pool: u128,
) -> Result<KernelParticipatingAllocation, ParticipatingKernelError> {
    if terms.preferred_shares == 0 {
        return Err(ParticipatingKernelError::ZeroPreferredShares);
    }
    if terms.common_shares == 0 {
        return Err(ParticipatingKernelError::ZeroCommonShares);
    }
    if terms.participation_ratio_num == 0 || terms.participation_ratio_den == 0 {
        return Err(ParticipatingKernelError::ZeroParticipationWeight);
    }

    let Some(full_pref_prior) = terms
        .preferred_shares
        .checked_mul(terms.prior_dividend_per_preferred)
    else {
        return Err(ParticipatingKernelError::Overflow);
    };
    let Some(full_comm_catchup) = terms
        .common_shares
        .checked_mul(terms.common_catchup_per_share)
    else {
        return Err(ParticipatingKernelError::Overflow);
    };

    // Tier 1: Preferred priority preference.
    let preferred_prior_payout = if distributable_pool < full_pref_prior {
        distributable_pool
    } else {
        full_pref_prior
    };
    let rem_after_prior = distributable_pool - preferred_prior_payout;

    // Tier 2: Common catch-up equalization.
    let common_catchup_payout = if rem_after_prior < full_comm_catchup {
        rem_after_prior
    } else {
        full_comm_catchup
    };
    let surplus_pool = rem_after_prior - common_catchup_payout;

    // Tier 3: Pro-rata participation split, optionally capped per preferred share.
    // Skip weight arithmetic entirely when no surplus remains.
    let (preferred_extra_payout, common_extra_payout, cap_binding) = if surplus_pool == 0 {
        (
            RationalU128 { num: 0, den: 1 },
            RationalU128 { num: 0, den: 1 },
            false,
        )
    } else {
        // Reduce `(preferred_shares * ratio_num) : (common_shares * ratio_den)`
        // before multiplying or summing to prevent avoidable overflow on
        // equivalent unreduced weights.
        let g_ratio = gcd_u128(terms.participation_ratio_num, terms.participation_ratio_den);
        let rn0 = terms.participation_ratio_num / g_ratio;
        let rd0 = terms.participation_ratio_den / g_ratio;

        let g_shares = gcd_u128(terms.preferred_shares, terms.common_shares);
        let ps0 = terms.preferred_shares / g_shares;
        let cs0 = terms.common_shares / g_shares;

        let g_cross_a = gcd_u128(ps0, rd0);
        let ps1 = ps0 / g_cross_a;
        let rd1 = rd0 / g_cross_a;

        let g_cross_b = gcd_u128(rn0, cs0);
        let rn1 = rn0 / g_cross_b;
        let cs1 = cs0 / g_cross_b;

        let Some(pref_weight) = ps1.checked_mul(rn1) else {
            return Err(ParticipatingKernelError::Overflow);
        };
        let Some(comm_weight) = cs1.checked_mul(rd1) else {
            return Err(ParticipatingKernelError::Overflow);
        };
        let Some(total_weight) = pref_weight.checked_add(comm_weight) else {
            return Err(ParticipatingKernelError::Overflow);
        };

        match terms.extra_cap_per_preferred {
            None => {
                let pref_extra = scale_u128_by_ratio(surplus_pool, pref_weight, total_weight)?;
                let comm_extra = scale_u128_by_ratio(surplus_pool, comm_weight, total_weight)?;
                (pref_extra, comm_extra, false)
            }
            Some(cap_per_share) => {
                let Some(max_extra) = terms.preferred_shares.checked_mul(cap_per_share) else {
                    return Err(ParticipatingKernelError::Overflow);
                };
                // Test cap binding via exact 256-bit cross-products before
                // constructing any uncapped rational:
                // surplus_pool * pref_weight > max_extra * total_weight.
                let lhs = mul_u128_wide(surplus_pool, pref_weight);
                let rhs = mul_u128_wide(max_extra, total_weight);
                if matches!(cmp_u256(lhs, rhs), RatioOrdering::Greater) {
                    let Some(comm_extra_int) = surplus_pool.checked_sub(max_extra) else {
                        return Err(ParticipatingKernelError::Overflow);
                    };
                    (
                        RationalU128 {
                            num: max_extra,
                            den: 1,
                        },
                        RationalU128 {
                            num: comm_extra_int,
                            den: 1,
                        },
                        true,
                    )
                } else {
                    let pref_extra = scale_u128_by_ratio(surplus_pool, pref_weight, total_weight)?;
                    let comm_extra = scale_u128_by_ratio(surplus_pool, comm_weight, total_weight)?;
                    (pref_extra, comm_extra, false)
                }
            }
        }
    };

    let total_preferred_payout =
        add_u128_and_rational(preferred_prior_payout, preferred_extra_payout)?;
    let total_common_payout = add_u128_and_rational(common_catchup_payout, common_extra_payout)?;

    let preferred_per_share = div_rational_by_u128(total_preferred_payout, terms.preferred_shares)?;
    let common_per_share = div_rational_by_u128(total_common_payout, terms.common_shares)?;

    Ok(KernelParticipatingAllocation {
        distributable_pool,
        preferred_prior_payout,
        common_catchup_payout,
        surplus_pool,
        preferred_extra_payout,
        common_extra_payout,
        total_preferred_payout,
        total_common_payout,
        preferred_per_share,
        common_per_share,
        cap_binding,
    })
}
