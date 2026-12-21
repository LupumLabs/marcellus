//! Dual-class restricted/deferred common stock dilution, dividend preference,
//! management profit-sharing contracts, and earnings-triggered release
//! schedules (Graham and Dodd, *Security Analysis*, Ch. 39, pp. 505-506:
//! Trico Products Corporation, Montana Power Company, and the General Rule
//! on participating and convertible privileges).
//!
//! Computes Graham and Dodd's exact three Trico Products columns:
//! - Column A (`eps_ignoring_restricted`): distributable earnings per
//!   currently unrestricted share,
//! - Column B (`eps_max_unrestricted_distribution`): maximum distributable per
//!   unrestricted share under the first-tier dividend preference plus equal
//!   pro-rata participation of both classes above the preference pool, and
//! - Column C (`eps_full_release_total_capitalization`): distributable
//!   earnings per total share allowing for full release of all restricted
//!   shares (Graham and Dodd's soundest measure).
//!
//! Also computes post-trigger share splits and compressed Columns A/B for any
//! earnings-triggered release blocks (`0..=16`).

use crate::antidilution::RationalU128;
use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    RatioOrdering, U256, add_u256_u128, cmp_u256, div_rem_u256_by_u128, gcd_u128, mul_u128_wide,
    negative_i128_magnitude, non_negative_i128_to_u128, reduce_signed_u256_over_u128,
    reduce_u256_over_u128,
};

/// Maximum number of earnings-triggered restricted-share release blocks.
pub const MAX_RELEASE_TRANCHES: usize = 16;

/// One contractual earnings-triggered release block for restricted common stock.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelRestrictedReleaseTranche {
    /// Minimum non-negative `earnings_for_common` required to release this block.
    pub earnings_threshold: u128,
    /// Number of restricted shares released into unrestricted status when triggered (`> 0`).
    pub shares_released: u128,
}

/// Strictly price-free inputs to [`evaluate_restricted_shares_dilution`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelRestrictedSharesInput {
    /// Currently unrestricted common shares (`> 0`).
    pub unrestricted_shares: u128,
    /// Currently restricted (deferred-dividend) common shares (`>= 0`).
    pub restricted_shares: u128,
    /// Net earnings available for common stock before management profit-sharing.
    pub earnings_for_common: i128,
    /// Numerator of unrestricted stock's first-tier dividend preference per share (`>= 0`).
    pub unrestricted_preference_num: u128,
    /// Denominator of unrestricted stock's first-tier dividend preference per share (`> 0`).
    pub unrestricted_preference_den: u128,
    /// Numerator of participating management profit-sharing fraction (`0 <= num < den`).
    pub management_profit_share_num: u128,
    /// Denominator of participating management profit-sharing fraction (`> num`).
    pub management_profit_share_den: u128,
}

/// Verified outputs from [`evaluate_restricted_shares_dilution`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelRestrictedSharesAudit {
    /// Total common shares (`unrestricted_shares + restricted_shares`).
    pub total_common_shares: u128,
    /// Restricted shares released by `release_tranches` at current `earnings_for_common`.
    pub triggered_released_shares: u128,
    /// Unrestricted shares after applying triggered releases.
    pub post_trigger_unrestricted_shares: u128,
    /// Remaining restricted shares after applying triggered releases.
    pub post_trigger_restricted_shares: u128,
    /// Participating management profit-sharing bonus deducted on positive earnings.
    pub management_bonus: RationalU128,
    /// Earnings available for common classes after management profit-sharing.
    pub distributable_earnings: RationalI128,
    /// Column A (current split): `distributable_earnings / unrestricted_shares`.
    pub eps_ignoring_restricted: RationalI128,
    /// Column B (current split): maximum distributable per unrestricted share under preference.
    pub eps_max_unrestricted_distribution: RationalI128,
    /// Per-share earnings accruing to each restricted share under current-split Column B.
    pub eps_restricted_current_share: RationalU128,
    /// Column C (full release): `distributable_earnings / total_common_shares`.
    pub eps_full_release_total_capitalization: RationalI128,
    /// Column A after triggered releases (`distributable_earnings / post_trigger_unrestricted_shares`).
    pub post_trigger_eps_ignoring_restricted: RationalI128,
    /// Column B after triggered releases under the post-trigger share split.
    pub post_trigger_eps_max_unrestricted: RationalI128,
    /// Per-share earnings accruing to each remaining restricted share post-trigger.
    pub post_trigger_eps_restricted_share: RationalU128,
    /// True iff `restricted_shares > 0` and `distributable_earnings` strictly exceeds the current unrestricted preference pool.
    pub excess_participation_active: bool,
    /// True iff `triggered_released_shares > 0`.
    pub release_tranches_triggered: bool,
    /// True iff `post_trigger_restricted_shares == 0`.
    pub all_restricted_released: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_restricted_shares_dilution`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RestrictedSharesKernelError {
    /// Unrestricted share count must be strictly positive.
    ZeroUnrestrictedShares,
    /// Unrestricted dividend preference denominator must be strictly positive.
    InvalidPreferenceRate,
    /// Management profit-sharing fraction must lie in `[0, 1)`.
    InvalidManagementProfitShare,
    /// Release tranche count exceeds [`MAX_RELEASE_TRANCHES`].
    TooManyReleaseTranches,
    /// Release tranche at the given 0-based index has zero `shares_released`.
    ZeroTrancheShares(usize),
    /// Sum of `shares_released` across all tranches exceeds `restricted_shares`.
    ReleaseSharesExceedRestricted,
    /// Exact integer or rational reduction exceeded `u128`/`i128` bounds.
    Overflow,
}

/// Exact 384-bit unsigned integer (`w2 * 2^256 + w1 * 2^128 + w0`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct U384 {
    w2: u128,
    w1: u128,
    w0: u128,
}

fn add_u128_with_carry(a: u128, b: u128) -> (u128, u128) {
    let headroom = u128::MAX - a;
    if b <= headroom {
        (a + b, 0)
    } else {
        (b - headroom - 1, 1)
    }
}

fn sub_u128_with_borrow(a: u128, b: u128) -> (u128, u128) {
    if a >= b {
        (a - b, 0)
    } else {
        let diff = b - a;
        ((u128::MAX - diff) + 1, 1)
    }
}

fn mul_u256_u128(a: U256, b: u128) -> U384 {
    let lo_prod = mul_u128_wide(a.lo, b);
    let hi_prod = mul_u128_wide(a.hi, b);
    let (w1, c1) = add_u128_with_carry(lo_prod.hi, hi_prod.lo);
    let w2 = hi_prod.hi + c1;
    U384 {
        w2,
        w1,
        w0: lo_prod.lo,
    }
}

fn cmp_u384(a: U384, b: U384) -> RatioOrdering {
    if a.w2 < b.w2 {
        RatioOrdering::Less
    } else if a.w2 > b.w2 {
        RatioOrdering::Greater
    } else if a.w1 < b.w1 {
        RatioOrdering::Less
    } else if a.w1 > b.w1 {
        RatioOrdering::Greater
    } else if a.w0 < b.w0 {
        RatioOrdering::Less
    } else if a.w0 > b.w0 {
        RatioOrdering::Greater
    } else {
        RatioOrdering::Equal
    }
}

#[allow(clippy::question_mark)]
fn add_u384(a: U384, b: U384) -> Option<U384> {
    let (w0, c0) = add_u128_with_carry(a.w0, b.w0);
    let (s1, c1a) = add_u128_with_carry(a.w1, b.w1);
    let (w1, c1b) = add_u128_with_carry(s1, c0);
    let c1 = c1a + c1b;
    let Some(s2) = a.w2.checked_add(b.w2) else {
        return None;
    };
    let Some(w2) = s2.checked_add(c1) else {
        return None;
    };
    Some(U384 { w2, w1, w0 })
}

fn sub_u384_ge(a: U384, b: U384) -> Option<U384> {
    if cmp_u384(a, b) == RatioOrdering::Less {
        return None;
    }
    let (w0, b0) = sub_u128_with_borrow(a.w0, b.w0);
    let (d1a, b1a) = sub_u128_with_borrow(a.w1, b.w1);
    let (w1, b1b) = sub_u128_with_borrow(d1a, b0);
    let b1 = b1a + b1b;
    let w2 = a.w2 - b.w2 - b1;
    Some(U384 { w2, w1, w0 })
}

#[allow(clippy::question_mark)]
fn div_rem_u384_by_u128(n: U384, d: u128) -> Option<(U384, u128)> {
    if d == 0 {
        return None;
    }
    let q2 = n.w2 / d;
    let r2 = n.w2 % d;
    let Some((q1_u256, r1)) = div_rem_u256_by_u128(U256 { hi: r2, lo: n.w1 }, d) else {
        return None;
    };
    let Some((q0_u256, r0)) = div_rem_u256_by_u128(U256 { hi: r1, lo: n.w0 }, d) else {
        return None;
    };
    Some((
        U384 {
            w2: q2,
            w1: q1_u256.lo,
            w0: q0_u256.lo,
        },
        r0,
    ))
}

#[allow(clippy::question_mark)]
fn gcd_u384_u128(a: U384, d: u128) -> Option<u128> {
    if d == 0 {
        return None;
    }
    let Some((_, rem)) = div_rem_u384_by_u128(a, d) else {
        return None;
    };
    Some(gcd_u128(d, rem))
}

#[allow(clippy::question_mark)]
fn reduce_u384_over_3_factors(n: U384, d1: u128, d2: u128, d3: u128) -> Option<RationalU128> {
    if d1 == 0 || d2 == 0 || d3 == 0 {
        return None;
    }
    if n.w2 == 0 && n.w1 == 0 && n.w0 == 0 {
        return Some(RationalU128 { num: 0, den: 1 });
    }
    let Some(g1) = gcd_u384_u128(n, d1) else {
        return None;
    };
    let Some((n1, _)) = div_rem_u384_by_u128(n, g1) else {
        return None;
    };
    let d1_red = d1 / g1;

    let Some(g2) = gcd_u384_u128(n1, d2) else {
        return None;
    };
    let Some((n2, _)) = div_rem_u384_by_u128(n1, g2) else {
        return None;
    };
    let d2_red = d2 / g2;

    let Some(g3) = gcd_u384_u128(n2, d3) else {
        return None;
    };
    let Some((n3, _)) = div_rem_u384_by_u128(n2, g3) else {
        return None;
    };
    let d3_red = d3 / g3;

    if n3.w2 != 0 || n3.w1 != 0 {
        return None;
    }
    let Some(d12) = d1_red.checked_mul(d2_red) else {
        return None;
    };
    let Some(den) = d12.checked_mul(d3_red) else {
        return None;
    };
    Some(RationalU128 { num: n3.w0, den })
}

#[allow(clippy::question_mark)]
fn reduce_signed_u384_over_3_factors(
    is_neg: bool,
    n: U384,
    d1: u128,
    d2: u128,
    d3: u128,
) -> Option<RationalI128> {
    let Some(r) = reduce_u384_over_3_factors(n, d1, d2, d3) else {
        return None;
    };
    let (pos, neg) = if is_neg {
        (U256 { hi: 0, lo: 0 }, U256 { hi: 0, lo: r.num })
    } else {
        (U256 { hi: 0, lo: r.num }, U256 { hi: 0, lo: 0 })
    };
    let Some((num, den)) = reduce_signed_u256_over_u128(pos, neg, r.den) else {
        return None;
    };
    Some(RationalI128 { num, den })
}

#[allow(clippy::question_mark)]
fn div_rational_i128_by_u128(value: RationalI128, divisor: u128) -> Option<RationalI128> {
    if value.den == 0 || divisor == 0 {
        return None;
    }
    if let Some(mag) = non_negative_i128_to_u128(value.num) {
        reduce_signed_u384_over_3_factors(
            false,
            U384 {
                w2: 0,
                w1: 0,
                w0: mag,
            },
            value.den,
            divisor,
            1,
        )
    } else {
        let Some(mag) = negative_i128_magnitude(value.num) else {
            return None;
        };
        reduce_signed_u384_over_3_factors(
            true,
            U384 {
                w2: 0,
                w1: 0,
                w0: mag,
            },
            value.den,
            divisor,
            1,
        )
    }
}

/// Validate that every release tranche has strictly positive `shares_released`.
fn validate_tranche_shares_positive(
    tranches: &[KernelRestrictedReleaseTranche],
) -> Result<(), RestrictedSharesKernelError> {
    let mut i = 0;
    while i < tranches.len() {
        if tranches[i].shares_released == 0 {
            return Err(RestrictedSharesKernelError::ZeroTrancheShares(i));
        }
        i += 1;
    }
    Ok(())
}

/// Validate that the sum of `shares_released` across all `<= 16` tranches
/// (computed in `U256`) does not exceed `restricted_shares`.
fn validate_tranche_sum_bounded(
    restricted_shares: u128,
    tranches: &[KernelRestrictedReleaseTranche],
) -> Result<(), RestrictedSharesKernelError> {
    let mut sum = U256 { hi: 0, lo: 0 };
    let mut j = 0;
    while j < tranches.len() {
        let Some(next) = add_u256_u128(sum, tranches[j].shares_released) else {
            return Err(RestrictedSharesKernelError::Overflow);
        };
        sum = next;
        j += 1;
    }
    if cmp_u256(
        sum,
        U256 {
            hi: 0,
            lo: restricted_shares,
        },
    ) == RatioOrdering::Greater
    {
        return Err(RestrictedSharesKernelError::ReleaseSharesExceedRestricted);
    }
    Ok(())
}

/// Sum `shares_released` across all tranches whose `earnings_threshold` is met
/// by `earnings_for_common`. Safe from overflow because validated sum `<= restricted_shares`.
#[allow(clippy::question_mark)]
fn sum_triggered_releases(
    earnings_for_common: i128,
    tranches: &[KernelRestrictedReleaseTranche],
) -> Option<u128> {
    let Some(e_u128) = non_negative_i128_to_u128(earnings_for_common) else {
        return Some(0);
    };
    let mut released: u128 = 0;
    let mut i = 0;
    while i < tranches.len() {
        if e_u128 >= tranches[i].earnings_threshold {
            let Some(next) = released.checked_add(tranches[i].shares_released) else {
                return None;
            };
            released = next;
        }
        i += 1;
    }
    Some(released)
}

/// Outputs for a single `(unrestricted, restricted)` share split.
#[derive(Clone, Copy)]
struct SplitEpsOutputs {
    col_a: RationalI128,
    col_b: RationalI128,
    restricted_eps: RationalU128,
    excess_active: bool,
}

#[allow(clippy::question_mark)]
fn compute_split_eps(
    dist: RationalI128,
    unrestricted: u128,
    restricted: u128,
    total: u128,
    pref_num: u128,
    pref_den: u128,
) -> Option<SplitEpsOutputs> {
    let Some(col_a) = div_rational_i128_by_u128(dist, unrestricted) else {
        return None;
    };
    let Some(d_mag) = non_negative_i128_to_u128(dist.num) else {
        return Some(SplitEpsOutputs {
            col_a,
            col_b: col_a,
            restricted_eps: RationalU128 { num: 0, den: 1 },
            excess_active: false,
        });
    };
    let lhs_384 = mul_u256_u128(mul_u128_wide(d_mag, pref_den), 1);
    let rhs_384 = mul_u256_u128(mul_u128_wide(unrestricted, pref_num), dist.den);
    if restricted > 0 && cmp_u384(lhs_384, rhs_384) == RatioOrdering::Greater {
        let Some(excess_384) = sub_u384_ge(lhs_384, rhs_384) else {
            return None;
        };
        let Some(restricted_eps) =
            reduce_u384_over_3_factors(excess_384, dist.den, pref_den, total)
        else {
            return None;
        };
        let res_pref_384 = mul_u256_u128(mul_u128_wide(restricted, pref_num), dist.den);
        let Some(col_b_num_384) = add_u384(lhs_384, res_pref_384) else {
            return None;
        };
        let Some(col_b) =
            reduce_signed_u384_over_3_factors(false, col_b_num_384, dist.den, pref_den, total)
        else {
            return None;
        };
        Some(SplitEpsOutputs {
            col_a,
            col_b,
            restricted_eps,
            excess_active: true,
        })
    } else {
        Some(SplitEpsOutputs {
            col_a,
            col_b: col_a,
            restricted_eps: RationalU128 { num: 0, den: 1 },
            excess_active: false,
        })
    }
}

/// Evaluates Graham and Dodd's three Trico Products EPS columns (A, B, C),
/// management profit-sharing drag, and earnings-triggered restricted-share
/// releases.
///
/// Strict validation precedence:
/// `ZeroUnrestrictedShares` < `InvalidPreferenceRate` <
/// `InvalidManagementProfitShare` < `TooManyReleaseTranches` <
/// first-offending `ZeroTrancheShares(idx)` < `ReleaseSharesExceedRestricted`
/// < `Overflow`.
#[allow(clippy::question_mark, clippy::too_many_lines)]
pub fn evaluate_restricted_shares_dilution(
    input: KernelRestrictedSharesInput,
    release_tranches: &[KernelRestrictedReleaseTranche],
) -> Result<KernelRestrictedSharesAudit, RestrictedSharesKernelError> {
    if input.unrestricted_shares == 0 {
        return Err(RestrictedSharesKernelError::ZeroUnrestrictedShares);
    }
    if input.unrestricted_preference_den == 0 {
        return Err(RestrictedSharesKernelError::InvalidPreferenceRate);
    }
    if input.management_profit_share_den == 0
        || input.management_profit_share_num >= input.management_profit_share_den
    {
        return Err(RestrictedSharesKernelError::InvalidManagementProfitShare);
    }
    if release_tranches.len() > MAX_RELEASE_TRANCHES {
        return Err(RestrictedSharesKernelError::TooManyReleaseTranches);
    }
    validate_tranche_shares_positive(release_tranches)?;
    validate_tranche_sum_bounded(input.restricted_shares, release_tranches)?;

    let Some(total_common_shares) = input
        .unrestricted_shares
        .checked_add(input.restricted_shares)
    else {
        return Err(RestrictedSharesKernelError::Overflow);
    };
    let Some(triggered_released_shares) =
        sum_triggered_releases(input.earnings_for_common, release_tranches)
    else {
        return Err(RestrictedSharesKernelError::Overflow);
    };
    let Some(post_trigger_unrestricted_shares) = input
        .unrestricted_shares
        .checked_add(triggered_released_shares)
    else {
        return Err(RestrictedSharesKernelError::Overflow);
    };
    let Some(post_trigger_restricted_shares) = input
        .restricted_shares
        .checked_sub(triggered_released_shares)
    else {
        return Err(RestrictedSharesKernelError::Overflow);
    };

    // Deduct participating management profit-sharing bonus on positive earnings.
    let (management_bonus, distributable_earnings) =
        if let Some(e_u128) = non_negative_i128_to_u128(input.earnings_for_common) {
            let bonus_w = mul_u128_wide(e_u128, input.management_profit_share_num);
            let Some((b_num, b_den)) =
                reduce_u256_over_u128(bonus_w, input.management_profit_share_den)
            else {
                return Err(RestrictedSharesKernelError::Overflow);
            };
            let keep_num = input.management_profit_share_den - input.management_profit_share_num;
            let dist_w = mul_u128_wide(e_u128, keep_num);
            let Some((d_num, d_den)) = reduce_signed_u256_over_u128(
                dist_w,
                U256 { hi: 0, lo: 0 },
                input.management_profit_share_den,
            ) else {
                return Err(RestrictedSharesKernelError::Overflow);
            };
            (
                RationalU128 {
                    num: b_num,
                    den: b_den,
                },
                RationalI128 {
                    num: d_num,
                    den: d_den,
                },
            )
        } else {
            (
                RationalU128 { num: 0, den: 1 },
                RationalI128 {
                    num: input.earnings_for_common,
                    den: 1,
                },
            )
        };

    let Some(eps_full_release_total_capitalization) =
        div_rational_i128_by_u128(distributable_earnings, total_common_shares)
    else {
        return Err(RestrictedSharesKernelError::Overflow);
    };

    let Some(curr) = compute_split_eps(
        distributable_earnings,
        input.unrestricted_shares,
        input.restricted_shares,
        total_common_shares,
        input.unrestricted_preference_num,
        input.unrestricted_preference_den,
    ) else {
        return Err(RestrictedSharesKernelError::Overflow);
    };

    let Some(post) = compute_split_eps(
        distributable_earnings,
        post_trigger_unrestricted_shares,
        post_trigger_restricted_shares,
        total_common_shares,
        input.unrestricted_preference_num,
        input.unrestricted_preference_den,
    ) else {
        return Err(RestrictedSharesKernelError::Overflow);
    };

    Ok(KernelRestrictedSharesAudit {
        total_common_shares,
        triggered_released_shares,
        post_trigger_unrestricted_shares,
        post_trigger_restricted_shares,
        management_bonus,
        distributable_earnings,
        eps_ignoring_restricted: curr.col_a,
        eps_max_unrestricted_distribution: curr.col_b,
        eps_restricted_current_share: curr.restricted_eps,
        eps_full_release_total_capitalization,
        post_trigger_eps_ignoring_restricted: post.col_a,
        post_trigger_eps_max_unrestricted: post.col_b,
        post_trigger_eps_restricted_share: post.restricted_eps,
        excess_participation_active: curr.excess_active,
        release_tranches_triggered: triggered_released_shares > 0,
        all_restricted_released: post_trigger_restricted_shares == 0,
    })
}
