//! Segmented earning-power durability, contractual profit-sharing royalty drag,
//! contractual profit ceiling, and finite-life run-off audit (Graham and Dodd,
//! *Security Analysis*, Ch. 38, pp. 487-495: Calumet & Hecla Consolidated
//! Copper, Freeport Sulphur, and Interborough Rapid Transit).
//!
//! Strictly price-free of market quotes: separates permanent continuing earning
//! power (after contractual profit ceilings and lessor profit-sharing
//! royalties) from finite-life and nonrecurring sources, quantifies remaining
//! undiscounted finite-life run-off profits, and detects permanent common
//! deficits masked by temporary earnings.

use alloc::vec::Vec;

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::book_tax_divergence::{ExactFracAcc, add_proper_frac_exact, finalize_exact_frac};
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256,
    div_rem_u256_by_u128, gcd_u128, mul_u128_wide, negate_u128_to_i128,
    reduce_signed_u256_over_u128, sub_u256_to_u128, u128_to_non_negative_i128,
};

/// Maximum number of operating segments in one durability audit.
pub const MAX_DURABILITY_SEGMENTS: usize = 32;

/// Durability classification of an operating profit source.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelSegmentDurabilityKind {
    /// Permanent ongoing operation (subject to optional profit cap and royalty).
    Permanent,
    /// Exhausting source with a known number of remaining periods (`0` behaves
    /// like a nonrecurring item with zero remaining run-off).
    FiniteLife(u128),
    /// One-time or nonrecurring profit source (e.g., sale of prior-period
    /// inventory or back preferential payment).
    Nonrecurring,
}

/// One operating segment or profit source in a Ch. 38 durability audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelOperatingSegment {
    /// Current-period operating profit or loss contributed by this source.
    pub current_operating_profit: i128,
    /// Durability classification (`Permanent`, `FiniteLife`, or `Nonrecurring`).
    pub durability: KernelSegmentDurabilityKind,
    /// Numerator of contractual profit-sharing royalty rate on positive
    /// permanent earnings (`0 <= royalty_share_num <= royalty_share_den`).
    pub royalty_share_num: u128,
    /// Denominator of contractual profit-sharing royalty rate (`> 0`).
    pub royalty_share_den: u128,
    /// Optional contractual maximum recurring profit ceiling for a `Permanent`
    /// segment (e.g., Interborough's City contract cap).
    pub contractual_profit_cap: Option<u128>,
}

/// Capital-structure parameters for a Ch. 38 segment durability audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelSegmentDurabilityInput {
    /// Annual senior fixed charges (bond interest plus preferred dividends).
    pub senior_fixed_charges: u128,
    /// Outstanding common shares (strictly positive).
    pub common_shares: u128,
}

/// Complete Ch. 38 segmented earning-power durability audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelSegmentDurabilityAudit {
    /// Total number of segments evaluated (`1..=MAX_DURABILITY_SEGMENTS`).
    pub segment_count: usize,
    /// Number of `Permanent` segments.
    pub permanent_segment_count: usize,
    /// Number of `FiniteLife` or `Nonrecurring` segments.
    pub expiring_or_nonrecurring_count: usize,
    /// Total reported operating profit across all segments.
    pub total_reported_profit: i128,
    /// Total continuing profit from `Permanent` segments after contractual caps
    /// and before profit-sharing royalties.
    pub permanent_pre_royalty_profit: i128,
    /// Reported profit at risk of run-off or contractual capping
    /// (`total_reported_profit - permanent_pre_royalty_profit`).
    pub expiring_and_capped_profit: i128,
    /// Exact permanent continuing profit after contractual profit-sharing royalties.
    pub permanent_post_royalty_profit: RationalI128,
    /// Exact total profit-sharing royalty drag on positive permanent earnings
    /// (`permanent_pre_royalty_profit - permanent_post_royalty_profit >= 0`).
    pub total_royalty_drag: RationalU128,
    /// Aggregate undiscounted future profit from positive `FiniteLife` segments
    /// (`sum max(0, profit_j) * remaining_periods_j`, Calumet & Hecla pp. 487-488).
    pub total_finite_runoff_profit: u128,
    /// Share of reported profit that is permanent after royalties
    /// (`permanent_post_royalty_profit / total_reported_profit`, `None` if
    /// `total_reported_profit <= 0`).
    pub permanent_profit_share: Option<RationalI128>,
    /// Reported senior-charge coverage (`None` if `senior_fixed_charges == 0`).
    pub reported_senior_coverage: Option<RationalI128>,
    /// Permanent post-royalty senior-charge coverage (`None` if `senior_fixed_charges == 0`).
    pub permanent_senior_coverage: Option<RationalI128>,
    /// Reported common earnings balance (`total_reported_profit - senior_fixed_charges`).
    pub reported_common_balance: i128,
    /// Permanent post-royalty common earnings balance
    /// (`permanent_post_royalty_profit - senior_fixed_charges`).
    pub permanent_common_balance: RationalI128,
    /// Reported common earnings per share.
    pub reported_common_eps: RationalI128,
    /// Permanent post-royalty common earnings per share.
    pub permanent_common_eps: RationalI128,
    /// `true` iff reported common balance is non-negative while permanent
    /// post-royalty common balance is strictly negative (Interborough trap,
    /// Ch. 38 pp. 492-495).
    pub permanent_deficit_masked_by_expiring: bool,
}

/// Rejection reasons for [`evaluate_segment_durability`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SegmentDurabilityKernelError {
    EmptySegments,
    TooManySegments,
    ZeroCommonShares,
    InvalidRoyaltyShare(usize),
    Overflow,
}

/// Validate that every segment's royalty fraction is in `[0, 1]` with positive denominator.
fn validate_segments(
    segments: &[KernelOperatingSegment],
) -> Result<(), SegmentDurabilityKernelError> {
    let mut i = 0usize;
    while i < segments.len() {
        let s = segments[i];
        if s.royalty_share_den == 0 || s.royalty_share_num > s.royalty_share_den {
            return Err(SegmentDurabilityKernelError::InvalidRoyaltyShare(i));
        }
        i += 1;
    }
    Ok(())
}

/// Divide a signed rational `r` by a strictly positive `u128` scalar `d`,
/// returning a reduced `RationalI128`.
#[allow(clippy::question_mark)]
fn div_rational_i128_by_u128(r: RationalI128, d: u128) -> Option<RationalI128> {
    if r.den == 0 || d == 0 {
        return None;
    }
    if r.num == 0 {
        return Some(RationalI128 { num: 0, den: 1 });
    }
    let mag = abs_i128_to_u128(r.num);
    let g1 = gcd_u128(mag, r.den);
    let m1 = mag / g1;
    let rd1 = r.den / g1;
    let g2 = gcd_u128(m1, d);
    let m2 = m1 / g2;
    let d2 = d / g2;
    let Some(den) = rd1.checked_mul(d2) else {
        return None;
    };
    let num = if r.num < 0 {
        let Some(n) = negate_u128_to_i128(m2) else {
            return None;
        };
        n
    } else {
        let Some(n) = u128_to_non_negative_i128(m2) else {
            return None;
        };
        n
    };
    Some(RationalI128 { num, den })
}

/// Compute `(pre_royalty_profit, drag_whole, drag_rem, drag_den)` for one
/// `Permanent` segment after applying its optional contractual cap and lessor
/// royalty fraction with double-GCD pre-reduction (`0 <= drag_rem < drag_den`).
#[allow(clippy::question_mark)]
fn eval_permanent_segment(s: &KernelOperatingSegment) -> Option<(i128, U256, u128, u128)> {
    let pre = match s.contractual_profit_cap {
        None => s.current_operating_profit,
        Some(cap) => {
            if s.current_operating_profit > 0 && abs_i128_to_u128(s.current_operating_profit) > cap
            {
                let Some(c) = u128_to_non_negative_i128(cap) else {
                    return None;
                };
                c
            } else {
                s.current_operating_profit
            }
        }
    };
    if pre <= 0 || s.royalty_share_num == 0 {
        return Some((pre, U256 { hi: 0, lo: 0 }, 0, 1));
    }
    let pre_u = abs_i128_to_u128(pre);
    let g1 = gcd_u128(pre_u, s.royalty_share_den);
    let p1 = pre_u / g1;
    let d1 = s.royalty_share_den / g1;
    let g2 = gcd_u128(s.royalty_share_num, d1);
    let r1 = s.royalty_share_num / g2;
    let d2 = d1 / g2;
    let drag_wide = mul_u128_wide(p1, r1);
    let Some((whole, rem)) = div_rem_u256_by_u128(drag_wide, d2) else {
        return None;
    };
    Some((pre, whole, rem, d2))
}

/// Subtract a non-negative `RationalU128` royalty drag from a signed `i128`
/// pre-royalty total, returning the exact reduced `RationalI128`.
#[allow(clippy::question_mark)]
fn sub_i128_rational_u128(pre: i128, drag: RationalU128) -> Option<RationalI128> {
    if drag.den == 0 {
        return None;
    }
    let pre_mag = abs_i128_to_u128(pre);
    let pre_scaled = mul_u128_wide(pre_mag, drag.den);
    let drag_wide = U256 {
        hi: 0,
        lo: drag.num,
    };
    let (pos, neg) = if pre >= 0 {
        (pre_scaled, drag_wide)
    } else {
        let Some(neg_sum) = add_u256(pre_scaled, drag_wide) else {
            return None;
        };
        (U256 { hi: 0, lo: 0 }, neg_sum)
    };
    let Some((num, den)) = reduce_signed_u256_over_u128(pos, neg, drag.den) else {
        return None;
    };
    Some(RationalI128 { num, den })
}

/// Running accumulator across operating segments.
#[derive(Clone, Copy)]
struct DurabilityAcc {
    permanent_count: usize,
    expiring_count: usize,
    reported_acc: SignedAcc256,
    perm_pre_acc: SignedAcc256,
    royalty_int_pos: U256,
    finite_runoff: u128,
}

/// Process one operating segment, accumulating fractional royalty drag into
/// `frac` without intermediate denominator narrowing.
fn step_durability_segment(
    acc: DurabilityAcc,
    frac: &mut ExactFracAcc,
    s: &KernelOperatingSegment,
) -> Result<DurabilityAcc, SegmentDurabilityKernelError> {
    let Some(next_rep) = acc_add_i128(acc.reported_acc, s.current_operating_profit) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    match s.durability {
        KernelSegmentDurabilityKind::Permanent => {
            let Some((pre, drag_whole, drag_rem, drag_den)) = eval_permanent_segment(s) else {
                return Err(SegmentDurabilityKernelError::Overflow);
            };
            let Some(next_pre) = acc_add_i128(acc.perm_pre_acc, pre) else {
                return Err(SegmentDurabilityKernelError::Overflow);
            };
            let Some(next_royalty_int) = add_u256(acc.royalty_int_pos, drag_whole) else {
                return Err(SegmentDurabilityKernelError::Overflow);
            };
            let Ok(()) = add_proper_frac_exact(frac, drag_rem, drag_den) else {
                return Err(SegmentDurabilityKernelError::Overflow);
            };
            Ok(DurabilityAcc {
                permanent_count: acc.permanent_count + 1,
                expiring_count: acc.expiring_count,
                reported_acc: next_rep,
                perm_pre_acc: next_pre,
                royalty_int_pos: next_royalty_int,
                finite_runoff: acc.finite_runoff,
            })
        }
        KernelSegmentDurabilityKind::FiniteLife(rem_periods) => {
            let next_runoff = if s.current_operating_profit > 0 {
                let Some(seg_runoff) =
                    abs_i128_to_u128(s.current_operating_profit).checked_mul(rem_periods)
                else {
                    return Err(SegmentDurabilityKernelError::Overflow);
                };
                let Some(sum_runoff) = acc.finite_runoff.checked_add(seg_runoff) else {
                    return Err(SegmentDurabilityKernelError::Overflow);
                };
                sum_runoff
            } else {
                acc.finite_runoff
            };
            Ok(DurabilityAcc {
                permanent_count: acc.permanent_count,
                expiring_count: acc.expiring_count + 1,
                reported_acc: next_rep,
                perm_pre_acc: acc.perm_pre_acc,
                royalty_int_pos: acc.royalty_int_pos,
                finite_runoff: next_runoff,
            })
        }
        KernelSegmentDurabilityKind::Nonrecurring => Ok(DurabilityAcc {
            permanent_count: acc.permanent_count,
            expiring_count: acc.expiring_count + 1,
            reported_acc: next_rep,
            perm_pre_acc: acc.perm_pre_acc,
            royalty_int_pos: acc.royalty_int_pos,
            finite_runoff: acc.finite_runoff,
        }),
    }
}

/// Accumulate all operating segments and finalize exact multiprecision
/// fractional royalty drag before narrowing.
#[allow(clippy::vec_init_then_push)] // Avoid `vec![1]` boxed-slice macro for Charon/Aeneas extraction.
fn accumulate_durability_segments(
    segments: &[KernelOperatingSegment],
) -> Result<(DurabilityAcc, u128, u128), SegmentDurabilityKernelError> {
    let mut acc = DurabilityAcc {
        permanent_count: 0,
        expiring_count: 0,
        reported_acc: SignedAcc256::ZERO,
        perm_pre_acc: SignedAcc256::ZERO,
        royalty_int_pos: U256 { hi: 0, lo: 0 },
        finite_runoff: 0,
    };
    let mut init_den: Vec<u128> = Vec::new();
    init_den.push(1);
    let mut frac = ExactFracAcc {
        num: Vec::new(),
        den: init_den,
        den_factors: Vec::new(),
    };
    let mut i = 0usize;
    while i < segments.len() {
        acc = step_durability_segment(acc, &mut frac, &segments[i])?;
        i += 1;
    }
    let Ok((final_int, frac_num, frac_den)) = finalize_exact_frac(frac, acc.royalty_int_pos) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    acc.royalty_int_pos = final_int;
    Ok((acc, frac_num, frac_den))
}

/// Subtract a non-negative `u128` charge from a signed `RationalI128`.
#[allow(clippy::question_mark)]
fn sub_rational_i128_u128(r: RationalI128, charge: u128) -> Option<RationalI128> {
    if r.den == 0 {
        return None;
    }
    let charge_scaled = mul_u128_wide(charge, r.den);
    let r_mag = abs_i128_to_u128(r.num);
    let (pos, neg) = if r.num >= 0 {
        (U256 { hi: 0, lo: r_mag }, charge_scaled)
    } else {
        let Some(neg_sum) = add_u256(U256 { hi: 0, lo: r_mag }, charge_scaled) else {
            return None;
        };
        (U256 { hi: 0, lo: 0 }, neg_sum)
    };
    let Some((num, den)) = reduce_signed_u256_over_u128(pos, neg, r.den) else {
        return None;
    };
    Some(RationalI128 { num, den })
}

/// Compute reported and permanent senior fixed-charge coverages when senior
/// fixed charges are strictly positive.
fn compute_senior_coverages(
    total_reported_profit: i128,
    permanent_post_royalty_profit: RationalI128,
    senior_fixed_charges: u128,
) -> Result<(Option<RationalI128>, Option<RationalI128>), SegmentDurabilityKernelError> {
    if senior_fixed_charges == 0 {
        return Ok((None, None));
    }
    let Ok(rep_cov) = reduce_rational_i128(total_reported_profit, senior_fixed_charges) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let Some(perm_cov) =
        div_rational_i128_by_u128(permanent_post_royalty_profit, senior_fixed_charges)
    else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    Ok((Some(rep_cov), Some(perm_cov)))
}

/// Narrow finalized `(royalty_int_pos, drag_frac_num, drag_frac_den)` to
/// reduced `RationalU128`.
fn finalize_royalty_drag(
    royalty_int_pos: U256,
    drag_frac_num: u128,
    drag_frac_den: u128,
) -> Result<RationalU128, SegmentDurabilityKernelError> {
    let Some(drag_int_u128) = sub_u256_to_u128(royalty_int_pos, U256 { hi: 0, lo: 0 }) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let Some(drag_scaled) = drag_int_u128.checked_mul(drag_frac_den) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let Some(drag_total_num) = drag_scaled.checked_add(drag_frac_num) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let Ok(total_royalty_drag) = reduce_rational_u128(drag_total_num, drag_frac_den) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    Ok(total_royalty_drag)
}

/// Finalize Ch. 38 durability ratios, coverage, common balance, EPS, and trap flag.
fn finalize_durability_audit(
    segment_count: usize,
    input: KernelSegmentDurabilityInput,
    acc: DurabilityAcc,
    drag_frac_num: u128,
    drag_frac_den: u128,
) -> Result<KernelSegmentDurabilityAudit, SegmentDurabilityKernelError> {
    let Some(total_reported_profit) = acc_to_i128(acc.reported_acc) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let Some(permanent_pre_royalty_profit) = acc_to_i128(acc.perm_pre_acc) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let total_royalty_drag =
        finalize_royalty_drag(acc.royalty_int_pos, drag_frac_num, drag_frac_den)?;
    let Some(permanent_post_royalty_profit) =
        sub_i128_rational_u128(permanent_pre_royalty_profit, total_royalty_drag)
    else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let Some(exp_pos) = add_u256(acc.reported_acc.pos, acc.perm_pre_acc.neg) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let Some(exp_neg) = add_u256(acc.reported_acc.neg, acc.perm_pre_acc.pos) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let Some(expiring_and_capped_profit) = acc_to_i128(SignedAcc256 {
        pos: exp_pos,
        neg: exp_neg,
    }) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let permanent_profit_share = if total_reported_profit > 0 {
        let Some(share) = div_rational_i128_by_u128(
            permanent_post_royalty_profit,
            abs_i128_to_u128(total_reported_profit),
        ) else {
            return Err(SegmentDurabilityKernelError::Overflow);
        };
        Some(share)
    } else {
        None
    };
    let (reported_senior_coverage, permanent_senior_coverage) = compute_senior_coverages(
        total_reported_profit,
        permanent_post_royalty_profit,
        input.senior_fixed_charges,
    )?;
    let Some(rep_bal_neg) = add_u256(
        acc.reported_acc.neg,
        U256 {
            hi: 0,
            lo: input.senior_fixed_charges,
        },
    ) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let Some(reported_common_balance) = acc_to_i128(SignedAcc256 {
        pos: acc.reported_acc.pos,
        neg: rep_bal_neg,
    }) else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let Some(permanent_common_balance) =
        sub_rational_i128_u128(permanent_post_royalty_profit, input.senior_fixed_charges)
    else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let Ok(reported_common_eps) =
        reduce_rational_i128(reported_common_balance, input.common_shares)
    else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let Some(permanent_common_eps) =
        div_rational_i128_by_u128(permanent_common_balance, input.common_shares)
    else {
        return Err(SegmentDurabilityKernelError::Overflow);
    };
    let permanent_deficit_masked_by_expiring =
        reported_common_balance >= 0 && permanent_common_balance.num < 0;
    Ok(KernelSegmentDurabilityAudit {
        segment_count,
        permanent_segment_count: acc.permanent_count,
        expiring_or_nonrecurring_count: acc.expiring_count,
        total_reported_profit,
        permanent_pre_royalty_profit,
        expiring_and_capped_profit,
        permanent_post_royalty_profit,
        total_royalty_drag,
        total_finite_runoff_profit: acc.finite_runoff,
        permanent_profit_share,
        reported_senior_coverage,
        permanent_senior_coverage,
        reported_common_balance,
        permanent_common_balance,
        reported_common_eps,
        permanent_common_eps,
        permanent_deficit_masked_by_expiring,
    })
}

/// Evaluate Ch. 38 segmented earning-power durability, contractual royalty
/// drag, contractual profit ceilings, and finite-life run-off across
/// `1..=MAX_DURABILITY_SEGMENTS` segments.
pub fn evaluate_segment_durability(
    input: KernelSegmentDurabilityInput,
    segments: &[KernelOperatingSegment],
) -> Result<KernelSegmentDurabilityAudit, SegmentDurabilityKernelError> {
    if segments.is_empty() {
        return Err(SegmentDurabilityKernelError::EmptySegments);
    }
    if segments.len() > MAX_DURABILITY_SEGMENTS {
        return Err(SegmentDurabilityKernelError::TooManySegments);
    }
    if input.common_shares == 0 {
        return Err(SegmentDurabilityKernelError::ZeroCommonShares);
    }
    validate_segments(segments)?;
    let (acc, drag_frac_num, drag_frac_den) = accumulate_durability_segments(segments)?;
    finalize_durability_audit(segments.len(), input, acc, drag_frac_num, drag_frac_den)
}
