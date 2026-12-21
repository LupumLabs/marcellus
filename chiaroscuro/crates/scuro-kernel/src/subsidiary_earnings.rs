//! Unconsolidated subsidiary true-earning-power reconciliation (Graham and
//! Dodd, *Security Analysis*, Ch. 33, pp. 441-452: Tobacco Products, Erie
//! Railroad, Northern Pacific, and Western Pacific).

use alloc::vec::Vec;

use crate::wide::{
    abs_i128_to_u128, checked_sub_i128_u128, gcd_u128, negate_u128_to_i128,
    u128_to_non_negative_i128,
};

/// Maximum number of unconsolidated subsidiaries in one reconciliation.
pub const MAX_UNCONSOLIDATED_SUBSIDIARIES: usize = 16;

/// Exact reduced signed rational `num / den` with `den > 0`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct RationalI128 {
    pub num: i128,
    pub den: u128,
}

/// Input specification for one non-consolidated subsidiary holding.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelSubsidiaryHolding {
    /// Numerator of parent's ownership fraction (`0 < ownership_num <= ownership_den`).
    pub ownership_num: u128,
    /// Denominator of parent's ownership fraction (`ownership_den > 0`).
    pub ownership_den: u128,
    /// Subsidiary's net earnings or loss for the period (common-scale signed units).
    pub subsidiary_earnings: i128,
    /// Cash dividends received by the parent and already booked into parent
    /// reported earnings (non-negative common-scale units).
    pub dividends_received_by_parent: u128,
}

/// Per-subsidiary economic share and undistributed distortion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelSubsidiaryAdjustment {
    /// Parent's proportionate share `(ownership_num / ownership_den) * subsidiary_earnings`.
    pub proportionate_share: RationalI128,
    /// Full distortion `proportionate_share - dividends_received_by_parent`.
    /// Negative indicates parent overstatement (surplus-drain dividends);
    /// positive indicates parent understatement (retained subsidiary earnings).
    pub undistributed_distortion: RationalI128,
    /// Abandonable-subsidiary distortion `max(0, proportionate_share) - dividends_received_by_parent`
    /// (Graham and Dodd, Ch. 33, p. 449).
    pub abandonable_distortion: RationalI128,
}

/// Consolidated true-earning-power reconciliation across all unconsolidated
/// subsidiaries.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelSubsidiaryReconciliation {
    pub parent_reported_earnings: i128,
    /// Total distortion across all holdings under full proportionate consolidation.
    pub total_full_distortion: RationalI128,
    /// Parent earnings adjusted for full proportionate share of all subsidiaries.
    pub full_consolidated_earnings: RationalI128,
    /// Total distortion when subsidiary losses are capped at zero (abandonable
    /// non-essential subsidiary bound, Ch. 33, p. 449).
    pub total_abandonable_distortion: RationalI128,
    /// Parent earnings under the abandonable-subsidiary loss cap.
    pub abandonable_loss_capped_earnings: RationalI128,
    pub holdings: Vec<KernelSubsidiaryAdjustment>,
}

/// Rejection reasons for [`evaluate_unconsolidated_subsidiaries`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SubsidiaryKernelError {
    TooManyHoldings,
    InvalidOwnership(usize),
    ZeroDenominator,
    Overflow,
}

/// Reduce a signed rational `num / den` to lowest terms with strictly positive
/// denominator (`den > 0`, `gcd(|num|, den) == 1`).
pub fn reduce_rational_i128(num: i128, den: u128) -> Result<RationalI128, SubsidiaryKernelError> {
    if den == 0 {
        return Err(SubsidiaryKernelError::ZeroDenominator);
    }
    if num == 0 {
        return Ok(RationalI128 { num: 0, den: 1 });
    }
    let mag = abs_i128_to_u128(num);
    let g = gcd_u128(mag, den);
    let red_mag = mag / g;
    let red_den = den / g;
    if num >= 0 {
        let Some(pos) = u128_to_non_negative_i128(red_mag) else {
            return Err(SubsidiaryKernelError::Overflow);
        };
        Ok(RationalI128 {
            num: pos,
            den: red_den,
        })
    } else {
        let Some(neg) = negate_u128_to_i128(red_mag) else {
            return Err(SubsidiaryKernelError::Overflow);
        };
        Ok(RationalI128 {
            num: neg,
            den: red_den,
        })
    }
}

/// Exact addition of two signed rationals with zero fast paths, LCM
/// cross-cancellation, and lowest-terms reduction.
pub fn add_rational_i128(
    a: RationalI128,
    b: RationalI128,
) -> Result<RationalI128, SubsidiaryKernelError> {
    if a.den == 0 || b.den == 0 {
        return Err(SubsidiaryKernelError::ZeroDenominator);
    }
    if a.num == 0 {
        return reduce_rational_i128(b.num, b.den);
    }
    if b.num == 0 {
        return reduce_rational_i128(a.num, a.den);
    }
    let g = gcd_u128(a.den, b.den);
    let b_scale = b.den / g;
    let a_scale = a.den / g;
    let Some(common_den) = a.den.checked_mul(b_scale) else {
        return Err(SubsidiaryKernelError::Overflow);
    };
    let Some(b_scale_i) = u128_to_non_negative_i128(b_scale) else {
        return Err(SubsidiaryKernelError::Overflow);
    };
    let Some(a_scale_i) = u128_to_non_negative_i128(a_scale) else {
        return Err(SubsidiaryKernelError::Overflow);
    };
    let Some(lhs) = a.num.checked_mul(b_scale_i) else {
        return Err(SubsidiaryKernelError::Overflow);
    };
    let Some(rhs) = b.num.checked_mul(a_scale_i) else {
        return Err(SubsidiaryKernelError::Overflow);
    };
    let Some(sum_num) = lhs.checked_add(rhs) else {
        return Err(SubsidiaryKernelError::Overflow);
    };
    reduce_rational_i128(sum_num, common_den)
}

/// Reconcile parent reported earnings against proportionate economic share of
/// non-consolidated subsidiaries under both full consolidation and the
/// abandonable-subsidiary loss-cap bound.
///
/// Reduces each ownership fraction and cancels common factors with subsidiary
/// earnings magnitude before multiplying so equivalent ownership fractions
/// (such as `2/2` and `1/1`) behave identically without spurious overflow.
pub fn evaluate_unconsolidated_subsidiaries(
    parent_reported_earnings: i128,
    holdings: &[KernelSubsidiaryHolding],
) -> Result<KernelSubsidiaryReconciliation, SubsidiaryKernelError> {
    if holdings.len() > MAX_UNCONSOLIDATED_SUBSIDIARIES {
        return Err(SubsidiaryKernelError::TooManyHoldings);
    }

    let mut total_full = RationalI128 { num: 0, den: 1 };
    let mut total_aband = RationalI128 { num: 0, den: 1 };
    let mut out_holdings: Vec<KernelSubsidiaryAdjustment> = Vec::new();

    let mut idx = 0usize;
    while idx < holdings.len() {
        let h = holdings[idx];
        if h.ownership_den == 0 || h.ownership_num == 0 || h.ownership_num > h.ownership_den {
            return Err(SubsidiaryKernelError::InvalidOwnership(idx));
        }

        // Reduce ownership fraction first, then cancel common factors between
        // earnings magnitude and the reduced ownership denominator.
        let g_own = gcd_u128(h.ownership_num, h.ownership_den);
        let own_num = h.ownership_num / g_own;
        let own_den = h.ownership_den / g_own;

        let earn_mag = abs_i128_to_u128(h.subsidiary_earnings);
        let proportionate_share = if earn_mag == 0 {
            RationalI128 { num: 0, den: 1 }
        } else {
            let g_earn = gcd_u128(earn_mag, own_den);
            let earn_red = earn_mag / g_earn;
            let share_den = own_den / g_earn;
            let Some(share_mag) = earn_red.checked_mul(own_num) else {
                return Err(SubsidiaryKernelError::Overflow);
            };
            let share_num = if h.subsidiary_earnings >= 0 {
                let Some(pos) = u128_to_non_negative_i128(share_mag) else {
                    return Err(SubsidiaryKernelError::Overflow);
                };
                pos
            } else {
                let Some(neg) = negate_u128_to_i128(share_mag) else {
                    return Err(SubsidiaryKernelError::Overflow);
                };
                neg
            };
            RationalI128 {
                num: share_num,
                den: share_den,
            }
        };

        let Some(div_scaled) = h
            .dividends_received_by_parent
            .checked_mul(proportionate_share.den)
        else {
            return Err(SubsidiaryKernelError::Overflow);
        };
        let Some(full_dist_num) = checked_sub_i128_u128(proportionate_share.num, div_scaled) else {
            return Err(SubsidiaryKernelError::Overflow);
        };
        let undistributed_distortion =
            reduce_rational_i128(full_dist_num, proportionate_share.den)?;

        let abandonable_distortion = if proportionate_share.num >= 0 {
            undistributed_distortion
        } else {
            let Some(neg_div) = negate_u128_to_i128(h.dividends_received_by_parent) else {
                return Err(SubsidiaryKernelError::Overflow);
            };
            RationalI128 {
                num: neg_div,
                den: 1,
            }
        };

        total_full = add_rational_i128(total_full, undistributed_distortion)?;
        total_aband = add_rational_i128(total_aband, abandonable_distortion)?;

        out_holdings.push(KernelSubsidiaryAdjustment {
            proportionate_share,
            undistributed_distortion,
            abandonable_distortion,
        });
        idx += 1;
    }

    let parent_rat = RationalI128 {
        num: parent_reported_earnings,
        den: 1,
    };
    let full_consolidated_earnings = add_rational_i128(parent_rat, total_full)?;
    let abandonable_loss_capped_earnings = add_rational_i128(parent_rat, total_aband)?;

    Ok(KernelSubsidiaryReconciliation {
        parent_reported_earnings,
        total_full_distortion: total_full,
        full_consolidated_earnings,
        total_abandonable_distortion: total_aband,
        abandonable_loss_capped_earnings,
        holdings: out_holdings,
    })
}
