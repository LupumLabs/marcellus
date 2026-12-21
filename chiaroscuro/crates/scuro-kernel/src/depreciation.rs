//! Multi-period depreciation normalization and plant write-down artifice audit
//! (Graham and Dodd, *Security Analysis*, Ch. 34, pp. 453-471: American
//! Locomotive surplus write-down artifice and Hall Printing surplus-charged
//! depreciation bypass).

use crate::antidilution::RationalU128;
use crate::participating::scale_u128_by_ratio;
use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256_u128,
    cmp_u256, gcd_u128, mul_u128_wide, negate_u128_to_i128, sub_u256_to_u128,
    u128_to_non_negative_i128,
};

/// Maximum number of periods admitted in one depreciation normalization audit.
pub const MAX_DEPRECIATION_PERIODS: usize = 256;

/// Single-period plant base and depreciation input in common integer units.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDepreciationPeriod {
    /// Net income reported for the period.
    pub reported_earnings: i128,
    /// Original historical-cost depreciable plant base prior to surplus
    /// mark-downs.
    pub gross_plant_original_cost: u128,
    /// Cumulative plant write-down charged to surplus (`<= gross_plant_original_cost`).
    pub surplus_plant_writedown: u128,
    /// Depreciation actually charged against the income account.
    pub reported_income_depreciation: u128,
    /// Depreciation charged directly against capital surplus instead of income
    /// (Hall Printing artifice, Ch. 34, p. 456).
    pub surplus_charged_depreciation: u128,
}

/// Multi-period depreciation normalization and three-way distortion audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDepreciationAudit {
    pub period_count: usize,
    pub normalized_rate_num: u128,
    pub normalized_rate_den: u128,
    pub total_reported_earnings: i128,
    pub total_gross_plant_original_cost: u128,
    pub total_surplus_plant_writedown: u128,
    pub total_carrying_plant_base: u128,
    pub total_reported_income_depreciation: u128,
    pub total_surplus_charged_depreciation: u128,
    /// Exact rational `total_gross_plant_original_cost * rate_num / rate_den`.
    pub total_normalized_depreciation: RationalU128,
    /// Exact rational depreciation avoided via surplus plant write-downs:
    /// `total_surplus_plant_writedown * rate_num / rate_den`.
    pub total_writedown_relief: RationalU128,
    /// Exact rational residual rate deficiency on carrying plant base:
    /// `total_carrying_plant_base * rate_num / rate_den - (reported_income + surplus_charged)`.
    pub total_residual_rate_deficiency: RationalI128,
    /// Total earnings overstatement from under-depreciation and surplus bypass:
    /// `total_normalized_depreciation - total_reported_income_depreciation`.
    pub total_earnings_overstatement: RationalI128,
    /// Normalized earnings `total_reported_earnings - total_earnings_overstatement`.
    pub total_normalized_earnings: RationalI128,
    pub any_writedown_artifice: bool,
    pub any_surplus_depreciation_bypass: bool,
}

/// Rejection reasons for [`evaluate_depreciation_normalization`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DepreciationKernelError {
    EmptyPeriods,
    TooManyPeriods,
    InvalidNormalizedRate,
    WritedownExceedsOriginalCost(usize),
    Overflow,
}

/// Exact 256-bit unsigned difference `lhs - rhs` as `(is_neg, mag)`.
/// Always succeeds because `U256` differences never overflow `U256`.
fn diff_u256_signed(lhs: U256, rhs: U256) -> (bool, U256) {
    match cmp_u256(lhs, rhs) {
        RatioOrdering::Equal => (false, U256 { hi: 0, lo: 0 }),
        RatioOrdering::Greater => {
            if lhs.lo >= rhs.lo {
                (
                    false,
                    U256 {
                        hi: lhs.hi - rhs.hi,
                        lo: lhs.lo - rhs.lo,
                    },
                )
            } else {
                let tail = u128::MAX - rhs.lo;
                (
                    false,
                    U256 {
                        hi: lhs.hi - rhs.hi - 1,
                        lo: tail + lhs.lo + 1,
                    },
                )
            }
        }
        RatioOrdering::Less => {
            if rhs.lo >= lhs.lo {
                (
                    true,
                    U256 {
                        hi: rhs.hi - lhs.hi,
                        lo: rhs.lo - lhs.lo,
                    },
                )
            } else {
                let tail = u128::MAX - lhs.lo;
                (
                    true,
                    U256 {
                        hi: rhs.hi - lhs.hi - 1,
                        lo: tail + rhs.lo + 1,
                    },
                )
            }
        }
    }
}

/// Narrow a signed `U256` difference `(is_neg, lhs - rhs)` divided by `den > 0`
/// into a reduced `RationalI128`.
fn signed_u256_diff_to_rational(
    lhs_neg: bool,
    lhs: U256,
    rhs_neg: bool,
    rhs: U256,
    den: u128,
) -> Result<RationalI128, DepreciationKernelError> {
    if den == 0 {
        return Err(DepreciationKernelError::InvalidNormalizedRate);
    }
    if lhs_neg == rhs_neg {
        // Same sign: sum magnitudes. If hi != 0 after adding, then magnitude >= 2^128.
        // Wait: even if total >= 2^128, gcd(total, den) could cancel when den > 1?
        // In our callers, lhs comes from (b_red * rn - sub1 * d_red) where
        // gcd(b_red * rn, d_red) == 1, so gcd(total, d_red) == 1 whenever
        // rhs is a multiple of d_red; thus total >= 2^128 cannot fit in i128.
        let Some(after_lo) = add_u256_u128(lhs, rhs.lo) else {
            return Err(DepreciationKernelError::Overflow);
        };
        let Some(sum_hi) = after_lo.hi.checked_add(rhs.hi) else {
            return Err(DepreciationKernelError::Overflow);
        };
        if sum_hi != 0 {
            return Err(DepreciationKernelError::Overflow);
        }
        let mag = after_lo.lo;
        if mag == 0 {
            return Ok(RationalI128 { num: 0, den: 1 });
        }
        let g = gcd_u128(mag, den);
        let num_mag = mag / g;
        let den_out = den / g;
        if lhs_neg {
            let Some(num) = negate_u128_to_i128(num_mag) else {
                return Err(DepreciationKernelError::Overflow);
            };
            Ok(RationalI128 { num, den: den_out })
        } else {
            let Some(num) = u128_to_non_negative_i128(num_mag) else {
                return Err(DepreciationKernelError::Overflow);
            };
            Ok(RationalI128 { num, den: den_out })
        }
    } else {
        // Opposite signs: compute exact difference before narrowing to u128.
        match cmp_u256(lhs, rhs) {
            RatioOrdering::Equal => Ok(RationalI128 { num: 0, den: 1 }),
            RatioOrdering::Greater => {
                let Some(diff) = sub_u256_to_u128(lhs, rhs) else {
                    return Err(DepreciationKernelError::Overflow);
                };
                let g = gcd_u128(diff, den);
                let num_mag = diff / g;
                let den_out = den / g;
                if lhs_neg {
                    let Some(num) = negate_u128_to_i128(num_mag) else {
                        return Err(DepreciationKernelError::Overflow);
                    };
                    Ok(RationalI128 { num, den: den_out })
                } else {
                    let Some(num) = u128_to_non_negative_i128(num_mag) else {
                        return Err(DepreciationKernelError::Overflow);
                    };
                    Ok(RationalI128 { num, den: den_out })
                }
            }
            RatioOrdering::Less => {
                let Some(diff) = sub_u256_to_u128(rhs, lhs) else {
                    return Err(DepreciationKernelError::Overflow);
                };
                let g = gcd_u128(diff, den);
                let num_mag = diff / g;
                let den_out = den / g;
                if rhs_neg {
                    let Some(num) = negate_u128_to_i128(num_mag) else {
                        return Err(DepreciationKernelError::Overflow);
                    };
                    Ok(RationalI128 { num, den: den_out })
                } else {
                    let Some(num) = u128_to_non_negative_i128(num_mag) else {
                        return Err(DepreciationKernelError::Overflow);
                    };
                    Ok(RationalI128 { num, den: den_out })
                }
            }
        }
    }
}

/// Exact reduced rational `(base * rate_num / rate_den) - sub1 - sub2`
/// computed via cross-cancellation and 256-bit signed cancellation so large
/// offsetting deductions (including `sub1 + sub2 > u128::MAX`) never trigger
/// false intermediate overflow.
pub fn scaled_u128_sub_two_u128(
    base: u128,
    rate_num: u128,
    rate_den: u128,
    sub1: u128,
    sub2: u128,
) -> Result<RationalI128, DepreciationKernelError> {
    if rate_den == 0 {
        return Err(DepreciationKernelError::InvalidNormalizedRate);
    }
    let g1 = gcd_u128(rate_num, rate_den);
    let rn = rate_num / g1;
    let rd = rate_den / g1;
    let g2 = gcd_u128(base, rd);
    let b_red = base / g2;
    let d_red = rd / g2;

    let scaled_base = mul_u128_wide(b_red, rn);
    let scaled_sub1 = mul_u128_wide(sub1, d_red);
    let scaled_sub2 = mul_u128_wide(sub2, d_red);

    // Cancel scaled_base against scaled_sub1 first in exact U256, then
    // subtract scaled_sub2 before narrowing.
    let (neg_1, mag_1) = diff_u256_signed(scaled_base, scaled_sub1);
    signed_u256_diff_to_rational(neg_1, mag_1, true, scaled_sub2, d_red)
}

/// Exact reduced rational `(reported_earnings + reported_dep) - base * (rate_num / rate_den)`
/// keeping intermediate sums in 256-bit arithmetic until `reported_dep` cancels
/// against normalized depreciation.
pub fn normalized_earnings_rational(
    reported_earnings: i128,
    reported_dep: u128,
    base: u128,
    rate_num: u128,
    rate_den: u128,
) -> Result<RationalI128, DepreciationKernelError> {
    if rate_den == 0 {
        return Err(DepreciationKernelError::InvalidNormalizedRate);
    }
    let g1 = gcd_u128(rate_num, rate_den);
    let rn = rate_num / g1;
    let rd = rate_den / g1;
    let g2 = gcd_u128(base, rd);
    let b_red = base / g2;
    let d_red = rd / g2;

    let rep_dep_scaled = mul_u128_wide(reported_dep, d_red);
    let norm_dep_scaled = mul_u128_wide(b_red, rn);
    let (dep_neg, dep_mag) = diff_u256_signed(rep_dep_scaled, norm_dep_scaled);

    let earn_mag = abs_i128_to_u128(reported_earnings);
    let earn_scaled = mul_u128_wide(earn_mag, d_red);
    let earn_neg = reported_earnings < 0;

    signed_u256_diff_to_rational(dep_neg, dep_mag, earn_neg, earn_scaled, d_red)
}

#[derive(Debug, Clone, Copy)]
struct DepreciationLoopState {
    reported_acc: SignedAcc256,
    total_gross_plant: u128,
    total_writedown: u128,
    total_reported_dep: u128,
    total_surplus_dep: u128,
}

fn step_depreciation_state(
    state: &DepreciationLoopState,
    period: KernelDepreciationPeriod,
    idx: usize,
) -> Result<DepreciationLoopState, DepreciationKernelError> {
    if period.surplus_plant_writedown > period.gross_plant_original_cost {
        return Err(DepreciationKernelError::WritedownExceedsOriginalCost(idx));
    }
    let Some(reported_acc) = acc_add_i128(state.reported_acc, period.reported_earnings) else {
        return Err(DepreciationKernelError::Overflow);
    };
    let Some(total_gross_plant) = state
        .total_gross_plant
        .checked_add(period.gross_plant_original_cost)
    else {
        return Err(DepreciationKernelError::Overflow);
    };
    let Some(total_writedown) = state
        .total_writedown
        .checked_add(period.surplus_plant_writedown)
    else {
        return Err(DepreciationKernelError::Overflow);
    };
    let Some(total_reported_dep) = state
        .total_reported_dep
        .checked_add(period.reported_income_depreciation)
    else {
        return Err(DepreciationKernelError::Overflow);
    };
    let Some(total_surplus_dep) = state
        .total_surplus_dep
        .checked_add(period.surplus_charged_depreciation)
    else {
        return Err(DepreciationKernelError::Overflow);
    };

    Ok(DepreciationLoopState {
        reported_acc,
        total_gross_plant,
        total_writedown,
        total_reported_dep,
        total_surplus_dep,
    })
}

fn accumulate_depreciation_periods(
    periods: &[KernelDepreciationPeriod],
) -> Result<DepreciationLoopState, DepreciationKernelError> {
    let mut state = DepreciationLoopState {
        reported_acc: SignedAcc256::ZERO,
        total_gross_plant: 0,
        total_writedown: 0,
        total_reported_dep: 0,
        total_surplus_dep: 0,
    };
    let mut idx: usize = 0;
    while idx < periods.len() {
        let next_state = step_depreciation_state(&state, periods[idx], idx)?;
        state = next_state;
        idx += 1;
    }
    Ok(state)
}

/// Evaluate multi-period straight-line depreciation normalization and decompose
/// earnings overstatement into surplus write-down relief, surplus-charged
/// depreciation bypass, and residual rate deficiency on carrying plant base.
pub fn evaluate_depreciation_normalization(
    periods: &[KernelDepreciationPeriod],
    normalized_rate_num: u128,
    normalized_rate_den: u128,
) -> Result<KernelDepreciationAudit, DepreciationKernelError> {
    if periods.is_empty() {
        return Err(DepreciationKernelError::EmptyPeriods);
    }
    if periods.len() > MAX_DEPRECIATION_PERIODS {
        return Err(DepreciationKernelError::TooManyPeriods);
    }
    if normalized_rate_num == 0
        || normalized_rate_den == 0
        || normalized_rate_num > normalized_rate_den
    {
        return Err(DepreciationKernelError::InvalidNormalizedRate);
    }

    let state = accumulate_depreciation_periods(periods)?;

    let Some(total_reported_earnings) = acc_to_i128(state.reported_acc) else {
        return Err(DepreciationKernelError::Overflow);
    };
    let total_carrying_plant_base = state.total_gross_plant - state.total_writedown;

    let Ok(total_normalized_depreciation) = scale_u128_by_ratio(
        state.total_gross_plant,
        normalized_rate_num,
        normalized_rate_den,
    ) else {
        return Err(DepreciationKernelError::Overflow);
    };
    let Ok(total_writedown_relief) = scale_u128_by_ratio(
        state.total_writedown,
        normalized_rate_num,
        normalized_rate_den,
    ) else {
        return Err(DepreciationKernelError::Overflow);
    };
    let total_residual_rate_deficiency = scaled_u128_sub_two_u128(
        total_carrying_plant_base,
        normalized_rate_num,
        normalized_rate_den,
        state.total_reported_dep,
        state.total_surplus_dep,
    )?;
    let total_earnings_overstatement = scaled_u128_sub_two_u128(
        state.total_gross_plant,
        normalized_rate_num,
        normalized_rate_den,
        state.total_reported_dep,
        0,
    )?;
    let total_normalized_earnings = normalized_earnings_rational(
        total_reported_earnings,
        state.total_reported_dep,
        state.total_gross_plant,
        normalized_rate_num,
        normalized_rate_den,
    )?;

    Ok(KernelDepreciationAudit {
        period_count: periods.len(),
        normalized_rate_num,
        normalized_rate_den,
        total_reported_earnings,
        total_gross_plant_original_cost: state.total_gross_plant,
        total_surplus_plant_writedown: state.total_writedown,
        total_carrying_plant_base,
        total_reported_income_depreciation: state.total_reported_dep,
        total_surplus_charged_depreciation: state.total_surplus_dep,
        total_normalized_depreciation,
        total_writedown_relief,
        total_residual_rate_deficiency,
        total_earnings_overstatement,
        total_normalized_earnings,
        any_writedown_artifice: state.total_writedown > 0,
        any_surplus_depreciation_bypass: state.total_surplus_dep > 0,
    })
}
