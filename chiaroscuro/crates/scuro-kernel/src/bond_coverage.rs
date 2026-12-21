//! Multi-period fixed-charge coverage, pro-forma debt-growth audit, and
//! Graham and Dodd margin-of-safety kernel (*Security Analysis*, Ch. 8 and
//! Ch. 15, pp. 179-185, 192-198; Ch. 37, pp. 472-481).

use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::waterfall::{KernelCoverageOutcome, classify_coverage};
use crate::wide::{
    RatioOrdering, SignedAcc256, acc_add_i128, acc_to_i128, checked_sub_u128_to_i128,
    cmp_u128_ratio, gcd_u128, non_negative_i128_to_u128,
};

/// Maximum number of annual periods admitted in one multi-year coverage audit.
pub const MAX_COVERAGE_PERIODS: usize = 32;

/// Single-period earnings and historical fixed charges in common-scale units.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCoveragePeriod {
    pub earnings_before_charges: i128,
    pub fixed_charges: u128,
}

/// Exact margin of safety `(E - C) / E` when `E > 0`, or qualitative
/// [`KernelMarginOfSafety::NonPositiveEarnings`] when `E <= 0` (preventing
/// sign-inverted deficit ratios per Ch. 37, pp. 480-481).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelMarginOfSafety {
    PositiveEarnings(RationalI128),
    NonPositiveEarnings { earnings: i128, charges: u128 },
}

/// Multi-year historical and pro-forma current-charge coverage audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelMultiYearCoverageAudit {
    pub period_count: usize,
    pub total_earnings: i128,
    pub total_historical_charges: u128,
    pub current_fixed_charges: u128,
    pub total_pro_forma_charges: u128,
    pub deficit_period_count: usize,
    pub min_earnings: i128,
    pub min_earnings_period_index: usize,
    pub historical_average_coverage: KernelCoverageOutcome,
    pub historical_min_year_coverage: KernelCoverageOutcome,
    pub historical_min_year_index: usize,
    pub historical_max_year_coverage: KernelCoverageOutcome,
    pub historical_max_year_index: usize,
    pub pro_forma_average_coverage: KernelCoverageOutcome,
    pub pro_forma_min_year_coverage: KernelCoverageOutcome,
    pub historical_margin_of_safety: KernelMarginOfSafety,
    pub pro_forma_margin_of_safety: KernelMarginOfSafety,
}

/// Rejection reasons for [`evaluate_multi_year_coverage`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BondCoverageKernelError {
    EmptyPeriods,
    TooManyPeriods,
    Overflow,
}

/// Compute exact margin of safety `(earnings - charges) / earnings` when
/// `earnings > 0`, or [`KernelMarginOfSafety::NonPositiveEarnings`] otherwise.
pub fn compute_margin_of_safety(
    earnings: i128,
    charges: u128,
) -> Result<KernelMarginOfSafety, BondCoverageKernelError> {
    if earnings <= 0 {
        return Ok(KernelMarginOfSafety::NonPositiveEarnings { earnings, charges });
    }
    let Some(e_u) = non_negative_i128_to_u128(earnings) else {
        return Err(BondCoverageKernelError::Overflow);
    };
    let g = gcd_u128(e_u, charges);
    let e_red = e_u / g;
    let c_red = charges / g;
    let Some(numerator) = checked_sub_u128_to_i128(e_red, c_red) else {
        return Err(BondCoverageKernelError::Overflow);
    };
    let Ok(ratio) = reduce_rational_i128(numerator, e_red) else {
        return Err(BondCoverageKernelError::Overflow);
    };
    Ok(KernelMarginOfSafety::PositiveEarnings(ratio))
}

fn coverage_rank(c: KernelCoverageOutcome) -> u8 {
    match c {
        KernelCoverageOutcome::OperatingDeficit { .. } => 0,
        KernelCoverageOutcome::NoPriorCharges { earnings } => {
            if earnings < 0 {
                1
            } else {
                3
            }
        }
        KernelCoverageOutcome::NonNegativeEarnings { .. } => 2,
    }
}

/// Strict order on [`KernelCoverageOutcome`]:
/// `OperatingDeficit` < negative `NoPriorCharges` < `NonNegativeEarnings` (by
/// exact rational comparison) < non-negative `NoPriorCharges`.
pub fn coverage_outcome_lt(a: KernelCoverageOutcome, b: KernelCoverageOutcome) -> bool {
    let ra = coverage_rank(a);
    let rb = coverage_rank(b);
    if ra != rb {
        return ra < rb;
    }
    match (a, b) {
        (
            KernelCoverageOutcome::OperatingDeficit { shortfall: sa, .. },
            KernelCoverageOutcome::OperatingDeficit { shortfall: sb, .. },
        ) => sa > sb,
        (
            KernelCoverageOutcome::NoPriorCharges { earnings: ea },
            KernelCoverageOutcome::NoPriorCharges { earnings: eb },
        ) => ea < eb,
        (
            KernelCoverageOutcome::NonNegativeEarnings {
                earnings: ea,
                cumulative_charges: ca,
            },
            KernelCoverageOutcome::NonNegativeEarnings {
                earnings: eb,
                cumulative_charges: cb,
            },
        ) => matches!(cmp_u128_ratio(ea, ca, eb, cb), RatioOrdering::Less),
        _ => false,
    }
}

struct CoverageLoopState {
    earnings_acc: SignedAcc256,
    total_historical_charges: u128,
    total_pro_forma_charges: u128,
    deficit_period_count: usize,
    min_earnings: i128,
    min_earnings_period_index: usize,
    min_cov: KernelCoverageOutcome,
    min_cov_index: usize,
    max_cov: KernelCoverageOutcome,
    max_cov_index: usize,
}

fn step_coverage_state(
    state: &CoverageLoopState,
    period: KernelCoveragePeriod,
    idx: usize,
    current_fixed_charges: u128,
) -> Result<CoverageLoopState, BondCoverageKernelError> {
    let Some(earnings_acc) = acc_add_i128(state.earnings_acc, period.earnings_before_charges)
    else {
        return Err(BondCoverageKernelError::Overflow);
    };
    let Some(total_historical_charges) = state
        .total_historical_charges
        .checked_add(period.fixed_charges)
    else {
        return Err(BondCoverageKernelError::Overflow);
    };
    let Some(total_pro_forma_charges) = state
        .total_pro_forma_charges
        .checked_add(current_fixed_charges)
    else {
        return Err(BondCoverageKernelError::Overflow);
    };
    let Ok(cov) = classify_coverage(period.earnings_before_charges, period.fixed_charges) else {
        return Err(BondCoverageKernelError::Overflow);
    };

    let deficit_period_count = if period.earnings_before_charges < 0 {
        let Some(next) = state.deficit_period_count.checked_add(1) else {
            return Err(BondCoverageKernelError::Overflow);
        };
        next
    } else {
        state.deficit_period_count
    };

    let (min_earnings, min_earnings_period_index) =
        if period.earnings_before_charges < state.min_earnings {
            (period.earnings_before_charges, idx)
        } else {
            (state.min_earnings, state.min_earnings_period_index)
        };

    let (min_cov, min_cov_index) = if coverage_outcome_lt(cov, state.min_cov) {
        (cov, idx)
    } else {
        (state.min_cov, state.min_cov_index)
    };

    let (max_cov, max_cov_index) = if coverage_outcome_lt(state.max_cov, cov) {
        (cov, idx)
    } else {
        (state.max_cov, state.max_cov_index)
    };

    Ok(CoverageLoopState {
        earnings_acc,
        total_historical_charges,
        total_pro_forma_charges,
        deficit_period_count,
        min_earnings,
        min_earnings_period_index,
        min_cov,
        min_cov_index,
        max_cov,
        max_cov_index,
    })
}

fn accumulate_coverage_periods(
    periods: &[KernelCoveragePeriod],
    current_fixed_charges: u128,
    first_earnings: i128,
    first_cov: KernelCoverageOutcome,
) -> Result<CoverageLoopState, BondCoverageKernelError> {
    let mut state = CoverageLoopState {
        earnings_acc: SignedAcc256::ZERO,
        total_historical_charges: 0,
        total_pro_forma_charges: 0,
        deficit_period_count: 0,
        min_earnings: first_earnings,
        min_earnings_period_index: 0,
        min_cov: first_cov,
        min_cov_index: 0,
        max_cov: first_cov,
        max_cov_index: 0,
    };

    let mut idx: usize = 0;
    while idx < periods.len() {
        let Ok(next_state) = step_coverage_state(&state, periods[idx], idx, current_fixed_charges)
        else {
            return Err(BondCoverageKernelError::Overflow);
        };
        state = next_state;
        idx += 1;
    }

    Ok(state)
}

/// Evaluate multi-year historical coverage, worst-year coverage, pro-forma
/// current-charge coverage, and exact margins of safety across `periods`.
pub fn evaluate_multi_year_coverage(
    periods: &[KernelCoveragePeriod],
    current_fixed_charges: u128,
) -> Result<KernelMultiYearCoverageAudit, BondCoverageKernelError> {
    if periods.is_empty() {
        return Err(BondCoverageKernelError::EmptyPeriods);
    }
    if periods.len() > MAX_COVERAGE_PERIODS {
        return Err(BondCoverageKernelError::TooManyPeriods);
    }

    let first = periods[0];
    let Ok(first_cov) = classify_coverage(first.earnings_before_charges, first.fixed_charges)
    else {
        return Err(BondCoverageKernelError::Overflow);
    };

    let Ok(state) = accumulate_coverage_periods(
        periods,
        current_fixed_charges,
        first.earnings_before_charges,
        first_cov,
    ) else {
        return Err(BondCoverageKernelError::Overflow);
    };

    let Some(total_earnings) = acc_to_i128(state.earnings_acc) else {
        return Err(BondCoverageKernelError::Overflow);
    };

    let period_count = periods.len();

    let Ok(historical_average_coverage) =
        classify_coverage(total_earnings, state.total_historical_charges)
    else {
        return Err(BondCoverageKernelError::Overflow);
    };
    let Ok(pro_forma_average_coverage) =
        classify_coverage(total_earnings, state.total_pro_forma_charges)
    else {
        return Err(BondCoverageKernelError::Overflow);
    };
    let Ok(pro_forma_min_year_coverage) =
        classify_coverage(state.min_earnings, current_fixed_charges)
    else {
        return Err(BondCoverageKernelError::Overflow);
    };

    let Ok(historical_margin_of_safety) =
        compute_margin_of_safety(total_earnings, state.total_historical_charges)
    else {
        return Err(BondCoverageKernelError::Overflow);
    };
    let Ok(pro_forma_margin_of_safety) =
        compute_margin_of_safety(total_earnings, state.total_pro_forma_charges)
    else {
        return Err(BondCoverageKernelError::Overflow);
    };

    Ok(KernelMultiYearCoverageAudit {
        period_count,
        total_earnings,
        total_historical_charges: state.total_historical_charges,
        current_fixed_charges,
        total_pro_forma_charges: state.total_pro_forma_charges,
        deficit_period_count: state.deficit_period_count,
        min_earnings: state.min_earnings,
        min_earnings_period_index: state.min_earnings_period_index,
        historical_average_coverage,
        historical_min_year_coverage: state.min_cov,
        historical_min_year_index: state.min_cov_index,
        historical_max_year_coverage: state.max_cov,
        historical_max_year_index: state.max_cov_index,
        pro_forma_average_coverage,
        pro_forma_min_year_coverage,
        historical_margin_of_safety,
        pro_forma_margin_of_safety,
    })
}
