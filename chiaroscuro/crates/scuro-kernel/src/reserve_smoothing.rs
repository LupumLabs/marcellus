//! Multi-period reserve-smoothing and extraordinary-item earnings
//! reconciliation (Graham and Dodd, *Security Analysis*, Ch. 32, pp. 424-434:
//! Wilson & Co. 1934, Swift & Co. 1933-1938, Goodyear & U.S. Rubber).

use alloc::vec::Vec;

use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256_u128,
    checked_sub_u128_to_i128, cmp_u256, sub_u256_to_u128,
};

/// Maximum number of periods admitted in one reserve-smoothing audit.
pub const MAX_RESERVE_PERIODS: usize = 256;

/// Single-period reserve roll-forward and reported-earnings input in common
/// integer monetary units.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelReservePeriod {
    /// Net income reported for the period.
    pub reported_earnings: i128,
    /// Provision charged against reported income to build the reserve.
    pub income_provision: u128,
    /// Appropriation transferred directly from surplus into the reserve
    /// (bypassing the income account; Wilson & Co., Ch. 32, p. 428).
    pub surplus_appropriation: u128,
    /// Realized economic loss absorbed by the reserve instead of hitting the
    /// income account.
    pub loss_charged_to_reserve: u128,
    /// Reserve balance released back into reported income.
    pub income_release: u128,
    /// Reserve balance released directly to surplus (bypassing the income
    /// account; Swift & Co., Ch. 32, p. 428).
    pub surplus_release: u128,
}

/// Evaluated single-period reserve balance and earnings distortion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelReservePeriodEval {
    pub opening_reserve: u128,
    pub ending_reserve: u128,
    /// `reported_earnings - true_economic_earnings =
    ///  loss_charged_to_reserve + income_release - income_provision`.
    /// Positive values indicate reported earnings were overstated; negative
    /// values indicate reported earnings were understated.
    pub earnings_distortion: i128,
    /// `reported_earnings - earnings_distortion`.
    pub true_economic_earnings: i128,
}

/// Multi-period reserve-smoothing reconciliation audit.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelReserveSmoothingAudit {
    pub period_count: usize,
    pub opening_reserve: u128,
    pub ending_reserve: u128,
    /// `ending_reserve - opening_reserve`.
    pub net_reserve_change: i128,
    pub total_reported_earnings: i128,
    pub total_true_economic_earnings: i128,
    /// `total_reported_earnings - total_true_economic_earnings`.
    pub cumulative_earnings_distortion: i128,
    pub total_income_provisions: u128,
    pub total_surplus_appropriations: u128,
    pub total_losses_charged_to_reserve: u128,
    pub total_income_releases: u128,
    pub total_surplus_releases: u128,
    /// `total_surplus_appropriations - total_surplus_releases`.
    pub net_surplus_pipeline: i128,
    pub max_abs_period_distortion: u128,
    pub max_abs_period_distortion_index: usize,
    pub periods: Vec<KernelReservePeriodEval>,
}

/// Rejection reasons for [`evaluate_reserve_smoothing`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ReserveSmoothingKernelError {
    EmptyPeriods,
    TooManyPeriods,
    NegativeReserveBalance(usize),
    Overflow,
}

#[derive(Debug, Clone, Copy)]
struct ReserveLoopState {
    current_reserve: u128,
    reported_acc: SignedAcc256,
    true_acc: SignedAcc256,
    distortion_acc: SignedAcc256,
    total_income_provisions: u128,
    total_surplus_appropriations: u128,
    total_losses_charged_to_reserve: u128,
    total_income_releases: u128,
    total_surplus_releases: u128,
    max_abs_period_distortion: u128,
    max_abs_period_distortion_index: usize,
}

fn eval_reserve_period(
    current_reserve: u128,
    period: KernelReservePeriod,
    idx: usize,
) -> Result<KernelReservePeriodEval, ReserveSmoothingKernelError> {
    // Exact 256-bit reserve balance roll-forward so large offsetting inflows
    // and outflows never trigger false intermediate u128 overflow.
    let zero_u256 = U256 { hi: 0, lo: 0 };
    let Some(inflow_0) = add_u256_u128(zero_u256, current_reserve) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(inflow_1) = add_u256_u128(inflow_0, period.income_provision) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(inflow) = add_u256_u128(inflow_1, period.surplus_appropriation) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };

    let Some(outflow_0) = add_u256_u128(zero_u256, period.loss_charged_to_reserve) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(outflow_1) = add_u256_u128(outflow_0, period.income_release) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(outflow) = add_u256_u128(outflow_1, period.surplus_release) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };

    if matches!(cmp_u256(inflow, outflow), RatioOrdering::Less) {
        return Err(ReserveSmoothingKernelError::NegativeReserveBalance(idx));
    }
    let Some(ending_reserve) = sub_u256_to_u128(inflow, outflow) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };

    // Period earnings distortion:
    //   loss_charged_to_reserve + income_release - income_provision.
    let Some(d_pos_0) = add_u256_u128(zero_u256, period.loss_charged_to_reserve) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(d_pos) = add_u256_u128(d_pos_0, period.income_release) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(d_neg) = add_u256_u128(zero_u256, period.income_provision) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(earnings_distortion) = acc_to_i128(SignedAcc256 {
        pos: d_pos,
        neg: d_neg,
    }) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };

    // Period true economic earnings:
    //   reported_earnings + income_provision - loss_charged_to_reserve - income_release.
    let Some(t_acc_0) = acc_add_i128(SignedAcc256::ZERO, period.reported_earnings) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(t_pos) = add_u256_u128(t_acc_0.pos, period.income_provision) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(t_neg_0) = add_u256_u128(t_acc_0.neg, period.loss_charged_to_reserve) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(t_neg) = add_u256_u128(t_neg_0, period.income_release) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(true_economic_earnings) = acc_to_i128(SignedAcc256 {
        pos: t_pos,
        neg: t_neg,
    }) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };

    Ok(KernelReservePeriodEval {
        opening_reserve: current_reserve,
        ending_reserve,
        earnings_distortion,
        true_economic_earnings,
    })
}

fn step_reserve_state(
    state: &ReserveLoopState,
    period: KernelReservePeriod,
    idx: usize,
) -> Result<(ReserveLoopState, KernelReservePeriodEval), ReserveSmoothingKernelError> {
    let eval = eval_reserve_period(state.current_reserve, period, idx)?;

    let Some(reported_acc) = acc_add_i128(state.reported_acc, period.reported_earnings) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(true_acc) = acc_add_i128(state.true_acc, eval.true_economic_earnings) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(distortion_acc) = acc_add_i128(state.distortion_acc, eval.earnings_distortion) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };

    let Some(total_income_provisions) = state
        .total_income_provisions
        .checked_add(period.income_provision)
    else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(total_surplus_appropriations) = state
        .total_surplus_appropriations
        .checked_add(period.surplus_appropriation)
    else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(total_losses_charged_to_reserve) = state
        .total_losses_charged_to_reserve
        .checked_add(period.loss_charged_to_reserve)
    else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(total_income_releases) = state
        .total_income_releases
        .checked_add(period.income_release)
    else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(total_surplus_releases) = state
        .total_surplus_releases
        .checked_add(period.surplus_release)
    else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };

    let abs_dist = abs_i128_to_u128(eval.earnings_distortion);
    let (max_abs_period_distortion, max_abs_period_distortion_index) =
        if idx == 0 || abs_dist > state.max_abs_period_distortion {
            (abs_dist, idx)
        } else {
            (
                state.max_abs_period_distortion,
                state.max_abs_period_distortion_index,
            )
        };

    let next_state = ReserveLoopState {
        current_reserve: eval.ending_reserve,
        reported_acc,
        true_acc,
        distortion_acc,
        total_income_provisions,
        total_surplus_appropriations,
        total_losses_charged_to_reserve,
        total_income_releases,
        total_surplus_releases,
        max_abs_period_distortion,
        max_abs_period_distortion_index,
    };

    Ok((next_state, eval))
}

fn accumulate_reserve_periods(
    opening_reserve: u128,
    periods: &[KernelReservePeriod],
) -> Result<(ReserveLoopState, Vec<KernelReservePeriodEval>), ReserveSmoothingKernelError> {
    let mut state = ReserveLoopState {
        current_reserve: opening_reserve,
        reported_acc: SignedAcc256::ZERO,
        true_acc: SignedAcc256::ZERO,
        distortion_acc: SignedAcc256::ZERO,
        total_income_provisions: 0,
        total_surplus_appropriations: 0,
        total_losses_charged_to_reserve: 0,
        total_income_releases: 0,
        total_surplus_releases: 0,
        max_abs_period_distortion: 0,
        max_abs_period_distortion_index: 0,
    };
    let mut evals = Vec::new();
    let mut idx: usize = 0;
    while idx < periods.len() {
        let (next_state, eval) = step_reserve_state(&state, periods[idx], idx)?;
        evals.push(eval);
        state = next_state;
        idx += 1;
    }
    Ok((state, evals))
}

/// Evaluate multi-period reserve-smoothing conservation, reported-vs-true
/// earnings reconciliation, and surplus-pipeline distortion across `periods`.
pub fn evaluate_reserve_smoothing(
    opening_reserve: u128,
    periods: &[KernelReservePeriod],
) -> Result<KernelReserveSmoothingAudit, ReserveSmoothingKernelError> {
    if periods.is_empty() {
        return Err(ReserveSmoothingKernelError::EmptyPeriods);
    }
    if periods.len() > MAX_RESERVE_PERIODS {
        return Err(ReserveSmoothingKernelError::TooManyPeriods);
    }

    let (state, evals) = accumulate_reserve_periods(opening_reserve, periods)?;

    let Some(net_reserve_change) = checked_sub_u128_to_i128(state.current_reserve, opening_reserve)
    else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(total_reported_earnings) = acc_to_i128(state.reported_acc) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(total_true_economic_earnings) = acc_to_i128(state.true_acc) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(cumulative_earnings_distortion) = acc_to_i128(state.distortion_acc) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };
    let Some(net_surplus_pipeline) = checked_sub_u128_to_i128(
        state.total_surplus_appropriations,
        state.total_surplus_releases,
    ) else {
        return Err(ReserveSmoothingKernelError::Overflow);
    };

    Ok(KernelReserveSmoothingAudit {
        period_count: periods.len(),
        opening_reserve,
        ending_reserve: state.current_reserve,
        net_reserve_change,
        total_reported_earnings,
        total_true_economic_earnings,
        cumulative_earnings_distortion,
        total_income_provisions: state.total_income_provisions,
        total_surplus_appropriations: state.total_surplus_appropriations,
        total_losses_charged_to_reserve: state.total_losses_charged_to_reserve,
        total_income_releases: state.total_income_releases,
        total_surplus_releases: state.total_surplus_releases,
        net_surplus_pipeline,
        max_abs_period_distortion: state.max_abs_period_distortion,
        max_abs_period_distortion_index: state.max_abs_period_distortion_index,
        periods: evals,
    })
}
