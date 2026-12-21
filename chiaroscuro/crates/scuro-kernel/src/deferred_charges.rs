//! Ch. 32 (pp. 431-433): Multi-period deferred charges, balance-sheet
//! roll-forward conservation, Kraft Cheese / International Telephone &
//! Telegraph surplus write-off artifice, and immediate cash-expensing
//! restatement.

use crate::wide::{
    RatioOrdering, SignedAcc256, U256, acc_add_i128, acc_to_i128, add_u256_u128,
    checked_sub_u128_to_i128, cmp_u256, negative_i128_magnitude, non_negative_i128_to_u128,
    sub_u256,
};

/// Maximum number of reporting periods supported in one deferred-charge audit.
pub const MAX_DEFERRED_CHARGE_PERIODS: usize = 32;

/// One reporting period's deferred-charge outlays, amortization, and surplus write-offs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDeferredChargePeriod {
    /// Net earnings reported in the income account for the period.
    pub reported_earnings: i128,
    /// Total cash outlay incurred on deferrable items (advertising, development, moving, etc.).
    pub cash_outlay_incurred: u128,
    /// Portion of `cash_outlay_incurred` charged directly to the period's income account.
    pub expensed_to_income: u128,
    /// Amortization of deferred charges deducted in the period's income account.
    pub amortized_to_income: u128,
    /// Write-off of deferred charges deducted directly from surplus (bypassing income).
    pub written_off_to_surplus: u128,
}

/// Complete exact output of a multi-period deferred-charge audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDeferredChargeAudit {
    /// Number of periods evaluated (`1..=MAX_DEFERRED_CHARGE_PERIODS`).
    pub period_count: usize,
    /// Balance-sheet deferred-charge asset at the start of the window.
    pub opening_deferred_balance: u128,
    /// Balance-sheet deferred-charge asset at the end of the window.
    pub ending_deferred_balance: u128,
    /// Net change in the deferred-charge balance (`ending - opening`).
    pub net_deferred_balance_change: i128,
    /// Sum of `cash_outlay_incurred` across all periods.
    pub total_cash_outlays: u128,
    /// Sum of `expensed_to_income` across all periods.
    pub total_expensed_to_income: u128,
    /// Sum of newly capitalized outlays (`cash_outlay_incurred - expensed_to_income`).
    pub total_capitalized_additions: u128,
    /// Sum of `amortized_to_income` across all periods.
    pub total_amortized_to_income: u128,
    /// Sum of `written_off_to_surplus` across all periods.
    pub total_written_off_to_surplus: u128,
    /// Cumulative reported earnings across all periods.
    pub total_reported_earnings: i128,
    /// Cumulative earnings after restoring all surplus-bypassed write-offs to income.
    pub total_surplus_restored_earnings: i128,
    /// Cumulative earnings had all deferrable outlays been expensed immediately as incurred.
    pub total_cash_expensed_earnings: i128,
    /// Cumulative earnings overstatement vs. immediate expensing
    /// (`net_deferred_balance_change + total_written_off_to_surplus`).
    pub cumulative_overstatement_vs_cash_expensing: i128,
    /// `L1` sum of per-period absolute deferral distortions `|capitalized_t - amortized_t|`.
    pub total_abs_period_deferral_distortion: u128,
    /// `L_inf` peak per-period absolute deferral distortion.
    pub max_abs_period_deferral_distortion: u128,
    /// Zero-based index of the first period attaining `max_abs_period_deferral_distortion`.
    pub peak_distortion_period_index: usize,
    /// True when any deferred charge was written off directly to surplus.
    pub surplus_bypass_detected: bool,
    /// True when reported cumulative earnings strictly exceed immediate-expensing earnings.
    pub reported_overstates_cash_expensing: bool,
    /// True when cumulative overstatement vs. immediate expensing equals zero.
    pub deferral_cycle_self_canceled: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_deferred_charges`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DeferredChargeKernelError {
    /// At least one period is required.
    EmptyPeriods,
    /// Period count exceeds [`MAX_DEFERRED_CHARGE_PERIODS`].
    TooManyPeriods,
    /// Period at the given 0-based index has `expensed_to_income > cash_outlay_incurred`.
    ExpensedExceedsOutlay(usize),
    /// Period at the given 0-based index reduces the deferred balance below zero.
    DeferredBalanceOverdraft(usize),
    /// Exact integer accumulation exceeded `u128`/`i128` bounds.
    Overflow,
}

#[derive(Clone, Copy)]
struct DeferredLoopAcc {
    total_outlays: u128,
    total_expensed: u128,
    total_capitalized: u128,
    total_amortized: u128,
    total_surplus_writeoffs: u128,
    reported_acc: SignedAcc256,
    cash_expensed_acc: SignedAcc256,
    total_abs_distortion: u128,
    max_abs_distortion: u128,
    peak_index: usize,
}

fn validate_deferred_periods(
    periods: &[KernelDeferredChargePeriod],
) -> Result<(), DeferredChargeKernelError> {
    let mut i = 0;
    while i < periods.len() {
        let p = periods[i];
        if p.expensed_to_income > p.cash_outlay_incurred {
            return Err(DeferredChargeKernelError::ExpensedExceedsOutlay(i));
        }
        i += 1;
    }
    Ok(())
}

fn step_balance_roll_forward(
    balance: U256,
    p: KernelDeferredChargePeriod,
    i: usize,
) -> Result<U256, DeferredChargeKernelError> {
    let cap_add = p.cash_outlay_incurred - p.expensed_to_income;
    let Some(avail_wide) = add_u256_u128(balance, cap_add) else {
        return Err(DeferredChargeKernelError::Overflow);
    };
    let Some(draw_wide) = add_u256_u128(
        U256 {
            hi: 0,
            lo: p.amortized_to_income,
        },
        p.written_off_to_surplus,
    ) else {
        return Err(DeferredChargeKernelError::Overflow);
    };
    if cmp_u256(avail_wide, draw_wide) == RatioOrdering::Less {
        return Err(DeferredChargeKernelError::DeferredBalanceOverdraft(i));
    }
    let Some(next) = sub_u256(avail_wide, draw_wide) else {
        return Err(DeferredChargeKernelError::Overflow);
    };
    Ok(next)
}

fn validate_deferred_roll_forward(
    opening_deferred_balance: u128,
    periods: &[KernelDeferredChargePeriod],
) -> Result<U256, DeferredChargeKernelError> {
    let mut balance = U256 {
        hi: 0,
        lo: opening_deferred_balance,
    };
    let mut i = 0;
    while i < periods.len() {
        balance = step_balance_roll_forward(balance, periods[i], i)?;
        i += 1;
    }
    Ok(balance)
}

#[allow(clippy::question_mark)]
fn acc_add_u128_diff(acc: SignedAcc256, add_val: u128, sub_val: u128) -> Option<SignedAcc256> {
    let Some(pos) = add_u256_u128(acc.pos, add_val) else {
        return None;
    };
    let Some(neg) = add_u256_u128(acc.neg, sub_val) else {
        return None;
    };
    Some(SignedAcc256 { pos, neg })
}

#[allow(clippy::manual_abs_diff)]
fn u128_abs_diff(a: u128, b: u128) -> u128 {
    if a >= b { a - b } else { b - a }
}

#[allow(clippy::question_mark)]
fn sub_i128_checked(a: i128, b: i128) -> Option<i128> {
    let Some(acc1) = acc_add_i128(SignedAcc256::ZERO, a) else {
        return None;
    };
    if let Some(b_u) = non_negative_i128_to_u128(b) {
        let Some(neg) = add_u256_u128(acc1.neg, b_u) else {
            return None;
        };
        acc_to_i128(SignedAcc256 { pos: acc1.pos, neg })
    } else {
        let Some(b_mag) = negative_i128_magnitude(b) else {
            return None;
        };
        let Some(pos) = add_u256_u128(acc1.pos, b_mag) else {
            return None;
        };
        acc_to_i128(SignedAcc256 { pos, neg: acc1.neg })
    }
}

#[allow(clippy::question_mark)]
fn sub_i128_u128_checked(a: i128, b: u128) -> Option<i128> {
    let Some(acc1) = acc_add_i128(SignedAcc256::ZERO, a) else {
        return None;
    };
    let Some(neg) = add_u256_u128(acc1.neg, b) else {
        return None;
    };
    acc_to_i128(SignedAcc256 { pos: acc1.pos, neg })
}

#[allow(clippy::question_mark)]
fn step_deferred_period(
    state: &DeferredLoopAcc,
    p: KernelDeferredChargePeriod,
    i: usize,
) -> Option<DeferredLoopAcc> {
    let cap_add = p.cash_outlay_incurred - p.expensed_to_income;

    let Some(total_outlays) = state.total_outlays.checked_add(p.cash_outlay_incurred) else {
        return None;
    };
    let Some(total_expensed) = state.total_expensed.checked_add(p.expensed_to_income) else {
        return None;
    };
    let Some(total_capitalized) = state.total_capitalized.checked_add(cap_add) else {
        return None;
    };
    let Some(total_amortized) = state.total_amortized.checked_add(p.amortized_to_income) else {
        return None;
    };
    let Some(total_surplus_writeoffs) = state
        .total_surplus_writeoffs
        .checked_add(p.written_off_to_surplus)
    else {
        return None;
    };

    let Some(reported_acc) = acc_add_i128(state.reported_acc, p.reported_earnings) else {
        return None;
    };
    let Some(c1) = acc_add_i128(state.cash_expensed_acc, p.reported_earnings) else {
        return None;
    };
    let Some(cash_expensed_acc) = acc_add_u128_diff(c1, p.amortized_to_income, cap_add) else {
        return None;
    };

    let abs_dist = u128_abs_diff(cap_add, p.amortized_to_income);
    let Some(total_abs_distortion) = state.total_abs_distortion.checked_add(abs_dist) else {
        return None;
    };
    let (max_abs_distortion, peak_index) = if i == 0 || abs_dist > state.max_abs_distortion {
        (abs_dist, i)
    } else {
        (state.max_abs_distortion, state.peak_index)
    };

    Some(DeferredLoopAcc {
        total_outlays,
        total_expensed,
        total_capitalized,
        total_amortized,
        total_surplus_writeoffs,
        reported_acc,
        cash_expensed_acc,
        total_abs_distortion,
        max_abs_distortion,
        peak_index,
    })
}

#[allow(clippy::question_mark)]
fn accumulate_deferred_periods(periods: &[KernelDeferredChargePeriod]) -> Option<DeferredLoopAcc> {
    let mut state = DeferredLoopAcc {
        total_outlays: 0,
        total_expensed: 0,
        total_capitalized: 0,
        total_amortized: 0,
        total_surplus_writeoffs: 0,
        reported_acc: SignedAcc256::ZERO,
        cash_expensed_acc: SignedAcc256::ZERO,
        total_abs_distortion: 0,
        max_abs_distortion: 0,
        peak_index: 0,
    };
    let mut i = 0;
    while i < periods.len() {
        let Some(next) = step_deferred_period(&state, periods[i], i) else {
            return None;
        };
        state = next;
        i += 1;
    }
    Some(state)
}

/// Evaluates a Ch. 32 multi-period deferred-charge roll-forward and earnings restatement.
///
/// # Errors
///
/// Returns [`DeferredChargeKernelError`] in strict validation precedence:
/// `EmptyPeriods`, `TooManyPeriods`, first-offending `ExpensedExceedsOutlay`,
/// first-offending `DeferredBalanceOverdraft`, or `Overflow`.
pub fn evaluate_deferred_charges(
    opening_deferred_balance: u128,
    periods: &[KernelDeferredChargePeriod],
) -> Result<KernelDeferredChargeAudit, DeferredChargeKernelError> {
    if periods.is_empty() {
        return Err(DeferredChargeKernelError::EmptyPeriods);
    }
    if periods.len() > MAX_DEFERRED_CHARGE_PERIODS {
        return Err(DeferredChargeKernelError::TooManyPeriods);
    }
    validate_deferred_periods(periods)?;
    let ending_bal_wide = validate_deferred_roll_forward(opening_deferred_balance, periods)?;
    if ending_bal_wide.hi != 0 {
        return Err(DeferredChargeKernelError::Overflow);
    }
    let ending_deferred_balance = ending_bal_wide.lo;

    let Some(acc) = accumulate_deferred_periods(periods) else {
        return Err(DeferredChargeKernelError::Overflow);
    };
    let Some(net_deferred_balance_change) =
        checked_sub_u128_to_i128(ending_deferred_balance, opening_deferred_balance)
    else {
        return Err(DeferredChargeKernelError::Overflow);
    };
    let Some(total_reported_earnings) = acc_to_i128(acc.reported_acc) else {
        return Err(DeferredChargeKernelError::Overflow);
    };
    let Some(total_surplus_restored_earnings) =
        sub_i128_u128_checked(total_reported_earnings, acc.total_surplus_writeoffs)
    else {
        return Err(DeferredChargeKernelError::Overflow);
    };
    let Some(total_cash_expensed_earnings) = acc_to_i128(acc.cash_expensed_acc) else {
        return Err(DeferredChargeKernelError::Overflow);
    };
    let Some(cumulative_overstatement_vs_cash_expensing) =
        sub_i128_checked(total_reported_earnings, total_cash_expensed_earnings)
    else {
        return Err(DeferredChargeKernelError::Overflow);
    };

    Ok(KernelDeferredChargeAudit {
        period_count: periods.len(),
        opening_deferred_balance,
        ending_deferred_balance,
        net_deferred_balance_change,
        total_cash_outlays: acc.total_outlays,
        total_expensed_to_income: acc.total_expensed,
        total_capitalized_additions: acc.total_capitalized,
        total_amortized_to_income: acc.total_amortized,
        total_written_off_to_surplus: acc.total_surplus_writeoffs,
        total_reported_earnings,
        total_surplus_restored_earnings,
        total_cash_expensed_earnings,
        cumulative_overstatement_vs_cash_expensing,
        total_abs_period_deferral_distortion: acc.total_abs_distortion,
        max_abs_period_deferral_distortion: acc.max_abs_distortion,
        peak_distortion_period_index: acc.peak_index,
        surplus_bypass_detected: acc.total_surplus_writeoffs > 0,
        reported_overstates_cash_expensing: cumulative_overstatement_vs_cash_expensing > 0,
        deferral_cycle_self_canceled: cumulative_overstatement_vs_cash_expensing == 0,
    })
}
