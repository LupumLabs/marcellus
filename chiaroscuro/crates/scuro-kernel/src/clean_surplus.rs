//! Multi-period clean-surplus conservation and balance-sheet earnings audit
//! (Graham and Dodd, *Security Analysis*, Ch. 32-33 and Ch. 45, pp. 422,
//! 435-437, 598-601).

use crate::wide::{SignedAcc256, acc_abs_u128, acc_add_i128, acc_to_i128};

/// Maximum number of articulated periods admitted in one clean-surplus check.
pub const MAX_CLEAN_SURPLUS_PERIODS: usize = 256;

/// Single articulated equity-bridge period in common-scale signed units.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCleanSurplusPeriod {
    pub beginning_equity: i128,
    pub ending_equity: i128,
    pub net_income: i128,
    pub owner_transactions: i128,
    pub other_comprehensive_income: i128,
    pub reclassifications: i128,
    pub corrections: i128,
}

/// Multi-period clean-surplus reconciliation summary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCleanSurplusSummary {
    pub period_count: usize,
    pub beginning_equity: i128,
    pub ending_equity: i128,
    pub actual_equity_change: i128,
    pub cumulative_reported_net_income: i128,
    pub cumulative_owner_transactions: i128,
    pub indicated_surplus_change: i128,
    pub cumulative_other_comprehensive_income: i128,
    pub cumulative_reclassifications: i128,
    pub cumulative_corrections: i128,
    pub bypass_surplus_discrepancy: i128,
    pub balance_sheet_adjusted_earnings: i128,
    pub max_abs_period_bypass: u128,
    pub all_periods_clean: bool,
}

/// Rejection reasons for [`evaluate_clean_surplus`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CleanSurplusKernelError {
    Empty,
    TooManyPeriods,
    UnbalancedPeriod(usize),
    DiscontinuousEquity(usize),
    Overflow,
}

/// Evaluate a non-empty, contiguous sequence of articulated equity bridges and
/// compute exact telescoping clean-surplus totals and bypass diagnostics.
///
/// Uses [`SignedAcc256`] for single-period bridge/bypass verification and
/// multi-period totals so offsetting signed movements cancel exactly before
/// narrowing back to `i128`.
#[allow(clippy::too_many_lines)]
pub fn evaluate_clean_surplus(
    periods: &[KernelCleanSurplusPeriod],
) -> Result<KernelCleanSurplusSummary, CleanSurplusKernelError> {
    if periods.is_empty() {
        return Err(CleanSurplusKernelError::Empty);
    }
    if periods.len() > MAX_CLEAN_SURPLUS_PERIODS {
        return Err(CleanSurplusKernelError::TooManyPeriods);
    }

    let first = periods[0];
    let beginning_equity = first.beginning_equity;
    let mut prev_ending = beginning_equity;
    let mut cum_ni_acc = SignedAcc256::ZERO;
    let mut cum_owner_acc = SignedAcc256::ZERO;
    let mut cum_oci_acc = SignedAcc256::ZERO;
    let mut cum_reclass_acc = SignedAcc256::ZERO;
    let mut cum_corr_acc = SignedAcc256::ZERO;
    let mut max_abs_bypass: u128 = 0;
    let mut all_clean = true;

    let mut idx = 0usize;
    while idx < periods.len() {
        let period = periods[idx];
        if idx > 0 && period.beginning_equity != prev_ending {
            return Err(CleanSurplusKernelError::DiscontinuousEquity(idx));
        }

        // Exact cancellation-aware period bypass:
        // p_bypass = other_comprehensive_income + reclassifications + corrections.
        let Some(b1) = acc_add_i128(SignedAcc256::ZERO, period.other_comprehensive_income) else {
            return Err(CleanSurplusKernelError::Overflow);
        };
        let Some(b2) = acc_add_i128(b1, period.reclassifications) else {
            return Err(CleanSurplusKernelError::Overflow);
        };
        let Some(b3) = acc_add_i128(b2, period.corrections) else {
            return Err(CleanSurplusKernelError::Overflow);
        };
        let Some(abs_bypass) = acc_abs_u128(b3) else {
            return Err(CleanSurplusKernelError::Overflow);
        };

        // Exact cancellation-aware single-period equity-bridge check:
        // beginning_equity + net_income + owner_transactions + oci
        //   + reclassifications + corrections == ending_equity.
        let Some(e1) = acc_add_i128(b3, period.beginning_equity) else {
            return Err(CleanSurplusKernelError::Overflow);
        };
        let Some(e2) = acc_add_i128(e1, period.net_income) else {
            return Err(CleanSurplusKernelError::Overflow);
        };
        let Some(e3) = acc_add_i128(e2, period.owner_transactions) else {
            return Err(CleanSurplusKernelError::Overflow);
        };
        let Some(expected_ending) = acc_to_i128(e3) else {
            return Err(CleanSurplusKernelError::UnbalancedPeriod(idx));
        };
        if expected_ending != period.ending_equity {
            return Err(CleanSurplusKernelError::UnbalancedPeriod(idx));
        }

        if abs_bypass > max_abs_bypass {
            max_abs_bypass = abs_bypass;
        }
        if abs_bypass != 0 {
            all_clean = false;
        }

        let Some(next_ni) = acc_add_i128(cum_ni_acc, period.net_income) else {
            return Err(CleanSurplusKernelError::Overflow);
        };
        let Some(next_owner) = acc_add_i128(cum_owner_acc, period.owner_transactions) else {
            return Err(CleanSurplusKernelError::Overflow);
        };
        let Some(next_oci) = acc_add_i128(cum_oci_acc, period.other_comprehensive_income) else {
            return Err(CleanSurplusKernelError::Overflow);
        };
        let Some(next_reclass) = acc_add_i128(cum_reclass_acc, period.reclassifications) else {
            return Err(CleanSurplusKernelError::Overflow);
        };
        let Some(next_corr) = acc_add_i128(cum_corr_acc, period.corrections) else {
            return Err(CleanSurplusKernelError::Overflow);
        };

        cum_ni_acc = next_ni;
        cum_owner_acc = next_owner;
        cum_oci_acc = next_oci;
        cum_reclass_acc = next_reclass;
        cum_corr_acc = next_corr;
        prev_ending = period.ending_equity;
        idx += 1;
    }

    let Some(cum_ni) = acc_to_i128(cum_ni_acc) else {
        return Err(CleanSurplusKernelError::Overflow);
    };
    let Some(cum_owner) = acc_to_i128(cum_owner_acc) else {
        return Err(CleanSurplusKernelError::Overflow);
    };
    let Some(cum_oci) = acc_to_i128(cum_oci_acc) else {
        return Err(CleanSurplusKernelError::Overflow);
    };
    let Some(cum_reclass) = acc_to_i128(cum_reclass_acc) else {
        return Err(CleanSurplusKernelError::Overflow);
    };
    let Some(cum_corr) = acc_to_i128(cum_corr_acc) else {
        return Err(CleanSurplusKernelError::Overflow);
    };

    let ending_equity = prev_ending;
    let Some(actual_equity_change) = ending_equity.checked_sub(beginning_equity) else {
        return Err(CleanSurplusKernelError::Overflow);
    };
    let Some(indicated_surplus_change) = cum_ni.checked_add(cum_owner) else {
        return Err(CleanSurplusKernelError::Overflow);
    };
    let Some(bypass_surplus_discrepancy) =
        actual_equity_change.checked_sub(indicated_surplus_change)
    else {
        return Err(CleanSurplusKernelError::Overflow);
    };
    let Some(balance_sheet_adjusted_earnings) = actual_equity_change.checked_sub(cum_owner) else {
        return Err(CleanSurplusKernelError::Overflow);
    };

    Ok(KernelCleanSurplusSummary {
        period_count: periods.len(),
        beginning_equity,
        ending_equity,
        actual_equity_change,
        cumulative_reported_net_income: cum_ni,
        cumulative_owner_transactions: cum_owner,
        indicated_surplus_change,
        cumulative_other_comprehensive_income: cum_oci,
        cumulative_reclassifications: cum_reclass,
        cumulative_corrections: cum_corr,
        bypass_surplus_discrepancy,
        balance_sheet_adjusted_earnings,
        max_abs_period_bypass: max_abs_bypass,
        all_periods_clean: all_clean,
    })
}
