//! Cumulative and non-cumulative income-bond arrearage ledger, dividend-stopper
//! covenant, and overall-basis coverage waterfall (Graham and Dodd,
//! *Security Analysis*, Ch. 16 and Ch. 18, pp. 202-208, 229-241:
//! Missouri-Kansas-Texas Adjustment 5s, Green Bay & Western, Colorado Fuel & Iron).

use alloc::vec::Vec;

use crate::waterfall::{KernelCoverageOutcome, classify_coverage};
use crate::wide::{checked_sub_i128_u128, non_negative_i128_to_u128};

/// Maximum number of periods admitted in one income-bond schedule.
pub const MAX_INCOME_BOND_PERIODS: usize = 32;

/// Single-period earnings and indenture inputs for an income bond.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelIncomeBondPeriod {
    /// Earnings available before fixed interest and income-bond interest.
    pub earnings_before_charges: i128,
    /// Fixed charges strictly senior to the income bond.
    pub prior_fixed_charges: u128,
    /// Indenture-permitted discretionary capex/reserve withholding deducted
    /// before computing income available for contingent interest (Ch. 16, p. 203).
    pub discretionary_withholding: u128,
    /// Contractual periodic coupon on the income bond.
    pub scheduled_coupon: u128,
}

/// Single-period evaluation of an income bond under its accrual and coverage rules.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelIncomeBondPeriodEval {
    /// `earnings_before_charges - prior_fixed_charges`.
    pub available_after_fixed: i128,
    /// `max(0, available_after_fixed - discretionary_withholding)`.
    pub distributable_income: u128,
    /// `scheduled_coupon + prior_arrears` if cumulative, else `scheduled_coupon`.
    pub total_obligation: u128,
    /// `min(distributable_income, total_obligation)`.
    pub interest_paid: u128,
    /// Unpaid arrears carried forward (`total_obligation - interest_paid` if
    /// cumulative, else `0`).
    pub ending_arrears: u128,
    /// True iff unpaid arrears remain (`ending_arrears > 0`), blocking junior
    /// dividends under protective covenants (Ch. 18 & Ch. 20).
    pub dividend_stopper_active: bool,
    /// Coverage of senior fixed charges alone.
    pub senior_fixed_coverage: KernelCoverageOutcome,
    /// Overall-basis coverage of `prior_fixed_charges + scheduled_coupon`
    /// (prohibiting prior-deductions overstatement, Ch. 16, pp. 205-206).
    pub overall_coverage: KernelCoverageOutcome,
}

/// Complete multi-period income-bond arrearage and coverage ledger.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelIncomeBondSchedule {
    pub cumulative: bool,
    pub initial_arrears: u128,
    pub total_scheduled_coupons: u128,
    pub total_interest_paid: u128,
    pub final_arrears: u128,
    pub periods: Vec<KernelIncomeBondPeriodEval>,
}

/// Rejection reasons for [`evaluate_income_bond_schedule`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IncomeBondKernelError {
    Empty,
    TooManyPeriods,
    NonZeroInitialArrearsForNonCumulative,
    Overflow,
}

/// Evaluate a multi-period income-bond payment, arrearage, dividend-stopper,
/// and overall-basis coverage schedule.
#[allow(clippy::too_many_lines)]
pub fn evaluate_income_bond_schedule(
    periods: &[KernelIncomeBondPeriod],
    initial_arrears: u128,
    cumulative: bool,
) -> Result<KernelIncomeBondSchedule, IncomeBondKernelError> {
    if periods.is_empty() {
        return Err(IncomeBondKernelError::Empty);
    }
    if periods.len() > MAX_INCOME_BOND_PERIODS {
        return Err(IncomeBondKernelError::TooManyPeriods);
    }
    if !cumulative && initial_arrears != 0 {
        return Err(IncomeBondKernelError::NonZeroInitialArrearsForNonCumulative);
    }

    let mut arrears = initial_arrears;
    let mut total_coupons: u128 = 0;
    let mut total_paid: u128 = 0;
    let mut evals: Vec<KernelIncomeBondPeriodEval> = Vec::new();

    let mut idx = 0usize;
    while idx < periods.len() {
        let p = periods[idx];
        let Some(available_after_fixed) =
            checked_sub_i128_u128(p.earnings_before_charges, p.prior_fixed_charges)
        else {
            return Err(IncomeBondKernelError::Overflow);
        };
        // Floor non-positive available income at zero before subtracting
        // discretionary withholding so i128::MIN or oversized withholding
        // never triggers spurious signed underflow.
        let distributable_income = match non_negative_i128_to_u128(available_after_fixed) {
            Some(avail_u) if avail_u >= p.discretionary_withholding => {
                avail_u - p.discretionary_withholding
            }
            _ => 0,
        };

        let total_obligation = if cumulative {
            let Some(ob) = p.scheduled_coupon.checked_add(arrears) else {
                return Err(IncomeBondKernelError::Overflow);
            };
            ob
        } else {
            p.scheduled_coupon
        };

        let interest_paid = if distributable_income <= total_obligation {
            distributable_income
        } else {
            total_obligation
        };

        let ending_arrears = if cumulative {
            total_obligation - interest_paid
        } else {
            0
        };
        let dividend_stopper_active = ending_arrears > 0;

        let Ok(senior_fixed_coverage) =
            classify_coverage(p.earnings_before_charges, p.prior_fixed_charges)
        else {
            return Err(IncomeBondKernelError::Overflow);
        };
        let Some(overall_charges) = p.prior_fixed_charges.checked_add(p.scheduled_coupon) else {
            return Err(IncomeBondKernelError::Overflow);
        };
        let Ok(overall_coverage) = classify_coverage(p.earnings_before_charges, overall_charges)
        else {
            return Err(IncomeBondKernelError::Overflow);
        };

        let Some(next_total_coupons) = total_coupons.checked_add(p.scheduled_coupon) else {
            return Err(IncomeBondKernelError::Overflow);
        };
        let Some(next_total_paid) = total_paid.checked_add(interest_paid) else {
            return Err(IncomeBondKernelError::Overflow);
        };

        total_coupons = next_total_coupons;
        total_paid = next_total_paid;
        arrears = ending_arrears;

        evals.push(KernelIncomeBondPeriodEval {
            available_after_fixed,
            distributable_income,
            total_obligation,
            interest_paid,
            ending_arrears,
            dividend_stopper_active,
            senior_fixed_coverage,
            overall_coverage,
        });
        idx += 1;
    }

    Ok(KernelIncomeBondSchedule {
        cumulative,
        initial_arrears,
        total_scheduled_coupons: total_coupons,
        total_interest_paid: total_paid,
        final_arrears: arrears,
        periods: evals,
    })
}
