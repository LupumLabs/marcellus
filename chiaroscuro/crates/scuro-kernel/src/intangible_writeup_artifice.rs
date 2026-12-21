//! Ch. 33 (pp. 435-439): Multi-period goodwill, trademark, and leasehold
//! write-up income-padding artifice, direct surplus write-off bypass, and
//! tangible-equity reconciliation (Park and Tilford, Inc. / Tintex 1929-1930
//! and 1939; United Cigar Stores 1924-1927).

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, acc_add_i128, acc_to_i128, add_u256, add_u256_u128,
    checked_sub_i128_u128, checked_sub_u128_to_i128, cmp_u256, non_negative_i128_to_u128, sub_u256,
};

/// Maximum number of reporting periods supported in one intangible write-up audit.
pub const MAX_INTANGIBLE_WRITEUP_PERIODS: usize = 32;

/// Header inputs for [`evaluate_intangible_writeup_artifice`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelIntangibleWriteupInput {
    /// Balance-sheet intangible / goodwill asset at the start of the window.
    pub opening_intangible_balance: u128,
    /// Reported common equity (capital and surplus) at the end of the window.
    pub reported_ending_common_equity: i128,
    /// Common shares outstanding (`> 0`).
    pub common_shares: u128,
}

/// One reporting period's intangible write-ups, amortization, and surplus bypasses.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelIntangibleWriteupPeriod {
    /// Net earnings reported in the income account for the period.
    pub reported_earnings: i128,
    /// Write-up of goodwill, trademarks, or leaseholds credited to income / deducted from expense.
    pub intangible_writeup_credited_to_income: u128,
    /// Amortization of legitimate opening intangibles charged to the income account.
    pub opening_intangible_amortization_charged_to_income: u128,
    /// Amortization of previously capitalized artificial write-ups charged to the income account
    /// (restored in corrected earnings because the underlying write-up is reversed).
    pub writeup_amortization_charged_to_income: u128,
    /// Write-off of legitimate opening intangibles charged directly to surplus.
    pub opening_intangible_written_off_to_surplus: u128,
    /// Write-off of previously capitalized artificial write-ups charged directly to surplus
    /// (bypassing income, e.g., Park & Tilford 1939; does not reverse prior income padding).
    pub writeup_written_off_to_surplus: u128,
    /// Other operating / non-intangible charges deducted directly from surplus (e.g., Park & Tilford 1930).
    pub other_direct_surplus_charges: u128,
}

/// Verified outputs from [`evaluate_intangible_writeup_artifice`].
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelIntangibleWriteupAudit {
    /// Number of periods evaluated (`1..=MAX_INTANGIBLE_WRITEUP_PERIODS`).
    pub period_count: usize,
    /// Opening intangible balance.
    pub opening_intangible_balance: u128,
    /// Ending intangible balance (`opening + total_writeups - total_opening_amort - total_writeup_amort - total_opening_surplus_writeoffs - total_writeup_surplus_writeoffs`).
    pub ending_intangible_balance: u128,
    /// Net change in intangible balance (`ending - opening`).
    pub net_intangible_balance_change: i128,
    /// Cumulative intangible write-ups credited to income.
    pub total_writeups_credited_to_income: u128,
    /// Cumulative amortization of legitimate opening intangibles charged to income.
    pub total_opening_amortization_charged_to_income: u128,
    /// Cumulative income-account amortization of artificial write-ups reversed out of expense.
    pub total_writeup_amortization_charged_to_income: u128,
    /// Cumulative opening-intangible write-offs charged directly to surplus.
    pub total_opening_written_off_to_surplus: u128,
    /// Cumulative artificial-write-up write-offs charged directly to surplus.
    pub total_writeup_written_off_to_surplus: u128,
    /// Cumulative other charges deducted directly from surplus.
    pub total_other_direct_surplus_charges: u128,
    /// Cumulative reported earnings across all periods.
    pub total_reported_earnings: i128,
    /// Cumulative corrected earnings (`total_reported - total_earnings_overstatement`).
    pub total_corrected_earnings: i128,
    /// Cumulative net earnings overstatement
    /// (`(total_writeups - total_writeup_amortization) + total_other_direct_surplus_charges`).
    pub total_earnings_overstatement: u128,
    /// Tangible ending common equity (`reported_ending_common_equity - ending_intangible_balance`).
    pub tangible_ending_common_equity: i128,
    /// Cumulative reported EPS (`total_reported_earnings / common_shares`).
    pub reported_eps: RationalI128,
    /// Cumulative corrected EPS (`total_corrected_earnings / common_shares`).
    pub corrected_eps: RationalI128,
    /// Cumulative overstatement per share (`total_earnings_overstatement / common_shares`).
    pub overstatement_per_share: RationalU128,
    /// Tangible ending book value per share (`tangible_ending_common_equity / common_shares`).
    pub tangible_bvps: RationalI128,
    /// Ratio of ending intangibles to reported ending equity (`None` iff `reported_ending_common_equity <= 0`).
    pub intangible_to_reported_equity: Option<RationalU128>,
    /// Peak single-period positive overstatement
    /// (`max_t max(writeup_t + other_surplus_t - writeup_amortization_t, 0)`).
    pub max_period_earnings_overstatement: u128,
    /// First 0-based period index attaining `max_period_earnings_overstatement`.
    pub peak_overstatement_period_index: usize,
    /// True iff `total_writeups_credited_to_income > 0`.
    pub writeup_padding_detected: bool,
    /// True iff any intangible write-off or other charge bypassed income via surplus.
    pub surplus_writeoff_bypass_detected: bool,
    /// True iff `total_reported_earnings >= 0` while `total_corrected_earnings < 0`.
    pub masked_cumulative_loss: bool,
    /// True iff `tangible_ending_common_equity < 0`.
    pub tangible_equity_deficit: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_intangible_writeup_artifice`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IntangibleWriteupKernelError {
    /// Common share count must be strictly positive.
    ZeroCommonShares,
    /// At least one period is required.
    EmptyPeriods,
    /// Period count exceeds [`MAX_INTANGIBLE_WRITEUP_PERIODS`].
    TooManyPeriods,
    /// Period at the given 0-based index reduces the intangible balance below zero.
    IntangibleBalanceOverdraft(usize),
    /// Exact integer or rational reduction exceeded `u128`/`i128` bounds.
    Overflow,
}

#[derive(Clone, Copy)]
struct IntangiblePoolState {
    opening_pool: U256,
    artificial_pool: U256,
}

#[derive(Clone, Copy)]
struct IntangibleLoopAcc {
    total_writeups: u128,
    total_opening_amortized: u128,
    total_writeup_amortized: u128,
    total_opening_surplus_writeoffs: u128,
    total_writeup_surplus_writeoffs: u128,
    total_other_surplus: u128,
    reported_acc: SignedAcc256,
    max_period_overstatement: u128,
    peak_index: usize,
}

struct PerShareOutputs {
    reported_eps: RationalI128,
    corrected_eps: RationalI128,
    overstatement_per_share: RationalU128,
    tangible_bvps: RationalI128,
    intangible_to_reported_equity: Option<RationalU128>,
}

fn step_intangible_roll_forward(
    state: IntangiblePoolState,
    p: KernelIntangibleWriteupPeriod,
    i: usize,
) -> Result<IntangiblePoolState, IntangibleWriteupKernelError> {
    let Some(open_draw) = add_u256_u128(
        U256 {
            hi: 0,
            lo: p.opening_intangible_amortization_charged_to_income,
        },
        p.opening_intangible_written_off_to_surplus,
    ) else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };
    if cmp_u256(state.opening_pool, open_draw) == RatioOrdering::Less {
        return Err(IntangibleWriteupKernelError::IntangibleBalanceOverdraft(i));
    }
    let Some(next_open) = sub_u256(state.opening_pool, open_draw) else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };

    let Some(art_avail) = add_u256_u128(
        state.artificial_pool,
        p.intangible_writeup_credited_to_income,
    ) else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };
    let Some(art_draw) = add_u256_u128(
        U256 {
            hi: 0,
            lo: p.writeup_amortization_charged_to_income,
        },
        p.writeup_written_off_to_surplus,
    ) else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };
    if cmp_u256(art_avail, art_draw) == RatioOrdering::Less {
        return Err(IntangibleWriteupKernelError::IntangibleBalanceOverdraft(i));
    }
    let Some(next_art) = sub_u256(art_avail, art_draw) else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };

    Ok(IntangiblePoolState {
        opening_pool: next_open,
        artificial_pool: next_art,
    })
}

#[allow(clippy::question_mark)]
fn validate_intangible_roll_forward(
    opening_intangible_balance: u128,
    periods: &[KernelIntangibleWriteupPeriod],
) -> Result<U256, IntangibleWriteupKernelError> {
    let mut state = IntangiblePoolState {
        opening_pool: U256 {
            hi: 0,
            lo: opening_intangible_balance,
        },
        artificial_pool: U256 { hi: 0, lo: 0 },
    };
    let mut i = 0;
    while i < periods.len() {
        state = match step_intangible_roll_forward(state, periods[i], i) {
            Ok(next_state) => next_state,
            Err(err) => return Err(err),
        };
        i += 1;
    }
    let Some(ending) = add_u256(state.opening_pool, state.artificial_pool) else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };
    Ok(ending)
}

#[allow(clippy::question_mark)]
fn step_intangible_period(
    acc: IntangibleLoopAcc,
    p: KernelIntangibleWriteupPeriod,
    i: usize,
) -> Option<IntangibleLoopAcc> {
    let Some(total_writeups) = acc
        .total_writeups
        .checked_add(p.intangible_writeup_credited_to_income)
    else {
        return None;
    };
    let Some(total_opening_amortized) = acc
        .total_opening_amortized
        .checked_add(p.opening_intangible_amortization_charged_to_income)
    else {
        return None;
    };
    let Some(total_writeup_amortized) = acc
        .total_writeup_amortized
        .checked_add(p.writeup_amortization_charged_to_income)
    else {
        return None;
    };
    let Some(total_opening_surplus_writeoffs) = acc
        .total_opening_surplus_writeoffs
        .checked_add(p.opening_intangible_written_off_to_surplus)
    else {
        return None;
    };
    let Some(total_writeup_surplus_writeoffs) = acc
        .total_writeup_surplus_writeoffs
        .checked_add(p.writeup_written_off_to_surplus)
    else {
        return None;
    };
    let Some(total_other_surplus) = acc
        .total_other_surplus
        .checked_add(p.other_direct_surplus_charges)
    else {
        return None;
    };
    let Some(reported_acc) = acc_add_i128(acc.reported_acc, p.reported_earnings) else {
        return None;
    };
    let Some(gross_wide) = add_u256_u128(
        U256 {
            hi: 0,
            lo: p.intangible_writeup_credited_to_income,
        },
        p.other_direct_surplus_charges,
    ) else {
        return None;
    };
    let am_wu_wide = U256 {
        hi: 0,
        lo: p.writeup_amortization_charged_to_income,
    };
    let period_overstatement = if cmp_u256(gross_wide, am_wu_wide) == RatioOrdering::Less {
        0
    } else {
        let Some(net_wide) = sub_u256(gross_wide, am_wu_wide) else {
            return None;
        };
        if net_wide.hi != 0 {
            return None;
        }
        net_wide.lo
    };
    let (max_period_overstatement, peak_index) =
        if period_overstatement > acc.max_period_overstatement {
            (period_overstatement, i)
        } else {
            (acc.max_period_overstatement, acc.peak_index)
        };
    Some(IntangibleLoopAcc {
        total_writeups,
        total_opening_amortized,
        total_writeup_amortized,
        total_opening_surplus_writeoffs,
        total_writeup_surplus_writeoffs,
        total_other_surplus,
        reported_acc,
        max_period_overstatement,
        peak_index,
    })
}

#[allow(clippy::question_mark)]
fn accumulate_intangible_periods(
    periods: &[KernelIntangibleWriteupPeriod],
) -> Option<IntangibleLoopAcc> {
    let zero_u256 = U256 { hi: 0, lo: 0 };
    let mut acc = IntangibleLoopAcc {
        total_writeups: 0,
        total_opening_amortized: 0,
        total_writeup_amortized: 0,
        total_opening_surplus_writeoffs: 0,
        total_writeup_surplus_writeoffs: 0,
        total_other_surplus: 0,
        reported_acc: SignedAcc256 {
            pos: zero_u256,
            neg: zero_u256,
        },
        max_period_overstatement: 0,
        peak_index: 0,
    };
    let mut i = 0;
    while i < periods.len() {
        let Some(next_acc) = step_intangible_period(acc, periods[i], i) else {
            return None;
        };
        acc = next_acc;
        i += 1;
    }
    Some(acc)
}

#[allow(clippy::question_mark)]
fn compute_per_share_outputs(
    total_reported_earnings: i128,
    total_corrected_earnings: i128,
    total_earnings_overstatement: u128,
    tangible_ending_common_equity: i128,
    reported_ending_common_equity: i128,
    ending_intangible_balance: u128,
    common_shares: u128,
) -> Option<PerShareOutputs> {
    let Ok(reported_eps) = reduce_rational_i128(total_reported_earnings, common_shares) else {
        return None;
    };
    let Ok(corrected_eps) = reduce_rational_i128(total_corrected_earnings, common_shares) else {
        return None;
    };
    let Ok(overstatement_per_share) =
        reduce_rational_u128(total_earnings_overstatement, common_shares)
    else {
        return None;
    };
    let Ok(tangible_bvps) = reduce_rational_i128(tangible_ending_common_equity, common_shares)
    else {
        return None;
    };
    let intangible_to_reported_equity =
        match non_negative_i128_to_u128(reported_ending_common_equity) {
            Some(eq_u128) if eq_u128 > 0 => {
                let Ok(ratio) = reduce_rational_u128(ending_intangible_balance, eq_u128) else {
                    return None;
                };
                Some(ratio)
            }
            _ => None,
        };
    Some(PerShareOutputs {
        reported_eps,
        corrected_eps,
        overstatement_per_share,
        tangible_bvps,
        intangible_to_reported_equity,
    })
}

fn has_surplus_writeoff_bypass(open_sw: u128, wu_sw: u128, other_sw: u128) -> bool {
    open_sw > 0 || wu_sw > 0 || other_sw > 0
}

/// Evaluates Ch. 33 multi-period intangible write-up income padding, surplus
/// write-off bypass, and tangible-equity restatement.
#[allow(clippy::question_mark)]
pub fn evaluate_intangible_writeup_artifice(
    input: KernelIntangibleWriteupInput,
    periods: &[KernelIntangibleWriteupPeriod],
) -> Result<KernelIntangibleWriteupAudit, IntangibleWriteupKernelError> {
    if input.common_shares == 0 {
        return Err(IntangibleWriteupKernelError::ZeroCommonShares);
    }
    if periods.is_empty() {
        return Err(IntangibleWriteupKernelError::EmptyPeriods);
    }
    if periods.len() > MAX_INTANGIBLE_WRITEUP_PERIODS {
        return Err(IntangibleWriteupKernelError::TooManyPeriods);
    }

    let ending_wide =
        match validate_intangible_roll_forward(input.opening_intangible_balance, periods) {
            Ok(w) => w,
            Err(err) => return Err(err),
        };
    if ending_wide.hi != 0 {
        return Err(IntangibleWriteupKernelError::Overflow);
    }
    let ending_intangible_balance = ending_wide.lo;

    let Some(acc) = accumulate_intangible_periods(periods) else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };
    let Some(net_intangible_balance_change) =
        checked_sub_u128_to_i128(ending_intangible_balance, input.opening_intangible_balance)
    else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };
    let Some(net_unreversed_writeups) = acc.total_writeups.checked_sub(acc.total_writeup_amortized)
    else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };
    let Some(total_earnings_overstatement) =
        net_unreversed_writeups.checked_add(acc.total_other_surplus)
    else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };
    let Some(total_reported_earnings) = acc_to_i128(acc.reported_acc) else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };
    let Some(total_corrected_earnings) =
        checked_sub_i128_u128(total_reported_earnings, total_earnings_overstatement)
    else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };
    let Some(tangible_ending_common_equity) = checked_sub_i128_u128(
        input.reported_ending_common_equity,
        ending_intangible_balance,
    ) else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };
    let Some(ps) = compute_per_share_outputs(
        total_reported_earnings,
        total_corrected_earnings,
        total_earnings_overstatement,
        tangible_ending_common_equity,
        input.reported_ending_common_equity,
        ending_intangible_balance,
        input.common_shares,
    ) else {
        return Err(IntangibleWriteupKernelError::Overflow);
    };

    let writeup_padding_detected = acc.total_writeups > 0;
    let surplus_writeoff_bypass_detected = has_surplus_writeoff_bypass(
        acc.total_opening_surplus_writeoffs,
        acc.total_writeup_surplus_writeoffs,
        acc.total_other_surplus,
    );
    let masked_cumulative_loss = total_reported_earnings >= 0 && total_corrected_earnings < 0;
    let tangible_equity_deficit = tangible_ending_common_equity < 0;

    Ok(KernelIntangibleWriteupAudit {
        period_count: periods.len(),
        opening_intangible_balance: input.opening_intangible_balance,
        ending_intangible_balance,
        net_intangible_balance_change,
        total_writeups_credited_to_income: acc.total_writeups,
        total_opening_amortization_charged_to_income: acc.total_opening_amortized,
        total_writeup_amortization_charged_to_income: acc.total_writeup_amortized,
        total_opening_written_off_to_surplus: acc.total_opening_surplus_writeoffs,
        total_writeup_written_off_to_surplus: acc.total_writeup_surplus_writeoffs,
        total_other_direct_surplus_charges: acc.total_other_surplus,
        total_reported_earnings,
        total_corrected_earnings,
        total_earnings_overstatement,
        tangible_ending_common_equity,
        reported_eps: ps.reported_eps,
        corrected_eps: ps.corrected_eps,
        overstatement_per_share: ps.overstatement_per_share,
        tangible_bvps: ps.tangible_bvps,
        intangible_to_reported_equity: ps.intangible_to_reported_equity,
        max_period_earnings_overstatement: acc.max_period_overstatement,
        peak_overstatement_period_index: acc.peak_index,
        writeup_padding_detected,
        surplus_writeoff_bypass_detected,
        masked_cumulative_loss,
        tangible_equity_deficit,
    })
}
