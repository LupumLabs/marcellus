//! Nonrecurrent income restatement and asymmetric surplus-routing audit
//! (Graham and Dodd, *Security Analysis*, Ch. 31, pp. 412-423).
//!
//! Classifies disclosed items across the 2x2 matrix of booking location
//! (income account vs. direct to surplus) and economic recurrence
//! (nonrecurrent special item vs. recurring operating item), using exact
//! 256-bit signed accumulation so canceling items never falsely overflow.

use crate::wide::{SignedAcc256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256_u128};

/// Maximum number of disclosed special items accepted in one audit.
pub const MAX_NONRECURRENT_ITEMS: usize = 64;

/// Where management booked a disclosed item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelItemBooking {
    IncludedInIncome,
    DirectToSurplus,
}

/// Analytical recurrence classification of a disclosed item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelItemNature {
    Nonrecurrent,
    OperatingRecurring,
}

/// One disclosed income or direct-to-surplus item.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelSpecialItem {
    /// Signed amount (positive for gains/credits, negative for losses/charges).
    pub amount: i128,
    pub booking: KernelItemBooking,
    pub nature: KernelItemNature,
}

/// Output of [`evaluate_nonrecurrent_audit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelNonrecurrentAudit {
    pub item_count: usize,
    /// Count of items distorting recurring operating earnings
    /// (`(IncludedInIncome, Nonrecurrent)` or `(DirectToSurplus, OperatingRecurring)`).
    pub distorting_item_count: usize,
    pub reported_net_income: i128,
    pub income_nonrecurrent_total: i128,
    pub income_operating_total: i128,
    pub surplus_operating_total: i128,
    pub surplus_nonrecurrent_total: i128,
    /// Net sum of all nonrecurrent items regardless of booking location.
    pub total_special_items_net: i128,
    /// Net sum of all direct-to-surplus items regardless of recurrence.
    pub total_direct_surplus_net: i128,
    /// Restated recurring operating earnings:
    /// `reported_net_income - income_nonrecurrent_total + surplus_operating_total`.
    pub recurring_operating_earnings: i128,
    /// All-inclusive comprehensive earnings:
    /// `reported_net_income + surplus_operating_total + surplus_nonrecurrent_total`.
    pub all_inclusive_earnings: i128,
    /// Overstatement of headline income relative to recurring operating earnings:
    /// `income_nonrecurrent_total - surplus_operating_total`.
    pub headline_overstatement: i128,
    /// True iff management booked net positive nonrecurrent gains into income
    /// while routing net negative items directly to surplus (Manhattan Electrical Supply).
    pub asymmetric_cherry_picking: bool,
    /// True iff `reported_net_income > 0` while `recurring_operating_earnings <= 0`
    /// (Gulf Oil 1932 / U.S. Steel 1931).
    pub profit_sign_reversal: bool,
    /// Largest absolute distorting item magnitude (`0` when `distorting_item_count == 0`).
    pub max_abs_distortion_item: u128,
    /// Index of the first distorting item attaining `max_abs_distortion_item`.
    pub max_abs_distortion_index: Option<usize>,
}

/// Validation or arithmetic failure in [`evaluate_nonrecurrent_audit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum NonrecurrentKernelError {
    TooManyItems,
    Overflow,
}

/// Subtracts a signed `i128` from a [`SignedAcc256`] without negating `i128::MIN`.
#[allow(clippy::manual_map)]
pub fn acc_sub_i128(acc: SignedAcc256, value: i128) -> Option<SignedAcc256> {
    let mag = abs_i128_to_u128(value);
    if value >= 0 {
        match add_u256_u128(acc.neg, mag) {
            Some(neg) => Some(SignedAcc256 { pos: acc.pos, neg }),
            None => None,
        }
    } else {
        match add_u256_u128(acc.pos, mag) {
            Some(pos) => Some(SignedAcc256 { pos, neg: acc.neg }),
            None => None,
        }
    }
}

struct NonrecurrentLoopState {
    inc_nonrec_acc: SignedAcc256,
    inc_oper_acc: SignedAcc256,
    sur_oper_acc: SignedAcc256,
    sur_nonrec_acc: SignedAcc256,
    special_acc: SignedAcc256,
    surplus_acc: SignedAcc256,
    recurring_acc: SignedAcc256,
    all_inclusive_acc: SignedAcc256,
    overstatement_acc: SignedAcc256,
    distorting_item_count: usize,
    max_abs_distortion_item: u128,
    max_abs_distortion_index: Option<usize>,
}

fn update_max_distortion(
    state: &mut NonrecurrentLoopState,
    amount: i128,
    idx: usize,
) -> Result<(), NonrecurrentKernelError> {
    let Some(next_count) = state.distorting_item_count.checked_add(1) else {
        return Err(NonrecurrentKernelError::Overflow);
    };
    state.distorting_item_count = next_count;
    let abs_amt = abs_i128_to_u128(amount);
    match state.max_abs_distortion_index {
        None => {
            state.max_abs_distortion_item = abs_amt;
            state.max_abs_distortion_index = Some(idx);
        }
        Some(_) => {
            if abs_amt > state.max_abs_distortion_item {
                state.max_abs_distortion_item = abs_amt;
                state.max_abs_distortion_index = Some(idx);
            }
        }
    }
    Ok(())
}

fn step_nonrecurrent_state(
    mut state: NonrecurrentLoopState,
    item: KernelSpecialItem,
    idx: usize,
) -> Result<NonrecurrentLoopState, NonrecurrentKernelError> {
    match (item.booking, item.nature) {
        (KernelItemBooking::IncludedInIncome, KernelItemNature::Nonrecurrent) => {
            let Some(a1) = acc_add_i128(state.inc_nonrec_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            let Some(a2) = acc_add_i128(state.special_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            let Some(a3) = acc_sub_i128(state.recurring_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            let Some(a4) = acc_add_i128(state.overstatement_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            state.inc_nonrec_acc = a1;
            state.special_acc = a2;
            state.recurring_acc = a3;
            state.overstatement_acc = a4;
            update_max_distortion(&mut state, item.amount, idx)?;
            Ok(state)
        }
        (KernelItemBooking::IncludedInIncome, KernelItemNature::OperatingRecurring) => {
            let Some(a1) = acc_add_i128(state.inc_oper_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            state.inc_oper_acc = a1;
            Ok(state)
        }
        (KernelItemBooking::DirectToSurplus, KernelItemNature::OperatingRecurring) => {
            let Some(a1) = acc_add_i128(state.sur_oper_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            let Some(a2) = acc_add_i128(state.surplus_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            let Some(a3) = acc_add_i128(state.recurring_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            let Some(a4) = acc_add_i128(state.all_inclusive_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            let Some(a5) = acc_sub_i128(state.overstatement_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            state.sur_oper_acc = a1;
            state.surplus_acc = a2;
            state.recurring_acc = a3;
            state.all_inclusive_acc = a4;
            state.overstatement_acc = a5;
            update_max_distortion(&mut state, item.amount, idx)?;
            Ok(state)
        }
        (KernelItemBooking::DirectToSurplus, KernelItemNature::Nonrecurrent) => {
            let Some(a1) = acc_add_i128(state.sur_nonrec_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            let Some(a2) = acc_add_i128(state.special_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            let Some(a3) = acc_add_i128(state.surplus_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            let Some(a4) = acc_add_i128(state.all_inclusive_acc, item.amount) else {
                return Err(NonrecurrentKernelError::Overflow);
            };
            state.sur_nonrec_acc = a1;
            state.special_acc = a2;
            state.surplus_acc = a3;
            state.all_inclusive_acc = a4;
            Ok(state)
        }
    }
}

fn accumulate_nonrecurrent_items(
    reported_net_income: i128,
    items: &[KernelSpecialItem],
) -> Result<NonrecurrentLoopState, NonrecurrentKernelError> {
    let Some(base_acc) = acc_add_i128(SignedAcc256::ZERO, reported_net_income) else {
        return Err(NonrecurrentKernelError::Overflow);
    };
    let mut state = NonrecurrentLoopState {
        inc_nonrec_acc: SignedAcc256::ZERO,
        inc_oper_acc: SignedAcc256::ZERO,
        sur_oper_acc: SignedAcc256::ZERO,
        sur_nonrec_acc: SignedAcc256::ZERO,
        special_acc: SignedAcc256::ZERO,
        surplus_acc: SignedAcc256::ZERO,
        recurring_acc: base_acc,
        all_inclusive_acc: base_acc,
        overstatement_acc: SignedAcc256::ZERO,
        distorting_item_count: 0,
        max_abs_distortion_item: 0,
        max_abs_distortion_index: None,
    };
    let mut idx: usize = 0;
    while idx < items.len() {
        state = step_nonrecurrent_state(state, items[idx], idx)?;
        idx += 1;
    }
    Ok(state)
}

/// Evaluates Ch. 31 nonrecurrent earnings restatement and asymmetric surplus-routing audit.
pub fn evaluate_nonrecurrent_audit(
    reported_net_income: i128,
    items: &[KernelSpecialItem],
) -> Result<KernelNonrecurrentAudit, NonrecurrentKernelError> {
    if items.len() > MAX_NONRECURRENT_ITEMS {
        return Err(NonrecurrentKernelError::TooManyItems);
    }
    let state = accumulate_nonrecurrent_items(reported_net_income, items)?;
    let Some(income_nonrecurrent_total) = acc_to_i128(state.inc_nonrec_acc) else {
        return Err(NonrecurrentKernelError::Overflow);
    };
    let Some(income_operating_total) = acc_to_i128(state.inc_oper_acc) else {
        return Err(NonrecurrentKernelError::Overflow);
    };
    let Some(surplus_operating_total) = acc_to_i128(state.sur_oper_acc) else {
        return Err(NonrecurrentKernelError::Overflow);
    };
    let Some(surplus_nonrecurrent_total) = acc_to_i128(state.sur_nonrec_acc) else {
        return Err(NonrecurrentKernelError::Overflow);
    };
    let Some(total_special_items_net) = acc_to_i128(state.special_acc) else {
        return Err(NonrecurrentKernelError::Overflow);
    };
    let Some(total_direct_surplus_net) = acc_to_i128(state.surplus_acc) else {
        return Err(NonrecurrentKernelError::Overflow);
    };
    let Some(recurring_operating_earnings) = acc_to_i128(state.recurring_acc) else {
        return Err(NonrecurrentKernelError::Overflow);
    };
    let Some(all_inclusive_earnings) = acc_to_i128(state.all_inclusive_acc) else {
        return Err(NonrecurrentKernelError::Overflow);
    };
    let Some(headline_overstatement) = acc_to_i128(state.overstatement_acc) else {
        return Err(NonrecurrentKernelError::Overflow);
    };

    Ok(KernelNonrecurrentAudit {
        item_count: items.len(),
        distorting_item_count: state.distorting_item_count,
        reported_net_income,
        income_nonrecurrent_total,
        income_operating_total,
        surplus_operating_total,
        surplus_nonrecurrent_total,
        total_special_items_net,
        total_direct_surplus_net,
        recurring_operating_earnings,
        all_inclusive_earnings,
        headline_overstatement,
        asymmetric_cherry_picking: income_nonrecurrent_total > 0 && total_direct_surplus_net < 0,
        profit_sign_reversal: reported_net_income > 0 && recurring_operating_earnings <= 0,
        max_abs_distortion_item: state.max_abs_distortion_item,
        max_abs_distortion_index: state.max_abs_distortion_index,
    })
}
