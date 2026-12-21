//! Balance-sheet working-capital liquidity ladder, acid-test inventory quality,
//! and voluntary-reserve-adjusted tangible book value per share
//! (Graham and Dodd, *Security Analysis*, Ch. 42-43, pp. 548-568).

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    SignedAcc256, acc_add_i128, acc_to_i128, add_u256_u128, checked_sub_u128_to_i128,
    non_negative_i128_to_u128,
};

/// Input for Ch. 42-43 working-capital liquidity and tangible book-value audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelWorkingCapitalInput {
    pub cash_and_marketable: u128,
    pub receivables: u128,
    pub inventory: u128,
    pub other_current_assets: u128,
    pub current_liabilities: u128,
    /// Common stock plus stated surplus before voluntary-reserve restoration and
    /// intangible deduction.
    pub common_capital_and_surplus: i128,
    /// Voluntary surplus reserves treated as part of common equity (Ch. 42, p. 549).
    pub voluntary_reserves: u128,
    /// Goodwill, patents, trade names, and other intangibles to deduct.
    pub intangibles: u128,
    /// Common shares outstanding (`> 0`).
    pub common_shares: u128,
}

/// Output of [`evaluate_working_capital`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelWorkingCapitalAudit {
    pub total_current_assets: u128,
    pub quick_assets: u128,
    pub net_working_capital: i128,
    /// `cash_and_marketable / current_liabilities`, or `None` when `current_liabilities == 0`.
    pub cash_ratio: Option<RationalU128>,
    /// `(cash_and_marketable + receivables) / current_liabilities`, or `None` when `CL == 0`.
    pub quick_ratio: Option<RationalU128>,
    /// `total_current_assets / current_liabilities`, or `None` when `current_liabilities == 0`.
    pub current_ratio: Option<RationalU128>,
    /// `inventory / total_current_assets`, or `None` when `total_current_assets == 0`.
    pub inventory_share_of_current_assets: Option<RationalU128>,
    /// `inventory / net_working_capital`, or `None` when `net_working_capital <= 0`.
    pub inventory_to_working_capital: Option<RationalU128>,
    /// `common_capital_and_surplus + voluntary_reserves - intangibles`.
    pub graham_dodd_tangible_book_equity: i128,
    /// `graham_dodd_tangible_book_equity / common_shares`, reduced to lowest terms.
    pub tangible_book_value_per_share: RationalI128,
}

/// Validation or arithmetic failure in [`evaluate_working_capital`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WorkingCapitalKernelError {
    ZeroCommonShares,
    Overflow,
}

/// Evaluates Ch. 42-43 working-capital liquidity ratios and Graham and Dodd
/// tangible book value per share.
pub fn evaluate_working_capital(
    input: KernelWorkingCapitalInput,
) -> Result<KernelWorkingCapitalAudit, WorkingCapitalKernelError> {
    if input.common_shares == 0 {
        return Err(WorkingCapitalKernelError::ZeroCommonShares);
    }

    let Some(quick_assets) = input.cash_and_marketable.checked_add(input.receivables) else {
        return Err(WorkingCapitalKernelError::Overflow);
    };
    let Some(ca_with_inv) = quick_assets.checked_add(input.inventory) else {
        return Err(WorkingCapitalKernelError::Overflow);
    };
    let Some(total_current_assets) = ca_with_inv.checked_add(input.other_current_assets) else {
        return Err(WorkingCapitalKernelError::Overflow);
    };
    let Some(net_working_capital) =
        checked_sub_u128_to_i128(total_current_assets, input.current_liabilities)
    else {
        return Err(WorkingCapitalKernelError::Overflow);
    };

    let (cash_ratio, quick_ratio, current_ratio) = if input.current_liabilities == 0 {
        (None, None, None)
    } else {
        let Ok(cr) = reduce_rational_u128(input.cash_and_marketable, input.current_liabilities)
        else {
            return Err(WorkingCapitalKernelError::Overflow);
        };
        let Ok(qr) = reduce_rational_u128(quick_assets, input.current_liabilities) else {
            return Err(WorkingCapitalKernelError::Overflow);
        };
        let Ok(cur) = reduce_rational_u128(total_current_assets, input.current_liabilities) else {
            return Err(WorkingCapitalKernelError::Overflow);
        };
        (Some(cr), Some(qr), Some(cur))
    };

    let inventory_share_of_current_assets = if total_current_assets == 0 {
        None
    } else {
        let Ok(ish) = reduce_rational_u128(input.inventory, total_current_assets) else {
            return Err(WorkingCapitalKernelError::Overflow);
        };
        Some(ish)
    };

    let inventory_to_working_capital = if net_working_capital <= 0 {
        None
    } else {
        let Some(nwc_u) = non_negative_i128_to_u128(net_working_capital) else {
            return Err(WorkingCapitalKernelError::Overflow);
        };
        let Ok(iwc) = reduce_rational_u128(input.inventory, nwc_u) else {
            return Err(WorkingCapitalKernelError::Overflow);
        };
        Some(iwc)
    };

    let Some(eq_acc0) = acc_add_i128(SignedAcc256::ZERO, input.common_capital_and_surplus) else {
        return Err(WorkingCapitalKernelError::Overflow);
    };
    let Some(eq_pos) = add_u256_u128(eq_acc0.pos, input.voluntary_reserves) else {
        return Err(WorkingCapitalKernelError::Overflow);
    };
    let Some(eq_neg) = add_u256_u128(eq_acc0.neg, input.intangibles) else {
        return Err(WorkingCapitalKernelError::Overflow);
    };
    let Some(graham_dodd_tangible_book_equity) = acc_to_i128(SignedAcc256 {
        pos: eq_pos,
        neg: eq_neg,
    }) else {
        return Err(WorkingCapitalKernelError::Overflow);
    };
    let Ok(tangible_book_value_per_share) =
        reduce_rational_i128(graham_dodd_tangible_book_equity, input.common_shares)
    else {
        return Err(WorkingCapitalKernelError::Overflow);
    };

    Ok(KernelWorkingCapitalAudit {
        total_current_assets,
        quick_assets,
        net_working_capital,
        cash_ratio,
        quick_ratio,
        current_ratio,
        inventory_share_of_current_assets,
        inventory_to_working_capital,
        graham_dodd_tangible_book_equity,
        tangible_book_value_per_share,
    })
}
