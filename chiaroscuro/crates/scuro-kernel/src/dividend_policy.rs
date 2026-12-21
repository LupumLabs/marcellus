//! Dividend payout, plowed-back earnings reinvestment, sustainable book
//! growth, and stock-dividend surplus conservation (Graham and Dodd,
//! *Security Analysis*, Ch. 29, pp. 377-392; Ch. 30: American Sugar Refining,
//! Atchison, Topeka & Santa Fe vs. Union Pacific 1915-1924).

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::debt_discount::combine_wide_int_and_ratio;
use crate::lease_coverage::div_rational_u128;
use crate::participating::{add_u128_and_rational, scale_u128_by_ratio};
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    SignedAcc256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256_u128,
    checked_sub_i128_u128, negate_u128_to_i128, non_negative_i128_to_u128,
    u128_to_non_negative_i128,
};

/// Input for Ch. 29-30 dividend policy, retention, and stock-dividend audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDividendPolicyInput {
    /// Opening common book equity (`> 0`).
    pub opening_common_book_equity: u128,
    /// Opening earned surplus (may be negative for an accumulated deficit).
    pub opening_earned_surplus: i128,
    /// Opening common shares outstanding (`> 0`).
    pub opening_common_shares: u128,
    /// Periodic net income available for common stockholders.
    pub net_income_to_common: i128,
    /// Cash dividends declared/paid on common stock.
    pub cash_dividends: u128,
    /// Stock dividend rate numerator (`0` for no stock dividend, e.g. `10` for 10%).
    pub stock_dividend_num: u128,
    /// Stock dividend rate denominator (`> 0`, e.g. `100` for percent).
    pub stock_dividend_den: u128,
    /// Par or stated value per newly issued stock-dividend share transferred
    /// from earned surplus to stated capital stock.
    pub capitalized_surplus_per_new_share: u128,
    /// Pre-stock-dividend share count of a sample stockholder
    /// (`<= opening_common_shares`), used to verify proportionate ownership
    /// invariance across stock dividends.
    pub sample_holder_shares: u128,
}

/// Output of [`evaluate_dividend_policy`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDividendPolicyAudit {
    /// `net_income_to_common - cash_dividends`.
    pub retained_earnings: i128,
    /// `opening_common_book_equity + retained_earnings` (invariant to stock
    /// dividends and surplus capitalization transfers).
    pub ending_common_book_equity: i128,
    /// `opening_common_shares * (stock_dividend_num / stock_dividend_den)`, reduced.
    pub new_stock_dividend_shares: RationalU128,
    /// `opening_common_shares + new_stock_dividend_shares`, reduced.
    pub ending_common_shares: RationalU128,
    /// `new_stock_dividend_shares * capitalized_surplus_per_new_share`, reduced.
    pub stock_dividend_surplus_transfer: RationalU128,
    /// `retained_earnings - stock_dividend_surplus_transfer`, reduced.
    pub net_earned_surplus_change: RationalI128,
    /// `opening_earned_surplus + net_earned_surplus_change`, reduced.
    pub ending_earned_surplus: RationalI128,
    /// True iff `net_earned_surplus_change < 0` (i.e., `ending_earned_surplus < opening_earned_surplus`).
    pub earned_surplus_depleted: bool,
    /// `net_income_to_common / opening_common_book_equity`, reduced.
    pub roe: RationalI128,
    /// `cash_dividends / net_income_to_common` when `net_income_to_common > 0`.
    pub payout_ratio: Option<RationalU128>,
    /// `retained_earnings / net_income_to_common` when `net_income_to_common > 0`.
    pub retention_ratio: Option<RationalI128>,
    /// `net_income_to_common / cash_dividends` when `cash_dividends > 0` and
    /// `net_income_to_common >= 0`.
    pub dividend_coverage: Option<RationalU128>,
    /// `retained_earnings / opening_common_book_equity`, reduced.
    pub sustainable_book_growth_rate: RationalI128,
    /// `net_income_to_common / opening_common_shares`, reduced.
    pub pre_split_eps: RationalI128,
    /// `net_income_to_common / ending_common_shares`, reduced.
    pub post_stock_dividend_eps: RationalI128,
    /// `ending_common_book_equity / opening_common_shares`, reduced.
    pub pre_split_ending_bvps: RationalI128,
    /// `ending_common_book_equity / ending_common_shares`, reduced.
    pub post_stock_dividend_ending_bvps: RationalI128,
    /// `sample_holder_shares * (1 + stock_dividend_rate)`, reduced.
    pub holder_shares_after: RationalU128,
    /// `sample_holder_shares / opening_common_shares`, reduced.
    pub holder_ownership_before: RationalU128,
    /// `holder_shares_after / ending_common_shares`, reduced.
    pub holder_ownership_after: RationalU128,
}

/// Validation or arithmetic failure in [`evaluate_dividend_policy`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DividendPolicyKernelError {
    ZeroOpeningBookEquity,
    ZeroOpeningShares,
    ZeroStockDividendDenominator,
    SampleHolderExceedsTotalShares,
    Overflow,
}

fn div_i128_by_pos_rational_u128(
    num: i128,
    denom: RationalU128,
) -> Result<RationalI128, DividendPolicyKernelError> {
    if denom.num == 0 || denom.den == 0 {
        return Err(DividendPolicyKernelError::Overflow);
    }
    if num == 0 {
        return Ok(RationalI128 { num: 0, den: 1 });
    }
    let mag = abs_i128_to_u128(num);
    let Ok(quot_u) = div_rational_u128(RationalU128 { num: mag, den: 1 }, denom) else {
        return Err(DividendPolicyKernelError::Overflow);
    };
    if num >= 0 {
        let Some(pos) = u128_to_non_negative_i128(quot_u.num) else {
            return Err(DividendPolicyKernelError::Overflow);
        };
        Ok(RationalI128 {
            num: pos,
            den: quot_u.den,
        })
    } else {
        let Some(neg) = negate_u128_to_i128(quot_u.num) else {
            return Err(DividendPolicyKernelError::Overflow);
        };
        Ok(RationalI128 {
            num: neg,
            den: quot_u.den,
        })
    }
}

#[allow(clippy::too_many_arguments)]
fn finalize_dividend_ratios_and_per_share(
    input: KernelDividendPolicyInput,
    retained_earnings: i128,
    ending_common_book_equity: i128,
    new_stock_dividend_shares: RationalU128,
    ending_common_shares: RationalU128,
    stock_dividend_surplus_transfer: RationalU128,
    net_earned_surplus_change: RationalI128,
    ending_earned_surplus: RationalI128,
) -> Result<KernelDividendPolicyAudit, DividendPolicyKernelError> {
    let earned_surplus_depleted = net_earned_surplus_change.num < 0;

    let Ok(roe) =
        reduce_rational_i128(input.net_income_to_common, input.opening_common_book_equity)
    else {
        return Err(DividendPolicyKernelError::Overflow);
    };

    let (payout_ratio, retention_ratio) = if input.net_income_to_common > 0 {
        let Some(ni_u) = non_negative_i128_to_u128(input.net_income_to_common) else {
            return Err(DividendPolicyKernelError::Overflow);
        };
        let Ok(payout) = reduce_rational_u128(input.cash_dividends, ni_u) else {
            return Err(DividendPolicyKernelError::Overflow);
        };
        let Ok(retention) = reduce_rational_i128(retained_earnings, ni_u) else {
            return Err(DividendPolicyKernelError::Overflow);
        };
        (Some(payout), Some(retention))
    } else {
        (None, None)
    };

    let dividend_coverage = if input.cash_dividends > 0 && input.net_income_to_common >= 0 {
        let Some(ni_u) = non_negative_i128_to_u128(input.net_income_to_common) else {
            return Err(DividendPolicyKernelError::Overflow);
        };
        let Ok(cov) = reduce_rational_u128(ni_u, input.cash_dividends) else {
            return Err(DividendPolicyKernelError::Overflow);
        };
        Some(cov)
    } else {
        None
    };

    let Ok(sustainable_book_growth_rate) =
        reduce_rational_i128(retained_earnings, input.opening_common_book_equity)
    else {
        return Err(DividendPolicyKernelError::Overflow);
    };

    let Ok(pre_split_eps) =
        reduce_rational_i128(input.net_income_to_common, input.opening_common_shares)
    else {
        return Err(DividendPolicyKernelError::Overflow);
    };
    let post_stock_dividend_eps =
        div_i128_by_pos_rational_u128(input.net_income_to_common, ending_common_shares)?;

    let Ok(pre_split_ending_bvps) =
        reduce_rational_i128(ending_common_book_equity, input.opening_common_shares)
    else {
        return Err(DividendPolicyKernelError::Overflow);
    };
    let post_stock_dividend_ending_bvps =
        div_i128_by_pos_rational_u128(ending_common_book_equity, ending_common_shares)?;

    let Ok(holder_new_shares) = scale_u128_by_ratio(
        input.sample_holder_shares,
        input.stock_dividend_num,
        input.stock_dividend_den,
    ) else {
        return Err(DividendPolicyKernelError::Overflow);
    };
    let Ok(holder_shares_after) =
        add_u128_and_rational(input.sample_holder_shares, holder_new_shares)
    else {
        return Err(DividendPolicyKernelError::Overflow);
    };
    let Ok(holder_ownership_before) =
        reduce_rational_u128(input.sample_holder_shares, input.opening_common_shares)
    else {
        return Err(DividendPolicyKernelError::Overflow);
    };
    let Ok(holder_ownership_after) = div_rational_u128(holder_shares_after, ending_common_shares)
    else {
        return Err(DividendPolicyKernelError::Overflow);
    };

    Ok(KernelDividendPolicyAudit {
        retained_earnings,
        ending_common_book_equity,
        new_stock_dividend_shares,
        ending_common_shares,
        stock_dividend_surplus_transfer,
        net_earned_surplus_change,
        ending_earned_surplus,
        earned_surplus_depleted,
        roe,
        payout_ratio,
        retention_ratio,
        dividend_coverage,
        sustainable_book_growth_rate,
        pre_split_eps,
        post_stock_dividend_eps,
        pre_split_ending_bvps,
        post_stock_dividend_ending_bvps,
        holder_shares_after,
        holder_ownership_before,
        holder_ownership_after,
    })
}

/// Evaluates Ch. 29-30 dividend payout, plowed-back earnings reinvestment,
/// sustainable book-equity growth, and stock-dividend surplus capitalization
/// conservation.
pub fn evaluate_dividend_policy(
    input: KernelDividendPolicyInput,
) -> Result<KernelDividendPolicyAudit, DividendPolicyKernelError> {
    if input.opening_common_book_equity == 0 {
        return Err(DividendPolicyKernelError::ZeroOpeningBookEquity);
    }
    if input.opening_common_shares == 0 {
        return Err(DividendPolicyKernelError::ZeroOpeningShares);
    }
    if input.stock_dividend_den == 0 {
        return Err(DividendPolicyKernelError::ZeroStockDividendDenominator);
    }
    if input.sample_holder_shares > input.opening_common_shares {
        return Err(DividendPolicyKernelError::SampleHolderExceedsTotalShares);
    }

    let Some(retained_earnings) =
        checked_sub_i128_u128(input.net_income_to_common, input.cash_dividends)
    else {
        return Err(DividendPolicyKernelError::Overflow);
    };

    let Some(eq_acc0) = acc_add_i128(SignedAcc256::ZERO, retained_earnings) else {
        return Err(DividendPolicyKernelError::Overflow);
    };
    let Some(eq_pos) = add_u256_u128(eq_acc0.pos, input.opening_common_book_equity) else {
        return Err(DividendPolicyKernelError::Overflow);
    };
    let Some(ending_common_book_equity) = acc_to_i128(SignedAcc256 {
        pos: eq_pos,
        neg: eq_acc0.neg,
    }) else {
        return Err(DividendPolicyKernelError::Overflow);
    };

    let Ok(new_stock_dividend_shares) = scale_u128_by_ratio(
        input.opening_common_shares,
        input.stock_dividend_num,
        input.stock_dividend_den,
    ) else {
        return Err(DividendPolicyKernelError::Overflow);
    };
    let Ok(ending_common_shares) =
        add_u128_and_rational(input.opening_common_shares, new_stock_dividend_shares)
    else {
        return Err(DividendPolicyKernelError::Overflow);
    };
    let Ok(stock_dividend_surplus_transfer) = scale_u128_by_ratio(
        input.capitalized_surplus_per_new_share,
        new_stock_dividend_shares.num,
        new_stock_dividend_shares.den,
    ) else {
        return Err(DividendPolicyKernelError::Overflow);
    };

    let Some(net_earned_surplus_change) = combine_wide_int_and_ratio(
        abs_i128_to_u128(retained_earnings),
        retained_earnings < 0,
        stock_dividend_surplus_transfer.num,
        true,
        stock_dividend_surplus_transfer.den,
    ) else {
        return Err(DividendPolicyKernelError::Overflow);
    };
    let Some(ending_earned_surplus) = combine_wide_int_and_ratio(
        abs_i128_to_u128(input.opening_earned_surplus),
        input.opening_earned_surplus < 0,
        abs_i128_to_u128(net_earned_surplus_change.num),
        net_earned_surplus_change.num < 0,
        net_earned_surplus_change.den,
    ) else {
        return Err(DividendPolicyKernelError::Overflow);
    };

    finalize_dividend_ratios_and_per_share(
        input,
        retained_earnings,
        ending_common_book_equity,
        new_stock_dividend_shares,
        ending_common_shares,
        stock_dividend_surplus_transfer,
        net_earned_surplus_change,
        ending_earned_surplus,
    )
}
