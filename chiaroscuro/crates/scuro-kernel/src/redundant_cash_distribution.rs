//! Redundant cash hoarding, return-of-capital capacity, dividend-suspension
//! vs. open-market repurchase asymmetry, and cash-hoard ROE drag (Graham and
//! Dodd, *Security Analysis*, Ch. 44, pp. 580-590: White Motor Co.,
//! Westmoreland Coal Co., and Northern Pipe Line).

use crate::antidilution::RationalU128;
use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256_u128,
    checked_sub_i128_u128, checked_sub_u128_to_i128, cmp_u256, mul_u128_wide,
    reduce_signed_u256_over_u128, reduce_u256_over_u128,
};

/// Single-period redundant cash hoarding and stockholder-management payout
/// conflict input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelRedundantCashInput {
    /// Pre-distribution liquid cash and marketable securities.
    pub cash_and_marketable_securities: u128,
    /// Non-cash current assets (receivables and inventory).
    pub other_current_assets: u128,
    /// Fixed and other tangible operating assets.
    pub fixed_and_other_tangible_assets: u128,
    /// Total current liabilities.
    pub current_liabilities: u128,
    /// Long-term debt and senior preferred claims at par / liquidating value.
    pub senior_debt_and_preferred: u128,
    /// Explicit caller-supplied liquid cash required to operate the business.
    pub operating_cash_requirement: u128,
    /// Operating earnings excluding passive yield earned on redundant cash.
    pub operating_earnings_before_cash_yield: i128,
    /// Passive interest / investment income earned on the cash hoard.
    pub redundant_cash_yield: u128,
    /// Prior established annual regular common dividend (e.g., White Motor's
    /// 15-year dividend).
    pub historical_annual_common_dividend: u128,
    /// Actual pro-rata cash common dividend paid in the current period.
    pub current_common_dividend_paid: u128,
    /// Cash spent on open-market share repurchases or insider relief purchases.
    pub open_market_repurchase_cash_spent: u128,
    /// Common shares outstanding (`> 0`).
    pub common_shares: u128,
}

/// Evaluated Ch. 44 redundant-cash distribution, ROE-drag, and payout-asymmetry
/// audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
#[allow(clippy::struct_excessive_bools)]
pub struct KernelRedundantCashAudit {
    /// Total reported earnings (`operating_earnings_before_cash_yield + redundant_cash_yield`).
    pub total_reported_earnings: i128,
    /// Tangible common equity (`total_tangible_assets - current_liabilities - senior_debt_and_preferred`).
    pub tangible_common_equity: i128,
    /// Net current assets (`cash_and_marketable_securities + other_current_assets - current_liabilities`).
    pub net_current_assets: i128,
    /// Graham's cash-asset value (`cash_and_marketable_securities - current_liabilities - senior_debt_and_preferred`).
    pub net_cash_over_all_claims: i128,
    /// Protective cash reserve floor (`max(operating_cash_requirement, current_liabilities + senior_debt_and_preferred)`).
    pub cash_reserve_floor: u128,
    /// Safely distributable redundant cash above both operating cash needs and
    /// all creditor / senior claims (`max(0, cash_and_marketable_securities - cash_reserve_floor)`).
    pub distributable_redundant_cash: u128,
    /// Remaining liquid cash if all `distributable_redundant_cash` were returned
    /// pro rata (`cash_and_marketable_securities - distributable_redundant_cash`).
    pub post_return_cash: u128,
    /// Operating tangible common equity after returning `distributable_redundant_cash`
    /// (`tangible_common_equity - distributable_redundant_cash`).
    pub post_return_tangible_common_equity: i128,
    /// Remaining liquid cash after actual dividend and repurchase outflows
    /// (`cash_and_marketable_securities - current_common_dividend_paid - open_market_repurchase_cash_spent`).
    pub remaining_cash_after_outflows: u128,
    /// Pro-rata dividend cut relative to historical regular dividend
    /// (`max(0, historical_annual_common_dividend - current_common_dividend_paid)`).
    pub pro_rata_dividend_shortfall: u128,
    /// Distributable redundant cash not paid out as pro-rata common dividends
    /// (`max(0, distributable_redundant_cash - current_common_dividend_paid)`).
    pub hoarded_redundant_cash: u128,
    /// Distributable redundant cash per common share.
    pub redundant_cash_per_share: RationalU128,
    /// Cash-asset value (`net_cash_over_all_claims`) per common share.
    pub cash_asset_value_per_share: RationalI128,
    /// Years of `historical_annual_common_dividend` covered by
    /// `distributable_redundant_cash`, or `None` when historical dividend is 0.
    pub dividend_coverage_years_from_redundant_cash: Option<RationalU128>,
    /// Reported return on tangible common equity (`total_reported_earnings / tangible_common_equity`),
    /// or `None` when `tangible_common_equity <= 0`.
    pub reported_return_on_tangible_equity: Option<RationalI128>,
    /// Operating return on operating tangible equity ex redundant cash
    /// (`operating_earnings_before_cash_yield / post_return_tangible_common_equity`),
    /// or `None` when `post_return_tangible_common_equity <= 0`.
    pub operating_return_on_operating_equity: Option<RationalI128>,
    /// True iff `distributable_redundant_cash > 0`.
    pub has_redundant_cash: bool,
    /// True iff management cut/omitted the established dividend while spending
    /// cash on open-market repurchases despite holding enough remaining hoarded
    /// redundant cash (`hoarded_redundant_cash >= pro_rata_dividend_shortfall`,
    /// equivalently `distributable_redundant_cash >= historical_annual_common_dividend`)
    /// to restore the full historical dividend without breaching the reserve
    /// floor (White Motor, 1931).
    pub white_motor_repurchase_over_dividend_asymmetry: bool,
    /// True iff `has_redundant_cash` and `open_market_repurchase_cash_spent > current_common_dividend_paid`
    /// (Westmoreland Coal, 1929-1938).
    pub westmoreland_buyback_exceeds_dividend: bool,
    /// True iff `total_reported_earnings >= 0` while `operating_earnings_before_cash_yield < 0`.
    pub redundant_cash_masks_operating_loss: bool,
    /// True iff both `tangible_common_equity > 0` and
    /// `post_return_tangible_common_equity > 0`, `distributable_redundant_cash > 0`,
    /// and the passive cash hoard drags reported ROE strictly below operating ROE
    /// (Northern Pipe Line).
    pub redundant_cash_dilutes_operating_roe: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_redundant_cash_distribution`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RedundantCashKernelError {
    /// Common share count was zero.
    ZeroCommonShares,
    /// Sum of current common dividend paid and open-market repurchase cash spent
    /// exceeded `cash_and_marketable_securities`.
    CashOutflowsExceedLiquidCash,
    /// Checked intermediate arithmetic overflowed.
    Overflow,
}

fn u256_zero() -> U256 {
    U256 { hi: 0, lo: 0 }
}

fn u256_of_u128(value: u128) -> U256 {
    U256 { hi: 0, lo: value }
}

fn reduce_i128_over_u128(value: i128, den: u128) -> Result<RationalI128, RedundantCashKernelError> {
    let mag = abs_i128_to_u128(value);
    let (pos, neg) = if value < 0 {
        (u256_zero(), u256_of_u128(mag))
    } else {
        (u256_of_u128(mag), u256_zero())
    };
    let Some((num, rden)) = reduce_signed_u256_over_u128(pos, neg, den) else {
        return Err(RedundantCashKernelError::Overflow);
    };
    Ok(RationalI128 { num, den: rden })
}

fn compute_total_reported_earnings(
    operating_earnings: i128,
    cash_yield: u128,
) -> Result<i128, RedundantCashKernelError> {
    let Some(a0) = acc_add_i128(SignedAcc256::ZERO, operating_earnings) else {
        return Err(RedundantCashKernelError::Overflow);
    };
    let Some(pos) = add_u256_u128(a0.pos, cash_yield) else {
        return Err(RedundantCashKernelError::Overflow);
    };
    let a1 = SignedAcc256 { pos, neg: a0.neg };
    let Some(total) = acc_to_i128(a1) else {
        return Err(RedundantCashKernelError::Overflow);
    };
    Ok(total)
}

#[allow(clippy::question_mark)]
fn compute_roe_outputs(
    total_reported_earnings: i128,
    operating_earnings: i128,
    redundant_cash_yield: u128,
    tangible_common_equity: i128,
    post_return_tangible_common_equity: i128,
    distributable_redundant_cash: u128,
) -> Result<(Option<RationalI128>, Option<RationalI128>, bool), RedundantCashKernelError> {
    let reported_roe = if tangible_common_equity > 0 {
        let eq_u = abs_i128_to_u128(tangible_common_equity);
        let r = match reduce_i128_over_u128(total_reported_earnings, eq_u) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        Some(r)
    } else {
        None
    };

    let operating_roe = if post_return_tangible_common_equity > 0 {
        let post_eq_u = abs_i128_to_u128(post_return_tangible_common_equity);
        let r = match reduce_i128_over_u128(operating_earnings, post_eq_u) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
        Some(r)
    } else {
        None
    };

    let dilutes_roe = if tangible_common_equity > 0
        && post_return_tangible_common_equity > 0
        && distributable_redundant_cash > 0
        && operating_earnings > 0
    {
        let post_eq_u = abs_i128_to_u128(post_return_tangible_common_equity);
        let op_earn_u = abs_i128_to_u128(operating_earnings);
        let yield_cross = mul_u128_wide(redundant_cash_yield, post_eq_u);
        let op_cross = mul_u128_wide(op_earn_u, distributable_redundant_cash);
        match cmp_u256(yield_cross, op_cross) {
            RatioOrdering::Less => true,
            RatioOrdering::Equal | RatioOrdering::Greater => false,
        }
    } else {
        false
    };

    Ok((reported_roe, operating_roe, dilutes_roe))
}

/// Evaluates Graham and Dodd's Ch. 44 redundant-cash distribution, ROE-drag,
/// and dividend-suspension vs. open-market repurchase asymmetry audit.
#[allow(
    clippy::question_mark,
    clippy::implicit_saturating_sub,
    clippy::too_many_lines
)]
pub fn evaluate_redundant_cash_distribution(
    input: KernelRedundantCashInput,
) -> Result<KernelRedundantCashAudit, RedundantCashKernelError> {
    if input.common_shares == 0 {
        return Err(RedundantCashKernelError::ZeroCommonShares);
    }

    let Some(outflows_u256) = add_u256_u128(
        u256_of_u128(input.current_common_dividend_paid),
        input.open_market_repurchase_cash_spent,
    ) else {
        return Err(RedundantCashKernelError::Overflow);
    };
    let cash_u256 = u256_of_u128(input.cash_and_marketable_securities);
    match cmp_u256(outflows_u256, cash_u256) {
        RatioOrdering::Greater => {
            return Err(RedundantCashKernelError::CashOutflowsExceedLiquidCash);
        }
        RatioOrdering::Less | RatioOrdering::Equal => {}
    }
    let remaining_cash_after_outflows = input.cash_and_marketable_securities - outflows_u256.lo;

    let total_reported_earnings = match compute_total_reported_earnings(
        input.operating_earnings_before_cash_yield,
        input.redundant_cash_yield,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let Some(total_prior_claims) = input
        .current_liabilities
        .checked_add(input.senior_debt_and_preferred)
    else {
        return Err(RedundantCashKernelError::Overflow);
    };
    let Some(total_current_assets) = input
        .cash_and_marketable_securities
        .checked_add(input.other_current_assets)
    else {
        return Err(RedundantCashKernelError::Overflow);
    };
    let Some(total_tangible_assets) =
        total_current_assets.checked_add(input.fixed_and_other_tangible_assets)
    else {
        return Err(RedundantCashKernelError::Overflow);
    };

    let Some(tangible_common_equity) =
        checked_sub_u128_to_i128(total_tangible_assets, total_prior_claims)
    else {
        return Err(RedundantCashKernelError::Overflow);
    };
    let Some(net_current_assets) =
        checked_sub_u128_to_i128(total_current_assets, input.current_liabilities)
    else {
        return Err(RedundantCashKernelError::Overflow);
    };
    let Some(net_cash_over_all_claims) =
        checked_sub_u128_to_i128(input.cash_and_marketable_securities, total_prior_claims)
    else {
        return Err(RedundantCashKernelError::Overflow);
    };

    let cash_reserve_floor = if input.operating_cash_requirement >= total_prior_claims {
        input.operating_cash_requirement
    } else {
        total_prior_claims
    };
    let distributable_redundant_cash = if input.cash_and_marketable_securities > cash_reserve_floor
    {
        input.cash_and_marketable_securities - cash_reserve_floor
    } else {
        0
    };
    let post_return_cash = input.cash_and_marketable_securities - distributable_redundant_cash;
    let Some(post_return_tangible_common_equity) =
        checked_sub_i128_u128(tangible_common_equity, distributable_redundant_cash)
    else {
        return Err(RedundantCashKernelError::Overflow);
    };

    let pro_rata_dividend_shortfall =
        if input.historical_annual_common_dividend > input.current_common_dividend_paid {
            input.historical_annual_common_dividend - input.current_common_dividend_paid
        } else {
            0
        };
    let hoarded_redundant_cash =
        if distributable_redundant_cash > input.current_common_dividend_paid {
            distributable_redundant_cash - input.current_common_dividend_paid
        } else {
            0
        };

    let Some((rcps_num, rcps_den)) = reduce_u256_over_u128(
        u256_of_u128(distributable_redundant_cash),
        input.common_shares,
    ) else {
        return Err(RedundantCashKernelError::Overflow);
    };
    let redundant_cash_per_share = RationalU128 {
        num: rcps_num,
        den: rcps_den,
    };

    let cash_asset_value_per_share =
        match reduce_i128_over_u128(net_cash_over_all_claims, input.common_shares) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

    let dividend_coverage_years_from_redundant_cash =
        if input.historical_annual_common_dividend == 0 {
            None
        } else {
            let Some((dy_num, dy_den)) = reduce_u256_over_u128(
                u256_of_u128(distributable_redundant_cash),
                input.historical_annual_common_dividend,
            ) else {
                return Err(RedundantCashKernelError::Overflow);
            };
            Some(RationalU128 {
                num: dy_num,
                den: dy_den,
            })
        };

    let (
        reported_return_on_tangible_equity,
        operating_return_on_operating_equity,
        redundant_cash_dilutes_operating_roe,
    ) = match compute_roe_outputs(
        total_reported_earnings,
        input.operating_earnings_before_cash_yield,
        input.redundant_cash_yield,
        tangible_common_equity,
        post_return_tangible_common_equity,
        distributable_redundant_cash,
    ) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let has_redundant_cash = distributable_redundant_cash > 0;
    let white_motor_repurchase_over_dividend_asymmetry = pro_rata_dividend_shortfall > 0
        && input.open_market_repurchase_cash_spent > 0
        && hoarded_redundant_cash >= pro_rata_dividend_shortfall;
    let westmoreland_buyback_exceeds_dividend = has_redundant_cash
        && input.open_market_repurchase_cash_spent > input.current_common_dividend_paid;
    let redundant_cash_masks_operating_loss =
        total_reported_earnings >= 0 && input.operating_earnings_before_cash_yield < 0;

    Ok(KernelRedundantCashAudit {
        total_reported_earnings,
        tangible_common_equity,
        net_current_assets,
        net_cash_over_all_claims,
        cash_reserve_floor,
        distributable_redundant_cash,
        post_return_cash,
        post_return_tangible_common_equity,
        remaining_cash_after_outflows,
        pro_rata_dividend_shortfall,
        hoarded_redundant_cash,
        redundant_cash_per_share,
        cash_asset_value_per_share,
        dividend_coverage_years_from_redundant_cash,
        reported_return_on_tangible_equity,
        operating_return_on_operating_equity,
        has_redundant_cash,
        white_motor_repurchase_over_dividend_asymmetry,
        westmoreland_buyback_exceeds_dividend,
        redundant_cash_masks_operating_loss,
        redundant_cash_dilutes_operating_roe,
    })
}
