//! Ch. 45 (pp. 598-607): Multi-year comparative balance-sheet verification of
//! reported cumulative earnings ("Where did the reported earnings go?"),
//! financing-adjusted real working-capital change, and masked cumulative
//! losses (U.S. Industrial Alcohol 1929-1938, Stewart Warner 1925-1932,
//! Plymouth Cordage vs. H. R. Mallinson 1929-1932).

use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    SignedAcc256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256_u128,
    checked_sub_u128_to_i128, gcd_u128, negate_u128_to_i128, negative_i128_magnitude,
    non_negative_i128_to_u128, u128_to_non_negative_i128,
};

/// Inputs for a Ch. 45 comparative balance-sheet earnings verification audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelBalanceSheetEarningsInput {
    /// Sum of reported net income for common over the multi-year window.
    pub reported_cumulative_earnings: i128,
    /// Total cash dividends paid to common stockholders over the window.
    pub cumulative_dividends_paid: u128,
    /// Cash proceeds received from issuing new common stock over the window.
    pub new_capital_stock_proceeds: u128,
    /// Cash outlays spent repurchasing or retiring common stock over the window.
    pub stock_repurchase_outlays: u128,
    /// Opening net working capital (current assets minus current liabilities).
    pub opening_net_working_capital: i128,
    /// Ending net working capital (current assets minus current liabilities).
    pub ending_net_working_capital: i128,
    /// Opening net fixed and miscellaneous non-current tangible assets.
    pub opening_net_fixed_and_other_assets: u128,
    /// Ending net fixed and miscellaneous non-current tangible assets.
    pub ending_net_fixed_and_other_assets: u128,
    /// Opening senior obligations (funded debt plus preferred stock).
    pub opening_senior_obligations: u128,
    /// Ending senior obligations (funded debt plus preferred stock).
    pub ending_senior_obligations: u128,
    /// Reference common share count for per-share reconciliation (must be > 0).
    pub common_shares: u128,
    /// Number of annual (one-year) reporting periods in the comparative window (must be > 0).
    ///
    /// Cumulative earnings are divided by `period_count` to form the annualized
    /// earnings and annual EPS outputs, so callers must pass a whole-year count.
    pub period_count: u128,
}

/// Complete exact output of a Ch. 45 comparative balance-sheet earnings proof.
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelBalanceSheetEarningsAudit {
    /// Implied opening common equity (`opening_wc + opening_fixed - opening_senior`).
    pub opening_common_equity: i128,
    /// Implied ending common equity (`ending_wc + ending_fixed - ending_senior`).
    pub ending_common_equity: i128,
    /// Net external equity capital raised (`new_stock_proceeds - repurchase_outlays`).
    pub net_external_equity_inflow: i128,
    /// Headline change in net working capital (`ending_wc - opening_wc`).
    pub nominal_working_capital_change: i128,
    /// Real change in net working capital excluding external equity financing
    /// (`nominal_working_capital_change - net_external_equity_inflow`).
    pub real_working_capital_change: i128,
    /// Change in net fixed and other non-current assets (`ending_fixed - opening_fixed`).
    pub net_fixed_asset_change: i128,
    /// Net reduction in senior obligations (`opening_senior - ending_senior`).
    pub senior_obligation_reduction: i128,
    /// Reported retained earnings (`reported_cumulative_earnings - cumulative_dividends_paid`).
    pub reported_retained_earnings: i128,
    /// Balance-sheet-indicated (verified) cumulative earnings
    /// (`(ending_equity - opening_equity) + dividends - net_external_equity_inflow`).
    pub verified_cumulative_earnings: i128,
    /// Balance-sheet-indicated retained earnings (`verified_cumulative_earnings - dividends`).
    pub verified_retained_earnings: i128,
    /// Unexplained income-account overstatement / direct surplus charge gap
    /// (`reported_cumulative_earnings - verified_cumulative_earnings`).
    pub unaccounted_earnings_gap: i128,
    /// Annualized reported earnings (`reported_cumulative_earnings / period_count`).
    pub reported_annual_earnings: RationalI128,
    /// Annualized balance-sheet-verified earnings (`verified_cumulative_earnings / period_count`).
    pub verified_annual_earnings: RationalI128,
    /// Cumulative unexplained earnings gap per common share (`unaccounted_gap / common_shares`).
    pub unaccounted_gap_per_share: RationalI128,
    /// Annualized reported earnings per share (`reported / (period_count * common_shares)`).
    pub reported_annual_eps: RationalI128,
    /// Annualized balance-sheet-verified earnings per share (`verified / (period_count * common_shares)`).
    pub verified_annual_eps: RationalI128,
    /// True when `unaccounted_earnings_gap > 0` (`verified < reported`).
    pub reported_earnings_overstated: bool,
    /// True when `reported_cumulative_earnings >= 0` while `verified_cumulative_earnings < 0`.
    pub masked_cumulative_loss: bool,
    /// True when `real_working_capital_change < 0`.
    pub working_capital_eroded_ex_financing: bool,
    /// True when `unaccounted_earnings_gap == 0`.
    pub earnings_fully_corroborated: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_balance_sheet_earnings_proof`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum BalanceSheetEarningsKernelError {
    /// Common share count must be strictly positive.
    ZeroCommonShares,
    /// Comparative window period count must be strictly positive.
    ZeroPeriodCount,
    /// Exact integer or rational reduction exceeded `u128`/`i128` bounds.
    Overflow,
}

#[allow(clippy::question_mark)]
fn acc_sub_i128(acc: SignedAcc256, v: i128) -> Option<SignedAcc256> {
    if let Some(v_u) = non_negative_i128_to_u128(v) {
        let Some(neg) = add_u256_u128(acc.neg, v_u) else {
            return None;
        };
        Some(SignedAcc256 { pos: acc.pos, neg })
    } else {
        let Some(v_mag) = negative_i128_magnitude(v) else {
            return None;
        };
        let Some(pos) = add_u256_u128(acc.pos, v_mag) else {
            return None;
        };
        Some(SignedAcc256 { pos, neg: acc.neg })
    }
}

#[allow(clippy::question_mark)]
fn acc_add_u128_pos(acc: SignedAcc256, v: u128) -> Option<SignedAcc256> {
    let Some(pos) = add_u256_u128(acc.pos, v) else {
        return None;
    };
    Some(SignedAcc256 { pos, neg: acc.neg })
}

#[allow(clippy::question_mark)]
fn acc_add_u128_neg(acc: SignedAcc256, v: u128) -> Option<SignedAcc256> {
    let Some(neg) = add_u256_u128(acc.neg, v) else {
        return None;
    };
    Some(SignedAcc256 { pos: acc.pos, neg })
}

#[allow(clippy::question_mark)]
fn equity_from_components(wc: i128, fixed: u128, senior: u128) -> Option<i128> {
    let Some(a1) = acc_add_i128(SignedAcc256::ZERO, wc) else {
        return None;
    };
    let Some(a2) = acc_add_u128_pos(a1, fixed) else {
        return None;
    };
    let Some(a3) = acc_add_u128_neg(a2, senior) else {
        return None;
    };
    acc_to_i128(a3)
}

#[allow(clippy::question_mark)]
fn sub_i128_exact(a: i128, b: i128) -> Option<i128> {
    let Some(a1) = acc_add_i128(SignedAcc256::ZERO, a) else {
        return None;
    };
    let Some(a2) = acc_sub_i128(a1, b) else {
        return None;
    };
    acc_to_i128(a2)
}

#[allow(clippy::question_mark)]
fn sub_i128_u128_exact(a: i128, b: u128) -> Option<i128> {
    let Some(a1) = acc_add_i128(SignedAcc256::ZERO, a) else {
        return None;
    };
    let Some(a2) = acc_add_u128_neg(a1, b) else {
        return None;
    };
    acc_to_i128(a2)
}

#[allow(clippy::question_mark)]
fn reduce_i128_over_product(val: i128, d1: u128, d2: u128) -> Option<RationalI128> {
    if d1 == 0 || d2 == 0 {
        return None;
    }
    if val == 0 {
        return Some(RationalI128 { num: 0, den: 1 });
    }
    let mag_u = abs_i128_to_u128(val);
    let g1 = gcd_u128(mag_u, d1);
    let m1 = mag_u / g1;
    let d1_red = d1 / g1;
    let g2 = gcd_u128(m1, d2);
    let m2 = m1 / g2;
    let d2_red = d2 / g2;
    let Some(den) = d1_red.checked_mul(d2_red) else {
        return None;
    };
    let num = if val < 0 {
        let Some(n) = negate_u128_to_i128(m2) else {
            return None;
        };
        n
    } else {
        let Some(n) = u128_to_non_negative_i128(m2) else {
            return None;
        };
        n
    };
    Some(RationalI128 { num, den })
}

struct VerifiedDeltas {
    opening_common_equity: i128,
    ending_common_equity: i128,
    net_external_equity_inflow: i128,
    nominal_working_capital_change: i128,
    real_working_capital_change: i128,
    net_fixed_asset_change: i128,
    senior_obligation_reduction: i128,
    reported_retained_earnings: i128,
    verified_cumulative_earnings: i128,
    verified_retained_earnings: i128,
    unaccounted_earnings_gap: i128,
}

#[allow(clippy::question_mark, clippy::too_many_lines)]
fn compute_verified_deltas(input: KernelBalanceSheetEarningsInput) -> Option<VerifiedDeltas> {
    let Some(opening_common_equity) = equity_from_components(
        input.opening_net_working_capital,
        input.opening_net_fixed_and_other_assets,
        input.opening_senior_obligations,
    ) else {
        return None;
    };
    let Some(ending_common_equity) = equity_from_components(
        input.ending_net_working_capital,
        input.ending_net_fixed_and_other_assets,
        input.ending_senior_obligations,
    ) else {
        return None;
    };
    let Some(net_external_equity_inflow) = checked_sub_u128_to_i128(
        input.new_capital_stock_proceeds,
        input.stock_repurchase_outlays,
    ) else {
        return None;
    };
    let Some(nominal_working_capital_change) = sub_i128_exact(
        input.ending_net_working_capital,
        input.opening_net_working_capital,
    ) else {
        return None;
    };
    let Some(real_working_capital_change) =
        sub_i128_exact(nominal_working_capital_change, net_external_equity_inflow)
    else {
        return None;
    };
    let Some(net_fixed_asset_change) = checked_sub_u128_to_i128(
        input.ending_net_fixed_and_other_assets,
        input.opening_net_fixed_and_other_assets,
    ) else {
        return None;
    };
    let Some(senior_obligation_reduction) = checked_sub_u128_to_i128(
        input.opening_senior_obligations,
        input.ending_senior_obligations,
    ) else {
        return None;
    };
    let Some(reported_retained_earnings) = sub_i128_u128_exact(
        input.reported_cumulative_earnings,
        input.cumulative_dividends_paid,
    ) else {
        return None;
    };

    // Accumulate verified cumulative earnings directly in SignedAcc256 from all raw components.
    let Some(v1) = acc_add_i128(SignedAcc256::ZERO, ending_common_equity) else {
        return None;
    };
    let Some(v2) = acc_sub_i128(v1, opening_common_equity) else {
        return None;
    };
    let Some(v3) = acc_add_u128_pos(v2, input.cumulative_dividends_paid) else {
        return None;
    };
    let Some(v4) = acc_sub_i128(v3, net_external_equity_inflow) else {
        return None;
    };
    let Some(verified_cumulative_earnings) = acc_to_i128(v4) else {
        return None;
    };

    let Some(verified_retained_earnings) = sub_i128_u128_exact(
        verified_cumulative_earnings,
        input.cumulative_dividends_paid,
    ) else {
        return None;
    };
    let Some(unaccounted_earnings_gap) = sub_i128_exact(
        input.reported_cumulative_earnings,
        verified_cumulative_earnings,
    ) else {
        return None;
    };

    Some(VerifiedDeltas {
        opening_common_equity,
        ending_common_equity,
        net_external_equity_inflow,
        nominal_working_capital_change,
        real_working_capital_change,
        net_fixed_asset_change,
        senior_obligation_reduction,
        reported_retained_earnings,
        verified_cumulative_earnings,
        verified_retained_earnings,
        unaccounted_earnings_gap,
    })
}

/// Evaluates a Ch. 45 multi-year comparative balance-sheet earnings proof.
///
/// # Errors
///
/// Returns [`BalanceSheetEarningsKernelError`] in strict validation precedence:
/// `ZeroCommonShares`, `ZeroPeriodCount`, or `Overflow`.
pub fn evaluate_balance_sheet_earnings_proof(
    input: KernelBalanceSheetEarningsInput,
) -> Result<KernelBalanceSheetEarningsAudit, BalanceSheetEarningsKernelError> {
    if input.common_shares == 0 {
        return Err(BalanceSheetEarningsKernelError::ZeroCommonShares);
    }
    if input.period_count == 0 {
        return Err(BalanceSheetEarningsKernelError::ZeroPeriodCount);
    }

    let Some(d) = compute_verified_deltas(input) else {
        return Err(BalanceSheetEarningsKernelError::Overflow);
    };
    let Ok(reported_annual_earnings) =
        reduce_rational_i128(input.reported_cumulative_earnings, input.period_count)
    else {
        return Err(BalanceSheetEarningsKernelError::Overflow);
    };
    let Ok(verified_annual_earnings) =
        reduce_rational_i128(d.verified_cumulative_earnings, input.period_count)
    else {
        return Err(BalanceSheetEarningsKernelError::Overflow);
    };
    let Ok(unaccounted_gap_per_share) =
        reduce_rational_i128(d.unaccounted_earnings_gap, input.common_shares)
    else {
        return Err(BalanceSheetEarningsKernelError::Overflow);
    };
    let Some(reported_annual_eps) = reduce_i128_over_product(
        input.reported_cumulative_earnings,
        input.period_count,
        input.common_shares,
    ) else {
        return Err(BalanceSheetEarningsKernelError::Overflow);
    };
    let Some(verified_annual_eps) = reduce_i128_over_product(
        d.verified_cumulative_earnings,
        input.period_count,
        input.common_shares,
    ) else {
        return Err(BalanceSheetEarningsKernelError::Overflow);
    };

    Ok(KernelBalanceSheetEarningsAudit {
        opening_common_equity: d.opening_common_equity,
        ending_common_equity: d.ending_common_equity,
        net_external_equity_inflow: d.net_external_equity_inflow,
        nominal_working_capital_change: d.nominal_working_capital_change,
        real_working_capital_change: d.real_working_capital_change,
        net_fixed_asset_change: d.net_fixed_asset_change,
        senior_obligation_reduction: d.senior_obligation_reduction,
        reported_retained_earnings: d.reported_retained_earnings,
        verified_cumulative_earnings: d.verified_cumulative_earnings,
        verified_retained_earnings: d.verified_retained_earnings,
        unaccounted_earnings_gap: d.unaccounted_earnings_gap,
        reported_annual_earnings,
        verified_annual_earnings,
        unaccounted_gap_per_share,
        reported_annual_eps,
        verified_annual_eps,
        reported_earnings_overstated: d.unaccounted_earnings_gap > 0,
        masked_cumulative_loss: input.reported_cumulative_earnings >= 0
            && d.verified_cumulative_earnings < 0,
        working_capital_eroded_ex_financing: d.real_working_capital_change < 0,
        earnings_fully_corroborated: d.unaccounted_earnings_gap == 0,
    })
}
