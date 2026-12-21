//! Multi-period working-capital conversion, inventory-liquidation paradox,
//! and liquidating-value vs. reported-earnings cross-check (Graham and Dodd,
//! *Security Analysis*, Ch. 45, pp. 598-607: Manhattan Shirt 1929-1932,
//! Plymouth Cordage vs. H. R. Mallinson 1929-1932, and U.S. Rubber 1919-1920).

use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    SignedAcc256, U256, acc_add_i128, acc_to_i128, add_u256, add_u256_u128, mul_u128_wide,
    negative_i128_magnitude, non_negative_i128_to_u128, reduce_signed_u256_over_u128,
};

/// Single-date balance-sheet composition for a Ch. 45 working-capital
/// conversion audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelBalanceSheetSnapshot {
    /// Cash and marketable securities (valued at 100% in conservative liquidation).
    pub cash_and_marketable: u128,
    /// Accounts and notes receivable.
    pub receivables: u128,
    /// Merchandise and raw-material inventories.
    pub inventory: u128,
    /// Net fixed plant and miscellaneous tangible assets.
    pub fixed_and_other_assets: u128,
    /// Current liabilities (valued at 100% obligation).
    pub current_liabilities: u128,
    /// Funded long-term debt and prior preferred equity at effective par
    /// (valued at 100% obligation).
    pub long_term_debt_and_prior_claims: u128,
}

/// Inputs for [`evaluate_wc_conversion`].
///
/// Conservative realization weights (`receivables_weight_num / weight_den`,
/// `inventory_weight_num / weight_den`, `fixed_weight_num / weight_den`) are
/// explicit caller-supplied parameters in `[0, 1]`, never ambient defaults.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelWcConversionInput {
    /// Opening balance sheet at the start of the comparison window.
    pub opening: KernelBalanceSheetSnapshot,
    /// Ending balance sheet at the close of the comparison window.
    pub ending: KernelBalanceSheetSnapshot,
    /// Cumulative net income reported for common stock over the window.
    pub cumulative_reported_net_income: i128,
    /// Cumulative cash dividends paid to common stock over the window.
    pub cash_dividends_paid: u128,
    /// Net common equity issued (`> 0`) or retired/repurchased (`< 0`).
    pub net_equity_issuance: i128,
    /// Conservative realization weight numerator for receivables (`<= weight_den`).
    pub receivables_weight_num: u128,
    /// Conservative realization weight numerator for inventory (`<= weight_den`).
    pub inventory_weight_num: u128,
    /// Conservative realization weight numerator for fixed/other assets (`<= weight_den`).
    pub fixed_weight_num: u128,
    /// Common positive denominator for realization weights (`> 0`).
    pub weight_den: u128,
}

/// Output of [`evaluate_wc_conversion`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelWcConversionAudit {
    /// Opening net working capital (`cash + receivables + inventory - current_liabilities`).
    pub opening_net_working_capital: i128,
    /// Ending net working capital.
    pub ending_net_working_capital: i128,
    /// Change in net working capital (`ending - opening`).
    pub delta_net_working_capital: i128,
    /// Opening quick net current assets excluding inventory
    /// (`cash + receivables - current_liabilities`, Plymouth Cordage p. 601).
    pub opening_quick_net_assets: i128,
    /// Ending quick net current assets excluding inventory.
    pub ending_quick_net_assets: i128,
    /// Change in quick net current assets (`ending - opening`).
    pub delta_quick_net_assets: i128,
    /// Opening net cash minus all liabilities and prior claims
    /// (`cash - current_liabilities - long_term_debt_and_prior_claims`).
    pub opening_net_cash_position: i128,
    /// Ending net cash minus all liabilities and prior claims.
    pub ending_net_cash_position: i128,
    /// Change in net cash position (`ending - opening`).
    pub delta_net_cash_position: i128,
    /// Change in receivables (`ending - opening`).
    pub delta_receivables: i128,
    /// Change in inventories (`ending - opening`).
    pub delta_inventory: i128,
    /// Change in fixed and other assets (`ending - opening`).
    pub delta_fixed_and_other: i128,
    /// Change in current liabilities (`ending - opening`).
    pub delta_current_liabilities: i128,
    /// Change in total liabilities and prior claims (`ending - opening`).
    pub delta_total_debt_and_prior_claims: i128,
    /// Opening common book value (`total_assets - total_liabilities_and_prior_claims`).
    pub opening_common_book_value: i128,
    /// Ending common book value.
    pub ending_common_book_value: i128,
    /// Change in common book value (`ending - opening`).
    pub delta_common_book_value: i128,
    /// Book-value change indicated by reported earnings and owner flows
    /// (`cumulative_reported_net_income - cash_dividends_paid + net_equity_issuance`).
    pub indicated_book_change_from_income: i128,
    /// Direct surplus and reserve discrepancy
    /// (`delta_common_book_value - indicated_book_change_from_income`).
    pub surplus_and_reserve_discrepancy: i128,
    /// Opening conservative estimated liquidating value, reduced.
    pub opening_liquidating_value: RationalI128,
    /// Ending conservative estimated liquidating value, reduced.
    pub ending_liquidating_value: RationalI128,
    /// Change in conservative liquidating value (`ending - opening`), reduced.
    pub delta_liquidating_value: RationalI128,
    /// Total economic gain on liquidation basis adjusted for dividends and
    /// equity issuance (`delta_liquidating_value + cash_dividends_paid - net_equity_issuance`),
    /// reduced (Manhattan Shirt p. 604).
    pub total_liquidating_gain_including_dividends: RationalI128,
    /// Haircut conversion wedge (`delta_liquidating_value - delta_common_book_value`),
    /// equal to `-((1 - w_rec) * delta_rec + (1 - w_inv) * delta_inv + (1 - w_fixed) * delta_fixed)`,
    /// reduced.
    pub liquidation_conversion_advantage: RationalI128,
    /// True iff `cumulative_reported_net_income < 0 && delta_liquidating_value > 0`
    /// (Manhattan Shirt 1929-1932 paradox: accounting loss alongside rising
    /// conservative liquidating value).
    pub manhattan_shirt_paradox: bool,
    /// True iff `cumulative_reported_net_income > 0 && delta_quick_net_assets < 0`
    /// (U.S. Rubber 1919-1920 warning: reported profit alongside shrinking
    /// quick liquidity due to inventory/debt expansion).
    pub us_rubber_liquidity_deterioration: bool,
    /// True iff `cumulative_reported_net_income > 0 && delta_liquidating_value < 0`
    /// (reported profit alongside declining conservative liquidating value).
    pub us_rubber_liquidating_erosion: bool,
}

/// Validation or arithmetic failure in [`evaluate_wc_conversion`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WcConversionKernelError {
    ZeroWeightDenominator,
    WeightExceedsOne,
    Overflow,
}

#[allow(clippy::question_mark)]
fn sum_four_u256(a: U256, b: U256, c: U256, d: U256) -> Option<U256> {
    let Some(s1) = add_u256(a, b) else {
        return None;
    };
    let Some(s2) = add_u256(s1, c) else {
        return None;
    };
    add_u256(s2, d)
}

#[allow(clippy::question_mark)]
fn sum_three_u256(a: U256, b: U256, c: U256) -> Option<U256> {
    let Some(s1) = add_u256(a, b) else {
        return None;
    };
    add_u256(s1, c)
}

#[allow(clippy::question_mark)]
fn acc_sub(lhs: SignedAcc256, rhs: SignedAcc256) -> Option<SignedAcc256> {
    let Some(pos) = add_u256(lhs.pos, rhs.neg) else {
        return None;
    };
    let Some(neg) = add_u256(lhs.neg, rhs.pos) else {
        return None;
    };
    Some(SignedAcc256 { pos, neg })
}

/// Reduce `(pos - neg) / den` (`den > 0`) in 256 bits before narrowing the
/// reduced numerator to `i128`.
#[allow(clippy::question_mark)]
fn signed_scaled_ratio(pos: U256, neg: U256, den: u128) -> Option<RationalI128> {
    let Some((num, red_den)) = reduce_signed_u256_over_u128(pos, neg, den) else {
        return None;
    };
    Some(RationalI128 { num, den: red_den })
}

#[allow(clippy::question_mark)]
fn snapshot_scaled_liquidation(
    s: KernelBalanceSheetSnapshot,
    w_rec: u128,
    w_inv: u128,
    w_fixed: u128,
    den: u128,
) -> Option<SignedAcc256> {
    let Some(pos) = sum_four_u256(
        mul_u128_wide(den, s.cash_and_marketable),
        mul_u128_wide(w_rec, s.receivables),
        mul_u128_wide(w_inv, s.inventory),
        mul_u128_wide(w_fixed, s.fixed_and_other_assets),
    ) else {
        return None;
    };
    let Some(neg) = add_u256(
        mul_u128_wide(den, s.current_liabilities),
        mul_u128_wide(den, s.long_term_debt_and_prior_claims),
    ) else {
        return None;
    };
    Some(SignedAcc256 { pos, neg })
}

#[derive(Debug, Clone, Copy)]
struct SnapshotStocksAcc {
    nwc: SignedAcc256,
    quick: SignedAcc256,
    net_cash: SignedAcc256,
    book: SignedAcc256,
    debt: SignedAcc256,
}

#[allow(clippy::question_mark)]
fn snapshot_stocks_acc(s: KernelBalanceSheetSnapshot) -> Option<SnapshotStocksAcc> {
    let z = U256 { hi: 0, lo: 0 };
    let Some(cash_u) = add_u256_u128(z, s.cash_and_marketable) else {
        return None;
    };
    let Some(quick_pos) = add_u256_u128(cash_u, s.receivables) else {
        return None;
    };
    let Some(nwc_pos) = add_u256_u128(quick_pos, s.inventory) else {
        return None;
    };
    let Some(book_pos) = add_u256_u128(nwc_pos, s.fixed_and_other_assets) else {
        return None;
    };
    let Some(cl_u) = add_u256_u128(z, s.current_liabilities) else {
        return None;
    };
    let Some(debt_u) = add_u256_u128(cl_u, s.long_term_debt_and_prior_claims) else {
        return None;
    };
    Some(SnapshotStocksAcc {
        nwc: SignedAcc256 {
            pos: nwc_pos,
            neg: cl_u,
        },
        quick: SignedAcc256 {
            pos: quick_pos,
            neg: cl_u,
        },
        net_cash: SignedAcc256 {
            pos: cash_u,
            neg: debt_u,
        },
        book: SignedAcc256 {
            pos: book_pos,
            neg: debt_u,
        },
        debt: SignedAcc256 {
            pos: debt_u,
            neg: z,
        },
    })
}

#[allow(clippy::question_mark)]
fn diff_u128_to_i128(ending: u128, opening: u128) -> Option<i128> {
    let z = U256 { hi: 0, lo: 0 };
    let Some(pos) = add_u256_u128(z, ending) else {
        return None;
    };
    let Some(neg) = add_u256_u128(z, opening) else {
        return None;
    };
    acc_to_i128(SignedAcc256 { pos, neg })
}

#[derive(Debug, Clone, Copy)]
struct LiquidationOutputs {
    opening_liquidating_value: RationalI128,
    ending_liquidating_value: RationalI128,
    delta_liquidating_value: RationalI128,
    total_liquidating_gain_including_dividends: RationalI128,
    liquidation_conversion_advantage: RationalI128,
}

#[allow(clippy::question_mark)]
fn compute_liquidation_outputs(input: &KernelWcConversionInput) -> Option<LiquidationOutputs> {
    let den = input.weight_den;
    let Some(open_liq_acc) = snapshot_scaled_liquidation(
        input.opening,
        input.receivables_weight_num,
        input.inventory_weight_num,
        input.fixed_weight_num,
        den,
    ) else {
        return None;
    };
    let Some(end_liq_acc) = snapshot_scaled_liquidation(
        input.ending,
        input.receivables_weight_num,
        input.inventory_weight_num,
        input.fixed_weight_num,
        den,
    ) else {
        return None;
    };
    let Some(delta_liq_acc) = acc_sub(end_liq_acc, open_liq_acc) else {
        return None;
    };

    let Some(opening_liquidating_value) =
        signed_scaled_ratio(open_liq_acc.pos, open_liq_acc.neg, den)
    else {
        return None;
    };
    let Some(ending_liquidating_value) = signed_scaled_ratio(end_liq_acc.pos, end_liq_acc.neg, den)
    else {
        return None;
    };
    let Some(delta_liquidating_value) =
        signed_scaled_ratio(delta_liq_acc.pos, delta_liq_acc.neg, den)
    else {
        return None;
    };

    // Total liquidating gain = delta_liq + cash_dividends_paid - net_equity_issuance.
    let div_scaled = mul_u128_wide(den, input.cash_dividends_paid);
    let Some(gain_pos_1) = add_u256(delta_liq_acc.pos, div_scaled) else {
        return None;
    };
    let (gain_pos, gain_neg) =
        if let Some(iss_u) = non_negative_i128_to_u128(input.net_equity_issuance) {
            let Some(neg) = add_u256(delta_liq_acc.neg, mul_u128_wide(den, iss_u)) else {
                return None;
            };
            (gain_pos_1, neg)
        } else if let Some(ret_mag) = negative_i128_magnitude(input.net_equity_issuance) {
            let Some(pos) = add_u256(gain_pos_1, mul_u128_wide(den, ret_mag)) else {
                return None;
            };
            (pos, delta_liq_acc.neg)
        } else {
            return None;
        };
    let Some(total_liquidating_gain_including_dividends) =
        signed_scaled_ratio(gain_pos, gain_neg, den)
    else {
        return None;
    };

    // Exact haircut wedge:
    // adv = ((h_rec * open_rec + h_inv * open_inv + h_fixed * open_fixed)
    //      - (h_rec * end_rec  + h_inv * end_inv  + h_fixed * end_fixed)) / den.
    let h_rec = den - input.receivables_weight_num;
    let h_inv = den - input.inventory_weight_num;
    let h_fixed = den - input.fixed_weight_num;
    let Some(adv_pos) = sum_three_u256(
        mul_u128_wide(h_rec, input.opening.receivables),
        mul_u128_wide(h_inv, input.opening.inventory),
        mul_u128_wide(h_fixed, input.opening.fixed_and_other_assets),
    ) else {
        return None;
    };
    let Some(adv_neg) = sum_three_u256(
        mul_u128_wide(h_rec, input.ending.receivables),
        mul_u128_wide(h_inv, input.ending.inventory),
        mul_u128_wide(h_fixed, input.ending.fixed_and_other_assets),
    ) else {
        return None;
    };
    let Some(liquidation_conversion_advantage) = signed_scaled_ratio(adv_pos, adv_neg, den) else {
        return None;
    };

    Some(LiquidationOutputs {
        opening_liquidating_value,
        ending_liquidating_value,
        delta_liquidating_value,
        total_liquidating_gain_including_dividends,
        liquidation_conversion_advantage,
    })
}

#[derive(Debug, Clone, Copy)]
struct LiquidityOutputs {
    opening_net_working_capital: i128,
    ending_net_working_capital: i128,
    delta_net_working_capital: i128,
    opening_quick_net_assets: i128,
    ending_quick_net_assets: i128,
    delta_quick_net_assets: i128,
    opening_net_cash_position: i128,
    ending_net_cash_position: i128,
    delta_net_cash_position: i128,
}

#[allow(clippy::question_mark)]
fn compute_liquidity_outputs(
    open_s: &SnapshotStocksAcc,
    end_s: &SnapshotStocksAcc,
) -> Option<LiquidityOutputs> {
    let Some(opening_net_working_capital) = acc_to_i128(open_s.nwc) else {
        return None;
    };
    let Some(ending_net_working_capital) = acc_to_i128(end_s.nwc) else {
        return None;
    };
    let Some(delta_nwc_acc) = acc_sub(end_s.nwc, open_s.nwc) else {
        return None;
    };
    let Some(delta_net_working_capital) = acc_to_i128(delta_nwc_acc) else {
        return None;
    };
    let Some(opening_quick_net_assets) = acc_to_i128(open_s.quick) else {
        return None;
    };
    let Some(ending_quick_net_assets) = acc_to_i128(end_s.quick) else {
        return None;
    };
    let Some(delta_quick_acc) = acc_sub(end_s.quick, open_s.quick) else {
        return None;
    };
    let Some(delta_quick_net_assets) = acc_to_i128(delta_quick_acc) else {
        return None;
    };
    let Some(opening_net_cash_position) = acc_to_i128(open_s.net_cash) else {
        return None;
    };
    let Some(ending_net_cash_position) = acc_to_i128(end_s.net_cash) else {
        return None;
    };
    let Some(delta_net_cash_acc) = acc_sub(end_s.net_cash, open_s.net_cash) else {
        return None;
    };
    let Some(delta_net_cash_position) = acc_to_i128(delta_net_cash_acc) else {
        return None;
    };
    Some(LiquidityOutputs {
        opening_net_working_capital,
        ending_net_working_capital,
        delta_net_working_capital,
        opening_quick_net_assets,
        ending_quick_net_assets,
        delta_quick_net_assets,
        opening_net_cash_position,
        ending_net_cash_position,
        delta_net_cash_position,
    })
}

#[derive(Debug, Clone, Copy)]
struct AssetDebtDeltas {
    receivables: i128,
    inventory: i128,
    fixed_and_other: i128,
    current_liabilities: i128,
    total_debt_and_prior_claims: i128,
}

#[allow(clippy::question_mark)]
fn compute_asset_debt_deltas(
    input: &KernelWcConversionInput,
    open_s: &SnapshotStocksAcc,
    end_s: &SnapshotStocksAcc,
) -> Option<AssetDebtDeltas> {
    let Some(receivables) = diff_u128_to_i128(input.ending.receivables, input.opening.receivables)
    else {
        return None;
    };
    let Some(inventory) = diff_u128_to_i128(input.ending.inventory, input.opening.inventory) else {
        return None;
    };
    let Some(fixed_and_other) = diff_u128_to_i128(
        input.ending.fixed_and_other_assets,
        input.opening.fixed_and_other_assets,
    ) else {
        return None;
    };
    let Some(current_liabilities) = diff_u128_to_i128(
        input.ending.current_liabilities,
        input.opening.current_liabilities,
    ) else {
        return None;
    };
    let Some(delta_debt_acc) = acc_sub(end_s.debt, open_s.debt) else {
        return None;
    };
    let Some(total_debt_and_prior_claims) = acc_to_i128(delta_debt_acc) else {
        return None;
    };
    Some(AssetDebtDeltas {
        receivables,
        inventory,
        fixed_and_other,
        current_liabilities,
        total_debt_and_prior_claims,
    })
}

#[derive(Debug, Clone, Copy)]
struct BookSurplusOutputs {
    opening_common_book_value: i128,
    ending_common_book_value: i128,
    delta_common_book_value: i128,
    indicated_book_change_from_income: i128,
    surplus_and_reserve_discrepancy: i128,
}

#[allow(clippy::question_mark)]
fn compute_book_surplus_outputs(
    input: &KernelWcConversionInput,
    open_s: &SnapshotStocksAcc,
    end_s: &SnapshotStocksAcc,
) -> Option<BookSurplusOutputs> {
    let Some(opening_common_book_value) = acc_to_i128(open_s.book) else {
        return None;
    };
    let Some(ending_common_book_value) = acc_to_i128(end_s.book) else {
        return None;
    };
    let Some(delta_book_acc) = acc_sub(end_s.book, open_s.book) else {
        return None;
    };
    let Some(delta_common_book_value) = acc_to_i128(delta_book_acc) else {
        return None;
    };
    let Some(ind_1) = acc_add_i128(SignedAcc256::ZERO, input.cumulative_reported_net_income) else {
        return None;
    };
    let Some(ind_neg) = add_u256_u128(ind_1.neg, input.cash_dividends_paid) else {
        return None;
    };
    let Some(ind_acc) = acc_add_i128(
        SignedAcc256 {
            pos: ind_1.pos,
            neg: ind_neg,
        },
        input.net_equity_issuance,
    ) else {
        return None;
    };
    let Some(indicated_book_change_from_income) = acc_to_i128(ind_acc) else {
        return None;
    };
    let Some(disc_acc) = acc_sub(delta_book_acc, ind_acc) else {
        return None;
    };
    let Some(surplus_and_reserve_discrepancy) = acc_to_i128(disc_acc) else {
        return None;
    };
    Some(BookSurplusOutputs {
        opening_common_book_value,
        ending_common_book_value,
        delta_common_book_value,
        indicated_book_change_from_income,
        surplus_and_reserve_discrepancy,
    })
}

/// Evaluate Ch. 45 working-capital conversion, quick-liquidity trajectory,
/// clean-surplus book discrepancy, and conservative liquidating-value conversion.
#[allow(clippy::question_mark)]
pub fn evaluate_wc_conversion(
    input: KernelWcConversionInput,
) -> Result<KernelWcConversionAudit, WcConversionKernelError> {
    if input.weight_den == 0 {
        return Err(WcConversionKernelError::ZeroWeightDenominator);
    }
    if input.receivables_weight_num > input.weight_den
        || input.inventory_weight_num > input.weight_den
        || input.fixed_weight_num > input.weight_den
    {
        return Err(WcConversionKernelError::WeightExceedsOne);
    }

    let Some(open_s) = snapshot_stocks_acc(input.opening) else {
        return Err(WcConversionKernelError::Overflow);
    };
    let Some(end_s) = snapshot_stocks_acc(input.ending) else {
        return Err(WcConversionKernelError::Overflow);
    };
    let Some(liquidity) = compute_liquidity_outputs(&open_s, &end_s) else {
        return Err(WcConversionKernelError::Overflow);
    };
    let Some(deltas) = compute_asset_debt_deltas(&input, &open_s, &end_s) else {
        return Err(WcConversionKernelError::Overflow);
    };
    let Some(book) = compute_book_surplus_outputs(&input, &open_s, &end_s) else {
        return Err(WcConversionKernelError::Overflow);
    };
    let Some(liq) = compute_liquidation_outputs(&input) else {
        return Err(WcConversionKernelError::Overflow);
    };

    Ok(KernelWcConversionAudit {
        opening_net_working_capital: liquidity.opening_net_working_capital,
        ending_net_working_capital: liquidity.ending_net_working_capital,
        delta_net_working_capital: liquidity.delta_net_working_capital,
        opening_quick_net_assets: liquidity.opening_quick_net_assets,
        ending_quick_net_assets: liquidity.ending_quick_net_assets,
        delta_quick_net_assets: liquidity.delta_quick_net_assets,
        opening_net_cash_position: liquidity.opening_net_cash_position,
        ending_net_cash_position: liquidity.ending_net_cash_position,
        delta_net_cash_position: liquidity.delta_net_cash_position,
        delta_receivables: deltas.receivables,
        delta_inventory: deltas.inventory,
        delta_fixed_and_other: deltas.fixed_and_other,
        delta_current_liabilities: deltas.current_liabilities,
        delta_total_debt_and_prior_claims: deltas.total_debt_and_prior_claims,
        opening_common_book_value: book.opening_common_book_value,
        ending_common_book_value: book.ending_common_book_value,
        delta_common_book_value: book.delta_common_book_value,
        indicated_book_change_from_income: book.indicated_book_change_from_income,
        surplus_and_reserve_discrepancy: book.surplus_and_reserve_discrepancy,
        opening_liquidating_value: liq.opening_liquidating_value,
        ending_liquidating_value: liq.ending_liquidating_value,
        delta_liquidating_value: liq.delta_liquidating_value,
        total_liquidating_gain_including_dividends: liq.total_liquidating_gain_including_dividends,
        liquidation_conversion_advantage: liq.liquidation_conversion_advantage,
        manhattan_shirt_paradox: input.cumulative_reported_net_income < 0
            && liq.delta_liquidating_value.num > 0,
        us_rubber_liquidity_deterioration: input.cumulative_reported_net_income > 0
            && liquidity.delta_quick_net_assets < 0,
        us_rubber_liquidating_erosion: input.cumulative_reported_net_income > 0
            && liq.delta_liquidating_value.num < 0,
    })
}
