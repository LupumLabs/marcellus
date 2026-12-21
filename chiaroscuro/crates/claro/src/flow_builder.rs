use scuro::{Currency, Decimal, Money, NonNegativeMoney};

use crate::{FREE_DRIVER_COUNT, FirmFundamentalState, FreeDriverIndex, PeriodFlowProposal};

/// Sentinel error for checked base-10 arithmetic overflow while constructing a
/// period flow proposal.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(crate) struct ArithmeticOverflow;

pub(crate) fn checked_add(lhs: Decimal, rhs: Decimal) -> Result<Decimal, ArithmeticOverflow> {
    lhs.checked_add(rhs).ok_or(ArithmeticOverflow)
}

pub(crate) fn checked_sub(lhs: Decimal, rhs: Decimal) -> Result<Decimal, ArithmeticOverflow> {
    lhs.checked_sub(rhs).ok_or(ArithmeticOverflow)
}

pub(crate) fn checked_mul(lhs: Decimal, rhs: Decimal) -> Result<Decimal, ArithmeticOverflow> {
    lhs.checked_mul(rhs).ok_or(ArithmeticOverflow)
}

/// Scale a non-negative base (stock, pre-tax income, or common earnings) by a
/// unit-interval rate.
///
/// Exact boundary rates (`0` and `1`) preserve the exact zero or full base
/// without rounding loss so sub-cent stocks, taxes, and payouts resolve
/// cleanly at rate `1`. Strictly fractional rates (`0 < rate < 1`) round to
/// two decimal places and clamp at `base` so fractional deductions never
/// exceed their positive base; sub-cent residuals below `$0.005` under
/// fractional rates carry forward unchanged until retired at rate `1`.
pub(crate) fn scale_non_negative_amount(
    base: Decimal,
    rate: Decimal,
) -> Result<Decimal, ArithmeticOverflow> {
    if rate.is_zero() || base.is_zero() {
        return Ok(Decimal::ZERO);
    }
    if rate == Decimal::ONE {
        return Ok(base);
    }
    Ok(checked_mul(base, rate)?.round_dp(2).min(base))
}

pub(crate) fn nn_money(amount: Decimal, currency: Currency) -> NonNegativeMoney {
    NonNegativeMoney::new(amount.max(Decimal::ZERO), currency)
        .unwrap_or_else(|_| NonNegativeMoney::zero(currency))
}

/// Convert the canonical nine free economic drivers into an accounting-ready
/// [`PeriodFlowProposal`] against `current_state` and `prev_rev`.
pub(crate) fn drivers_to_flow_proposal(
    current_state: &FirmFundamentalState,
    prev_rev: Decimal,
    drivers: &[Decimal; FREE_DRIVER_COUNT],
) -> Result<PeriodFlowProposal, ArithmeticOverflow> {
    let currency = current_state.currency();
    let zero = Money::zero(currency);
    let zero_nn = NonNegativeMoney::zero(currency);

    let rev_growth = drivers[FreeDriverIndex::RevenueGrowth.index()];
    let op_margin = drivers[FreeDriverIndex::OperatingMargin.index()];
    let dep_rate = drivers[FreeDriverIndex::DepreciationRateOnPpe.index()];
    let capex_ratio = drivers[FreeDriverIndex::CapexToDepreciationRatio.index()];
    let interest_rate = drivers[FreeDriverIndex::EffectiveDebtInterestRate.index()];
    let pref_div_rate = drivers[FreeDriverIndex::PreferredDividendRate.index()];
    let tax_rate = drivers[FreeDriverIndex::EffectiveTaxRate.index()];
    let payout_ratio = drivers[FreeDriverIndex::CommonDividendPayoutRatio.index()];
    let st_paydown_frac = drivers[FreeDriverIndex::ShortTermDebtPaydownFraction.index()];

    let rev_factor = checked_add(Decimal::ONE, rev_growth)?;
    let revenue_amt = checked_mul(prev_rev, rev_factor)?
        .max(Decimal::ZERO)
        .round_dp(2);

    let net_ppe_amt = current_state.net_fixed_assets().amount();
    let depreciation_amt = scale_non_negative_amount(net_ppe_amt, dep_rate)?;
    let capex_amt = checked_mul(depreciation_amt, capex_ratio)?.round_dp(2);

    // Cash operating expenses derive from target EBIT = revenue * margin.
    let target_ebit = checked_mul(revenue_amt, op_margin)?.round_dp(2);
    let raw_opex = checked_sub(checked_sub(revenue_amt, target_ebit)?, depreciation_amt)?;
    let cash_opex_amt = raw_opex.max(Decimal::ZERO).round_dp(2);

    let st_debt_amt = current_state.short_term_debt().amount();
    let total_debt = checked_add(st_debt_amt, current_state.long_term_debt().amount())?;
    let interest_amt = checked_mul(total_debt, interest_rate)?.round_dp(2);
    let pref_div_amt =
        checked_mul(current_state.prior_equity_claims().amount(), pref_div_rate)?.round_dp(2);

    let actual_ebit = checked_sub(checked_sub(revenue_amt, cash_opex_amt)?, depreciation_amt)?;
    let pre_tax = checked_sub(actual_ebit, interest_amt)?;
    let tax_amt = if pre_tax > Decimal::ZERO {
        scale_non_negative_amount(pre_tax, tax_rate)?
    } else {
        Decimal::ZERO
    };
    let net_income = checked_sub(pre_tax, tax_amt)?;
    let common_earnings = checked_sub(net_income, pref_div_amt)?;

    let st_debt_paydown = scale_non_negative_amount(st_debt_amt, st_paydown_frac)?;
    let common_div_amt = if common_earnings > Decimal::ZERO {
        scale_non_negative_amount(common_earnings, payout_ratio)?
    } else {
        Decimal::ZERO
    };

    Ok(PeriodFlowProposal {
        revenue: nn_money(revenue_amt, currency),
        cash_operating_expenses: nn_money(cash_opex_amt, currency),
        depreciation_and_amortization_ppe: nn_money(depreciation_amt, currency),
        intangible_amortization: zero_nn,
        fixed_interest_expense: nn_money(interest_amt, currency),
        lease_equivalent_charges: zero_nn,
        income_tax_expense: Money::new(tax_amt, currency),
        non_operating_cash_items: zero,
        delta_receivables: zero,
        delta_inventories: zero,
        delta_other_current_assets: zero,
        delta_trade_and_accrued_current_liabilities: zero,
        delta_other_non_current_liabilities: zero,
        capital_expenditures: nn_money(capex_amt, currency),
        ppe_disposals_book_value: zero_nn,
        intangible_additions: zero_nn,
        ppe_revaluations_and_impairments: zero,
        intangible_impairments: zero_nn,
        net_short_term_debt_change: Money::new(-st_debt_paydown, currency),
        net_long_term_debt_change: zero,
        net_prior_equity_change: zero,
        preferred_dividends_paid: nn_money(pref_div_amt, currency),
        common_dividends_paid: nn_money(common_div_amt, currency),
        net_common_equity_issuance: zero,
        fx_cash_translation: zero,
        net_share_count_change: Decimal::ZERO,
    })
}
