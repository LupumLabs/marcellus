//! Long-range study of earning power and capital resources across multi-year
//! eras (Graham and Dodd, *Security Analysis*, Ch. 45, pp. 607-619: United
//! States Steel Corporation 1903-1932 and Corn Products Refining Company
//! 1906-1935).

use crate::antidilution::RationalU128;
use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256,
    add_u256_u128, checked_sub_u128_to_i128, cmp_u256, mul_u128_wide, reduce_signed_u256_over_u128,
    reduce_u256_over_u128,
};

/// Maximum number of consecutive multi-year eras admitted in one long-range
/// capital productivity study.
pub const MAX_CAPITAL_ERAS: usize = 16;

/// Opening balance-sheet capital boundary for a long-range capital study.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelLongRangeCapitalInput {
    /// Opening total capitalization (bonds, preferred stock, common equity,
    /// surplus, and voluntary reserves, net of initial intangible "water").
    pub initial_total_capital: u128,
    /// Opening common-stock equity (common stock, surplus, and voluntary
    /// reserves). Must satisfy `initial_common_equity <= initial_total_capital`.
    pub initial_common_equity: u128,
}

/// One consecutive multi-year era (for example, a 10-year decade in Graham
/// and Dodd's U.S. Steel and Corn Products Refining tables).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCapitalEraSpec {
    /// Number of years spanned by this era (`> 0`).
    pub years: u128,
    /// Total capitalization at the end of this era.
    pub ending_total_capital: u128,
    /// Common-stock equity at the end of this era (`<= ending_total_capital`).
    pub ending_common_equity: u128,
    /// Aggregate net earnings available for total capitalization across this
    /// era (after depreciation, before deducting bond interest and preferred
    /// dividends, matching Graham and Dodd's U.S. Steel Table A, p. 608).
    pub net_earnings: i128,
    /// Aggregate bond interest paid across this era.
    pub bond_interest: u128,
    /// Aggregate preferred dividends paid across this era.
    pub preferred_dividends: u128,
    /// Aggregate cash dividends paid on common stock across this era,
    /// excluding stock dividends.
    pub cash_common_dividends: u128,
    /// Aggregate nominal amount of stock dividends issued in this era
    /// (tracked for disclosure; excluded from cash distributions and
    /// retention rates, per Graham and Dodd's U.S. Steel footnote).
    pub stock_dividends_nominal: u128,
}

/// Evaluated long-range capital productivity audit across all eras.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelLongRangeCapitalAudit {
    /// Number of consecutive eras evaluated (`1..=MAX_CAPITAL_ERAS`).
    pub era_count: usize,
    /// Total number of years spanned across all eras.
    pub total_years: u128,
    /// Opening total capitalization at the start of era 0.
    pub initial_total_capital: u128,
    /// Ending total capitalization at the close of the final era.
    pub final_total_capital: u128,
    /// Net total capitalization added (`final_total_capital - initial_total_capital`).
    pub net_total_capital_added: i128,
    /// Opening common-stock equity at the start of era 0.
    pub initial_common_equity: u128,
    /// Ending common-stock equity at the close of the final era.
    pub final_common_equity: u128,
    /// Net common-stock equity added (`final_common_equity - initial_common_equity`).
    pub net_common_equity_added: i128,
    /// Cumulative net earnings across all eras.
    pub cumulative_net_earnings: i128,
    /// Cumulative earnings available for common stock
    /// (`cumulative_net_earnings - cumulative_bond_interest - cumulative_preferred_dividends`).
    pub cumulative_common_earnings: i128,
    /// Cumulative cash distributions to all capital providers
    /// (`cumulative_bond_interest + cumulative_preferred_dividends + cumulative_cash_common_dividends`).
    pub cumulative_cash_distributions: u128,
    /// Cumulative cash common dividends (excluding stock dividends).
    pub cumulative_cash_common_dividends: u128,
    /// Cumulative retained earnings (`cumulative_common_earnings - cumulative_cash_common_dividends`).
    pub cumulative_retained_earnings: i128,
    /// Cumulative nominal stock dividends disclosed across all eras.
    pub cumulative_stock_dividends_nominal: u128,
    /// Clean-surplus equity gap (`net_common_equity_added - cumulative_retained_earnings`),
    /// capturing net external equity issuance or direct surplus write-offs.
    pub clean_surplus_equity_gap: i128,
    /// Time-weighted average total capitalization across the full span.
    pub weighted_avg_total_capital: RationalU128,
    /// Time-weighted average common-stock equity across the full span.
    pub weighted_avg_common_equity: RationalU128,
    /// Annualized rate earned on time-weighted average total capitalization.
    pub earned_on_avg_capital: RationalI128,
    /// Annualized cash distribution rate paid on time-weighted average total capitalization.
    pub paid_on_avg_capital: RationalU128,
    /// Annualized retention rate on time-weighted average total capitalization.
    pub retained_on_avg_capital: RationalI128,
    /// Annualized rate earned on time-weighted average common-stock equity.
    pub earned_on_avg_common_equity: RationalI128,
    /// Annualized cash dividend rate paid on time-weighted average common-stock equity.
    pub paid_on_avg_common_equity: RationalU128,
    /// Annualized retention rate on time-weighted average common-stock equity.
    pub retained_on_avg_common_equity: RationalI128,
    /// Minimum per-era annualized return on average total capitalization.
    pub min_era_return_on_capital: RationalI128,
    /// Maximum per-era annualized return on average total capitalization.
    pub max_era_return_on_capital: RationalI128,
    /// Minimum per-era annualized return on average common-stock equity.
    pub min_era_roe: RationalI128,
    /// Maximum per-era annualized return on average common-stock equity.
    pub max_era_roe: RationalI128,
    /// Annualized return on average total capitalization in era 0.
    pub first_era_return_on_capital: RationalI128,
    /// Annualized return on average total capitalization in the final era.
    pub final_era_return_on_capital: RationalI128,
    /// Exact incremental annualized return on added average total capital between
    /// the first era and the final era (`None` iff final average capital does not
    /// strictly exceed first-era average capital).
    pub incremental_return_on_added_capital: Option<RationalI128>,
    /// True iff final-era average total capital strictly exceeds first-era average
    /// total capital while final-era return on capital fell below first-era return.
    pub capital_productivity_eroded: bool,
    /// True iff final-era average total capital strictly exceeds first-era average
    /// total capital while final-era annualized earnings failed to exceed
    /// first-era annualized earnings (`incremental_return_on_added_capital <= 0`).
    pub reinvestment_earnings_destructive: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_long_range_capital_productivity`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LongRangeCapitalKernelError {
    /// No eras were supplied.
    EmptyEras,
    /// More than [`MAX_CAPITAL_ERAS`] eras were supplied.
    TooManyEras,
    /// Opening common equity exceeded opening total capital.
    InitialCommonEquityExceedsTotalCapital,
    /// Era `0..eras.len()` carried zero years.
    ZeroEraYears(usize),
    /// Era `0..eras.len()` carried ending common equity above ending total capital.
    CommonEquityExceedsTotalCapital(usize),
    /// Era `0..eras.len()` carried zero beginning and ending total capital.
    ZeroAverageCapital(usize),
    /// Era `0..eras.len()` carried zero beginning and ending common equity.
    ZeroAverageCommonEquity(usize),
    /// Checked intermediate arithmetic overflowed.
    Overflow,
}

#[derive(Debug, Clone, Copy)]
struct EraAccumState {
    prev_cap: u128,
    prev_eq: u128,
    total_years: u128,
    cap_years_2: u128,
    eq_years_2: u128,
    cum_net_earnings: SignedAcc256,
    cum_common_earnings: SignedAcc256,
    cum_retained_earnings: SignedAcc256,
    cum_cash_distributions: u128,
    cum_cash_common_dividends: u128,
    cum_stock_dividends_nominal: u128,
    first_era_cap_sum: u128,
    first_era_years: u128,
    first_era_net_earnings: i128,
    final_era_cap_sum: u128,
    final_era_years: u128,
    final_era_net_earnings: i128,
    first_era_roc: RationalI128,
    final_era_roc: RationalI128,
    min_era_roc: RationalI128,
    max_era_roc: RationalI128,
    min_era_roe: RationalI128,
    max_era_roe: RationalI128,
}

fn u256_zero() -> U256 {
    U256 { hi: 0, lo: 0 }
}

fn u256_of_u128(value: u128) -> U256 {
    U256 { hi: 0, lo: value }
}

fn signed_double_to_u256_pair(value: i128) -> (U256, U256) {
    let mag = abs_i128_to_u128(value);
    let doubled = mul_u128_wide(2, mag);
    if value < 0 {
        (u256_zero(), doubled)
    } else {
        (doubled, u256_zero())
    }
}

fn reduce_double_signed_over_u128(
    value: i128,
    den: u128,
) -> Result<RationalI128, LongRangeCapitalKernelError> {
    let (pos, neg) = signed_double_to_u256_pair(value);
    let Some((num, rden)) = reduce_signed_u256_over_u128(pos, neg, den) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    Ok(RationalI128 { num, den: rden })
}

fn reduce_double_u128_over_u128(
    value: u128,
    den: u128,
) -> Result<RationalU128, LongRangeCapitalKernelError> {
    let doubled = mul_u128_wide(2, value);
    let Some((num, rden)) = reduce_u256_over_u128(doubled, den) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    Ok(RationalU128 { num, den: rden })
}

fn cmp_rational_i128(lhs: RationalI128, rhs: RationalI128) -> RatioOrdering {
    if lhs.num < 0 && rhs.num >= 0 {
        return RatioOrdering::Less;
    }
    if lhs.num >= 0 && rhs.num < 0 {
        return RatioOrdering::Greater;
    }
    let lhs_mag = abs_i128_to_u128(lhs.num);
    let rhs_mag = abs_i128_to_u128(rhs.num);
    let lhs_prod = mul_u128_wide(lhs_mag, rhs.den);
    let rhs_prod = mul_u128_wide(rhs_mag, lhs.den);
    if lhs.num < 0 {
        cmp_u256(rhs_prod, lhs_prod)
    } else {
        cmp_u256(lhs_prod, rhs_prod)
    }
}

fn validate_eras(
    input: KernelLongRangeCapitalInput,
    eras: &[KernelCapitalEraSpec],
) -> Result<(), LongRangeCapitalKernelError> {
    if eras.is_empty() {
        return Err(LongRangeCapitalKernelError::EmptyEras);
    }
    if eras.len() > MAX_CAPITAL_ERAS {
        return Err(LongRangeCapitalKernelError::TooManyEras);
    }
    if input.initial_common_equity > input.initial_total_capital {
        return Err(LongRangeCapitalKernelError::InitialCommonEquityExceedsTotalCapital);
    }

    let mut prev_cap = input.initial_total_capital;
    let mut prev_eq = input.initial_common_equity;
    let mut idx: usize = 0;
    while idx < eras.len() {
        let era = eras[idx];
        if era.years == 0 {
            return Err(LongRangeCapitalKernelError::ZeroEraYears(idx));
        }
        if era.ending_common_equity > era.ending_total_capital {
            return Err(LongRangeCapitalKernelError::CommonEquityExceedsTotalCapital(idx));
        }
        if prev_cap == 0 && era.ending_total_capital == 0 {
            return Err(LongRangeCapitalKernelError::ZeroAverageCapital(idx));
        }
        if prev_eq == 0 && era.ending_common_equity == 0 {
            return Err(LongRangeCapitalKernelError::ZeroAverageCommonEquity(idx));
        }
        prev_cap = era.ending_total_capital;
        prev_eq = era.ending_common_equity;
        idx += 1;
    }
    Ok(())
}

#[allow(clippy::question_mark)]
fn acc_sub_u128(acc: SignedAcc256, rhs: u128) -> Option<SignedAcc256> {
    let Some(neg) = add_u256_u128(acc.neg, rhs) else {
        return None;
    };
    Some(SignedAcc256 { pos: acc.pos, neg })
}

fn compute_era_common_and_retained(
    era: KernelCapitalEraSpec,
) -> Result<(i128, i128, u128), LongRangeCapitalKernelError> {
    let Some(senior_dist) = era.bond_interest.checked_add(era.preferred_dividends) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(total_dist) = senior_dist.checked_add(era.cash_common_dividends) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };

    let Some(c0) = acc_add_i128(SignedAcc256::ZERO, era.net_earnings) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(c1) = acc_sub_u128(c0, senior_dist) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(common_earnings) = acc_to_i128(c1) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };

    let Some(r1) = acc_sub_u128(c1, era.cash_common_dividends) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(retained_earnings) = acc_to_i128(r1) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };

    Ok((common_earnings, retained_earnings, total_dist))
}

#[allow(clippy::question_mark, clippy::too_many_lines)]
fn step_era_state(
    state: &EraAccumState,
    era: KernelCapitalEraSpec,
    is_first: bool,
) -> Result<EraAccumState, LongRangeCapitalKernelError> {
    let Some(cap_sum) = state.prev_cap.checked_add(era.ending_total_capital) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(eq_sum) = state.prev_eq.checked_add(era.ending_common_equity) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(era_cap_years_2) = era.years.checked_mul(cap_sum) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(era_eq_years_2) = era.years.checked_mul(eq_sum) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(total_years) = state.total_years.checked_add(era.years) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(cap_years_2) = state.cap_years_2.checked_add(era_cap_years_2) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(eq_years_2) = state.eq_years_2.checked_add(era_eq_years_2) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };

    let (common_earnings, retained_earnings, total_dist) =
        match compute_era_common_and_retained(era) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

    let Some(cum_net_earnings) = acc_add_i128(state.cum_net_earnings, era.net_earnings) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(cum_common_earnings) = acc_add_i128(state.cum_common_earnings, common_earnings) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(cum_retained_earnings) = acc_add_i128(state.cum_retained_earnings, retained_earnings)
    else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(cum_cash_distributions) = state.cum_cash_distributions.checked_add(total_dist) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(cum_cash_common_dividends) = state
        .cum_cash_common_dividends
        .checked_add(era.cash_common_dividends)
    else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(cum_stock_dividends_nominal) = state
        .cum_stock_dividends_nominal
        .checked_add(era.stock_dividends_nominal)
    else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };

    let era_cap_rate = match reduce_double_signed_over_u128(era.net_earnings, era_cap_years_2) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let era_eq_rate = match reduce_double_signed_over_u128(common_earnings, era_eq_years_2) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let (
        first_cap_sum,
        first_years,
        first_earn,
        first_cap_rate,
        min_cap_rate,
        max_cap_rate,
        min_eq_rate,
        max_eq_rate,
    ) = if is_first {
        (
            cap_sum,
            era.years,
            era.net_earnings,
            era_cap_rate,
            era_cap_rate,
            era_cap_rate,
            era_eq_rate,
            era_eq_rate,
        )
    } else {
        let next_min_cap = match cmp_rational_i128(era_cap_rate, state.min_era_roc) {
            RatioOrdering::Less => era_cap_rate,
            RatioOrdering::Equal | RatioOrdering::Greater => state.min_era_roc,
        };
        let next_max_cap = match cmp_rational_i128(era_cap_rate, state.max_era_roc) {
            RatioOrdering::Greater => era_cap_rate,
            RatioOrdering::Less | RatioOrdering::Equal => state.max_era_roc,
        };
        let next_min_eq = match cmp_rational_i128(era_eq_rate, state.min_era_roe) {
            RatioOrdering::Less => era_eq_rate,
            RatioOrdering::Equal | RatioOrdering::Greater => state.min_era_roe,
        };
        let next_max_eq = match cmp_rational_i128(era_eq_rate, state.max_era_roe) {
            RatioOrdering::Greater => era_eq_rate,
            RatioOrdering::Less | RatioOrdering::Equal => state.max_era_roe,
        };
        (
            state.first_era_cap_sum,
            state.first_era_years,
            state.first_era_net_earnings,
            state.first_era_roc,
            next_min_cap,
            next_max_cap,
            next_min_eq,
            next_max_eq,
        )
    };

    Ok(EraAccumState {
        prev_cap: era.ending_total_capital,
        prev_eq: era.ending_common_equity,
        total_years,
        cap_years_2,
        eq_years_2,
        cum_net_earnings,
        cum_common_earnings,
        cum_retained_earnings,
        cum_cash_distributions,
        cum_cash_common_dividends,
        cum_stock_dividends_nominal,
        first_era_cap_sum: first_cap_sum,
        first_era_years: first_years,
        first_era_net_earnings: first_earn,
        final_era_cap_sum: cap_sum,
        final_era_years: era.years,
        final_era_net_earnings: era.net_earnings,
        first_era_roc: first_cap_rate,
        final_era_roc: era_cap_rate,
        min_era_roc: min_cap_rate,
        max_era_roc: max_cap_rate,
        min_era_roe: min_eq_rate,
        max_era_roe: max_eq_rate,
    })
}

fn compute_incremental_return(
    first_cap_sum: u128,
    first_years: u128,
    first_earn: i128,
    final_cap_sum: u128,
    final_years: u128,
    final_earn: i128,
) -> Result<(Option<RationalI128>, bool), LongRangeCapitalKernelError> {
    if final_cap_sum <= first_cap_sum {
        return Ok((None, false));
    }
    let delta_cap_sum = final_cap_sum - first_cap_sum;
    let Some(years_prod) = first_years.checked_mul(final_years) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(den) = years_prod.checked_mul(delta_cap_sum) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };

    let final_mag = abs_i128_to_u128(final_earn);
    let first_mag = abs_i128_to_u128(first_earn);
    let final_term = mul_u128_wide(final_mag, first_years);
    let first_term = mul_u128_wide(first_mag, final_years);

    let (pos0, neg0) = if final_earn < 0 {
        (u256_zero(), final_term)
    } else {
        (final_term, u256_zero())
    };
    let (pos, neg) = if first_earn < 0 {
        let Some(next_pos) = add_u256(pos0, first_term) else {
            return Err(LongRangeCapitalKernelError::Overflow);
        };
        (next_pos, neg0)
    } else {
        let Some(next_neg) = add_u256(neg0, first_term) else {
            return Err(LongRangeCapitalKernelError::Overflow);
        };
        (pos0, next_neg)
    };

    let destructive = match cmp_u256(pos, neg) {
        RatioOrdering::Greater => false,
        RatioOrdering::Less | RatioOrdering::Equal => true,
    };

    let Some(pos2) = add_u256(pos, pos) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(neg2) = add_u256(neg, neg) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some((num, rden)) = reduce_signed_u256_over_u128(pos2, neg2, den) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };

    Ok((Some(RationalI128 { num, den: rden }), destructive))
}

/// Evaluate Graham and Dodd's Ch. 45 long-range capital productivity study
/// across `1..=MAX_CAPITAL_ERAS` consecutive eras.
#[allow(clippy::question_mark, clippy::too_many_lines)]
pub fn evaluate_long_range_capital_productivity(
    input: KernelLongRangeCapitalInput,
    eras: &[KernelCapitalEraSpec],
) -> Result<KernelLongRangeCapitalAudit, LongRangeCapitalKernelError> {
    if let Err(e) = validate_eras(input, eras) {
        return Err(e);
    }

    let zero_rat = RationalI128 { num: 0, den: 1 };
    let mut state = EraAccumState {
        prev_cap: input.initial_total_capital,
        prev_eq: input.initial_common_equity,
        total_years: 0,
        cap_years_2: 0,
        eq_years_2: 0,
        cum_net_earnings: SignedAcc256::ZERO,
        cum_common_earnings: SignedAcc256::ZERO,
        cum_retained_earnings: SignedAcc256::ZERO,
        cum_cash_distributions: 0,
        cum_cash_common_dividends: 0,
        cum_stock_dividends_nominal: 0,
        first_era_cap_sum: 0,
        first_era_years: 1,
        first_era_net_earnings: 0,
        final_era_cap_sum: 0,
        final_era_years: 1,
        final_era_net_earnings: 0,
        first_era_roc: zero_rat,
        final_era_roc: zero_rat,
        min_era_roc: zero_rat,
        max_era_roc: zero_rat,
        min_era_roe: zero_rat,
        max_era_roe: zero_rat,
    };

    let mut idx: usize = 0;
    while idx < eras.len() {
        let era = eras[idx];
        state = match step_era_state(&state, era, idx == 0) {
            Ok(s) => s,
            Err(e) => return Err(e),
        };
        idx += 1;
    }

    let Some(cumulative_net_earnings) = acc_to_i128(state.cum_net_earnings) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(cumulative_common_earnings) = acc_to_i128(state.cum_common_earnings) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(cumulative_retained_earnings) = acc_to_i128(state.cum_retained_earnings) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };

    let Some(net_total_capital_added) =
        checked_sub_u128_to_i128(state.prev_cap, input.initial_total_capital)
    else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(net_common_equity_added) =
        checked_sub_u128_to_i128(state.prev_eq, input.initial_common_equity)
    else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some(clean_surplus_equity_gap) =
        net_common_equity_added.checked_sub(cumulative_retained_earnings)
    else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };

    let Some(two_total_years) = state.total_years.checked_mul(2) else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some((avg_cap_num, avg_cap_den)) =
        reduce_u256_over_u128(u256_of_u128(state.cap_years_2), two_total_years)
    else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };
    let Some((avg_eq_num, avg_eq_den)) =
        reduce_u256_over_u128(u256_of_u128(state.eq_years_2), two_total_years)
    else {
        return Err(LongRangeCapitalKernelError::Overflow);
    };

    let earned_on_avg_capital =
        match reduce_double_signed_over_u128(cumulative_net_earnings, state.cap_years_2) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let paid_on_avg_capital =
        match reduce_double_u128_over_u128(state.cum_cash_distributions, state.cap_years_2) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let retained_on_avg_capital =
        match reduce_double_signed_over_u128(cumulative_retained_earnings, state.cap_years_2) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let earned_on_avg_common_equity =
        match reduce_double_signed_over_u128(cumulative_common_earnings, state.eq_years_2) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let paid_on_avg_common_equity =
        match reduce_double_u128_over_u128(state.cum_cash_common_dividends, state.eq_years_2) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };
    let retained_on_avg_common_equity =
        match reduce_double_signed_over_u128(cumulative_retained_earnings, state.eq_years_2) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

    let (incremental_return_on_added_capital, reinvestment_earnings_destructive) =
        match compute_incremental_return(
            state.first_era_cap_sum,
            state.first_era_years,
            state.first_era_net_earnings,
            state.final_era_cap_sum,
            state.final_era_years,
            state.final_era_net_earnings,
        ) {
            Ok(v) => v,
            Err(e) => return Err(e),
        };

    let capital_productivity_eroded = state.final_era_cap_sum > state.first_era_cap_sum
        && match cmp_rational_i128(state.final_era_roc, state.first_era_roc) {
            RatioOrdering::Less => true,
            RatioOrdering::Equal | RatioOrdering::Greater => false,
        };

    Ok(KernelLongRangeCapitalAudit {
        era_count: eras.len(),
        total_years: state.total_years,
        initial_total_capital: input.initial_total_capital,
        final_total_capital: state.prev_cap,
        net_total_capital_added,
        initial_common_equity: input.initial_common_equity,
        final_common_equity: state.prev_eq,
        net_common_equity_added,
        cumulative_net_earnings,
        cumulative_common_earnings,
        cumulative_cash_distributions: state.cum_cash_distributions,
        cumulative_cash_common_dividends: state.cum_cash_common_dividends,
        cumulative_retained_earnings,
        cumulative_stock_dividends_nominal: state.cum_stock_dividends_nominal,
        clean_surplus_equity_gap,
        weighted_avg_total_capital: RationalU128 {
            num: avg_cap_num,
            den: avg_cap_den,
        },
        weighted_avg_common_equity: RationalU128 {
            num: avg_eq_num,
            den: avg_eq_den,
        },
        earned_on_avg_capital,
        paid_on_avg_capital,
        retained_on_avg_capital,
        earned_on_avg_common_equity,
        paid_on_avg_common_equity,
        retained_on_avg_common_equity,
        min_era_return_on_capital: state.min_era_roc,
        max_era_return_on_capital: state.max_era_roc,
        min_era_roe: state.min_era_roe,
        max_era_roe: state.max_era_roe,
        first_era_return_on_capital: state.first_era_roc,
        final_era_return_on_capital: state.final_era_roc,
        incremental_return_on_added_capital,
        capital_productivity_eroded,
        reinvestment_earnings_destructive,
    })
}
