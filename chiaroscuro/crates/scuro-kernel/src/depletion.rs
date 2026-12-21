//! Wasting-asset depletion, intangible drilling and development capitalization
//! normalization, reserve-life tracking, and return-of-capital dividend
//! decomposition (Graham and Dodd, *Security Analysis*, Ch. 34, pp. 464-471:
//! Anaconda Copper, Kennecott, Texas Gulf Sulphur, and Marland Oil 1925-1927).

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::debt_discount::combine_wide_int_and_ratio;
use crate::lease_coverage::div_rational_u128;
use crate::participating::scale_u128_by_ratio;
use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, acc_add_i128, acc_to_i128,
    checked_sub_u128_to_i128, cmp_u128_ratio, cmp_u256, mul_u128_wide, non_negative_i128_to_u128,
    sub_u256_to_u128,
};

/// Maximum number of extraction periods in one wasting-asset audit.
pub const MAX_DEPLETION_PERIODS: usize = 32;

/// Opening reserve and cost-base parameters for [`evaluate_wasting_asset_depletion`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDepletionInput {
    /// Opening recoverable physical reserve units (tons, barrels, ounces; `> 0`).
    pub opening_recoverable_units: u128,
    /// Total depletable capital cost base of the property or reserves.
    pub depletable_cost_base: u128,
}

/// One period of physical extraction, reported earnings, depletion, development
/// capitalization, and cash dividends for a wasting-asset enterprise.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDepletionPeriod {
    /// Physical units extracted during the period.
    pub units_extracted: u128,
    /// Reported net income available for common stock for the period.
    pub reported_net_income: i128,
    /// Depletion charge deducted in the reported income statement.
    pub reported_depletion_in_income: u128,
    /// Intangible drilling or mine development costs capitalized in the period.
    pub capitalized_development_costs: u128,
    /// Prior capitalized development/drilling costs amortized into income.
    pub amortized_development_in_income: u128,
    /// Cash dividends paid to stockholders in the period.
    pub cash_dividends_paid: u128,
}

/// Output of [`evaluate_wasting_asset_depletion`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDepletionAudit {
    /// Number of periods evaluated (`1..=MAX_DEPLETION_PERIODS`).
    pub period_count: usize,
    /// Cumulative physical units extracted across all periods.
    pub total_units_extracted: u128,
    /// Remaining recoverable physical units (`opening_recoverable_units - total_units_extracted`).
    pub remaining_recoverable_units: u128,
    /// Unit-of-production depletion cost (`depletable_cost_base / opening_recoverable_units`), reduced.
    pub unit_depletion_cost: RationalU128,
    /// Exact economic unit-of-production depletion
    /// (`total_units_extracted * depletable_cost_base / opening_recoverable_units`), reduced.
    pub total_true_depletion: RationalU128,
    /// Cumulative depletion reported in income across all periods.
    pub total_reported_depletion: u128,
    /// Cumulative development/drilling costs capitalized across all periods.
    pub total_capitalized_development: u128,
    /// Cumulative development/drilling amortization deducted in income.
    pub total_amortized_development: u128,
    /// Net capitalized development (`total_capitalized_development - total_amortized_development`).
    pub net_capitalized_development: i128,
    /// Cumulative reported net income across all periods.
    pub total_reported_net_income: i128,
    /// Cumulative cash dividends paid across all periods.
    pub total_cash_dividends: u128,
    /// Economic depletion understatement (`total_true_depletion - total_reported_depletion`), reduced.
    pub depletion_understatement: RationalI128,
    /// Total earnings overstatement
    /// (`depletion_understatement + net_capitalized_development`), reduced.
    pub total_earnings_overstatement: RationalI128,
    /// Restated cumulative net income after full economic depletion and
    /// current expensing of intangible development/drilling costs, reduced.
    pub restated_net_income: RationalI128,
    /// Portion of cumulative cash dividends funded by positive restated
    /// earnings (`max(0, min(total_cash_dividends, restated_net_income))`), reduced.
    pub true_earnings_funded_dividends: RationalU128,
    /// Portion of cumulative cash dividends representing return of depleting
    /// capital (`total_cash_dividends - true_earnings_funded_dividends`), reduced.
    pub capital_return_dividends: RationalU128,
    /// True iff `capital_return_dividends > 0`.
    pub dividend_contains_return_of_capital: bool,
    /// Implied remaining reserve life in periods at the average extraction
    /// rate (`remaining_recoverable_units * period_count / total_units_extracted`)
    /// when `total_units_extracted > 0`.
    pub remaining_reserve_life_periods: Option<RationalU128>,
}

/// Validation or arithmetic failure in [`evaluate_wasting_asset_depletion`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DepletionKernelError {
    ZeroRecoverableReserves,
    EmptyPeriods,
    TooManyPeriods,
    ReservesOverdrawn,
    Overflow,
}

#[derive(Debug, Clone, Copy)]
struct DepletionAcc {
    total_extracted: u128,
    remaining_units: u128,
    reported_ni_acc: SignedAcc256,
    total_reported_dep: u128,
    total_cap_dev: u128,
    total_amort_dev: u128,
    total_cash_div: u128,
}

fn step_depletion_period(
    acc: DepletionAcc,
    p: KernelDepletionPeriod,
) -> Result<DepletionAcc, DepletionKernelError> {
    if p.units_extracted > acc.remaining_units {
        return Err(DepletionKernelError::ReservesOverdrawn);
    }
    let remaining_units = acc.remaining_units - p.units_extracted;
    let Some(total_extracted) = acc.total_extracted.checked_add(p.units_extracted) else {
        return Err(DepletionKernelError::Overflow);
    };
    let Some(reported_ni_acc) = acc_add_i128(acc.reported_ni_acc, p.reported_net_income) else {
        return Err(DepletionKernelError::Overflow);
    };
    let Some(total_reported_dep) = acc
        .total_reported_dep
        .checked_add(p.reported_depletion_in_income)
    else {
        return Err(DepletionKernelError::Overflow);
    };
    let Some(total_cap_dev) = acc
        .total_cap_dev
        .checked_add(p.capitalized_development_costs)
    else {
        return Err(DepletionKernelError::Overflow);
    };
    let Some(total_amort_dev) = acc
        .total_amort_dev
        .checked_add(p.amortized_development_in_income)
    else {
        return Err(DepletionKernelError::Overflow);
    };
    let Some(total_cash_div) = acc.total_cash_div.checked_add(p.cash_dividends_paid) else {
        return Err(DepletionKernelError::Overflow);
    };
    Ok(DepletionAcc {
        total_extracted,
        remaining_units,
        reported_ni_acc,
        total_reported_dep,
        total_cap_dev,
        total_amort_dev,
        total_cash_div,
    })
}

fn accumulate_depletion_periods(
    opening_units: u128,
    periods: &[KernelDepletionPeriod],
) -> Result<DepletionAcc, DepletionKernelError> {
    let mut acc = DepletionAcc {
        total_extracted: 0,
        remaining_units: opening_units,
        reported_ni_acc: SignedAcc256::ZERO,
        total_reported_dep: 0,
        total_cap_dev: 0,
        total_amort_dev: 0,
        total_cash_div: 0,
    };
    let mut idx = 0usize;
    while idx < periods.len() {
        acc = step_depletion_period(acc, periods[idx])?;
        idx += 1;
    }
    Ok(acc)
}

fn decompose_dividend_return_of_capital(
    total_cash_dividends: u128,
    restated_net_income: RationalI128,
) -> Result<(RationalU128, RationalU128), DepletionKernelError> {
    if restated_net_income.num <= 0 {
        return Ok((
            RationalU128 { num: 0, den: 1 },
            RationalU128 {
                num: total_cash_dividends,
                den: 1,
            },
        ));
    }
    let Some(r_pos) = non_negative_i128_to_u128(restated_net_income.num) else {
        return Err(DepletionKernelError::Overflow);
    };
    let ord = cmp_u128_ratio(r_pos, restated_net_income.den, total_cash_dividends, 1);
    match ord {
        RatioOrdering::Less => {
            let Ok(funded) = reduce_rational_u128(r_pos, restated_net_income.den) else {
                return Err(DepletionKernelError::Overflow);
            };
            let div_scaled = mul_u128_wide(total_cash_dividends, restated_net_income.den);
            let r_wide = U256 { hi: 0, lo: r_pos };
            let cmp = cmp_u256(div_scaled, r_wide);
            match cmp {
                RatioOrdering::Greater => {
                    let Some(diff) = sub_u256_to_u128(div_scaled, r_wide) else {
                        return Err(DepletionKernelError::Overflow);
                    };
                    let Ok(cap_ret) = reduce_rational_u128(diff, restated_net_income.den) else {
                        return Err(DepletionKernelError::Overflow);
                    };
                    Ok((funded, cap_ret))
                }
                RatioOrdering::Equal | RatioOrdering::Less => Err(DepletionKernelError::Overflow),
            }
        }
        RatioOrdering::Equal | RatioOrdering::Greater => Ok((
            RationalU128 {
                num: total_cash_dividends,
                den: 1,
            },
            RationalU128 { num: 0, den: 1 },
        )),
    }
}

fn compute_depletion_earnings_restatement(
    total_reported_depletion: u128,
    net_capitalized_development: i128,
    total_reported_net_income: i128,
    total_true_depletion: RationalU128,
) -> Result<(RationalI128, RationalI128, RationalI128), DepletionKernelError> {
    let Some(depletion_understatement) = combine_wide_int_and_ratio(
        total_reported_depletion,
        true,
        total_true_depletion.num,
        false,
        total_true_depletion.den,
    ) else {
        return Err(DepletionKernelError::Overflow);
    };
    let Some(total_earnings_overstatement) = combine_wide_int_and_ratio(
        abs_i128_to_u128(net_capitalized_development),
        net_capitalized_development < 0,
        abs_i128_to_u128(depletion_understatement.num),
        depletion_understatement.num < 0,
        depletion_understatement.den,
    ) else {
        return Err(DepletionKernelError::Overflow);
    };
    let Some(restated_net_income) = combine_wide_int_and_ratio(
        abs_i128_to_u128(total_reported_net_income),
        total_reported_net_income < 0,
        abs_i128_to_u128(total_earnings_overstatement.num),
        total_earnings_overstatement.num > 0,
        total_earnings_overstatement.den,
    ) else {
        return Err(DepletionKernelError::Overflow);
    };
    Ok((
        depletion_understatement,
        total_earnings_overstatement,
        restated_net_income,
    ))
}

fn finalize_depletion_audit(
    input: KernelDepletionInput,
    period_count: usize,
    acc: DepletionAcc,
) -> Result<KernelDepletionAudit, DepletionKernelError> {
    let Ok(unit_depletion_cost) =
        reduce_rational_u128(input.depletable_cost_base, input.opening_recoverable_units)
    else {
        return Err(DepletionKernelError::Overflow);
    };
    let Ok(raw_true_dep) = scale_u128_by_ratio(
        acc.total_extracted,
        input.depletable_cost_base,
        input.opening_recoverable_units,
    ) else {
        return Err(DepletionKernelError::Overflow);
    };
    let Ok(total_true_depletion) = reduce_rational_u128(raw_true_dep.num, raw_true_dep.den) else {
        return Err(DepletionKernelError::Overflow);
    };
    let Some(net_capitalized_development) =
        checked_sub_u128_to_i128(acc.total_cap_dev, acc.total_amort_dev)
    else {
        return Err(DepletionKernelError::Overflow);
    };
    let Some(total_reported_net_income) = acc_to_i128(acc.reported_ni_acc) else {
        return Err(DepletionKernelError::Overflow);
    };
    let (depletion_understatement, total_earnings_overstatement, restated_net_income) =
        compute_depletion_earnings_restatement(
            acc.total_reported_dep,
            net_capitalized_development,
            total_reported_net_income,
            total_true_depletion,
        )?;
    let (true_earnings_funded_dividends, capital_return_dividends) =
        decompose_dividend_return_of_capital(acc.total_cash_div, restated_net_income)?;
    let remaining_reserve_life_periods = if acc.total_extracted > 0 {
        let Ok(life) = div_rational_u128(
            RationalU128 {
                num: acc.remaining_units,
                den: 1,
            },
            RationalU128 {
                num: acc.total_extracted,
                den: period_count as u128,
            },
        ) else {
            return Err(DepletionKernelError::Overflow);
        };
        Some(life)
    } else {
        None
    };
    Ok(KernelDepletionAudit {
        period_count,
        total_units_extracted: acc.total_extracted,
        remaining_recoverable_units: acc.remaining_units,
        unit_depletion_cost,
        total_true_depletion,
        total_reported_depletion: acc.total_reported_dep,
        total_capitalized_development: acc.total_cap_dev,
        total_amortized_development: acc.total_amort_dev,
        net_capitalized_development,
        total_reported_net_income,
        total_cash_dividends: acc.total_cash_div,
        depletion_understatement,
        total_earnings_overstatement,
        restated_net_income,
        true_earnings_funded_dividends,
        capital_return_dividends,
        dividend_contains_return_of_capital: capital_return_dividends.num > 0,
        remaining_reserve_life_periods,
    })
}

/// Evaluates Ch. 34 wasting-asset depletion, intangible drilling/development
/// capitalization normalization, dividend return-of-capital decomposition, and
/// implied remaining reserve life across `1..=MAX_DEPLETION_PERIODS` periods.
pub fn evaluate_wasting_asset_depletion(
    input: KernelDepletionInput,
    periods: &[KernelDepletionPeriod],
) -> Result<KernelDepletionAudit, DepletionKernelError> {
    if input.opening_recoverable_units == 0 {
        return Err(DepletionKernelError::ZeroRecoverableReserves);
    }
    if periods.is_empty() {
        return Err(DepletionKernelError::EmptyPeriods);
    }
    if periods.len() > MAX_DEPLETION_PERIODS {
        return Err(DepletionKernelError::TooManyPeriods);
    }
    let acc = accumulate_depletion_periods(input.opening_recoverable_units, periods)?;
    finalize_depletion_audit(input, periods.len(), acc)
}
