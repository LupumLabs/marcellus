//! Source-of-income decomposition and high-cost vs. low-cost operating-margin
//! leverage (Graham and Dodd, *Security Analysis*, Ch. 41, pp. 524-531:
//! Company A/B/C copper-producer cost-interest equivalence, Northern Pipe Line
//! 1923-1925, Lackawanna Securities 1931, and Tobacco Products Corp. 1931).

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::debt_discount::combine_wide_int_and_ratio;
use crate::lease_coverage::div_rational_u128;
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, abs_i128_to_u128, acc_add_i128, acc_to_i128,
    checked_sub_u128_to_i128, cmp_u256, gcd_u128, mul_u128_wide, negate_u128_to_i128,
    non_negative_i128_to_u128, sub_u256_to_u128, u128_to_non_negative_i128,
};

/// Input for Ch. 41 source-of-income and operating-cost leverage analysis.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelIncomeSourceInput {
    /// Operating revenue at baseline selling prices and physical output.
    pub operating_revenue: u128,
    /// Total operating costs at baseline physical output.
    pub operating_costs: u128,
    /// Prior senior fixed charges (bond interest and senior preferred dividends).
    pub senior_fixed_charges: u128,
    /// Recurring passive income from gilt-edged investments, cash, or leases.
    pub passive_investment_income: i128,
    /// Book capital employed in core operations.
    pub operating_book_capital: u128,
    /// Carrying value of non-operating gilt-edged investments / cash assets.
    pub passive_investment_assets: u128,
    /// Common shares outstanding (`> 0`).
    pub common_shares: u128,
    /// Counterfactual fractional selling-price shift numerator at constant
    /// physical output (e.g. `3` for a +30% commodity price rise).
    pub selling_price_shift_num: i128,
    /// Counterfactual fractional selling-price shift denominator (`> 0`).
    pub selling_price_shift_den: u128,
}

/// Output of [`evaluate_income_source`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelIncomeSourceAudit {
    /// `operating_revenue - operating_costs`.
    pub operating_profit: i128,
    /// Combined operating-cost and senior-charge hurdle (`operating_costs + senior_fixed_charges`).
    pub total_hurdle_burden: u128,
    /// Operating earnings available for common (`operating_revenue - total_hurdle_burden`).
    pub common_operating_earnings: i128,
    /// Total recurring common earnings (`common_operating_earnings + passive_investment_income`).
    pub total_common_earnings: i128,
    /// Total book capital (`operating_book_capital + passive_investment_assets`).
    pub total_book_capital: u128,
    /// `operating_profit / operating_revenue` when `operating_revenue > 0`, reduced.
    pub operating_margin: Option<RationalI128>,
    /// `common_operating_earnings / operating_revenue` when `operating_revenue > 0`, reduced.
    pub net_operating_margin: Option<RationalI128>,
    /// Selling-price leverage multiplier (`operating_revenue / common_operating_earnings`)
    /// when `common_operating_earnings > 0`, reduced.
    pub price_leverage_multiplier: Option<RationalU128>,
    /// Counterfactual common operating earnings after the selling-price shift
    /// (`common_operating_earnings + operating_revenue * (shift_num / shift_den)`), reduced.
    pub shifted_common_operating_earnings: RationalI128,
    /// Fractional change in common operating earnings from the selling-price
    /// shift (`price_leverage_multiplier * (shift_num / shift_den)`) when
    /// `common_operating_earnings > 0`, reduced.
    pub shifted_earnings_change_pct: Option<RationalI128>,
    /// `common_operating_earnings / total_common_earnings` when `total_common_earnings > 0`, reduced.
    pub operating_earnings_share: Option<RationalI128>,
    /// `passive_investment_income / total_common_earnings` when `total_common_earnings > 0`, reduced.
    pub passive_earnings_share: Option<RationalI128>,
    /// `common_operating_earnings / operating_book_capital` when `operating_book_capital > 0`, reduced.
    pub operating_return_on_operating_capital: Option<RationalI128>,
    /// `passive_investment_income / passive_investment_assets` when `passive_investment_assets > 0`, reduced.
    pub passive_investment_yield: Option<RationalI128>,
    /// `total_common_earnings / total_book_capital` when `total_book_capital > 0`, reduced.
    pub blended_return_on_total_capital: Option<RationalI128>,
    /// `common_operating_earnings / common_shares`, reduced.
    pub operating_eps: RationalI128,
    /// `passive_investment_income / common_shares`, reduced.
    pub passive_eps: RationalI128,
    /// `total_common_earnings / common_shares`, reduced.
    pub total_eps: RationalI128,
    /// `passive_investment_assets / common_shares`, reduced.
    pub passive_assets_per_share: RationalU128,
}

/// Validation or arithmetic failure in [`evaluate_income_source`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum IncomeSourceKernelError {
    ZeroCommonShares,
    ZeroShiftDenominator,
    Overflow,
}

fn optional_ratio_i128(
    num: i128,
    den: u128,
) -> Result<Option<RationalI128>, IncomeSourceKernelError> {
    if den == 0 {
        return Ok(None);
    }
    let Ok(r) = reduce_rational_i128(num, den) else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    Ok(Some(r))
}

fn compute_shifted_earnings_change_pct(
    price_leverage_multiplier: RationalU128,
    shift_num: i128,
    shift_den: u128,
) -> Result<RationalI128, IncomeSourceKernelError> {
    if shift_num == 0 || price_leverage_multiplier.num == 0 {
        return Ok(RationalI128 { num: 0, den: 1 });
    }
    let shift_mag = abs_i128_to_u128(shift_num);
    let Ok(prod_u) = div_rational_u128(
        price_leverage_multiplier,
        RationalU128 {
            num: shift_den,
            den: shift_mag,
        },
    ) else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    if shift_num < 0 {
        let Some(neg) = negate_u128_to_i128(prod_u.num) else {
            return Err(IncomeSourceKernelError::Overflow);
        };
        Ok(RationalI128 {
            num: neg,
            den: prod_u.den,
        })
    } else {
        let Some(pos) = u128_to_non_negative_i128(prod_u.num) else {
            return Err(IncomeSourceKernelError::Overflow);
        };
        Ok(RationalI128 {
            num: pos,
            den: prod_u.den,
        })
    }
}

fn compute_price_leverage_fields(
    operating_revenue: u128,
    common_operating_earnings: i128,
    shift_num: i128,
    shift_den: u128,
) -> Result<(Option<RationalU128>, Option<RationalI128>), IncomeSourceKernelError> {
    if common_operating_earnings <= 0 {
        return Ok((None, None));
    }
    let Some(coe_u) = non_negative_i128_to_u128(common_operating_earnings) else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Ok(mult) = reduce_rational_u128(operating_revenue, coe_u) else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let pct = compute_shifted_earnings_change_pct(mult, shift_num, shift_den)?;
    Ok((Some(mult), Some(pct)))
}

fn compute_earnings_share_fields(
    common_operating_earnings: i128,
    passive_investment_income: i128,
    total_common_earnings: i128,
) -> Result<(Option<RationalI128>, Option<RationalI128>), IncomeSourceKernelError> {
    if total_common_earnings <= 0 {
        return Ok((None, None));
    }
    let Some(tce_u) = non_negative_i128_to_u128(total_common_earnings) else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Ok(op_sh) = reduce_rational_i128(common_operating_earnings, tce_u) else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Ok(pas_sh) = reduce_rational_i128(passive_investment_income, tce_u) else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    Ok((Some(op_sh), Some(pas_sh)))
}

fn finalize_income_source_ratios(
    input: KernelIncomeSourceInput,
    operating_profit: i128,
    total_hurdle_burden: u128,
    common_operating_earnings: i128,
    total_common_earnings: i128,
    total_book_capital: u128,
    shifted_common_operating_earnings: RationalI128,
) -> Result<KernelIncomeSourceAudit, IncomeSourceKernelError> {
    let operating_margin = optional_ratio_i128(operating_profit, input.operating_revenue)?;
    let net_operating_margin =
        optional_ratio_i128(common_operating_earnings, input.operating_revenue)?;
    let (price_leverage_multiplier, shifted_earnings_change_pct) = compute_price_leverage_fields(
        input.operating_revenue,
        common_operating_earnings,
        input.selling_price_shift_num,
        input.selling_price_shift_den,
    )?;
    let (operating_earnings_share, passive_earnings_share) = compute_earnings_share_fields(
        common_operating_earnings,
        input.passive_investment_income,
        total_common_earnings,
    )?;
    let operating_return_on_operating_capital =
        optional_ratio_i128(common_operating_earnings, input.operating_book_capital)?;
    let passive_investment_yield = optional_ratio_i128(
        input.passive_investment_income,
        input.passive_investment_assets,
    )?;
    let blended_return_on_total_capital =
        optional_ratio_i128(total_common_earnings, total_book_capital)?;
    let Ok(operating_eps) = reduce_rational_i128(common_operating_earnings, input.common_shares)
    else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Ok(passive_eps) =
        reduce_rational_i128(input.passive_investment_income, input.common_shares)
    else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Ok(total_eps) = reduce_rational_i128(total_common_earnings, input.common_shares) else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Ok(passive_assets_per_share) =
        reduce_rational_u128(input.passive_investment_assets, input.common_shares)
    else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    Ok(KernelIncomeSourceAudit {
        operating_profit,
        total_hurdle_burden,
        common_operating_earnings,
        total_common_earnings,
        total_book_capital,
        operating_margin,
        net_operating_margin,
        price_leverage_multiplier,
        shifted_common_operating_earnings,
        shifted_earnings_change_pct,
        operating_earnings_share,
        passive_earnings_share,
        operating_return_on_operating_capital,
        passive_investment_yield,
        blended_return_on_total_capital,
        operating_eps,
        passive_eps,
        total_eps,
        passive_assets_per_share,
    })
}

#[allow(clippy::question_mark)]
fn combine_i128_and_scaled_u128_ratio(
    lhs: i128,
    base: u128,
    scale_num: i128,
    scale_den: u128,
) -> Option<RationalI128> {
    if scale_den == 0 {
        return None;
    }
    let shift_mag = abs_i128_to_u128(scale_num);
    if base == 0 || shift_mag == 0 {
        return combine_wide_int_and_ratio(abs_i128_to_u128(lhs), lhs < 0, 0, false, 1);
    }
    let g1 = gcd_u128(shift_mag, scale_den);
    let sm = shift_mag / g1;
    let sd1 = scale_den / g1;
    let g2 = gcd_u128(base, sd1);
    let b2 = base / g2;
    let sd2 = sd1 / g2;

    let lhs_mag = abs_i128_to_u128(lhs);
    let lhs_neg = lhs < 0;
    let rhs_neg = scale_num < 0;
    let lhs_wide = mul_u128_wide(lhs_mag, sd2);
    let rhs_wide = mul_u128_wide(b2, sm);

    if lhs_neg == rhs_neg {
        if lhs_wide.hi != 0 || rhs_wide.hi != 0 {
            return None;
        }
        let Some(sum) = lhs_wide.lo.checked_add(rhs_wide.lo) else {
            return None;
        };
        combine_wide_int_and_ratio(0, false, sum, lhs_neg, sd2)
    } else {
        match cmp_u256(lhs_wide, rhs_wide) {
            RatioOrdering::Equal => Some(RationalI128 { num: 0, den: 1 }),
            RatioOrdering::Greater => {
                let Some(diff) = sub_u256_to_u128(lhs_wide, rhs_wide) else {
                    return None;
                };
                combine_wide_int_and_ratio(0, false, diff, lhs_neg, sd2)
            }
            RatioOrdering::Less => {
                let Some(diff) = sub_u256_to_u128(rhs_wide, lhs_wide) else {
                    return None;
                };
                combine_wide_int_and_ratio(0, false, diff, rhs_neg, sd2)
            }
        }
    }
}

/// Evaluates Ch. 41 source-of-income decomposition and operating-cost vs.
/// fixed-charge leverage under an explicit counterfactual selling-price shift.
pub fn evaluate_income_source(
    input: KernelIncomeSourceInput,
) -> Result<KernelIncomeSourceAudit, IncomeSourceKernelError> {
    if input.common_shares == 0 {
        return Err(IncomeSourceKernelError::ZeroCommonShares);
    }
    if input.selling_price_shift_den == 0 {
        return Err(IncomeSourceKernelError::ZeroShiftDenominator);
    }
    let Some(operating_profit) =
        checked_sub_u128_to_i128(input.operating_revenue, input.operating_costs)
    else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Some(total_hurdle_burden) = input
        .operating_costs
        .checked_add(input.senior_fixed_charges)
    else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Some(common_operating_earnings) =
        checked_sub_u128_to_i128(input.operating_revenue, total_hurdle_burden)
    else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Some(tce_acc0) = acc_add_i128(SignedAcc256::ZERO, common_operating_earnings) else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Some(tce_acc) = acc_add_i128(tce_acc0, input.passive_investment_income) else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Some(total_common_earnings) = acc_to_i128(tce_acc) else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Some(total_book_capital) = input
        .operating_book_capital
        .checked_add(input.passive_investment_assets)
    else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    let Some(shifted_common_operating_earnings) = combine_i128_and_scaled_u128_ratio(
        common_operating_earnings,
        input.operating_revenue,
        input.selling_price_shift_num,
        input.selling_price_shift_den,
    ) else {
        return Err(IncomeSourceKernelError::Overflow);
    };
    finalize_income_source_ratios(
        input,
        operating_profit,
        total_hurdle_burden,
        common_operating_earnings,
        total_common_earnings,
        total_book_capital,
        shifted_common_operating_earnings,
    )
}
