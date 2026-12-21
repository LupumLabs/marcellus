//! Operating ratio, fixed-charge ratio, net-to-gross margin of safety, high
//! operating-ratio illusion at equal coverage, and gross-revenue decline
//! breakeven stress analysis (Graham and Dodd, *Security Analysis*, Ch. 15,
//! pp. 190-201, and Ch. 49 Form I & II, pp. 655-659: Union Pacific vs.
//! Rock Island).
//!
//! Strictly price-free of security market quotes.

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, U256, abs_i128_to_u128, checked_sub_i128_u128, checked_sub_u128_to_i128,
    cmp_u256, div_rem_u256_by_u128, gcd_u128, gcd_u256_u128, mul_u128_wide, negate_u128_to_i128,
    non_negative_i128_to_u128, reduce_signed_u256_over_u128, sub_u256, u128_to_non_negative_i128,
};

/// Inputs for an operating-ratio and net-to-gross margin-of-safety audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelOperatingRatioInput {
    /// Gross operating revenues (strictly positive).
    pub gross_revenues: u128,
    /// Total operating expenses and operating taxes before fixed charges.
    pub operating_expenses: u128,
    /// Annual fixed charges (strictly positive).
    pub fixed_charges: u128,
    /// Annual preferred dividend requirements (`0` if no preferred stock).
    pub preferred_dividends: u128,
    /// Fractional gross-revenue decline numerator (`< revenue_decline_den`, i.e., in `[0, 1)`).
    pub revenue_decline_num: u128,
    /// Fractional gross-revenue decline denominator (`> 0`).
    pub revenue_decline_den: u128,
    /// Share of operating expenses that varies proportionally with gross revenues
    /// (`<= variable_expense_share_den`, i.e., in `[0, 1]`; `0` = rigid operating expenses).
    pub variable_expense_share_num: u128,
    /// Denominator of `variable_expense_share` (`> 0`).
    pub variable_expense_share_den: u128,
}

/// Complete Form I operating-ratio, margin-of-safety, and revenue-shock audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelOperatingRatioAudit {
    /// Operating income before fixed charges (`gross_revenues - operating_expenses`).
    pub operating_income: i128,
    /// Net income after fixed charges (`operating_income - fixed_charges`).
    pub net_after_fixed_charges: i128,
    /// Balance available for common (`operating_income - fixed_charges - preferred_dividends`).
    pub balance_for_common: i128,
    /// Operating ratio (`operating_expenses / gross_revenues`).
    pub operating_ratio: RationalU128,
    /// Operating income ratio (`operating_income / gross_revenues = 1 - operating_ratio`).
    pub operating_income_ratio: RationalI128,
    /// Fixed charges to gross revenues (`fixed_charges / gross_revenues`).
    pub fixed_charge_ratio: RationalU128,
    /// Preferred dividends to gross revenues (`preferred_dividends / gross_revenues`).
    pub preferred_dividend_ratio: RationalU128,
    /// Net-to-gross margin of safety (`net_after_fixed_charges / gross_revenues`).
    pub net_to_gross_margin_of_safety: RationalI128,
    /// Balance for common to gross revenues (`balance_for_common / gross_revenues`).
    pub common_balance_to_gross: RationalI128,
    /// Times fixed charges earned (`operating_income / fixed_charges`).
    pub fixed_charge_coverage: RationalI128,
    /// Overall-basis senior coverage (`operating_income / (fixed_charges + preferred_dividends)`).
    pub overall_senior_coverage: RationalI128,
    /// Operating income after the caller-supplied gross-revenue decline and variable cost share
    /// (`operating_income - d * (gross_revenues - v * operating_expenses)`).
    pub shocked_operating_income: RationalI128,
    /// Fixed-charge coverage after the revenue decline (`shocked_operating_income / fixed_charges`).
    pub shocked_fixed_charge_coverage: RationalI128,
    /// Exact fractional gross-revenue decline at which shocked operating income equals
    /// `fixed_charges` (`Some(net_after_fixed_charges / (gross_revenues - v * operating_expenses))`
    /// iff `v * operating_expenses < gross_revenues`).
    pub breakeven_revenue_decline: Option<RationalI128>,
    /// `true` iff `shocked_fixed_charge_coverage >= 1` (`shocked_operating_income >= fixed_charges`).
    pub shocked_covers_fixed_charges: bool,
}

/// Rejection reasons for [`evaluate_operating_ratio_safety`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum OperatingRatioKernelError {
    ZeroGrossRevenues,
    ZeroFixedCharges,
    InvalidRevenueDecline,
    InvalidVariableExpenseShare,
    Overflow,
}

/// Exact 384-bit unsigned integer (`hi * 2^256 + mid * 2^128 + lo`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct U384 {
    hi: u128,
    mid: u128,
    lo: u128,
}

/// Reduced revenue-decline and variable-expense-share fractions.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct ShockRates {
    d_num: u128,
    d_den: u128,
    v_num: u128,
    v_den: u128,
}

/// Add two `u128` words, returning `(sum mod 2^128, carry_out in {0, 1})`.
fn add_u128_with_carry(a: u128, b: u128) -> (u128, u128) {
    let headroom = u128::MAX - a;
    if b <= headroom {
        (a + b, 0)
    } else {
        (b - headroom - 1, 1)
    }
}

/// Subtract `a - b` in `u128`, returning `(diff mod 2^128, borrow_out in {0, 1})`.
fn sub_u128_with_borrow(a: u128, b: u128) -> (u128, u128) {
    if a >= b {
        (a - b, 0)
    } else {
        (u128::MAX - (b - a - 1), 1)
    }
}

/// Exact `a * b` where `a` is `U256` and `b` is `u128`, returning `U384`.
fn mul_u256_u128(a: U256, b: u128) -> U384 {
    let p_lo = mul_u128_wide(a.lo, b);
    let p_hi = mul_u128_wide(a.hi, b);
    let (mid, carry) = add_u128_with_carry(p_lo.hi, p_hi.lo);
    U384 {
        hi: p_hi.hi + carry,
        mid,
        lo: p_lo.lo,
    }
}

/// Compare two `U384` values.
fn cmp_u384(a: U384, b: U384) -> RatioOrdering {
    if a.hi < b.hi {
        RatioOrdering::Less
    } else if a.hi > b.hi {
        RatioOrdering::Greater
    } else if a.mid < b.mid {
        RatioOrdering::Less
    } else if a.mid > b.mid {
        RatioOrdering::Greater
    } else if a.lo < b.lo {
        RatioOrdering::Less
    } else if a.lo > b.lo {
        RatioOrdering::Greater
    } else {
        RatioOrdering::Equal
    }
}

/// Exact `a - b` on `U384` when `a >= b`.
#[allow(clippy::question_mark)]
fn sub_u384_ge(a: U384, b: U384) -> Option<U384> {
    let (lo, borrow_lo) = sub_u128_with_borrow(a.lo, b.lo);
    let (m1, borrow_m1) = sub_u128_with_borrow(a.mid, b.mid);
    let (mid, borrow_m2) = sub_u128_with_borrow(m1, borrow_lo);
    let Some(total_hi_sub) = b.hi.checked_add(borrow_m1 + borrow_m2) else {
        return None;
    };
    let Some(hi) = a.hi.checked_sub(total_hi_sub) else {
        return None;
    };
    Some(U384 { hi, mid, lo })
}

/// Exact `(q, r)` dividing `U384` by nonzero `d: u128`.
#[allow(clippy::question_mark)]
fn div_rem_u384_by_u128(n: U384, d: u128) -> Option<(U384, u128)> {
    if d == 0 {
        return None;
    }
    let q_hi = n.hi / d;
    let r_hi = n.hi % d;
    let Some((q_mid_u256, r_mid)) = div_rem_u256_by_u128(
        U256 {
            hi: r_hi,
            lo: n.mid,
        },
        d,
    ) else {
        return None;
    };
    let Some((q_lo_u256, r_lo)) = div_rem_u256_by_u128(
        U256 {
            hi: r_mid,
            lo: n.lo,
        },
        d,
    ) else {
        return None;
    };
    Some((
        U384 {
            hi: q_hi,
            mid: q_mid_u256.lo,
            lo: q_lo_u256.lo,
        },
        r_lo,
    ))
}

/// Exact `gcd(n, d)` for `U384` and nonzero `d: u128`.
#[allow(clippy::question_mark)]
fn gcd_u384_u128(n: U384, d: u128) -> Option<u128> {
    if d == 0 {
        return None;
    }
    let Some((_, rem)) = div_rem_u384_by_u128(n, d) else {
        return None;
    };
    Some(gcd_u128(d, rem))
}

/// Reduce unsigned `U384` numerator over product `d1 * d2 * d3` (`d1, d2, d3 > 0`).
#[allow(clippy::question_mark)]
fn reduce_u384_over_3_factors(n: U384, d1: u128, d2: u128, d3: u128) -> Option<RationalU128> {
    if d1 == 0 || d2 == 0 || d3 == 0 {
        return None;
    }
    let Some(g1) = gcd_u384_u128(n, d1) else {
        return None;
    };
    let Some((n1, _)) = div_rem_u384_by_u128(n, g1) else {
        return None;
    };
    let d1_red = d1 / g1;

    let Some(g2) = gcd_u384_u128(n1, d2) else {
        return None;
    };
    let Some((n2, _)) = div_rem_u384_by_u128(n1, g2) else {
        return None;
    };
    let d2_red = d2 / g2;

    let Some(g3) = gcd_u384_u128(n2, d3) else {
        return None;
    };
    let Some((n3, _)) = div_rem_u384_by_u128(n2, g3) else {
        return None;
    };
    let d3_red = d3 / g3;

    if n3.hi != 0 || n3.mid != 0 {
        return None;
    }
    let Some(d12) = d1_red.checked_mul(d2_red) else {
        return None;
    };
    let Some(den) = d12.checked_mul(d3_red) else {
        return None;
    };
    Some(RationalU128 { num: n3.lo, den })
}

/// Reduce signed `pos - neg` (`U384`) over product `d1 * d2 * d3`.
#[allow(clippy::question_mark)]
fn reduce_signed_u384_over_3_factors(
    pos: U384,
    neg: U384,
    d1: u128,
    d2: u128,
    d3: u128,
) -> Option<RationalI128> {
    if d1 == 0 || d2 == 0 || d3 == 0 {
        return None;
    }
    match cmp_u384(pos, neg) {
        RatioOrdering::Equal => Some(RationalI128 { num: 0, den: 1 }),
        RatioOrdering::Greater => {
            let Some(diff) = sub_u384_ge(pos, neg) else {
                return None;
            };
            let Some(red) = reduce_u384_over_3_factors(diff, d1, d2, d3) else {
                return None;
            };
            let Some(num) = u128_to_non_negative_i128(red.num) else {
                return None;
            };
            Some(RationalI128 { num, den: red.den })
        }
        RatioOrdering::Less => {
            let Some(diff) = sub_u384_ge(neg, pos) else {
                return None;
            };
            let Some(red) = reduce_u384_over_3_factors(diff, d1, d2, d3) else {
                return None;
            };
            let Some(num) = negate_u128_to_i128(red.num) else {
                return None;
            };
            Some(RationalI128 { num, den: red.den })
        }
    }
}

/// Reduce exact signed `(net_after_fc * v_den) / cm_wide` (`cm_wide > 0`, `v_den > 0`),
/// canceling common factors against the 256-bit denominator before narrowing.
#[allow(clippy::question_mark)]
fn reduce_breakeven_over_u256(
    net_after_fixed_charges: i128,
    v_den: u128,
    cm_wide: U256,
) -> Option<RationalI128> {
    if net_after_fixed_charges == 0 {
        return Some(RationalI128 { num: 0, den: 1 });
    }
    let n1 = abs_i128_to_u128(net_after_fixed_charges);
    let Some(g1) = gcd_u256_u128(cm_wide, n1) else {
        return None;
    };
    let Some((cm1, _)) = div_rem_u256_by_u128(cm_wide, g1) else {
        return None;
    };
    let n1_red = n1 / g1;

    let Some(g2) = gcd_u256_u128(cm1, v_den) else {
        return None;
    };
    let Some((cm2, _)) = div_rem_u256_by_u128(cm1, g2) else {
        return None;
    };
    let v_den_red = v_den / g2;

    if cm2.hi != 0 {
        return None;
    }
    let num_mag = mul_u128_wide(n1_red, v_den_red);
    let zero = U256 { hi: 0, lo: 0 };
    let (pos, neg) = if net_after_fixed_charges < 0 {
        (zero, num_mag)
    } else {
        (num_mag, zero)
    };
    let Some((bn, bd)) = reduce_signed_u256_over_u128(pos, neg, cm2.lo) else {
        return None;
    };
    Some(RationalI128 { num: bn, den: bd })
}

/// Compute shocked operating income, shocked fixed-charge coverage, and breakeven
/// revenue decline using exact 384-bit arithmetic.
#[allow(clippy::question_mark)]
fn compute_shock_and_breakeven(
    gross_revenues: u128,
    operating_expenses: u128,
    fixed_charges: u128,
    net_after_fixed_charges: i128,
    rates: ShockRates,
) -> Option<(RationalI128, RationalI128, Option<RationalI128>, bool)> {
    // Shocked operating income * (d_den * v_den)
    //   = gross * (d_den - d_num) * v_den - opex * (d_den * v_den - d_num * v_num).
    let keep_rev = rates.d_den - rates.d_num;
    let rev_term = mul_u256_u128(mul_u128_wide(gross_revenues, keep_rev), rates.v_den);

    let dv_den = mul_u128_wide(rates.d_den, rates.v_den);
    let dv_num = mul_u128_wide(rates.d_num, rates.v_num);
    let Some(keep_opex) = sub_u256(dv_den, dv_num) else {
        return None;
    };
    let opex_term = mul_u256_u128(keep_opex, operating_expenses);

    let Some(shocked_operating_income) =
        reduce_signed_u384_over_3_factors(rev_term, opex_term, rates.d_den, rates.v_den, 1)
    else {
        return None;
    };
    let Some(shocked_fixed_charge_coverage) = reduce_signed_u384_over_3_factors(
        rev_term,
        opex_term,
        rates.d_den,
        rates.v_den,
        fixed_charges,
    ) else {
        return None;
    };

    let shocked_covers_fixed_charges =
        if let Some(cov_u) = non_negative_i128_to_u128(shocked_fixed_charge_coverage.num) {
            cov_u >= shocked_fixed_charge_coverage.den
        } else {
            false
        };

    // Breakeven revenue decline d* = net_after_fixed_charges / (gross - v * opex),
    // defined whenever gross * v_den > opex * v_num.
    let gross_v = mul_u128_wide(gross_revenues, rates.v_den);
    let opex_v = mul_u128_wide(operating_expenses, rates.v_num);
    let breakeven_revenue_decline = match cmp_u256(gross_v, opex_v) {
        RatioOrdering::Greater => {
            let Some(cm_wide) = sub_u256(gross_v, opex_v) else {
                return None;
            };
            let Some(be) =
                reduce_breakeven_over_u256(net_after_fixed_charges, rates.v_den, cm_wide)
            else {
                return None;
            };
            Some(be)
        }
        RatioOrdering::Equal | RatioOrdering::Less => None,
    };

    Some((
        shocked_operating_income,
        shocked_fixed_charge_coverage,
        breakeven_revenue_decline,
        shocked_covers_fixed_charges,
    ))
}

/// Baseline Form I income-partition ratios and senior coverages.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct FormIRatios {
    operating_income: i128,
    net_after_fixed_charges: i128,
    balance_for_common: i128,
    operating_ratio: RationalU128,
    operating_income_ratio: RationalI128,
    fixed_charge_ratio: RationalU128,
    preferred_dividend_ratio: RationalU128,
    net_to_gross_margin_of_safety: RationalI128,
    common_balance_to_gross: RationalI128,
    fixed_charge_coverage: RationalI128,
    overall_senior_coverage: RationalI128,
}

/// Compute exact baseline Form I ratios and senior coverages.
#[allow(clippy::question_mark)]
fn compute_form_i_ratios(input: KernelOperatingRatioInput) -> Option<FormIRatios> {
    let Some(operating_income) =
        checked_sub_u128_to_i128(input.gross_revenues, input.operating_expenses)
    else {
        return None;
    };
    let Some(net_after_fixed_charges) =
        checked_sub_i128_u128(operating_income, input.fixed_charges)
    else {
        return None;
    };
    let Some(balance_for_common) =
        checked_sub_i128_u128(net_after_fixed_charges, input.preferred_dividends)
    else {
        return None;
    };
    let Some(total_senior_charges) = input.fixed_charges.checked_add(input.preferred_dividends)
    else {
        return None;
    };

    let Ok(operating_ratio) = reduce_rational_u128(input.operating_expenses, input.gross_revenues)
    else {
        return None;
    };
    let Ok(operating_income_ratio) = reduce_rational_i128(operating_income, input.gross_revenues)
    else {
        return None;
    };
    let Ok(fixed_charge_ratio) = reduce_rational_u128(input.fixed_charges, input.gross_revenues)
    else {
        return None;
    };
    let Ok(preferred_dividend_ratio) =
        reduce_rational_u128(input.preferred_dividends, input.gross_revenues)
    else {
        return None;
    };
    let Ok(net_to_gross_margin_of_safety) =
        reduce_rational_i128(net_after_fixed_charges, input.gross_revenues)
    else {
        return None;
    };
    let Ok(common_balance_to_gross) =
        reduce_rational_i128(balance_for_common, input.gross_revenues)
    else {
        return None;
    };
    let Ok(fixed_charge_coverage) = reduce_rational_i128(operating_income, input.fixed_charges)
    else {
        return None;
    };
    let Ok(overall_senior_coverage) = reduce_rational_i128(operating_income, total_senior_charges)
    else {
        return None;
    };

    Some(FormIRatios {
        operating_income,
        net_after_fixed_charges,
        balance_for_common,
        operating_ratio,
        operating_income_ratio,
        fixed_charge_ratio,
        preferred_dividend_ratio,
        net_to_gross_margin_of_safety,
        common_balance_to_gross,
        fixed_charge_coverage,
        overall_senior_coverage,
    })
}

/// Evaluate Form I operating ratios, net-to-gross margin of safety, and
/// gross-revenue decline breakeven coverage.
pub fn evaluate_operating_ratio_safety(
    input: KernelOperatingRatioInput,
) -> Result<KernelOperatingRatioAudit, OperatingRatioKernelError> {
    if input.gross_revenues == 0 {
        return Err(OperatingRatioKernelError::ZeroGrossRevenues);
    }
    if input.fixed_charges == 0 {
        return Err(OperatingRatioKernelError::ZeroFixedCharges);
    }
    if input.revenue_decline_den == 0 || input.revenue_decline_num >= input.revenue_decline_den {
        return Err(OperatingRatioKernelError::InvalidRevenueDecline);
    }
    if input.variable_expense_share_den == 0
        || input.variable_expense_share_num > input.variable_expense_share_den
    {
        return Err(OperatingRatioKernelError::InvalidVariableExpenseShare);
    }

    let d_g = gcd_u128(input.revenue_decline_num, input.revenue_decline_den);
    let d_num = input.revenue_decline_num / d_g;
    let d_den = input.revenue_decline_den / d_g;

    let v_g = gcd_u128(
        input.variable_expense_share_num,
        input.variable_expense_share_den,
    );
    let v_num = input.variable_expense_share_num / v_g;
    let v_den = input.variable_expense_share_den / v_g;

    let Some(base) = compute_form_i_ratios(input) else {
        return Err(OperatingRatioKernelError::Overflow);
    };

    let Some((
        shocked_operating_income,
        shocked_fixed_charge_coverage,
        breakeven_revenue_decline,
        shocked_covers_fixed_charges,
    )) = compute_shock_and_breakeven(
        input.gross_revenues,
        input.operating_expenses,
        input.fixed_charges,
        base.net_after_fixed_charges,
        ShockRates {
            d_num,
            d_den,
            v_num,
            v_den,
        },
    )
    else {
        return Err(OperatingRatioKernelError::Overflow);
    };

    Ok(KernelOperatingRatioAudit {
        operating_income: base.operating_income,
        net_after_fixed_charges: base.net_after_fixed_charges,
        balance_for_common: base.balance_for_common,
        operating_ratio: base.operating_ratio,
        operating_income_ratio: base.operating_income_ratio,
        fixed_charge_ratio: base.fixed_charge_ratio,
        preferred_dividend_ratio: base.preferred_dividend_ratio,
        net_to_gross_margin_of_safety: base.net_to_gross_margin_of_safety,
        common_balance_to_gross: base.common_balance_to_gross,
        fixed_charge_coverage: base.fixed_charge_coverage,
        overall_senior_coverage: base.overall_senior_coverage,
        shocked_operating_income,
        shocked_fixed_charge_coverage,
        breakeven_revenue_decline,
        shocked_covers_fixed_charges,
    })
}
