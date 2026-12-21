//! Open-end mortgage additional-bonds issuance capacity and covenant
//! safeguards (Graham and Dodd, *Security Analysis*, Ch. 19, pp. 243-244:
//! New York Edison, Wheeling Steel, Youngstown Sheet & Tube, Pere Marquette
//! Railway, Baltimore & Ohio, and Northern Pacific).
//!
//! Computes the exact new-money bond issuance capacity permitted simultaneously
//! by three standard indenture ceilings:
//! 1. Property-additions advance ceiling (`advance_rate * min(cost, fair_value)`),
//! 2. Consolidated earnings-coverage ceiling (`(earnings / min_coverage - existing_interest) / new_bond_coupon`), and
//! 3. Funded-debt-to-capital-stock ceiling (`max_debt_to_stock * capital_stock - existing_funded_debt`).

use crate::antidilution::RationalU128;
use crate::subsidiary_earnings::RationalI128;
use crate::wide::{
    RatioOrdering, U256, add_u256, cmp_u128_ratio, cmp_u256, div_rem_u256_by_u128, mul_u128_wide,
    negative_i128_magnitude, non_negative_i128_to_u128, reduce_signed_u256_over_u128,
    reduce_u256_over_u128, sub_u256,
};

/// Which of the three open-end mortgage indenture ceilings binds issuance
/// capacity (ties break in deterministic order: `PropertyAdditions`, then
/// `EarningsCoverage`, then `DebtToStockRatio`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AdditionalBondsConstraint {
    /// Advance-rate ceiling on lower-of-cost-or-fair-value net property additions.
    PropertyAdditions,
    /// Minimum pro-forma interest-coverage ceiling on recent consolidated earnings.
    EarningsCoverage,
    /// Maximum total funded-debt-to-capital-stock ceiling.
    DebtToStockRatio,
}

/// Strictly price-free inputs to [`evaluate_additional_bonds_capacity`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelAdditionalBondsInput {
    /// Recent 12-month consolidated net earnings available for bond interest.
    pub consolidated_net_earnings: i128,
    /// Existing aggregate funded debt principal prior to the proposed issue.
    pub existing_funded_debt: u128,
    /// Existing annual interest charges on aggregate funded debt.
    pub existing_annual_interest: u128,
    /// Capital stock / equity base governing the debt-to-stock ceiling.
    pub capital_stock_base: u128,
    /// Historical cost of eligible net property additions.
    pub property_additions_cost: u128,
    /// Appraised fair value of eligible net property additions.
    pub property_additions_fair_value: u128,
    /// Numerator of the contractual annual coupon rate on proposed new bonds (`> 0`).
    pub new_bond_coupon_num: u128,
    /// Denominator of the contractual annual coupon rate on proposed new bonds (`> 0`).
    pub new_bond_coupon_den: u128,
    /// Numerator of the property-additions advance rate (`0 < num <= den`).
    pub property_advance_num: u128,
    /// Denominator of the property-additions advance rate (`>= num > 0`).
    pub property_advance_den: u128,
    /// Numerator of the minimum pro-forma interest coverage floor (`>= den > 0`).
    pub min_coverage_num: u128,
    /// Denominator of the minimum pro-forma interest coverage floor (`> 0`).
    pub min_coverage_den: u128,
    /// Numerator of the maximum funded-debt-to-capital-stock ratio (`> 0`).
    pub max_debt_to_stock_num: u128,
    /// Denominator of the maximum funded-debt-to-capital-stock ratio (`> 0`).
    pub max_debt_to_stock_den: u128,
    /// Proposed new-money bond principal to test against the indenture ceilings.
    pub proposed_new_bonds: u128,
}

/// Verified outputs from [`evaluate_additional_bonds_capacity`].
#[allow(clippy::struct_excessive_bools)]
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelAdditionalBondsAudit {
    /// Lower of cost or fair value of eligible property additions (Pere Marquette rule).
    pub eligible_property_base: u128,
    /// Maximum new-money principal permitted by the property-additions ceiling.
    pub property_additions_capacity: RationalU128,
    /// Maximum new-money principal permitted by the earnings-coverage ceiling.
    pub earnings_coverage_capacity: RationalU128,
    /// Maximum new-money principal permitted by the debt-to-stock ceiling.
    pub debt_to_stock_capacity: RationalU128,
    /// Tightest (minimum) new-money issuance capacity across all three ceilings.
    pub effective_issuance_capacity: RationalU128,
    /// Which indenture ceiling attains `effective_issuance_capacity`.
    pub binding_constraint: AdditionalBondsConstraint,
    /// Pro-forma aggregate funded debt (`existing_funded_debt + proposed_new_bonds`).
    pub pro_forma_funded_debt: u128,
    /// Pro-forma annual interest charges (`existing_annual_interest + proposed * coupon`).
    pub pro_forma_annual_interest: RationalU128,
    /// Pro-forma interest coverage (`None` iff `pro_forma_annual_interest == 0`).
    pub pro_forma_interest_coverage: Option<RationalI128>,
    /// True iff `proposed_new_bonds <= property_additions_capacity`.
    pub proposed_passes_property_test: bool,
    /// True iff `consolidated_net_earnings >= 0` and pro-forma interest satisfies `min_coverage`.
    pub proposed_passes_earnings_test: bool,
    /// True iff `pro_forma_funded_debt <= max_debt_to_stock * capital_stock_base`.
    pub proposed_passes_debt_to_stock_test: bool,
    /// True iff all three indenture tests pass simultaneously for `proposed_new_bonds`.
    pub proposed_issuance_permitted: bool,
    /// True iff `effective_issuance_capacity == 0` (no positive new-money issue is permitted).
    pub issuance_completely_blocked: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_additional_bonds_capacity`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AdditionalBondsKernelError {
    /// Proposed bond coupon rate must have strictly positive numerator and denominator.
    InvalidNewBondCoupon,
    /// Property advance rate must lie in `(0, 1]`.
    InvalidPropertyAdvanceRate,
    /// Minimum interest coverage floor must satisfy `num >= den > 0` (`>= 1x`).
    InvalidMinCoverage,
    /// Maximum debt-to-stock ratio must have strictly positive numerator and denominator.
    InvalidMaxDebtToStock,
    /// Exact integer or rational reduction exceeded `u128`/`i128` bounds.
    Overflow,
}

/// Exact 384-bit unsigned integer (`w2 * 2^256 + w1 * 2^128 + w0`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
struct U384 {
    w2: u128,
    w1: u128,
    w0: u128,
}

fn add_u128_with_carry(a: u128, b: u128) -> (u128, u128) {
    let headroom = u128::MAX - a;
    if b <= headroom {
        (a + b, 0)
    } else {
        (b - headroom - 1, 1)
    }
}

fn mul_u256_u128(a: U256, b: u128) -> U384 {
    let lo_prod = mul_u128_wide(a.lo, b);
    let hi_prod = mul_u128_wide(a.hi, b);
    let (w1, c1) = add_u128_with_carry(lo_prod.hi, hi_prod.lo);
    let w2 = hi_prod.hi + c1;
    U384 {
        w2,
        w1,
        w0: lo_prod.lo,
    }
}

#[allow(clippy::question_mark)]
fn div_rem_u384_by_u128(n: U384, d: u128) -> Option<(U384, u128)> {
    if d == 0 {
        return None;
    }
    let q2 = n.w2 / d;
    let r2 = n.w2 % d;
    let Some((q1_u256, r1)) = div_rem_u256_by_u128(U256 { hi: r2, lo: n.w1 }, d) else {
        return None;
    };
    let Some((q0_u256, r0)) = div_rem_u256_by_u128(U256 { hi: r1, lo: n.w0 }, d) else {
        return None;
    };
    Some((
        U384 {
            w2: q2,
            w1: q1_u256.lo,
            w0: q0_u256.lo,
        },
        r0,
    ))
}

#[allow(clippy::question_mark)]
fn gcd_u384_u128(a: U384, d: u128) -> Option<u128> {
    if d == 0 {
        return None;
    }
    let Some((_, rem)) = div_rem_u384_by_u128(a, d) else {
        return None;
    };
    Some(crate::wide::gcd_u128(d, rem))
}

/// Reduce exact `n / (d1 * d2)` to lowest terms in `RationalU128`.
#[allow(clippy::question_mark)]
fn reduce_u384_over_2_factors(n: U384, d1: u128, d2: u128) -> Option<RationalU128> {
    if d1 == 0 || d2 == 0 {
        return None;
    }
    if n.w2 == 0 && n.w1 == 0 && n.w0 == 0 {
        return Some(RationalU128 { num: 0, den: 1 });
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

    if n2.w2 != 0 || n2.w1 != 0 {
        return None;
    }
    let Some(den) = d1_red.checked_mul(d2_red) else {
        return None;
    };
    Some(RationalU128 { num: n2.w0, den })
}

fn cmp_u384(a: U384, b: U384) -> RatioOrdering {
    if a.w2 < b.w2 {
        RatioOrdering::Less
    } else if a.w2 > b.w2 {
        RatioOrdering::Greater
    } else if a.w1 < b.w1 {
        RatioOrdering::Less
    } else if a.w1 > b.w1 {
        RatioOrdering::Greater
    } else if a.w0 < b.w0 {
        RatioOrdering::Less
    } else if a.w0 > b.w0 {
        RatioOrdering::Greater
    } else {
        RatioOrdering::Equal
    }
}

/// Evaluates open-end mortgage additional-bonds issuance capacity and tests
/// `proposed_new_bonds` against all three contractual indenture ceilings.
///
/// Strict validation precedence:
/// `InvalidNewBondCoupon` < `InvalidPropertyAdvanceRate` < `InvalidMinCoverage`
/// < `InvalidMaxDebtToStock` < `Overflow`.
#[allow(clippy::question_mark, clippy::too_many_lines)]
pub fn evaluate_additional_bonds_capacity(
    input: KernelAdditionalBondsInput,
) -> Result<KernelAdditionalBondsAudit, AdditionalBondsKernelError> {
    if input.new_bond_coupon_num == 0 || input.new_bond_coupon_den == 0 {
        return Err(AdditionalBondsKernelError::InvalidNewBondCoupon);
    }
    if input.property_advance_num == 0
        || input.property_advance_den == 0
        || input.property_advance_num > input.property_advance_den
    {
        return Err(AdditionalBondsKernelError::InvalidPropertyAdvanceRate);
    }
    if input.min_coverage_den == 0 || input.min_coverage_num < input.min_coverage_den {
        return Err(AdditionalBondsKernelError::InvalidMinCoverage);
    }
    if input.max_debt_to_stock_num == 0 || input.max_debt_to_stock_den == 0 {
        return Err(AdditionalBondsKernelError::InvalidMaxDebtToStock);
    }

    // 1. Property-additions ceiling (Pere Marquette lower-of-cost-or-fair-value rule).
    let eligible_property_base =
        if input.property_additions_cost <= input.property_additions_fair_value {
            input.property_additions_cost
        } else {
            input.property_additions_fair_value
        };
    let prop_num_w = mul_u128_wide(eligible_property_base, input.property_advance_num);
    let Some((prop_num, prop_den)) = reduce_u256_over_u128(prop_num_w, input.property_advance_den)
    else {
        return Err(AdditionalBondsKernelError::Overflow);
    };
    let property_additions_capacity = RationalU128 {
        num: prop_num,
        den: prop_den,
    };

    // 2. Earnings-coverage ceiling: max(0, (earnings / min_cov - existing_interest) / coupon).
    let earnings_coverage_capacity = if let Some(e_u128) =
        non_negative_i128_to_u128(input.consolidated_net_earnings)
    {
        let e_scaled = mul_u128_wide(e_u128, input.min_coverage_den);
        let exist_scaled = mul_u128_wide(input.existing_annual_interest, input.min_coverage_num);
        if cmp_u256(e_scaled, exist_scaled) == RatioOrdering::Greater {
            let Some(headroom_w) = sub_u256(e_scaled, exist_scaled) else {
                return Err(AdditionalBondsKernelError::Overflow);
            };
            let cap_num_384 = mul_u256_u128(headroom_w, input.new_bond_coupon_den);
            let Some(cap) = reduce_u384_over_2_factors(
                cap_num_384,
                input.min_coverage_num,
                input.new_bond_coupon_num,
            ) else {
                return Err(AdditionalBondsKernelError::Overflow);
            };
            cap
        } else {
            RationalU128 { num: 0, den: 1 }
        }
    } else {
        RationalU128 { num: 0, den: 1 }
    };

    // 3. Debt-to-capital-stock ceiling: max(0, max_dts * capital_stock_base - existing_debt).
    let max_debt_w = mul_u128_wide(input.capital_stock_base, input.max_debt_to_stock_num);
    let exist_debt_scaled = mul_u128_wide(input.existing_funded_debt, input.max_debt_to_stock_den);
    let debt_to_stock_capacity = if cmp_u256(max_debt_w, exist_debt_scaled)
        == RatioOrdering::Greater
    {
        let Some(dts_diff) = sub_u256(max_debt_w, exist_debt_scaled) else {
            return Err(AdditionalBondsKernelError::Overflow);
        };
        let Some((dts_num, dts_den)) = reduce_u256_over_u128(dts_diff, input.max_debt_to_stock_den)
        else {
            return Err(AdditionalBondsKernelError::Overflow);
        };
        RationalU128 {
            num: dts_num,
            den: dts_den,
        }
    } else {
        RationalU128 { num: 0, den: 1 }
    };

    // 4. Three-way minimum capacity and deterministic binding constraint.
    let (min_pe, bind_pe) = if cmp_u128_ratio(
        earnings_coverage_capacity.num,
        earnings_coverage_capacity.den,
        property_additions_capacity.num,
        property_additions_capacity.den,
    ) == RatioOrdering::Less
    {
        (
            earnings_coverage_capacity,
            AdditionalBondsConstraint::EarningsCoverage,
        )
    } else {
        (
            property_additions_capacity,
            AdditionalBondsConstraint::PropertyAdditions,
        )
    };
    let (effective_issuance_capacity, binding_constraint) = if cmp_u128_ratio(
        debt_to_stock_capacity.num,
        debt_to_stock_capacity.den,
        min_pe.num,
        min_pe.den,
    ) == RatioOrdering::Less
    {
        (
            debt_to_stock_capacity,
            AdditionalBondsConstraint::DebtToStockRatio,
        )
    } else {
        (min_pe, bind_pe)
    };

    // 5. Pro-forma funded debt, annual interest, and coverage for `proposed_new_bonds`.
    let Some(pro_forma_funded_debt) = input
        .existing_funded_debt
        .checked_add(input.proposed_new_bonds)
    else {
        return Err(AdditionalBondsKernelError::Overflow);
    };
    let exist_int_w = mul_u128_wide(input.existing_annual_interest, input.new_bond_coupon_den);
    let new_int_w = mul_u128_wide(input.proposed_new_bonds, input.new_bond_coupon_num);
    let Some(pf_int_w) = add_u256(exist_int_w, new_int_w) else {
        return Err(AdditionalBondsKernelError::Overflow);
    };
    let Some((pf_int_num, pf_int_den)) = reduce_u256_over_u128(pf_int_w, input.new_bond_coupon_den)
    else {
        return Err(AdditionalBondsKernelError::Overflow);
    };
    let pro_forma_annual_interest = RationalU128 {
        num: pf_int_num,
        den: pf_int_den,
    };

    let pro_forma_interest_coverage = if pro_forma_annual_interest.num == 0 {
        None
    } else if let Some(e_u128) = non_negative_i128_to_u128(input.consolidated_net_earnings) {
        let cov_num_w = mul_u128_wide(e_u128, pro_forma_annual_interest.den);
        let Some((c_num, c_den)) = reduce_signed_u256_over_u128(
            cov_num_w,
            U256 { hi: 0, lo: 0 },
            pro_forma_annual_interest.num,
        ) else {
            return Err(AdditionalBondsKernelError::Overflow);
        };
        Some(RationalI128 {
            num: c_num,
            den: c_den,
        })
    } else {
        let Some(e_mag) = negative_i128_magnitude(input.consolidated_net_earnings) else {
            return Err(AdditionalBondsKernelError::Overflow);
        };
        let cov_num_w = mul_u128_wide(e_mag, pro_forma_annual_interest.den);
        let Some((c_num, c_den)) = reduce_signed_u256_over_u128(
            U256 { hi: 0, lo: 0 },
            cov_num_w,
            pro_forma_annual_interest.num,
        ) else {
            return Err(AdditionalBondsKernelError::Overflow);
        };
        Some(RationalI128 {
            num: c_num,
            den: c_den,
        })
    };

    // 6. Exact individual covenant compliance tests (valid at `proposed_new_bonds == 0` too).
    let proposed_passes_property_test = cmp_u128_ratio(
        input.proposed_new_bonds,
        1,
        property_additions_capacity.num,
        property_additions_capacity.den,
    ) != RatioOrdering::Greater;

    let proposed_passes_earnings_test =
        if let Some(e_u128) = non_negative_i128_to_u128(input.consolidated_net_earnings) {
            let lhs = mul_u256_u128(
                mul_u128_wide(pro_forma_annual_interest.num, input.min_coverage_num),
                1,
            );
            let rhs = mul_u256_u128(
                mul_u128_wide(e_u128, input.min_coverage_den),
                pro_forma_annual_interest.den,
            );
            cmp_u384(lhs, rhs) != RatioOrdering::Greater
        } else {
            false
        };

    let pf_debt_scaled = mul_u128_wide(pro_forma_funded_debt, input.max_debt_to_stock_den);
    let proposed_passes_debt_to_stock_test =
        cmp_u256(pf_debt_scaled, max_debt_w) != RatioOrdering::Greater;

    let proposed_issuance_permitted = proposed_passes_property_test
        && proposed_passes_earnings_test
        && proposed_passes_debt_to_stock_test;
    let issuance_completely_blocked = effective_issuance_capacity.num == 0;

    Ok(KernelAdditionalBondsAudit {
        eligible_property_base,
        property_additions_capacity,
        earnings_coverage_capacity,
        debt_to_stock_capacity,
        effective_issuance_capacity,
        binding_constraint,
        pro_forma_funded_debt,
        pro_forma_annual_interest,
        pro_forma_interest_coverage,
        proposed_passes_property_test,
        proposed_passes_earnings_test,
        proposed_passes_debt_to_stock_test,
        proposed_issuance_permitted,
        issuance_completely_blocked,
    })
}
