//! Mortgaged-property bond coverage, equipment-trust amortization-vs.-depreciation
//! cushion, and utility/railroad combined maintenance-and-depreciation audit
//! (Graham and Dodd, *Security Analysis*, Ch. 10, pp. 180-189: New York
//! statutory property test, railroad equipment-trust certificates, Trinity
//! Buildings real-estate mortgage standards; Ch. 49 Form II, p. 660).
//!
//! Strictly price-free of market quotes: all inputs derive from actual cost of
//! pledged property, funded debt principal, serial amortization, reported
//! maintenance and depreciation, gross revenues, fixed charges, and an explicit
//! caller-supplied combined upkeep ratio norm.

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, U256, abs_i128_to_u128, add_u256_u128, checked_sub_u128_to_i128,
    cmp_u256, div_rem_u256_by_u128, gcd_u256_u128, mul_u128_wide, negate_u128_to_i128,
    reduce_signed_u256_over_u128, reduce_u256_over_u128, sub_u256, u128_to_non_negative_i128,
};

/// Mortgaged-property lien and combined upkeep inputs (common-scale integer
/// units).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelPropertyLienInput {
    /// Gross operating revenues (strictly positive).
    pub gross_revenues: u128,
    /// Reported maintenance and repairs expensed in the period (non-negative).
    pub reported_maintenance: u128,
    /// Reported depreciation expensed in the period (non-negative).
    pub reported_depreciation: u128,
    /// Numerator of explicit caller-supplied standard combined
    /// `(maintenance + depreciation) / gross_revenues` ratio (`<= den`).
    pub standard_upkeep_rate_num: u128,
    /// Denominator of standard combined upkeep ratio (strictly positive).
    pub standard_upkeep_rate_den: u128,
    /// Reported operating income available for fixed charges (signed EBIT,
    /// after reported maintenance and depreciation).
    pub reported_ebit: i128,
    /// Annual fixed charges on the bond issue and prior liens (strictly positive).
    pub annual_fixed_charges: u128,
    /// Depreciated actual cost of mortgaged property securing the lien
    /// (non-negative; ignores inflated appraisals per Ch. 10, p. 188).
    pub net_mortgaged_property_cost: u128,
    /// Total principal of funded debt secured by the lien (strictly positive).
    pub funded_debt_principal: u128,
    /// Scheduled annual serial/sinking-fund principal amortization
    /// (non-negative; e.g., 1/15th per year on equipment trusts, Ch. 10, p. 182).
    pub annual_principal_amortization: u128,
}

/// Complete Ch. 10 & Ch. 49 Form II property-lien and upkeep-adjusted coverage
/// audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelPropertyLienAudit {
    /// Combined reported upkeep (`reported_maintenance + reported_depreciation`).
    pub combined_upkeep: u128,
    /// Combined reported upkeep ratio (`combined_upkeep / gross_revenues`).
    pub combined_upkeep_ratio: RationalU128,
    /// Standard required upkeep (`gross_revenues * standard_upkeep_rate_num / standard_upkeep_rate_den`).
    pub standard_upkeep_required: RationalU128,
    /// Upkeep shortfall (`standard_upkeep_required - combined_upkeep`; positive
    /// indicates deferred maintenance/under-depreciation, negative indicates a
    /// conservative over-maintenance cushion).
    pub upkeep_shortfall: RationalI128,
    /// Upkeep-adjusted EBIT (`reported_ebit - upkeep_shortfall`).
    pub upkeep_adjusted_ebit: RationalI128,
    /// Reported fixed-charge coverage (`reported_ebit / annual_fixed_charges`).
    pub reported_interest_coverage: RationalI128,
    /// Upkeep-adjusted fixed-charge coverage (`upkeep_adjusted_ebit / annual_fixed_charges`).
    pub upkeep_adjusted_interest_coverage: RationalI128,
    /// Loan-to-value / debt-to-property ratio (`funded_debt_principal / net_mortgaged_property_cost`,
    /// `None` if `net_mortgaged_property_cost == 0`).
    pub debt_to_property_ratio: Option<RationalU128>,
    /// Property-to-debt asset coverage (`net_mortgaged_property_cost / funded_debt_principal`).
    pub property_to_debt_coverage: RationalU128,
    /// Net property excess over debt (`net_mortgaged_property_cost - funded_debt_principal`).
    pub property_excess_cushion: i128,
    /// Annual debt retirement excess over depreciation
    /// (`annual_principal_amortization - reported_depreciation`).
    pub amortization_minus_depreciation: i128,
    /// Annual principal amortization rate (`annual_principal_amortization / funded_debt_principal`).
    pub amortization_rate: RationalU128,
    /// Book depreciation rate on net property (`reported_depreciation / net_mortgaged_property_cost`,
    /// `None` if `net_mortgaged_property_cost == 0`).
    pub depreciation_rate_on_property: Option<RationalU128>,
    /// `true` iff `combined_upkeep < standard_upkeep_required`.
    pub under_maintained: bool,
    /// `true` iff `reported_depreciation < annual_principal_amortization`.
    pub debt_retires_faster_than_depreciation: bool,
}

/// Rejection reasons for [`evaluate_property_lien_coverage`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PropertyLienKernelError {
    ZeroGrossRevenues,
    InvalidUpkeepRate,
    ZeroFixedCharges,
    ZeroFundedDebt,
    Overflow,
}

#[allow(clippy::question_mark)]
fn reduce_u256_over_product(mag: U256, d1: u128, d2: u128) -> Option<RationalU128> {
    if d1 == 0 || d2 == 0 {
        return None;
    }
    let Some(g1) = gcd_u256_u128(mag, d1) else {
        return None;
    };
    let Some((m1, _)) = div_rem_u256_by_u128(mag, g1) else {
        return None;
    };
    let d1_red = d1 / g1;
    let Some(g2) = gcd_u256_u128(m1, d2) else {
        return None;
    };
    let Some((m2, _)) = div_rem_u256_by_u128(m1, g2) else {
        return None;
    };
    let d2_red = d2 / g2;
    if m2.hi != 0 {
        return None;
    }
    let Some(den) = d1_red.checked_mul(d2_red) else {
        return None;
    };
    Some(RationalU128 { num: m2.lo, den })
}

#[allow(clippy::question_mark)]
fn reduce_signed_u256_over_product(
    pos: U256,
    neg: U256,
    d1: u128,
    d2: u128,
) -> Option<RationalI128> {
    if d1 == 0 || d2 == 0 {
        return None;
    }
    let ord = cmp_u256(pos, neg);
    let (mag, is_neg) = match ord {
        RatioOrdering::Equal => return Some(RationalI128 { num: 0, den: 1 }),
        RatioOrdering::Greater => {
            let Some(m) = sub_u256(pos, neg) else {
                return None;
            };
            (m, false)
        }
        RatioOrdering::Less => {
            let Some(m) = sub_u256(neg, pos) else {
                return None;
            };
            (m, true)
        }
    };
    let Some(reduced) = reduce_u256_over_product(mag, d1, d2) else {
        return None;
    };
    let num = if is_neg {
        let Some(n) = negate_u128_to_i128(reduced.num) else {
            return None;
        };
        n
    } else {
        let Some(n) = u128_to_non_negative_i128(reduced.num) else {
            return None;
        };
        n
    };
    Some(RationalI128 {
        num,
        den: reduced.den,
    })
}

fn scale_i128_acc(value: i128, factor: u128) -> SignedAcc256 {
    let mag = abs_i128_to_u128(value);
    if value >= 0 {
        SignedAcc256 {
            pos: mul_u128_wide(mag, factor),
            neg: U256 { hi: 0, lo: 0 },
        }
    } else {
        SignedAcc256 {
            pos: U256 { hi: 0, lo: 0 },
            neg: mul_u128_wide(mag, factor),
        }
    }
}

struct UpkeepOutputs {
    combined_upkeep: u128,
    combined_upkeep_ratio: RationalU128,
    standard_upkeep_required: RationalU128,
    upkeep_shortfall: RationalI128,
    upkeep_adjusted_ebit: RationalI128,
    reported_interest_coverage: RationalI128,
    upkeep_adjusted_interest_coverage: RationalI128,
    under_maintained: bool,
}

#[allow(clippy::question_mark)]
fn compute_upkeep_outputs(input: KernelPropertyLienInput) -> Option<UpkeepOutputs> {
    let Some(combined_upkeep) = input
        .reported_maintenance
        .checked_add(input.reported_depreciation)
    else {
        return None;
    };
    let Ok(combined_upkeep_ratio) = reduce_rational_u128(combined_upkeep, input.gross_revenues)
    else {
        return None;
    };
    let std_req_wide = mul_u128_wide(input.gross_revenues, input.standard_upkeep_rate_num);
    let Some((req_num, req_den)) =
        reduce_u256_over_u128(std_req_wide, input.standard_upkeep_rate_den)
    else {
        return None;
    };
    let standard_upkeep_required = RationalU128 {
        num: req_num,
        den: req_den,
    };
    let upkeep_scaled = mul_u128_wide(combined_upkeep, input.standard_upkeep_rate_den);
    let Some((shortfall_num, shortfall_den)) =
        reduce_signed_u256_over_u128(std_req_wide, upkeep_scaled, input.standard_upkeep_rate_den)
    else {
        return None;
    };
    let upkeep_shortfall = RationalI128 {
        num: shortfall_num,
        den: shortfall_den,
    };
    let under_maintained = upkeep_shortfall.num > 0;

    let ebit_scaled = scale_i128_acc(input.reported_ebit, upkeep_shortfall.den);
    let sf_mag = abs_i128_to_u128(upkeep_shortfall.num);
    let (adj_pos, adj_neg) = if upkeep_shortfall.num >= 0 {
        let Some(neg) = add_u256_u128(ebit_scaled.neg, sf_mag) else {
            return None;
        };
        (ebit_scaled.pos, neg)
    } else {
        let Some(pos) = add_u256_u128(ebit_scaled.pos, sf_mag) else {
            return None;
        };
        (pos, ebit_scaled.neg)
    };
    let Some((ae_num, ae_den)) =
        reduce_signed_u256_over_u128(adj_pos, adj_neg, upkeep_shortfall.den)
    else {
        return None;
    };
    let upkeep_adjusted_ebit = RationalI128 {
        num: ae_num,
        den: ae_den,
    };
    let Ok(reported_interest_coverage) =
        reduce_rational_i128(input.reported_ebit, input.annual_fixed_charges)
    else {
        return None;
    };
    let Some(upkeep_adjusted_interest_coverage) = reduce_signed_u256_over_product(
        adj_pos,
        adj_neg,
        upkeep_shortfall.den,
        input.annual_fixed_charges,
    ) else {
        return None;
    };

    Some(UpkeepOutputs {
        combined_upkeep,
        combined_upkeep_ratio,
        standard_upkeep_required,
        upkeep_shortfall,
        upkeep_adjusted_ebit,
        reported_interest_coverage,
        upkeep_adjusted_interest_coverage,
        under_maintained,
    })
}

/// Evaluate Ch. 10 & Ch. 49 Form II mortgaged-property asset coverage,
/// equipment-trust amortization-vs.-depreciation cushion, and upkeep-adjusted
/// fixed-charge coverage.
#[allow(clippy::question_mark)]
pub fn evaluate_property_lien_coverage(
    input: KernelPropertyLienInput,
) -> Result<KernelPropertyLienAudit, PropertyLienKernelError> {
    if input.gross_revenues == 0 {
        return Err(PropertyLienKernelError::ZeroGrossRevenues);
    }
    if input.standard_upkeep_rate_den == 0
        || input.standard_upkeep_rate_num > input.standard_upkeep_rate_den
    {
        return Err(PropertyLienKernelError::InvalidUpkeepRate);
    }
    if input.annual_fixed_charges == 0 {
        return Err(PropertyLienKernelError::ZeroFixedCharges);
    }
    if input.funded_debt_principal == 0 {
        return Err(PropertyLienKernelError::ZeroFundedDebt);
    }

    let Some(upkeep) = compute_upkeep_outputs(input) else {
        return Err(PropertyLienKernelError::Overflow);
    };
    let debt_to_property_ratio = if input.net_mortgaged_property_cost > 0 {
        let Ok(r) = reduce_rational_u128(
            input.funded_debt_principal,
            input.net_mortgaged_property_cost,
        ) else {
            return Err(PropertyLienKernelError::Overflow);
        };
        Some(r)
    } else {
        None
    };
    let Ok(property_to_debt_coverage) = reduce_rational_u128(
        input.net_mortgaged_property_cost,
        input.funded_debt_principal,
    ) else {
        return Err(PropertyLienKernelError::Overflow);
    };
    let Some(property_excess_cushion) = checked_sub_u128_to_i128(
        input.net_mortgaged_property_cost,
        input.funded_debt_principal,
    ) else {
        return Err(PropertyLienKernelError::Overflow);
    };
    let Some(amortization_minus_depreciation) = checked_sub_u128_to_i128(
        input.annual_principal_amortization,
        input.reported_depreciation,
    ) else {
        return Err(PropertyLienKernelError::Overflow);
    };
    let Ok(amortization_rate) = reduce_rational_u128(
        input.annual_principal_amortization,
        input.funded_debt_principal,
    ) else {
        return Err(PropertyLienKernelError::Overflow);
    };
    let depreciation_rate_on_property = if input.net_mortgaged_property_cost > 0 {
        let Ok(r) = reduce_rational_u128(
            input.reported_depreciation,
            input.net_mortgaged_property_cost,
        ) else {
            return Err(PropertyLienKernelError::Overflow);
        };
        Some(r)
    } else {
        None
    };
    let debt_retires_faster_than_depreciation =
        input.reported_depreciation < input.annual_principal_amortization;

    Ok(KernelPropertyLienAudit {
        combined_upkeep: upkeep.combined_upkeep,
        combined_upkeep_ratio: upkeep.combined_upkeep_ratio,
        standard_upkeep_required: upkeep.standard_upkeep_required,
        upkeep_shortfall: upkeep.upkeep_shortfall,
        upkeep_adjusted_ebit: upkeep.upkeep_adjusted_ebit,
        reported_interest_coverage: upkeep.reported_interest_coverage,
        upkeep_adjusted_interest_coverage: upkeep.upkeep_adjusted_interest_coverage,
        debt_to_property_ratio,
        property_to_debt_coverage,
        property_excess_cushion,
        amortization_minus_depreciation,
        amortization_rate,
        depreciation_rate_on_property,
        under_maintained: upkeep.under_maintained,
        debt_retires_faster_than_depreciation,
    })
}
