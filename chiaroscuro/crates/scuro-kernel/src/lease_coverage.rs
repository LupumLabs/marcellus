//! Leasehold and guaranteed-rental fixed-charge coverage and capitalized debt
//! equivalence (Graham and Dodd, *Security Analysis*, Ch. 17, pp. 219-227).
//!
//! All policy parameters (the rental inclusion fraction and the rental
//! capitalization rate) are caller-supplied; no ambient defaults are embedded.

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::participating::{add_u128_and_rational, div_rational_by_u128, scale_u128_by_ratio};
use crate::subsidiary_earnings::RationalI128;
use crate::waterfall::{KernelCoverageOutcome, classify_coverage};
use crate::wide::{
    RatioOrdering, U256, abs_i128_to_u128, add_u256_u128, cmp_u256, gcd_u128, mul_u128_wide,
    negate_u128_to_i128, non_negative_i128_to_u128, sub_u256_to_u128, u128_to_non_negative_i128,
};

/// Input for Ch. 17 leasehold coverage and capitalized-lease leverage audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelLeaseCoverageInput {
    /// Operating earnings after full rentals and before direct fixed charges (`EBIT`).
    pub earnings_after_rentals_before_charges: i128,
    /// Direct fixed interest and prior senior charges (`I`).
    pub direct_fixed_charges: u128,
    /// Full contractual annual lease rentals (`R`).
    pub annual_rentals: u128,
    /// Numerator of the caller-supplied rental inclusion fraction (`0 < num <= den`).
    pub rental_inclusion_num: u128,
    /// Denominator of the caller-supplied rental inclusion fraction (`den > 0`).
    pub rental_inclusion_den: u128,
    /// Reported funded debt on the balance sheet (`D`).
    pub reported_funded_debt: u128,
    /// Common book equity (`E_book > 0`).
    pub common_book_equity: u128,
    /// Numerator of the caller-supplied rental capitalization rate (`c_num > 0`).
    pub rental_cap_rate_num: u128,
    /// Denominator of the caller-supplied rental capitalization rate (`c_den > 0`).
    pub rental_cap_rate_den: u128,
}

/// Output of [`evaluate_lease_coverage`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelLeaseCoverageAudit {
    /// Included portion of annual rentals (`alpha * R`), reduced to lowest terms.
    pub included_rental_charge: RationalU128,
    /// Unadjusted coverage of direct fixed charges (`EBIT / I`).
    pub unadjusted_coverage: KernelCoverageOutcome,
    /// Lease-adjusted earnings available for fixed charges (`EBIT + alpha * R`), reduced.
    pub lease_adjusted_available: RationalI128,
    /// Lease-adjusted total fixed charges (`I + alpha * R`), reduced.
    pub lease_adjusted_charges: RationalU128,
    /// True iff `lease_adjusted_available < 0`.
    pub lease_adjusted_deficit: bool,
    /// Lease-adjusted coverage `(EBIT + alpha * R) / (I + alpha * R)` when
    /// `lease_adjusted_charges > 0` and `!lease_adjusted_deficit`; `None` on zero
    /// adjusted charges or adjusted operating deficit.
    pub lease_adjusted_coverage_ratio: Option<RationalU128>,
    /// Capitalized lease debt equivalent `(alpha * R) / c`, reduced.
    pub capitalized_lease_liability: RationalU128,
    /// Effective total debt `D + (alpha * R) / c`, reduced.
    pub effective_total_debt: RationalU128,
    /// Reported funded debt to common equity `D / E_book`, reduced.
    pub reported_debt_to_equity: RationalU128,
    /// Effective total debt to common equity `(D + L_lease) / E_book`, reduced.
    pub effective_debt_to_equity: RationalU128,
}

/// Validation or arithmetic failure in [`evaluate_lease_coverage`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum LeaseCoverageKernelError {
    ZeroCommonEquity,
    InvalidRentalInclusionFraction,
    InvalidCapitalizationRate,
    Overflow,
}

/// Exact cross-canceled division of two unsigned rationals `lhs / rhs`,
/// returning a reduced [`RationalU128`].
pub fn div_rational_u128(
    lhs: RationalU128,
    rhs: RationalU128,
) -> Result<RationalU128, LeaseCoverageKernelError> {
    if lhs.den == 0 || rhs.num == 0 || rhs.den == 0 {
        return Err(LeaseCoverageKernelError::Overflow);
    }
    let Ok(lhs_red) = reduce_rational_u128(lhs.num, lhs.den) else {
        return Err(LeaseCoverageKernelError::Overflow);
    };
    let Ok(rhs_red) = reduce_rational_u128(rhs.num, rhs.den) else {
        return Err(LeaseCoverageKernelError::Overflow);
    };
    if lhs_red.num == 0 {
        return Ok(RationalU128 { num: 0, den: 1 });
    }
    let g_num = gcd_u128(lhs_red.num, rhs_red.num);
    let g_den = gcd_u128(rhs_red.den, lhs_red.den);
    let lhs_num_red = lhs_red.num / g_num;
    let rhs_den_red = rhs_red.den / g_den;
    let lhs_den_red = lhs_red.den / g_den;
    let rhs_num_red = rhs_red.num / g_num;
    let Some(num) = lhs_num_red.checked_mul(rhs_den_red) else {
        return Err(LeaseCoverageKernelError::Overflow);
    };
    let Some(den) = lhs_den_red.checked_mul(rhs_num_red) else {
        return Err(LeaseCoverageKernelError::Overflow);
    };
    match reduce_rational_u128(num, den) {
        Ok(reduced) => Ok(reduced),
        Err(_) => Err(LeaseCoverageKernelError::Overflow),
    }
}

/// Exact addition of a signed `i128` and an unsigned rational `rhs`, reducing
/// `rhs` first and canceling in 256-bit arithmetic before narrowing to lowest terms.
pub fn add_i128_and_rational_u128(
    lhs: i128,
    rhs: RationalU128,
) -> Result<RationalI128, LeaseCoverageKernelError> {
    let Ok(rhs_red) = reduce_rational_u128(rhs.num, rhs.den) else {
        return Err(LeaseCoverageKernelError::Overflow);
    };
    let lhs_mag = abs_i128_to_u128(lhs);
    let lhs_scaled = mul_u128_wide(lhs_mag, rhs_red.den);
    let rhs_u256 = U256 {
        hi: 0,
        lo: rhs_red.num,
    };
    if lhs >= 0 {
        let Some(sum) = add_u256_u128(lhs_scaled, rhs_red.num) else {
            return Err(LeaseCoverageKernelError::Overflow);
        };
        if sum.hi != 0 {
            return Err(LeaseCoverageKernelError::Overflow);
        }
        if sum.lo == 0 {
            return Ok(RationalI128 { num: 0, den: 1 });
        }
        let g = gcd_u128(sum.lo, rhs_red.den);
        let num_mag = sum.lo / g;
        let den_out = rhs_red.den / g;
        let Some(num) = u128_to_non_negative_i128(num_mag) else {
            return Err(LeaseCoverageKernelError::Overflow);
        };
        return Ok(RationalI128 { num, den: den_out });
    }
    match cmp_u256(lhs_scaled, rhs_u256) {
        RatioOrdering::Less => {
            let Some(diff) = sub_u256_to_u128(rhs_u256, lhs_scaled) else {
                return Err(LeaseCoverageKernelError::Overflow);
            };
            let g = gcd_u128(diff, rhs_red.den);
            let num_mag = diff / g;
            let den_out = rhs_red.den / g;
            let Some(num) = u128_to_non_negative_i128(num_mag) else {
                return Err(LeaseCoverageKernelError::Overflow);
            };
            Ok(RationalI128 { num, den: den_out })
        }
        RatioOrdering::Equal => Ok(RationalI128 { num: 0, den: 1 }),
        RatioOrdering::Greater => {
            let Some(diff) = sub_u256_to_u128(lhs_scaled, rhs_u256) else {
                return Err(LeaseCoverageKernelError::Overflow);
            };
            let g = gcd_u128(diff, rhs_red.den);
            let num_mag = diff / g;
            let den_out = rhs_red.den / g;
            let Some(num) = negate_u128_to_i128(num_mag) else {
                return Err(LeaseCoverageKernelError::Overflow);
            };
            Ok(RationalI128 { num, den: den_out })
        }
    }
}

/// Evaluates Ch. 17 leasehold coverage and capitalized-lease leverage equivalence.
pub fn evaluate_lease_coverage(
    input: KernelLeaseCoverageInput,
) -> Result<KernelLeaseCoverageAudit, LeaseCoverageKernelError> {
    if input.common_book_equity == 0 {
        return Err(LeaseCoverageKernelError::ZeroCommonEquity);
    }
    if input.rental_inclusion_num == 0
        || input.rental_inclusion_den == 0
        || input.rental_inclusion_num > input.rental_inclusion_den
    {
        return Err(LeaseCoverageKernelError::InvalidRentalInclusionFraction);
    }
    if input.rental_cap_rate_num == 0 || input.rental_cap_rate_den == 0 {
        return Err(LeaseCoverageKernelError::InvalidCapitalizationRate);
    }

    let Ok(included_rental_charge) = scale_u128_by_ratio(
        input.annual_rentals,
        input.rental_inclusion_num,
        input.rental_inclusion_den,
    ) else {
        return Err(LeaseCoverageKernelError::Overflow);
    };
    let Ok(unadjusted_coverage) = classify_coverage(
        input.earnings_after_rentals_before_charges,
        input.direct_fixed_charges,
    ) else {
        return Err(LeaseCoverageKernelError::Overflow);
    };
    let lease_adjusted_available = add_i128_and_rational_u128(
        input.earnings_after_rentals_before_charges,
        included_rental_charge,
    )?;
    let Ok(lease_adjusted_charges) =
        add_u128_and_rational(input.direct_fixed_charges, included_rental_charge)
    else {
        return Err(LeaseCoverageKernelError::Overflow);
    };
    let lease_adjusted_deficit = lease_adjusted_available.num < 0;
    let lease_adjusted_coverage_ratio = if lease_adjusted_charges.num == 0 || lease_adjusted_deficit
    {
        None
    } else {
        let Some(avail_u) = non_negative_i128_to_u128(lease_adjusted_available.num) else {
            return Err(LeaseCoverageKernelError::Overflow);
        };
        let avail_rat = RationalU128 {
            num: avail_u,
            den: lease_adjusted_available.den,
        };
        Some(div_rational_u128(avail_rat, lease_adjusted_charges)?)
    };

    let Ok(cap_rate) = reduce_rational_u128(input.rental_cap_rate_num, input.rental_cap_rate_den)
    else {
        return Err(LeaseCoverageKernelError::Overflow);
    };
    let capitalized_lease_liability = div_rational_u128(included_rental_charge, cap_rate)?;
    let Ok(effective_total_debt) =
        add_u128_and_rational(input.reported_funded_debt, capitalized_lease_liability)
    else {
        return Err(LeaseCoverageKernelError::Overflow);
    };
    let Ok(reported_debt_to_equity) =
        reduce_rational_u128(input.reported_funded_debt, input.common_book_equity)
    else {
        return Err(LeaseCoverageKernelError::Overflow);
    };
    let Ok(effective_debt_to_equity) =
        div_rational_by_u128(effective_total_debt, input.common_book_equity)
    else {
        return Err(LeaseCoverageKernelError::Overflow);
    };

    Ok(KernelLeaseCoverageAudit {
        included_rental_charge,
        unadjusted_coverage,
        lease_adjusted_available,
        lease_adjusted_charges,
        lease_adjusted_deficit,
        lease_adjusted_coverage_ratio,
        capitalized_lease_liability,
        effective_total_debt,
        reported_debt_to_equity,
        effective_debt_to_equity,
    })
}
