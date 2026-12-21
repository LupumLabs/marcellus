//! Capitalization structure, leverage crossover, and earnings amplification
//! laws (Graham and Dodd, *Security Analysis*, Ch. 40, pp. 507-519: Company
//! A/B/C capitalization structure and p. 508 earnings sensitivity table).

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::waterfall::{KernelCoverageOutcome, classify_coverage};
use crate::wide::{
    RatioOrdering, SignedAcc256, acc_add_i128, add_u256_u128, checked_sub_i128_u128, cmp_u256,
    gcd_u128, negate_u128_to_i128, non_negative_i128_to_u128, sub_u256_to_u128,
    u128_to_non_negative_i128,
};

/// Price-free book capitalization and operating earnings input.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCapitalizationInput {
    /// Book/par value of senior debt and preferred stock.
    pub senior_capital: u128,
    /// Book value of common equity (`> 0`).
    pub common_capital: u128,
    /// Contractual annual senior interest and preferred dividend charges
    /// (`0` whenever `senior_capital == 0`).
    pub senior_charges: u128,
    /// Operating earnings available before senior charges.
    pub operating_earnings: i128,
}

/// Exact capitalization leverage decomposition and senior coverage summary.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelCapitalizationAnalysis {
    pub total_capital: u128,
    pub common_earnings: i128,
    /// Return on total invested capital: `operating_earnings / total_capital`.
    pub roic: RationalI128,
    /// Return on common equity: `common_earnings / common_capital`.
    pub roe_common: RationalI128,
    /// Contractual senior capital cost `senior_charges / senior_capital` when
    /// `senior_capital > 0`, or `None` for an unlevered structure.
    pub senior_cost_rate: Option<RationalU128>,
    /// Book senior-to-common leverage ratio `senior_capital / common_capital`.
    pub leverage_ratio: RationalU128,
    /// Overall senior-claim coverage classification.
    pub senior_coverage: KernelCoverageOutcome,
    /// Financial leverage amplification factor `operating_earnings / common_earnings`
    /// (`= 1 / MarginOfSafety`) when `common_earnings > 0`, or `None` when
    /// operating earnings do not strictly exceed senior charges.
    pub earnings_amplification_factor: Option<RationalU128>,
}

/// Comparative operating vs. common earnings percentage sensitivity between a
/// base period (`base_common_earnings > 0`) and a shifted earnings scenario
/// (Graham and Dodd, Ch. 40, p. 508 table).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelLeverageSensitivity {
    pub base_operating_earnings: i128,
    pub shifted_operating_earnings: i128,
    pub senior_charges: u128,
    pub base_common_earnings: i128,
    pub shifted_common_earnings: i128,
    /// `base_operating_earnings / base_common_earnings`.
    pub amplification_factor: RationalU128,
    /// `(shifted_operating_earnings - base_operating_earnings) / base_operating_earnings`.
    pub operating_change_pct: RationalI128,
    /// `(shifted_common_earnings - base_common_earnings) / base_common_earnings`.
    pub common_change_pct: RationalI128,
}

/// Rejection reasons for [`evaluate_capitalization_leverage`] and
/// [`evaluate_leverage_sensitivity`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum CapitalizationKernelError {
    ZeroCommonCapital,
    SeniorChargesWithoutSeniorCapital,
    NonPositiveBaseCommonEarnings,
    Overflow,
}

/// Reduce `(shifted - base) / den` where `base > 0` and `den > 0` using
/// 256-bit signed accumulation and GCD cancellation prior to `i128` narrowing.
fn reduced_delta_over_u128(
    shifted: i128,
    base_u: u128,
    den: u128,
) -> Result<RationalI128, CapitalizationKernelError> {
    if den == 0 {
        return Err(CapitalizationKernelError::Overflow);
    }
    let Some(acc_0) = acc_add_i128(SignedAcc256::ZERO, shifted) else {
        return Err(CapitalizationKernelError::Overflow);
    };
    let Some(neg_with_base) = add_u256_u128(acc_0.neg, base_u) else {
        return Err(CapitalizationKernelError::Overflow);
    };
    match cmp_u256(acc_0.pos, neg_with_base) {
        RatioOrdering::Equal => Ok(RationalI128 { num: 0, den: 1 }),
        RatioOrdering::Greater => {
            let Some(diff) = sub_u256_to_u128(acc_0.pos, neg_with_base) else {
                return Err(CapitalizationKernelError::Overflow);
            };
            let g = gcd_u128(diff, den);
            let num_mag = diff / g;
            let den_out = den / g;
            let Some(num) = u128_to_non_negative_i128(num_mag) else {
                return Err(CapitalizationKernelError::Overflow);
            };
            Ok(RationalI128 { num, den: den_out })
        }
        RatioOrdering::Less => {
            let Some(diff) = sub_u256_to_u128(neg_with_base, acc_0.pos) else {
                return Err(CapitalizationKernelError::Overflow);
            };
            let g = gcd_u128(diff, den);
            let num_mag = diff / g;
            let den_out = den / g;
            let Some(num) = negate_u128_to_i128(num_mag) else {
                return Err(CapitalizationKernelError::Overflow);
            };
            Ok(RationalI128 { num, den: den_out })
        }
    }
}

/// Evaluate Graham and Dodd's Ch. 40 capitalization structure metrics:
/// `ROIC`, `ROE`, senior capital cost, leverage ratio, overall senior
/// coverage, and earnings amplification factor.
pub fn evaluate_capitalization_leverage(
    input: KernelCapitalizationInput,
) -> Result<KernelCapitalizationAnalysis, CapitalizationKernelError> {
    if input.common_capital == 0 {
        return Err(CapitalizationKernelError::ZeroCommonCapital);
    }
    if input.senior_capital == 0 && input.senior_charges != 0 {
        return Err(CapitalizationKernelError::SeniorChargesWithoutSeniorCapital);
    }

    let Some(total_capital) = input.senior_capital.checked_add(input.common_capital) else {
        return Err(CapitalizationKernelError::Overflow);
    };
    let Some(common_earnings) =
        checked_sub_i128_u128(input.operating_earnings, input.senior_charges)
    else {
        return Err(CapitalizationKernelError::Overflow);
    };

    let Ok(roic) = reduce_rational_i128(input.operating_earnings, total_capital) else {
        return Err(CapitalizationKernelError::Overflow);
    };
    let Ok(roe_common) = reduce_rational_i128(common_earnings, input.common_capital) else {
        return Err(CapitalizationKernelError::Overflow);
    };
    let senior_cost_rate = if input.senior_capital > 0 {
        let Ok(rate) = reduce_rational_u128(input.senior_charges, input.senior_capital) else {
            return Err(CapitalizationKernelError::Overflow);
        };
        Some(rate)
    } else {
        None
    };
    let Ok(leverage_ratio) = reduce_rational_u128(input.senior_capital, input.common_capital)
    else {
        return Err(CapitalizationKernelError::Overflow);
    };
    let Ok(senior_coverage) = classify_coverage(input.operating_earnings, input.senior_charges)
    else {
        return Err(CapitalizationKernelError::Overflow);
    };

    let earnings_amplification_factor = if common_earnings > 0 {
        let Some(op_u) = non_negative_i128_to_u128(input.operating_earnings) else {
            return Err(CapitalizationKernelError::Overflow);
        };
        let Some(comm_u) = non_negative_i128_to_u128(common_earnings) else {
            return Err(CapitalizationKernelError::Overflow);
        };
        let Ok(amp) = reduce_rational_u128(op_u, comm_u) else {
            return Err(CapitalizationKernelError::Overflow);
        };
        Some(amp)
    } else {
        None
    };

    Ok(KernelCapitalizationAnalysis {
        total_capital,
        common_earnings,
        roic,
        roe_common,
        senior_cost_rate,
        leverage_ratio,
        senior_coverage,
        earnings_amplification_factor,
    })
}

/// Evaluate exact comparative earnings percentage sensitivity between a base
/// operating-earnings level (`base_common_earnings > 0`) and a shifted level
/// under fixed `senior_charges` (Ch. 40, p. 508).
pub fn evaluate_leverage_sensitivity(
    base_operating_earnings: i128,
    shifted_operating_earnings: i128,
    senior_charges: u128,
) -> Result<KernelLeverageSensitivity, CapitalizationKernelError> {
    if base_operating_earnings <= 0 {
        return Err(CapitalizationKernelError::NonPositiveBaseCommonEarnings);
    }
    let Some(base_common_earnings) = checked_sub_i128_u128(base_operating_earnings, senior_charges)
    else {
        return Err(CapitalizationKernelError::NonPositiveBaseCommonEarnings);
    };
    if base_common_earnings <= 0 {
        return Err(CapitalizationKernelError::NonPositiveBaseCommonEarnings);
    }
    let Some(shifted_common_earnings) =
        checked_sub_i128_u128(shifted_operating_earnings, senior_charges)
    else {
        return Err(CapitalizationKernelError::Overflow);
    };

    let Some(base_op_u) = non_negative_i128_to_u128(base_operating_earnings) else {
        return Err(CapitalizationKernelError::Overflow);
    };
    let Some(base_comm_u) = non_negative_i128_to_u128(base_common_earnings) else {
        return Err(CapitalizationKernelError::Overflow);
    };
    let Ok(amplification_factor) = reduce_rational_u128(base_op_u, base_comm_u) else {
        return Err(CapitalizationKernelError::Overflow);
    };

    let operating_change_pct =
        reduced_delta_over_u128(shifted_operating_earnings, base_op_u, base_op_u)?;
    let common_change_pct =
        reduced_delta_over_u128(shifted_operating_earnings, base_op_u, base_comm_u)?;

    Ok(KernelLeverageSensitivity {
        base_operating_earnings,
        shifted_operating_earnings,
        senior_charges,
        base_common_earnings,
        shifted_common_earnings,
        amplification_factor,
        operating_change_pct,
        common_change_pct,
    })
}
