//! Overall-basis senior-claim coverage waterfall kernel (Graham and Dodd,
//! *Security Analysis*, Ch. 15, pp. 192-196; Ch. 37, pp. 480-481).

use alloc::vec::Vec;

use crate::wide::{checked_sub_i128_u128, negative_i128_magnitude, non_negative_i128_to_u128};

/// Maximum number of seniority tiers admitted in one coverage waterfall.
pub const MAX_SENIOR_CLAIM_TIERS: usize = 16;

/// Overall-basis coverage classification at one seniority tier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum KernelCoverageOutcome {
    NoPriorCharges {
        earnings: i128,
    },
    NonNegativeEarnings {
        earnings: u128,
        cumulative_charges: u128,
    },
    OperatingDeficit {
        earnings: i128,
        cumulative_charges: u128,
        shortfall: u128,
    },
}

/// Overall-basis evaluation of one tier in a [`KernelWaterfall`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelTierEvaluation {
    pub periodic_charge: u128,
    pub cumulative_charges: u128,
    pub residual_after_tier: i128,
    pub coverage: KernelCoverageOutcome,
}

/// Evaluated total-deductions senior-claim waterfall on common-scale integers.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelWaterfall {
    pub earnings_before_charges: i128,
    pub tiers: Vec<KernelTierEvaluation>,
    pub total_prior_charges: u128,
    pub balance_for_common: i128,
    pub overall_coverage: KernelCoverageOutcome,
}

/// Why a senior-claim waterfall evaluation failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WaterfallKernelError {
    TooManyTiers,
    Overflow,
}

/// Classify overall-basis coverage for `earnings_before_charges` against
/// `cumulative_charges`.
///
/// Negative earnings with positive cumulative charges always produce
/// [`KernelCoverageOutcome::OperatingDeficit`] with exact shortfall
/// `cumulative_charges - earnings_before_charges` (including `i128::MIN`
/// whenever the sum fits in `u128`), making ordinal negative coverage ratios
/// unrepresentable.
pub fn classify_coverage(
    earnings_before_charges: i128,
    cumulative_charges: u128,
) -> Result<KernelCoverageOutcome, WaterfallKernelError> {
    if cumulative_charges == 0 {
        return Ok(KernelCoverageOutcome::NoPriorCharges {
            earnings: earnings_before_charges,
        });
    }
    if let Some(non_neg_earnings) = non_negative_i128_to_u128(earnings_before_charges) {
        Ok(KernelCoverageOutcome::NonNegativeEarnings {
            earnings: non_neg_earnings,
            cumulative_charges,
        })
    } else {
        let Some(loss) = negative_i128_magnitude(earnings_before_charges) else {
            return Err(WaterfallKernelError::Overflow);
        };
        let Some(shortfall) = cumulative_charges.checked_add(loss) else {
            return Err(WaterfallKernelError::Overflow);
        };
        Ok(KernelCoverageOutcome::OperatingDeficit {
            earnings: earnings_before_charges,
            cumulative_charges,
            shortfall,
        })
    }
}

/// Evaluate an ordered stack of periodic senior charges against
/// `earnings_before_charges` on an overall (total-deductions) basis.
pub fn evaluate_waterfall(
    earnings_before_charges: i128,
    tier_charges: &[u128],
) -> Result<KernelWaterfall, WaterfallKernelError> {
    if tier_charges.len() > MAX_SENIOR_CLAIM_TIERS {
        return Err(WaterfallKernelError::TooManyTiers);
    }

    let mut evaluations = Vec::new();
    let mut cumulative_charges: u128 = 0;
    let mut index: usize = 0;

    while index < tier_charges.len() {
        let charge = tier_charges[index];
        let Some(next_cumulative) = cumulative_charges.checked_add(charge) else {
            return Err(WaterfallKernelError::Overflow);
        };
        let Some(residual_after_tier) =
            checked_sub_i128_u128(earnings_before_charges, next_cumulative)
        else {
            return Err(WaterfallKernelError::Overflow);
        };
        let coverage = classify_coverage(earnings_before_charges, next_cumulative)?;

        evaluations.push(KernelTierEvaluation {
            periodic_charge: charge,
            cumulative_charges: next_cumulative,
            residual_after_tier,
            coverage,
        });
        cumulative_charges = next_cumulative;
        index += 1;
    }

    let Some(balance_for_common) =
        checked_sub_i128_u128(earnings_before_charges, cumulative_charges)
    else {
        return Err(WaterfallKernelError::Overflow);
    };
    let overall_coverage = classify_coverage(earnings_before_charges, cumulative_charges)?;

    Ok(KernelWaterfall {
        earnings_before_charges,
        tiers: evaluations,
        total_prior_charges: cumulative_charges,
        balance_for_common,
        overall_coverage,
    })
}
