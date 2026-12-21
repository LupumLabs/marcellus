//! Multi-tier corporate pyramiding and structural-subordination kernel
//! (Graham and Dodd, *Security Analysis*, Ch. 48, pp. 644-653; Ch. 16-17,
//! pp. 202-228).

use alloc::vec::Vec;

use crate::wide::{checked_sub_i128_u128, non_negative_i128_to_u128, u128_to_non_negative_i128};

/// Maximum tiers in one corporate pyramid (operating entity plus holding tiers).
pub const MAX_PYRAMID_TIERS: usize = 8;

/// Input for one tier in a corporate pyramid, ordered from operating company
/// (index `0`) up to the top holding company.
///
/// Tier `0` must carry `ownership_num == ownership_den && ownership_den > 0`.
/// Every holding tier `k >= 1` owns fraction `0 < ownership_num <= ownership_den`
/// of tier `k - 1` and carries its own periodic senior fixed charges
/// `fixed_charges` (including any pari passu guarantee charges).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelPyramidTierInput {
    pub ownership_num: u128,
    pub ownership_den: u128,
    pub fixed_charges: u128,
}

/// Exact structural-subordination and overall-basis coverage state at one
/// pyramid tier.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelPyramidTierEval {
    /// Cumulative economic ownership in the operating company (`num / den`).
    pub cumulative_equity_num: u128,
    pub cumulative_equity_den: u128,
    /// Limited-liability upstream cash available before this tier's fixed
    /// charges (`num / den`, with `den > 0`).
    pub upstream_income_num: i128,
    pub upstream_income_den: u128,
    /// Residual cash available to this tier's common equity (`num / den`).
    pub residual_num: i128,
    pub residual_den: u128,
    /// Overall-basis pro-rata operating earnings attributed to this tier
    /// (`cumulative_equity_num * operating_income / cumulative_equity_den`).
    pub overall_earnings_num: i128,
    /// Overall-basis consolidated prior charges attributed to this tier
    /// (subsidiary pro-rata charges ahead of this tier plus this tier's own
    /// fixed charges, scaled over `cumulative_equity_den`).
    pub overall_charges_num: u128,
    /// Common denominator `cumulative_equity_den` for `overall_earnings_num`
    /// and `overall_charges_num`.
    pub overall_den: u128,
}

/// Evaluated multi-tier corporate pyramid.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelCorporatePyramid {
    pub operating_income: i128,
    pub tiers: Vec<KernelPyramidTierEval>,
}

/// Why a corporate pyramid evaluation failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum PyramidKernelError {
    EmptyPyramid,
    TooManyTiers,
    InvalidOperatingOwnership,
    InvalidHoldingOwnership,
    InvalidPreviousTier,
    Overflow,
}

/// Advance one holding-company tier above `prev` under limited-liability
/// upstreaming and overall-basis consolidated charge attribution.
pub fn step_holding_tier(
    prev: KernelPyramidTierEval,
    tier: KernelPyramidTierInput,
) -> Result<KernelPyramidTierEval, PyramidKernelError> {
    if prev.cumulative_equity_den == 0
        || prev.cumulative_equity_num == 0
        || prev.cumulative_equity_num > prev.cumulative_equity_den
        || prev.residual_den == 0
        || prev.overall_den != prev.cumulative_equity_den
    {
        return Err(PyramidKernelError::InvalidPreviousTier);
    }
    if tier.ownership_den == 0 || tier.ownership_num == 0 || tier.ownership_num > tier.ownership_den
    {
        return Err(PyramidKernelError::InvalidHoldingOwnership);
    }

    let Some(next_cum_num) = prev.cumulative_equity_num.checked_mul(tier.ownership_num) else {
        return Err(PyramidKernelError::Overflow);
    };
    let Some(next_cum_den) = prev.cumulative_equity_den.checked_mul(tier.ownership_den) else {
        return Err(PyramidKernelError::Overflow);
    };

    // Limited liability: a holding company receives its fractional share of
    // positive subsidiary residual only; subsidiary deficits transmit zero
    // upstream cash rather than negative dividends.
    let Some(own_num_i128) = u128_to_non_negative_i128(tier.ownership_num) else {
        return Err(PyramidKernelError::Overflow);
    };
    let (upstream_num, upstream_den) = if prev.residual_num > 0 {
        let Some(u_num) = prev.residual_num.checked_mul(own_num_i128) else {
            return Err(PyramidKernelError::Overflow);
        };
        let Some(u_den) = prev.residual_den.checked_mul(tier.ownership_den) else {
            return Err(PyramidKernelError::Overflow);
        };
        (u_num, u_den)
    } else {
        (0_i128, 1_u128)
    };

    let Some(tier_charges_scaled) = tier.fixed_charges.checked_mul(upstream_den) else {
        return Err(PyramidKernelError::Overflow);
    };
    let Some(residual_num) = checked_sub_i128_u128(upstream_num, tier_charges_scaled) else {
        return Err(PyramidKernelError::Overflow);
    };

    // Overall-basis consolidated attribution over common denominator `next_cum_den`:
    //   E_k = p_k * E_{k-1}  (numerator multiplied by ownership_num, den by ownership_den)
    //   Q_k = p_k * Q_{k-1} + C_k
    //       = (Q_{k-1} * ownership_num + C_k * next_cum_den) / next_cum_den
    let Some(next_overall_earnings_num) = prev.overall_earnings_num.checked_mul(own_num_i128)
    else {
        return Err(PyramidKernelError::Overflow);
    };
    let Some(sub_charges_part) = prev.overall_charges_num.checked_mul(tier.ownership_num) else {
        return Err(PyramidKernelError::Overflow);
    };
    let Some(own_charges_part) = tier.fixed_charges.checked_mul(next_cum_den) else {
        return Err(PyramidKernelError::Overflow);
    };
    let Some(next_overall_charges_num) = sub_charges_part.checked_add(own_charges_part) else {
        return Err(PyramidKernelError::Overflow);
    };

    Ok(KernelPyramidTierEval {
        cumulative_equity_num: next_cum_num,
        cumulative_equity_den: next_cum_den,
        upstream_income_num: upstream_num,
        upstream_income_den: upstream_den,
        residual_num,
        residual_den: upstream_den,
        overall_earnings_num: next_overall_earnings_num,
        overall_charges_num: next_overall_charges_num,
        overall_den: next_cum_den,
    })
}

/// Evaluate a multi-tier corporate pyramid from operating company (tier `0`)
/// up through each holding company tier.
pub fn evaluate_corporate_pyramid(
    operating_income: i128,
    tiers: &[KernelPyramidTierInput],
) -> Result<KernelCorporatePyramid, PyramidKernelError> {
    if tiers.is_empty() {
        return Err(PyramidKernelError::EmptyPyramid);
    }
    if tiers.len() > MAX_PYRAMID_TIERS {
        return Err(PyramidKernelError::TooManyTiers);
    }

    let op = tiers[0];
    if op.ownership_den == 0 || op.ownership_num != op.ownership_den {
        return Err(PyramidKernelError::InvalidOperatingOwnership);
    }

    let Some(op_residual) = checked_sub_i128_u128(operating_income, op.fixed_charges) else {
        return Err(PyramidKernelError::Overflow);
    };

    let mut prev = KernelPyramidTierEval {
        cumulative_equity_num: 1,
        cumulative_equity_den: 1,
        upstream_income_num: operating_income,
        upstream_income_den: 1,
        residual_num: op_residual,
        residual_den: 1,
        overall_earnings_num: operating_income,
        overall_charges_num: op.fixed_charges,
        overall_den: 1,
    };

    let mut evals = Vec::new();
    evals.push(prev);

    let mut idx: usize = 1;
    while idx < tiers.len() {
        prev = step_holding_tier(prev, tiers[idx])?;
        evals.push(prev);
        idx += 1;
    }

    Ok(KernelCorporatePyramid {
        operating_income,
        tiers: evals,
    })
}

/// Extract non-negative overall earnings numerator for coverage comparisons
/// when `operating_income >= 0`.
pub fn tier_non_negative_overall_earnings(eval: &KernelPyramidTierEval) -> Option<u128> {
    non_negative_i128_to_u128(eval.overall_earnings_num)
}
