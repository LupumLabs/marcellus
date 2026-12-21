//! Greedy as-converted anti-dilution kernel (Graham and Dodd,
//! *Security Analysis*, Ch. 39, pp. 496-506).

use alloc::vec::Vec;

use crate::wide::{
    RatioOrdering, cmp_u128_ratio, non_negative_i128_to_u128, u128_to_non_negative_i128,
};

/// Maximum convertible or warrant tranches admitted in one dilution pass.
pub const MAX_CONVERTIBLE_CLAIMS: usize = 16;

/// One potentially dilutive convertible tranche on common-scale integers.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelConvertibleClaim {
    pub avoided_charge: u128,
    pub incremental_shares: u128,
}

/// Output of the conservative as-converted dilution pass.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelDilutedResult {
    pub diluted_earnings: i128,
    pub diluted_shares: u128,
    pub applied_count: usize,
    pub is_deficit: bool,
}

/// Why diluted earning power evaluation failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum DilutionKernelError {
    ZeroBasicShares,
    ZeroIncrementalShares,
    TooManyClaims,
    Overflow,
}

/// True when `lhs` has strictly lower incremental EPS than `rhs`.
pub fn claim_eps_lt(lhs: KernelConvertibleClaim, rhs: KernelConvertibleClaim) -> bool {
    matches!(
        cmp_u128_ratio(
            lhs.avoided_charge,
            lhs.incremental_shares,
            rhs.avoided_charge,
            rhs.incremental_shares,
        ),
        RatioOrdering::Less
    )
}

#[allow(clippy::manual_swap)]
fn sift_claim_down(claims: &mut [KernelConvertibleClaim], start: usize) {
    let mut j = start;
    while j > 0 && claim_eps_lt(claims[j], claims[j - 1]) {
        // Explicit index swap avoids `slice::swap` so Charon/Aeneas emits
        // pure `Slice.index_usize` and `Slice.update` operations.
        let prev = claims[j - 1];
        claims[j - 1] = claims[j];
        claims[j] = prev;
        j -= 1;
    }
}

/// Sort convertible claims in place by ascending incremental EPS
/// (`avoided_charge / incremental_shares`) using insertion sort.
pub fn sort_claims_by_incremental_eps(claims: &mut [KernelConvertibleClaim]) {
    let mut i: usize = 1;
    while i < claims.len() {
        sift_claim_down(claims, i);
        i += 1;
    }
}

fn validate_and_copy_claims(
    claims: &[KernelConvertibleClaim],
) -> Result<Vec<KernelConvertibleClaim>, DilutionKernelError> {
    if claims.len() > MAX_CONVERTIBLE_CLAIMS {
        return Err(DilutionKernelError::TooManyClaims);
    }
    let mut tranches = Vec::new();
    let mut idx: usize = 0;
    while idx < claims.len() {
        let claim = claims[idx];
        if claim.incremental_shares == 0 {
            return Err(DilutionKernelError::ZeroIncrementalShares);
        }
        tranches.push(claim);
        idx += 1;
    }
    Ok(tranches)
}

fn accumulate_dilutive_tranches(
    basic_earnings: u128,
    basic_shares: u128,
    sorted_claims: &[KernelConvertibleClaim],
) -> Result<(u128, u128, usize), DilutionKernelError> {
    let mut curr_earnings = basic_earnings;
    let mut curr_shares = basic_shares;
    let mut k: usize = 0;

    while k < sorted_claims.len() {
        let tranche = sorted_claims[k];
        if !matches!(
            cmp_u128_ratio(
                tranche.avoided_charge,
                tranche.incremental_shares,
                curr_earnings,
                curr_shares,
            ),
            RatioOrdering::Less
        ) {
            return Ok((curr_earnings, curr_shares, k));
        }
        let Some(next_earnings) = curr_earnings.checked_add(tranche.avoided_charge) else {
            return Err(DilutionKernelError::Overflow);
        };
        let Some(next_shares) = curr_shares.checked_add(tranche.incremental_shares) else {
            return Err(DilutionKernelError::Overflow);
        };
        curr_earnings = next_earnings;
        curr_shares = next_shares;
        k += 1;
    }

    Ok((curr_earnings, curr_shares, k))
}

/// Evaluate conservatively diluted earning power by converting tranches in
/// ascending incremental-EPS order while each tranche strictly lowers running
/// diluted EPS.
///
/// Negative basic earnings are a qualitative deficit state and skip all
/// conversions (`applied_count == 0`, `is_deficit == true`).
pub fn evaluate_diluted_earning_power(
    basic_earnings: i128,
    basic_shares: u128,
    claims: &[KernelConvertibleClaim],
) -> Result<KernelDilutedResult, DilutionKernelError> {
    if basic_shares == 0 {
        return Err(DilutionKernelError::ZeroBasicShares);
    }

    let mut tranches = validate_and_copy_claims(claims)?;

    let Some(non_neg_basic) = non_negative_i128_to_u128(basic_earnings) else {
        return Ok(KernelDilutedResult {
            diluted_earnings: basic_earnings,
            diluted_shares: basic_shares,
            applied_count: 0,
            is_deficit: true,
        });
    };

    sort_claims_by_incremental_eps(&mut tranches);

    let (curr_earnings, curr_shares, applied_count) =
        accumulate_dilutive_tranches(non_neg_basic, basic_shares, &tranches)?;

    let Some(diluted_earnings) = u128_to_non_negative_i128(curr_earnings) else {
        return Err(DilutionKernelError::Overflow);
    };

    Ok(KernelDilutedResult {
        diluted_earnings,
        diluted_shares: curr_shares,
        applied_count,
        is_deficit: false,
    })
}
