//! Ch. 24 (pp. 316-318): Sliding-scale block conversion schedules, competitive
//! forestalling dilution, and harmonic-mean conversion price bounds (Anaconda
//! Copper Mining Debenture 7s, Hiram Walker-Goderham & Worts 4.25s, Porto
//! Rican-American Tobacco 6s, Engineers Public Service $5 Convertible
//! Preferred).
//!
//! All quantities are strictly price-free of market quotes: every block
//! carries a contractual principal amount and the contractual number of common
//! shares issuable upon full conversion of that block, implying an exact
//! rational conversion price `block_principal / block_shares`.

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::wide::{
    RatioOrdering, U256, add_u256, add_u256_u128, cmp_u128_ratio, cmp_u256, div_rem_u256_by_u128,
    gcd_u256_u128, mul_u128_wide, reduce_u256_over_u128, sub_u256,
};

/// Maximum number of sequential sliding-scale conversion blocks supported.
pub const MAX_CONVERSION_BLOCKS: usize = 16;

/// One sequential contractual conversion block in a sliding-scale indenture.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelConversionBlock {
    /// Contractual principal amount assigned to this block (must be > 0).
    pub block_principal: u128,
    /// Contractual common shares issuable if this entire block converts (must be > 0).
    pub block_shares: u128,
}

/// Scalar parameters for a sliding-scale conversion schedule audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelSlidingScaleInput {
    /// Common shares outstanding prior to any conversion of this issue (must be > 0).
    pub opening_common_shares: u128,
    /// Principal of this issue already presented for conversion prior to now.
    pub already_converted_principal: u128,
}

/// Complete exact output of a sliding-scale block conversion audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelSlidingScaleAudit {
    /// Number of contractual conversion blocks (`1..=MAX_CONVERSION_BLOCKS`).
    pub block_count: usize,
    /// Sum of contractual block principals across the entire issue.
    pub total_issue_principal: u128,
    /// Unconverted principal remaining (`total_issue_principal - already_converted_principal`).
    pub remaining_principal: u128,
    /// Exact maximum common shares issuable across all blocks.
    pub total_max_conversion_shares: u128,
    /// Total common shares outstanding after full conversion of the issue.
    pub post_full_conversion_common_shares: u128,
    /// Index of the current active block (or `block_count - 1` when fully converted).
    pub active_block_index: usize,
    /// Principal remaining in the active block before the next step-up (`0` when fully converted).
    pub remaining_in_active_block: u128,
    /// Implied contractual conversion price of the first block (`p_0`).
    pub initial_conversion_price: RationalU128,
    /// Implied contractual conversion price of the active block (`p_active`).
    pub active_conversion_price: RationalU128,
    /// Implied contractual conversion price of the final block (`p_last`).
    pub final_conversion_price: RationalU128,
    /// Principal-weighted harmonic-mean conversion price across the full issue.
    pub blended_conversion_price: RationalU128,
    /// Principal-weighted blended conversion price of the remaining unconverted principal.
    pub remaining_blended_conversion_price: Option<RationalU128>,
    /// Exact shares already issued to holders who converted `already_converted_principal`.
    pub already_converted_shares: RationalU128,
    /// Exact remaining shares issuable upon conversion of `remaining_principal`.
    pub remaining_conversion_shares: RationalU128,
    /// Naive share overhang if the entire issue converted at the headline initial price `p_0`.
    pub naive_initial_conversion_shares: RationalU128,
    /// Overhang shares avoided because later blocks step up above `p_0`.
    pub overhang_shares_saved_by_sliding_scale: RationalU128,
    /// Latecomer share-entitlement ratio at the active block (`p_0 / p_active`, in `(0, 1]`).
    pub active_to_initial_conversion_ratio: RationalU128,
    /// Maximum latecomer share-entitlement ratio at the final block (`p_0 / p_last`, in `(0, 1]`).
    pub final_to_initial_conversion_ratio: RationalU128,
    /// Ownership fraction of post-full-conversion common shares captured by this issue.
    pub max_dilution_ownership_share: RationalU128,
    /// True when `already_converted_principal == total_issue_principal`.
    pub fully_converted: bool,
    /// True when the schedule strictly steps up (`p_0 < p_last`).
    pub sliding_scale_step_up_present: bool,
    /// True when unconverted holders still face a higher future conversion price (`p_active < p_last`).
    pub competitive_forestalling_active: bool,
}

/// Typed validation and arithmetic errors for [`evaluate_sliding_scale_conversion`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum SlidingScaleKernelError {
    /// Opening common shares must be strictly positive.
    ZeroOpeningShares,
    /// At least one contractual conversion block is required.
    EmptyBlocks,
    /// Block count exceeds [`MAX_CONVERSION_BLOCKS`].
    TooManyBlocks,
    /// Block at the given 0-based index has zero principal.
    ZeroBlockPrincipal(usize),
    /// Block at the given 0-based index has zero issuable shares.
    ZeroBlockShares(usize),
    /// Block at the given 0-based index has a strictly lower conversion price than the prior block.
    NonMonotoneConversionPrice(usize),
    /// Already converted principal exceeds total issue principal.
    ConvertedExceedsTotalPrincipal,
    /// Exact integer or rational reduction exceeded `u128` bounds.
    Overflow,
}

#[derive(Clone, Copy)]
struct BlockScanAcc {
    total_principal: u128,
    total_shares: u128,
    active_found: bool,
    active_index: usize,
    converted_in_active: u128,
    remaining_in_active: u128,
    full_shares_before_active: u128,
    full_shares_after_active: u128,
}

fn validate_blocks(blocks: &[KernelConversionBlock]) -> Result<(), SlidingScaleKernelError> {
    let mut i = 0;
    while i < blocks.len() {
        let b = blocks[i];
        if b.block_principal == 0 {
            return Err(SlidingScaleKernelError::ZeroBlockPrincipal(i));
        }
        if b.block_shares == 0 {
            return Err(SlidingScaleKernelError::ZeroBlockShares(i));
        }
        if i > 0 {
            let prev = blocks[i - 1];
            if cmp_u128_ratio(
                b.block_principal,
                b.block_shares,
                prev.block_principal,
                prev.block_shares,
            ) == RatioOrdering::Less
            {
                return Err(SlidingScaleKernelError::NonMonotoneConversionPrice(i));
            }
        }
        i += 1;
    }
    Ok(())
}

fn validate_converted_principal(
    already_converted_principal: u128,
    blocks: &[KernelConversionBlock],
) -> Result<(), SlidingScaleKernelError> {
    let mut total_principal = U256 { hi: 0, lo: 0 };
    let mut i = 0;
    while i < blocks.len() {
        let Some(next) = add_u256_u128(total_principal, blocks[i].block_principal) else {
            return Err(SlidingScaleKernelError::Overflow);
        };
        total_principal = next;
        i += 1;
    }
    if cmp_u256(
        U256 {
            hi: 0,
            lo: already_converted_principal,
        },
        total_principal,
    ) == RatioOrdering::Greater
    {
        return Err(SlidingScaleKernelError::ConvertedExceedsTotalPrincipal);
    }
    Ok(())
}

#[allow(clippy::question_mark)]
fn step_block_scan(
    already_converted_principal: u128,
    state: BlockScanAcc,
    b: KernelConversionBlock,
    i: usize,
) -> Option<BlockScanAcc> {
    let Some(next_principal) = state.total_principal.checked_add(b.block_principal) else {
        return None;
    };
    let Some(next_shares) = state.total_shares.checked_add(b.block_shares) else {
        return None;
    };
    if state.active_found {
        let Some(full_shares_after_active) =
            state.full_shares_after_active.checked_add(b.block_shares)
        else {
            return None;
        };
        Some(BlockScanAcc {
            total_principal: next_principal,
            total_shares: next_shares,
            active_found: true,
            active_index: state.active_index,
            converted_in_active: state.converted_in_active,
            remaining_in_active: state.remaining_in_active,
            full_shares_before_active: state.full_shares_before_active,
            full_shares_after_active,
        })
    } else if already_converted_principal < next_principal {
        let converted_in_active = already_converted_principal - state.total_principal;
        let remaining_in_active = b.block_principal - converted_in_active;
        Some(BlockScanAcc {
            total_principal: next_principal,
            total_shares: next_shares,
            active_found: true,
            active_index: i,
            converted_in_active,
            remaining_in_active,
            full_shares_before_active: state.total_shares,
            full_shares_after_active: 0,
        })
    } else {
        Some(BlockScanAcc {
            total_principal: next_principal,
            total_shares: next_shares,
            active_found: false,
            active_index: i,
            converted_in_active: 0,
            remaining_in_active: 0,
            full_shares_before_active: next_shares,
            full_shares_after_active: 0,
        })
    }
}

#[allow(clippy::question_mark)]
fn scan_conversion_blocks(
    already_converted_principal: u128,
    blocks: &[KernelConversionBlock],
) -> Option<BlockScanAcc> {
    let mut state = BlockScanAcc {
        total_principal: 0,
        total_shares: 0,
        active_found: false,
        active_index: 0,
        converted_in_active: 0,
        remaining_in_active: 0,
        full_shares_before_active: 0,
        full_shares_after_active: 0,
    };
    let mut i = 0;
    while i < blocks.len() {
        let Some(next) = step_block_scan(already_converted_principal, state, blocks[i], i) else {
            return None;
        };
        state = next;
        i += 1;
    }
    Some(state)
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

fn ratio_of_conversion_prices(
    num_block: KernelConversionBlock,
    den_block: KernelConversionBlock,
) -> Option<RationalU128> {
    let wide_num = mul_u128_wide(num_block.block_principal, den_block.block_shares);
    reduce_u256_over_product(wide_num, num_block.block_shares, den_block.block_principal)
}

#[allow(clippy::question_mark)]
fn add_whole_and_scaled_fraction(
    whole: u128,
    frac_num_a: u128,
    frac_num_b: u128,
    den: u128,
) -> Option<RationalU128> {
    let whole_scaled = mul_u128_wide(whole, den);
    let frac_prod = mul_u128_wide(frac_num_a, frac_num_b);
    let Some(total_num) = add_u256(whole_scaled, frac_prod) else {
        return None;
    };
    let Some((num, d)) = reduce_u256_over_u128(total_num, den) else {
        return None;
    };
    Some(RationalU128 { num, den: d })
}

struct ConversionShareOutputs {
    already_converted_shares: RationalU128,
    remaining_conversion_shares: RationalU128,
    remaining_blended_conversion_price: Option<RationalU128>,
    naive_initial_conversion_shares: RationalU128,
    overhang_shares_saved_by_sliding_scale: RationalU128,
}

#[allow(clippy::question_mark)]
fn compute_conversion_share_outputs(
    first_block: KernelConversionBlock,
    active_block: KernelConversionBlock,
    remaining_principal: u128,
    scan: &BlockScanAcc,
) -> Option<ConversionShareOutputs> {
    let (already_converted_shares, remaining_conversion_shares, remaining_blended_conversion_price) =
        if scan.active_found {
            let Some(conv_sh) = add_whole_and_scaled_fraction(
                scan.full_shares_before_active,
                scan.converted_in_active,
                active_block.block_shares,
                active_block.block_principal,
            ) else {
                return None;
            };
            let Some(rem_sh) = add_whole_and_scaled_fraction(
                scan.full_shares_after_active,
                scan.remaining_in_active,
                active_block.block_shares,
                active_block.block_principal,
            ) else {
                return None;
            };
            let rem_price_num = mul_u128_wide(remaining_principal, rem_sh.den);
            let Some((rp_num, rp_den)) = reduce_u256_over_u128(rem_price_num, rem_sh.num) else {
                return None;
            };
            (
                conv_sh,
                rem_sh,
                Some(RationalU128 {
                    num: rp_num,
                    den: rp_den,
                }),
            )
        } else {
            (
                RationalU128 {
                    num: scan.total_shares,
                    den: 1,
                },
                RationalU128 { num: 0, den: 1 },
                None,
            )
        };

    let naive_num_wide = mul_u128_wide(scan.total_principal, first_block.block_shares);
    let Some((naive_num, naive_den)) =
        reduce_u256_over_u128(naive_num_wide, first_block.block_principal)
    else {
        return None;
    };
    let naive_initial_conversion_shares = RationalU128 {
        num: naive_num,
        den: naive_den,
    };

    let actual_scaled = mul_u128_wide(scan.total_shares, first_block.block_principal);
    let Some(saved_num_wide) = sub_u256(naive_num_wide, actual_scaled) else {
        return None;
    };
    let Some((saved_num, saved_den)) =
        reduce_u256_over_u128(saved_num_wide, first_block.block_principal)
    else {
        return None;
    };
    let overhang_shares_saved_by_sliding_scale = RationalU128 {
        num: saved_num,
        den: saved_den,
    };

    Some(ConversionShareOutputs {
        already_converted_shares,
        remaining_conversion_shares,
        remaining_blended_conversion_price,
        naive_initial_conversion_shares,
        overhang_shares_saved_by_sliding_scale,
    })
}

/// Evaluates a Ch. 24 sliding-scale block conversion schedule.
///
/// # Errors
///
/// Returns [`SlidingScaleKernelError`] in strict validation precedence:
/// `ZeroOpeningShares`, `EmptyBlocks`, `TooManyBlocks`, first-offending
/// `ZeroBlockPrincipal` / `ZeroBlockShares` / `NonMonotoneConversionPrice`,
/// `ConvertedExceedsTotalPrincipal`, or `Overflow`.
#[allow(clippy::too_many_lines)]
pub fn evaluate_sliding_scale_conversion(
    input: KernelSlidingScaleInput,
    blocks: &[KernelConversionBlock],
) -> Result<KernelSlidingScaleAudit, SlidingScaleKernelError> {
    if input.opening_common_shares == 0 {
        return Err(SlidingScaleKernelError::ZeroOpeningShares);
    }
    if blocks.is_empty() {
        return Err(SlidingScaleKernelError::EmptyBlocks);
    }
    if blocks.len() > MAX_CONVERSION_BLOCKS {
        return Err(SlidingScaleKernelError::TooManyBlocks);
    }
    validate_blocks(blocks)?;
    validate_converted_principal(input.already_converted_principal, blocks)?;

    let Some(scan) = scan_conversion_blocks(input.already_converted_principal, blocks) else {
        return Err(SlidingScaleKernelError::Overflow);
    };
    let remaining_principal = scan.total_principal - input.already_converted_principal;
    let Some(post_full_conversion_common_shares) =
        input.opening_common_shares.checked_add(scan.total_shares)
    else {
        return Err(SlidingScaleKernelError::Overflow);
    };

    let first_block = blocks[0];
    let last_block = blocks[blocks.len() - 1];
    let active_block = blocks[scan.active_index];

    let Ok(initial_conversion_price) =
        reduce_rational_u128(first_block.block_principal, first_block.block_shares)
    else {
        return Err(SlidingScaleKernelError::Overflow);
    };
    let Ok(active_conversion_price) =
        reduce_rational_u128(active_block.block_principal, active_block.block_shares)
    else {
        return Err(SlidingScaleKernelError::Overflow);
    };
    let Ok(final_conversion_price) =
        reduce_rational_u128(last_block.block_principal, last_block.block_shares)
    else {
        return Err(SlidingScaleKernelError::Overflow);
    };
    let Ok(blended_conversion_price) =
        reduce_rational_u128(scan.total_principal, scan.total_shares)
    else {
        return Err(SlidingScaleKernelError::Overflow);
    };
    let Ok(max_dilution_ownership_share) =
        reduce_rational_u128(scan.total_shares, post_full_conversion_common_shares)
    else {
        return Err(SlidingScaleKernelError::Overflow);
    };

    let Some(active_to_initial_conversion_ratio) =
        ratio_of_conversion_prices(first_block, active_block)
    else {
        return Err(SlidingScaleKernelError::Overflow);
    };
    let Some(final_to_initial_conversion_ratio) =
        ratio_of_conversion_prices(first_block, last_block)
    else {
        return Err(SlidingScaleKernelError::Overflow);
    };

    let Some(shares_out) =
        compute_conversion_share_outputs(first_block, active_block, remaining_principal, &scan)
    else {
        return Err(SlidingScaleKernelError::Overflow);
    };

    let fully_converted = !scan.active_found;
    let sliding_scale_step_up_present = cmp_u128_ratio(
        first_block.block_principal,
        first_block.block_shares,
        last_block.block_principal,
        last_block.block_shares,
    ) == RatioOrdering::Less;
    let competitive_forestalling_active = !fully_converted
        && cmp_u128_ratio(
            active_block.block_principal,
            active_block.block_shares,
            last_block.block_principal,
            last_block.block_shares,
        ) == RatioOrdering::Less;

    Ok(KernelSlidingScaleAudit {
        block_count: blocks.len(),
        total_issue_principal: scan.total_principal,
        remaining_principal,
        total_max_conversion_shares: scan.total_shares,
        post_full_conversion_common_shares,
        active_block_index: scan.active_index,
        remaining_in_active_block: scan.remaining_in_active,
        initial_conversion_price,
        active_conversion_price,
        final_conversion_price,
        blended_conversion_price,
        remaining_blended_conversion_price: shares_out.remaining_blended_conversion_price,
        already_converted_shares: shares_out.already_converted_shares,
        remaining_conversion_shares: shares_out.remaining_conversion_shares,
        naive_initial_conversion_shares: shares_out.naive_initial_conversion_shares,
        overhang_shares_saved_by_sliding_scale: shares_out.overhang_shares_saved_by_sliding_scale,
        active_to_initial_conversion_ratio,
        final_to_initial_conversion_ratio,
        max_dilution_ownership_share,
        fully_converted,
        sliding_scale_step_up_present,
        competitive_forestalling_active,
    })
}
