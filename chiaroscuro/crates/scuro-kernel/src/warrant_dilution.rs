//! Contractual option-warrant and subscription-right book-value and
//! earning-power dilution kernel (Graham and Dodd, *Security Analysis*,
//! Ch. 39, pp. 503-506; Ch. 46-47, pp. 634-643: Petroleum Corporation of
//! America, American Airlines, and underwriter/officer option warrants).
//!
//! Strictly price-free of market stock quotes: uses only contractual exercise
//! proceeds, accounting book equity, periodic earnings, share counts, and an
//! explicit caller-supplied incremental return rate on exercise cash proceeds.

use alloc::vec::Vec;

use crate::antidilution::{RationalU128, reduce_rational_u128};
use crate::lease_coverage::add_i128_and_rational_u128;
use crate::participating::{div_rational_by_u128, scale_u128_by_ratio};
use crate::subsidiary_earnings::{RationalI128, reduce_rational_i128};
use crate::wide::{
    RatioOrdering, SignedAcc256, abs_i128_to_u128, acc_add_i128, acc_to_i128, add_u256_u128,
    cmp_u128_ratio, negate_u128_to_i128, non_negative_i128_to_u128, u128_to_non_negative_i128,
};

/// Maximum option-warrant tranches admitted in one dilution audit.
pub const MAX_WARRANT_TRANCHES: usize = 32;

/// One contractual option-warrant or subscription-right tranche.
///
/// The implied contractual strike price per share is
/// `exercise_proceeds / warrant_shares`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelWarrantTranche {
    /// Additional common shares issuable upon exercise (`> 0`).
    pub warrant_shares: u128,
    /// Total contractual cash proceeds payable upon exercising this tranche.
    pub exercise_proceeds: u128,
}

/// Core balance-sheet, earnings, and proceeds-return parameters for
/// [`evaluate_warrant_dilution`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelWarrantDilutionInput {
    pub common_book_equity: i128,
    pub net_income_to_common: i128,
    /// Existing basic common shares outstanding (`> 0`).
    pub basic_shares: u128,
    /// Numerator of the caller-supplied incremental return rate on warrant
    /// exercise cash proceeds (e.g. `0` for zero return or `5` for 5%).
    pub proceeds_return_num: u128,
    /// Denominator of the caller-supplied incremental return rate (`> 0`).
    pub proceeds_return_den: u128,
}

/// Output of [`evaluate_warrant_dilution`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct KernelWarrantDilutionAudit {
    pub tranche_count: usize,
    pub total_warrant_shares: u128,
    pub total_exercise_proceeds: u128,
    /// `total_warrant_shares / basic_shares`, reduced to lowest terms.
    pub warrant_overhang_ratio: RationalU128,
    pub full_exercise_shares: u128,
    pub full_exercise_book_equity: i128,
    /// `common_book_equity / basic_shares`, reduced.
    pub basic_bvps: RationalI128,
    /// `(common_book_equity + total_exercise_proceeds) / (basic_shares + total_warrant_shares)`, reduced.
    pub full_exercise_bvps: RationalI128,
    /// `net_income_to_common / basic_shares`, reduced.
    pub basic_eps: RationalI128,
    /// `net_income_to_common / full_exercise_shares` assuming 0% return on
    /// exercise cash proceeds, reduced.
    pub full_exercise_eps_zero_return: RationalI128,
    /// `total_exercise_proceeds * (proceeds_return_num / proceeds_return_den)`, reduced.
    pub incremental_proceeds_earnings: RationalU128,
    /// `net_income_to_common + incremental_proceeds_earnings`, reduced.
    pub full_exercise_earnings_at_proceeds_rate: RationalI128,
    /// `full_exercise_earnings_at_proceeds_rate / full_exercise_shares`, reduced.
    pub full_exercise_eps_at_proceeds_rate: RationalI128,
    /// Number of tranches applied in the globally worst-case BVPS subset.
    pub dilutive_tranche_count: usize,
    /// Warrant shares exercised in the globally worst-case BVPS subset.
    pub dilutive_warrant_shares: u128,
    /// Contractual exercise proceeds in the globally worst-case BVPS subset.
    pub dilutive_exercise_proceeds: u128,
    /// Minimum achievable post-exercise BVPS across all `2^n` warrant subsets,
    /// reduced to lowest terms.
    pub min_post_exercise_bvps: RationalI128,
}

/// Validation or arithmetic failure in [`evaluate_warrant_dilution`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum WarrantDilutionKernelError {
    ZeroBasicShares,
    ZeroProceedsReturnDenominator,
    TooManyTranches,
    ZeroWarrantShares(usize),
    Overflow,
}

/// True when `lhs` has a strictly lower contractual strike price per share
/// than `rhs` (`lhs.exercise_proceeds / lhs.warrant_shares < rhs.exercise_proceeds / rhs.warrant_shares`).
pub fn warrant_strike_lt(lhs: KernelWarrantTranche, rhs: KernelWarrantTranche) -> bool {
    matches!(
        cmp_u128_ratio(
            lhs.exercise_proceeds,
            lhs.warrant_shares,
            rhs.exercise_proceeds,
            rhs.warrant_shares,
        ),
        RatioOrdering::Less
    )
}

#[allow(clippy::manual_swap)]
fn sift_warrant_down(tranches: &mut [KernelWarrantTranche], start: usize) {
    let mut j = start;
    while j > 0 && warrant_strike_lt(tranches[j], tranches[j - 1]) {
        // Explicit index swap avoids `slice::swap` so Charon/Aeneas emits
        // pure `Slice.index_usize` and `Slice.update` operations.
        let prev = tranches[j - 1];
        tranches[j - 1] = tranches[j];
        tranches[j] = prev;
        j -= 1;
    }
}

/// Sort warrant tranches in place by ascending contractual strike price per
/// share (`exercise_proceeds / warrant_shares`) using insertion sort.
pub fn sort_warrants_by_strike(tranches: &mut [KernelWarrantTranche]) {
    let mut i: usize = 1;
    while i < tranches.len() {
        sift_warrant_down(tranches, i);
        i += 1;
    }
}

fn validate_and_sum_warrants(
    tranches: &[KernelWarrantTranche],
) -> Result<(Vec<KernelWarrantTranche>, u128, u128), WarrantDilutionKernelError> {
    if tranches.len() > MAX_WARRANT_TRANCHES {
        return Err(WarrantDilutionKernelError::TooManyTranches);
    }
    let mut copied = Vec::new();
    let mut total_warrant_shares: u128 = 0;
    let mut total_exercise_proceeds: u128 = 0;

    let mut idx: usize = 0;
    while idx < tranches.len() {
        let t = tranches[idx];
        if t.warrant_shares == 0 {
            return Err(WarrantDilutionKernelError::ZeroWarrantShares(idx));
        }
        let Some(next_shares) = total_warrant_shares.checked_add(t.warrant_shares) else {
            return Err(WarrantDilutionKernelError::Overflow);
        };
        let Some(next_proceeds) = total_exercise_proceeds.checked_add(t.exercise_proceeds) else {
            return Err(WarrantDilutionKernelError::Overflow);
        };
        copied.push(t);
        total_warrant_shares = next_shares;
        total_exercise_proceeds = next_proceeds;
        idx += 1;
    }

    Ok((copied, total_warrant_shares, total_exercise_proceeds))
}

fn accumulate_bvps_dilutive_warrants(
    basic_equity: u128,
    basic_shares: u128,
    sorted_tranches: &[KernelWarrantTranche],
) -> Result<(u128, u128, u128, u128, usize), WarrantDilutionKernelError> {
    let mut curr_equity = basic_equity;
    let mut curr_shares = basic_shares;
    let mut dilutive_shares: u128 = 0;
    let mut dilutive_proceeds: u128 = 0;
    let mut k: usize = 0;

    while k < sorted_tranches.len() {
        let t = sorted_tranches[k];
        if !matches!(
            cmp_u128_ratio(
                t.exercise_proceeds,
                t.warrant_shares,
                curr_equity,
                curr_shares
            ),
            RatioOrdering::Less
        ) {
            return Ok((
                curr_equity,
                curr_shares,
                dilutive_shares,
                dilutive_proceeds,
                k,
            ));
        }
        let Some(next_equity) = curr_equity.checked_add(t.exercise_proceeds) else {
            return Err(WarrantDilutionKernelError::Overflow);
        };
        let Some(next_shares) = curr_shares.checked_add(t.warrant_shares) else {
            return Err(WarrantDilutionKernelError::Overflow);
        };
        let Some(next_dil_shares) = dilutive_shares.checked_add(t.warrant_shares) else {
            return Err(WarrantDilutionKernelError::Overflow);
        };
        let Some(next_dil_proceeds) = dilutive_proceeds.checked_add(t.exercise_proceeds) else {
            return Err(WarrantDilutionKernelError::Overflow);
        };
        curr_equity = next_equity;
        curr_shares = next_shares;
        dilutive_shares = next_dil_shares;
        dilutive_proceeds = next_dil_proceeds;
        k += 1;
    }

    Ok((
        curr_equity,
        curr_shares,
        dilutive_shares,
        dilutive_proceeds,
        k,
    ))
}

fn div_rational_i128_by_u128_signed(
    r: RationalI128,
    divisor: u128,
) -> Result<RationalI128, WarrantDilutionKernelError> {
    if r.den == 0 || divisor == 0 {
        return Err(WarrantDilutionKernelError::Overflow);
    }
    if r.num == 0 {
        return Ok(RationalI128 { num: 0, den: 1 });
    }
    let mag = abs_i128_to_u128(r.num);
    let Ok(quot_u) = div_rational_by_u128(
        RationalU128 {
            num: mag,
            den: r.den,
        },
        divisor,
    ) else {
        return Err(WarrantDilutionKernelError::Overflow);
    };
    if r.num >= 0 {
        let Some(pos) = u128_to_non_negative_i128(quot_u.num) else {
            return Err(WarrantDilutionKernelError::Overflow);
        };
        Ok(RationalI128 {
            num: pos,
            den: quot_u.den,
        })
    } else {
        let Some(neg) = negate_u128_to_i128(quot_u.num) else {
            return Err(WarrantDilutionKernelError::Overflow);
        };
        Ok(RationalI128 {
            num: neg,
            den: quot_u.den,
        })
    }
}

#[allow(clippy::too_many_arguments)]
fn finalize_warrant_dilution_audit(
    input: KernelWarrantDilutionInput,
    tranche_count: usize,
    total_warrant_shares: u128,
    total_exercise_proceeds: u128,
    dilutive_tranche_count: usize,
    dilutive_warrant_shares: u128,
    dilutive_exercise_proceeds: u128,
    min_post_exercise_bvps: RationalI128,
) -> Result<KernelWarrantDilutionAudit, WarrantDilutionKernelError> {
    let Ok(warrant_overhang_ratio) = reduce_rational_u128(total_warrant_shares, input.basic_shares)
    else {
        return Err(WarrantDilutionKernelError::Overflow);
    };
    let Some(full_exercise_shares) = input.basic_shares.checked_add(total_warrant_shares) else {
        return Err(WarrantDilutionKernelError::Overflow);
    };

    let Some(eq_acc0) = acc_add_i128(SignedAcc256::ZERO, input.common_book_equity) else {
        return Err(WarrantDilutionKernelError::Overflow);
    };
    let Some(eq_pos) = add_u256_u128(eq_acc0.pos, total_exercise_proceeds) else {
        return Err(WarrantDilutionKernelError::Overflow);
    };
    let Some(full_exercise_book_equity) = acc_to_i128(SignedAcc256 {
        pos: eq_pos,
        neg: eq_acc0.neg,
    }) else {
        return Err(WarrantDilutionKernelError::Overflow);
    };

    let Ok(basic_bvps) = reduce_rational_i128(input.common_book_equity, input.basic_shares) else {
        return Err(WarrantDilutionKernelError::Overflow);
    };
    let Ok(full_exercise_bvps) =
        reduce_rational_i128(full_exercise_book_equity, full_exercise_shares)
    else {
        return Err(WarrantDilutionKernelError::Overflow);
    };
    let Ok(basic_eps) = reduce_rational_i128(input.net_income_to_common, input.basic_shares) else {
        return Err(WarrantDilutionKernelError::Overflow);
    };
    let Ok(full_exercise_eps_zero_return) =
        reduce_rational_i128(input.net_income_to_common, full_exercise_shares)
    else {
        return Err(WarrantDilutionKernelError::Overflow);
    };

    let Ok(incremental_proceeds_earnings) = scale_u128_by_ratio(
        total_exercise_proceeds,
        input.proceeds_return_num,
        input.proceeds_return_den,
    ) else {
        return Err(WarrantDilutionKernelError::Overflow);
    };
    let Ok(full_exercise_earnings_at_proceeds_rate) =
        add_i128_and_rational_u128(input.net_income_to_common, incremental_proceeds_earnings)
    else {
        return Err(WarrantDilutionKernelError::Overflow);
    };
    let full_exercise_eps_at_proceeds_rate = div_rational_i128_by_u128_signed(
        full_exercise_earnings_at_proceeds_rate,
        full_exercise_shares,
    )?;

    Ok(KernelWarrantDilutionAudit {
        tranche_count,
        total_warrant_shares,
        total_exercise_proceeds,
        warrant_overhang_ratio,
        full_exercise_shares,
        full_exercise_book_equity,
        basic_bvps,
        full_exercise_bvps,
        basic_eps,
        full_exercise_eps_zero_return,
        incremental_proceeds_earnings,
        full_exercise_earnings_at_proceeds_rate,
        full_exercise_eps_at_proceeds_rate,
        dilutive_tranche_count,
        dilutive_warrant_shares,
        dilutive_exercise_proceeds,
        min_post_exercise_bvps,
    })
}

/// Evaluates contractual option-warrant full-exercise dilution and the
/// globally worst-case post-exercise BVPS floor across all `2^n` warrant
/// exercise subsets.
///
/// When `common_book_equity < 0`, every non-negative contractual strike price
/// is strictly above basic BVPS, so the worst-case BVPS floor exercises zero
/// tranches (`min_post_exercise_bvps == basic_bvps`).
pub fn evaluate_warrant_dilution(
    input: KernelWarrantDilutionInput,
    tranches: &[KernelWarrantTranche],
) -> Result<KernelWarrantDilutionAudit, WarrantDilutionKernelError> {
    if input.basic_shares == 0 {
        return Err(WarrantDilutionKernelError::ZeroBasicShares);
    }
    if input.proceeds_return_den == 0 {
        return Err(WarrantDilutionKernelError::ZeroProceedsReturnDenominator);
    }

    let (mut sorted_tranches, total_warrant_shares, total_exercise_proceeds) =
        validate_and_sum_warrants(tranches)?;
    let tranche_count = sorted_tranches.len();

    let (dil_count, dil_shares, dil_proceeds, min_bvps) = if let Some(non_neg_equity) =
        non_negative_i128_to_u128(input.common_book_equity)
    {
        sort_warrants_by_strike(&mut sorted_tranches);
        let (min_eq_u, min_sh_u, d_sh, d_pr, d_cnt) = accumulate_bvps_dilutive_warrants(
            non_neg_equity,
            input.basic_shares,
            &sorted_tranches,
        )?;
        let Some(min_eq_i) = u128_to_non_negative_i128(min_eq_u) else {
            return Err(WarrantDilutionKernelError::Overflow);
        };
        let Ok(min_bvps_rat) = reduce_rational_i128(min_eq_i, min_sh_u) else {
            return Err(WarrantDilutionKernelError::Overflow);
        };
        (d_cnt, d_sh, d_pr, min_bvps_rat)
    } else {
        let Ok(basic_bvps_rat) = reduce_rational_i128(input.common_book_equity, input.basic_shares)
        else {
            return Err(WarrantDilutionKernelError::Overflow);
        };
        (0, 0, 0, basic_bvps_rat)
    };

    finalize_warrant_dilution_audit(
        input,
        tranche_count,
        total_warrant_shares,
        total_exercise_proceeds,
        dil_count,
        dil_shares,
        dil_proceeds,
        min_bvps,
    )
}
