//! Allocation-free `d x d` complex Bloch block inverse verifier (Schur-Neumann inequality).

use super::f44_interval::{
    ComplexInterval, WideComplexF88, u256_add, u256_from_u128, u256_le, u256_mul,
};
use super::{ENDPOINT_CAP, FRAC_BITS, MAX_BLOCH_DIM, ONE_F44, RepairReject, U256};

/// Verified diagnostics for a single `d x d` complex Bloch block inverse (`||B^-1||_2 <= 1 / gamma`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlochBlockSummary {
    /// Block dimension `1 <= d <= MAX_BLOCH_DIM`.
    pub dim: usize,
    /// Outward upper bound `theta = max(||I - P B||_1, ||I - P B||_inf) <= theta_max` in F44 units.
    pub defect_f44: i64,
    /// Outward upper bound `||P||_inf` (max row L1 sum) in F44 units.
    pub p_row_norm_f44: u128,
    /// Outward upper bound `||P||_1` (max col L1 sum) in F44 units.
    pub p_col_norm_f44: u128,
    /// Certified positive singular-value lower bound `gamma` in F44 units.
    pub gamma_lower_f44: i64,
}

/// Kernel outcome used by [`verify_bloch_block_inverse`](super::super::verify_bloch_block_inverse).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BlochBlockOutcome {
    /// Exact division-free Schur-Neumann check certifies `sigma_min(B) >= gamma_lower`.
    Accepted(BlochBlockSummary),
    /// Block check failed closed.
    Rejected(RepairReject),
}

/// Verify a `dim x dim` (`1 <= dim <= MAX_BLOCH_DIM`) complex Bloch block inverse `P ~ B^-1`
/// (both row-major) with zero heap allocation and zero integer division:
/// 1. `theta = max(||I - P B||_1, ||I - P B||_inf) <= theta_max_f44 < 1.0`.
/// 2. `gamma_lower^2 * ||P||_1 * ||P||_inf <= (1 - theta)^2` in exact `U256`,
///    implying `||B^-1||_2 <= ||P||_2 / (1 - theta) <= sqrt(||P||_1 ||P||_inf) / (1 - theta) <= 1 / gamma_lower`.
pub const fn verify_bloch_block_inverse(
    dim: usize,
    b_row_major: &[ComplexInterval],
    p_row_major: &[ComplexInterval],
    theta_max_f44: i64,
    gamma_lower_f44: i64,
) -> BlochBlockOutcome {
    if dim == 0 || dim > MAX_BLOCH_DIM {
        return BlochBlockOutcome::Rejected(RepairReject::Shape);
    }
    let d2 = dim * dim;
    if b_row_major.len() != d2 || p_row_major.len() != d2 {
        return BlochBlockOutcome::Rejected(RepairReject::Shape);
    }
    if theta_max_f44 < 0 || theta_max_f44 >= ONE_F44 {
        return BlochBlockOutcome::Rejected(RepairReject::DefectExceeded);
    }
    if gamma_lower_f44 <= 0 || gamma_lower_f44 > ENDPOINT_CAP {
        return BlochBlockOutcome::Rejected(RepairReject::Cap);
    }

    // Compute ||P||_inf (row sums) and ||P||_1 (col sums) in F44, and ||E||_inf, ||E||_1 for
    // E = I - P B in exact F88 (`U256`) so sub-F44 defect entries sum without per-entry rounding.
    let mut p_row_max = 0_u128;
    let mut p_col_sums = [0_u128; MAX_BLOCH_DIM];
    let mut e_row_max_f88: U256 = [0; 4];
    let mut e_col_sums_f88: [U256; MAX_BLOCH_DIM] = [[0; 4]; MAX_BLOCH_DIM];

    let mut i = 0_usize;
    while i < dim {
        let mut p_row_sum = 0_u128;
        let mut e_row_sum_f88: U256 = [0; 4];
        let mut j = 0_usize;
        while j < dim {
            let p_ij = p_row_major[i * dim + j];
            let Some(p_abs) = p_ij.abs_l1_upper() else {
                return BlochBlockOutcome::Rejected(RepairReject::Overflow);
            };
            let Some(next_pr) = p_row_sum.checked_add(p_abs) else {
                return BlochBlockOutcome::Rejected(RepairReject::Overflow);
            };
            let Some(next_pc) = p_col_sums[j].checked_add(p_abs) else {
                return BlochBlockOutcome::Rejected(RepairReject::Overflow);
            };
            p_row_sum = next_pr;
            p_col_sums[j] = next_pc;

            let mut pb_ij = WideComplexF88::ZERO;
            let mut k = 0_usize;
            while k < dim {
                let Some(prod) = WideComplexF88::from_complex_mul(
                    p_row_major[i * dim + k],
                    b_row_major[k * dim + j],
                ) else {
                    return BlochBlockOutcome::Rejected(RepairReject::Overflow);
                };
                let Some(next_pb) = pb_ij.checked_add(prod) else {
                    return BlochBlockOutcome::Rejected(RepairReject::Overflow);
                };
                pb_ij = next_pb;
                k += 1;
            }
            let delta_ij = if i == j {
                WideComplexF88::ONE
            } else {
                WideComplexF88::ZERO
            };
            let Some(e_ij) = delta_ij.checked_sub(pb_ij) else {
                return BlochBlockOutcome::Rejected(RepairReject::Overflow);
            };
            let Some(e_abs_f88) = e_ij.abs_l1_upper_f88() else {
                return BlochBlockOutcome::Rejected(RepairReject::Overflow);
            };
            let Some(next_er) = u256_add(e_row_sum_f88, e_abs_f88) else {
                return BlochBlockOutcome::Rejected(RepairReject::Overflow);
            };
            let Some(next_ec) = u256_add(e_col_sums_f88[j], e_abs_f88) else {
                return BlochBlockOutcome::Rejected(RepairReject::Overflow);
            };
            e_row_sum_f88 = next_er;
            e_col_sums_f88[j] = next_ec;
            j += 1;
        }
        if p_row_sum > p_row_max {
            p_row_max = p_row_sum;
        }
        if !u256_le(e_row_sum_f88, e_row_max_f88) {
            e_row_max_f88 = e_row_sum_f88;
        }
        i += 1;
    }

    let mut p_col_max = 0_u128;
    let mut e_col_max_f88: U256 = [0; 4];
    let mut c = 0_usize;
    while c < dim {
        if p_col_sums[c] > p_col_max {
            p_col_max = p_col_sums[c];
        }
        if !u256_le(e_col_sums_f88[c], e_col_max_f88) {
            e_col_max_f88 = e_col_sums_f88[c];
        }
        c += 1;
    }

    let defect_f88 = if u256_le(e_col_max_f88, e_row_max_f88) {
        e_row_max_f88
    } else {
        e_col_max_f88
    };
    let theta_max_f88 = u256_from_u128((theta_max_f44 as u128) << FRAC_BITS);
    if !u256_le(defect_f88, theta_max_f88) {
        return BlochBlockOutcome::Rejected(RepairReject::DefectExceeded);
    }

    // Because `defect_f88 <= theta_max_f88 < 2^88`, `defect_f88` fits in `u128`.
    let defect_f88_u128 = (defect_f88[0] as u128) | ((defect_f88[1] as u128) << 64);

    // Division-free Schur-Neumann inequality in exact 2^-176 units:
    //   gamma^2 * p_row_max * p_col_max <= (2^88 - defect_f88)^2.
    let one_minus_theta_f88 = (1_u128 << (2 * FRAC_BITS)) - defect_f88_u128;
    let gamma = gamma_lower_f44 as u128;
    let Some(gamma_sq) = gamma.checked_mul(gamma) else {
        return BlochBlockOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(p_prod) = u256_mul(u256_from_u128(p_row_max), u256_from_u128(p_col_max)) else {
        return BlochBlockOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(lhs) = u256_mul(u256_from_u128(gamma_sq), p_prod) else {
        return BlochBlockOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(rhs) = u256_mul(
        u256_from_u128(one_minus_theta_f88),
        u256_from_u128(one_minus_theta_f88),
    ) else {
        return BlochBlockOutcome::Rejected(RepairReject::Overflow);
    };
    if !u256_le(lhs, rhs) {
        return BlochBlockOutcome::Rejected(RepairReject::BoundFailed);
    }

    let defect_f44_u128 = (defect_f88_u128 + ((ONE_F44 - 1) as u128)) >> FRAC_BITS;
    BlochBlockOutcome::Accepted(BlochBlockSummary {
        dim,
        defect_f44: defect_f44_u128 as i64,
        p_row_norm_f44: p_row_max,
        p_col_norm_f44: p_col_max,
        gamma_lower_f44,
    })
}
