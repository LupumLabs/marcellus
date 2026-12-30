//! End-to-end allocation-free dense two-sided Woodbury-Schur verifier in exact `I256`/`U512` arithmetic.

use super::f44_interval::{I256, ceil_sqrt_u128_checked, u256_le, u512_shr_264_ceil_u128};
use super::woodbury::{
    WoodburyCertificateInput, WoodburyCertificateSummary, WoodburyOutcome,
    column_matrix_gram_norm_upper_f44, verify_two_sided_woodbury_certificate,
};
use super::{ENDPOINT_CAP, FRAC_BITS, MAX_DENSE_DIM, RepairReject, U256};
use crate::exact_limbs::{U512, u256_mul_wide, u512_add, u512_le};

/// Verified conditional diagnostics returned by [`verify_dense_two_sided_woodbury_repair`](super::super::verify_dense_two_sided_woodbury_repair).
///
/// The norms (`U`, `Y`, `Z`, `T`), solve residuals (`U - B Y`, `U - B^T Z`), and coarse defect
/// (`I_r - T (I_r - (beta_f44 / 2^44) U^T Y)`) are unconditionally verified on the supplied F44
/// matrices; the resulting lower bound `cert.gamma_lower_f44 / 2^44 <= sigma_min(A_tilde)` is
/// conditional on the caller's separate accretivity premise
/// `Sym(A_tilde + (beta_f44 / 2^44) U U^T) >= (assumed_m_lower_f44 / 2^44) * I`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DenseWoodburySummary {
    /// Caller-supplied assumed accretivity lower bound `assumed_m_lower_f44 / 2^44` on `Sym(B)`.
    pub assumed_m_lower_f44: i64,
    /// Nonnegative rank-repair weight `beta_f44 / 2^44` in F44 units.
    pub beta_f44: i64,
    /// Certified Gram-Schur upper bound `u_norm_f44 / 2^44 >= ||U||_2`.
    pub u_norm_f44: i64,
    /// Certified Gram-Schur upper bound `y_norm_f44 / 2^44 >= ||Y||_2`.
    pub y_norm_f44: i64,
    /// Certified Gram-Schur upper bound `z_norm_f44 / 2^44 >= ||Z||_2`.
    pub z_norm_f44: i64,
    /// Certified Gram-Schur upper bound `t_norm_f44 / 2^44 >= ||T||_2`.
    pub t_norm_f44: i64,
    /// Certified Frobenius upper bound `y_residual_f44 / 2^44 >= ||U - B Y||_F`.
    pub y_residual_f44: i64,
    /// Certified Frobenius upper bound `z_residual_f44 / 2^44 >= ||U - B^T Z||_F`.
    pub z_residual_f44: i64,
    /// Certified Frobenius upper bound `coarse_defect_f44 / 2^44 >= ||I_r - T (I_r - (beta_f44 / 2^44) U^T Y)||_F`.
    pub coarse_defect_f44: i64,
    /// Conditional Woodbury certificate summary (`cert.gamma_lower_f44 / 2^44 <= sigma_min(A_tilde)` given accretivity).
    pub cert: WoodburyCertificateSummary,
}

/// Kernel outcome used by [`verify_dense_two_sided_woodbury_repair`](super::super::verify_dense_two_sided_woodbury_repair).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DenseWoodburyOutcome {
    /// Dense witness passed all residual, norm, margin, and conditional singular-value checks.
    Accepted(DenseWoodburySummary),
    /// Dense witness failed closed.
    Rejected(RepairReject),
}

/// End-to-end allocation-free verifier for a dense `dim x dim` matrix `a_tilde` (row-major F44,
/// `1 <= dim <= MAX_DENSE_DIM`) paired with `dim x rank` (`1 <= rank <= dim`) column-major
/// witnesses `u_cols`, `y_cols`, `z_cols` and `rank x rank` column-major coarse inverse `t_cols`.
///
/// Uses bounded stack scratch (`O(MAX_DENSE_DIM)`) to compute `<U_p, Y_col>` and `<U_p, Z_col>`
/// once per witness column, achieving `O(dim^2 * rank + dim * rank^2 + rank^3)` work.
///
/// The resulting singular-value bound `gamma_lower_f44 / 2^44 <= sigma_min(A_tilde)` is
/// conditional on the caller's separate accretivity proof
/// `Sym(A_tilde + (beta_f44 / 2^44) U U^T) >= (m_lower_f44 / 2^44) * I` (retained in
/// `assumed_m_lower_f44`); `||U||_2`, `||Y||_2`, `||Z||_2`, `||T||_2`, and all residuals are
/// verified internally.
#[allow(clippy::too_many_arguments)]
pub const fn verify_dense_two_sided_woodbury_repair(
    dim: usize,
    rank: usize,
    a_tilde_row_major: &[i64],
    u_cols: &[i64],
    y_cols: &[i64],
    z_cols: &[i64],
    t_cols: &[i64],
    beta_f44: i64,
    m_lower_f44: i64,
    gamma_lower_f44: i64,
) -> DenseWoodburyOutcome {
    if dim == 0 || rank == 0 || dim > MAX_DENSE_DIM || rank > dim {
        return DenseWoodburyOutcome::Rejected(RepairReject::Shape);
    }
    let Some(n2) = dim.checked_mul(dim) else {
        return DenseWoodburyOutcome::Rejected(RepairReject::Shape);
    };
    let Some(nr) = dim.checked_mul(rank) else {
        return DenseWoodburyOutcome::Rejected(RepairReject::Shape);
    };
    let Some(r2) = rank.checked_mul(rank) else {
        return DenseWoodburyOutcome::Rejected(RepairReject::Shape);
    };
    if a_tilde_row_major.len() != n2
        || u_cols.len() != nr
        || y_cols.len() != nr
        || z_cols.len() != nr
        || t_cols.len() != r2
    {
        return DenseWoodburyOutcome::Rejected(RepairReject::Shape);
    }
    if beta_f44 < 0
        || beta_f44 > ENDPOINT_CAP
        || m_lower_f44 <= 0
        || m_lower_f44 > ENDPOINT_CAP
        || gamma_lower_f44 <= 0
        || gamma_lower_f44 > ENDPOINT_CAP
    {
        return DenseWoodburyOutcome::Rejected(RepairReject::Cap);
    }

    let mut k = 0_usize;
    while k < n2 {
        let v = a_tilde_row_major[k];
        if v < -ENDPOINT_CAP || v > ENDPOINT_CAP {
            return DenseWoodburyOutcome::Rejected(RepairReject::Cap);
        }
        k += 1;
    }

    // 1. Certified Gram-Schur 2-norm upper bounds on U, Y, Z, and T (also validates their caps).
    let u_norm_f44 = match column_matrix_gram_norm_upper_f44(dim, rank, u_cols) {
        Ok(v) => v,
        Err(e) => return DenseWoodburyOutcome::Rejected(e),
    };
    let y_norm_f44 = match column_matrix_gram_norm_upper_f44(dim, rank, y_cols) {
        Ok(v) => v,
        Err(e) => return DenseWoodburyOutcome::Rejected(e),
    };
    let z_norm_f44 = match column_matrix_gram_norm_upper_f44(dim, rank, z_cols) {
        Ok(v) => v,
        Err(e) => return DenseWoodburyOutcome::Rejected(e),
    };
    let t_norm_f44 = match column_matrix_gram_norm_upper_f44(rank, rank, t_cols) {
        Ok(v) => v,
        Err(e) => return DenseWoodburyOutcome::Rejected(e),
    };

    // 2. Single-pass per witness column `col` in exact `I256` F176 (`2^-176`) units and exact
    //    `U512` squared Frobenius sums (`2^-352` units), so every residual and coarse-defect
    //    entry cancels with ZERO intermediate rounding and ZERO intermediate cap truncation.
    const ONE_F132: I256 = I256 {
        neg: false,
        mag: [0, 0, 16, 0], // 1 << 132 = 16 << 128
    };
    const ONE_F176: I256 = I256 {
        neg: false,
        mag: [0, 0, 1_u64 << 48, 0], // 1 << 176 = (1 << 48) << 128
    };
    const CAP_F176: U256 = [0, 0, 0, 1]; // ENDPOINT_CAP * 2^132 = 2^60 * 2^132 = 2^192
    const CAP_SQ_F352: U512 = [0, 0, 0, 0, 0, 0, 1, 0]; // (2^192)^2 = 2^384

    let mut ry_sq_f352: U512 = [0; 8];
    let mut rz_sq_f352: U512 = [0; 8];
    let mut ef_sq_f352: U512 = [0; 8];
    let mut b_uy_f132 = [I256::ZERO; MAX_DENSE_DIM];
    let mut b_uz_f132 = [I256::ZERO; MAX_DENSE_DIM];

    let mut col = 0_usize;
    while col < rank {
        if beta_f44 != 0 {
            let mut p = 0_usize;
            while p < rank {
                let mut dot_uy_f88 = 0_i128;
                let mut dot_uz_f88 = 0_i128;
                let mut s = 0_usize;
                while s < dim {
                    let u_sp = u_cols[p * dim + s] as i128;
                    let y_sc = y_cols[col * dim + s] as i128;
                    let z_sc = z_cols[col * dim + s] as i128;
                    let Some(p_uy) = u_sp.checked_mul(y_sc) else {
                        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                    };
                    let Some(p_uz) = u_sp.checked_mul(z_sc) else {
                        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                    };
                    let Some(n_uy) = dot_uy_f88.checked_add(p_uy) else {
                        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                    };
                    let Some(n_uz) = dot_uz_f88.checked_add(p_uz) else {
                        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                    };
                    dot_uy_f88 = n_uy;
                    dot_uz_f88 = n_uz;
                    s += 1;
                }
                let Some(scaled_uy) = I256::from_i128(dot_uy_f88).mul_i64(beta_f44) else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                let Some(scaled_uz) = I256::from_i128(dot_uz_f88).mul_i64(beta_f44) else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                b_uy_f132[p] = scaled_uy;
                b_uz_f132[p] = scaled_uz;
                p += 1;
            }
        }

        // Accumulate exact F176 residuals R_Y[:, col] and R_Z[:, col].
        let mut row = 0_usize;
        while row < dim {
            let mut ay_f88 = 0_i128;
            let mut atz_f88 = 0_i128;
            let mut kk = 0_usize;
            while kk < dim {
                let a_rk = a_tilde_row_major[row * dim + kk] as i128;
                let a_kr = a_tilde_row_major[kk * dim + row] as i128;
                let y_kc = y_cols[col * dim + kk] as i128;
                let z_kc = z_cols[col * dim + kk] as i128;
                let Some(py) = a_rk.checked_mul(y_kc) else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                let Some(pz) = a_kr.checked_mul(z_kc) else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                let Some(ny) = ay_f88.checked_add(py) else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                let Some(nz) = atz_f88.checked_add(pz) else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                ay_f88 = ny;
                atz_f88 = nz;
                kk += 1;
            }
            let Some(ay_f176) = I256::from_i128_shl(ay_f88, 2 * FRAC_BITS) else {
                return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
            };
            let Some(atz_f176) = I256::from_i128_shl(atz_f88, 2 * FRAC_BITS) else {
                return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
            };

            let by_f176: I256;
            let btz_f176: I256;
            if beta_f44 != 0 {
                let mut b_uuy = I256::ZERO;
                let mut b_uuz = I256::ZERO;
                let mut pp = 0_usize;
                while pp < rank {
                    let u_rp = u_cols[pp * dim + row];
                    let Some(t_y) = b_uy_f132[pp].mul_i64(u_rp) else {
                        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                    };
                    let Some(t_z) = b_uz_f132[pp].mul_i64(u_rp) else {
                        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                    };
                    let Some(n_uuy) = b_uuy.checked_add(t_y) else {
                        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                    };
                    let Some(n_uuz) = b_uuz.checked_add(t_z) else {
                        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                    };
                    b_uuy = n_uuy;
                    b_uuz = n_uuz;
                    pp += 1;
                }
                let Some(sum_y) = ay_f176.checked_add(b_uuy) else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                let Some(sum_z) = atz_f176.checked_add(b_uuz) else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                by_f176 = sum_y;
                btz_f176 = sum_z;
            } else {
                by_f176 = ay_f176;
                btz_f176 = atz_f176;
            }
            let Some(u_rc_f176) =
                I256::from_i128_shl(u_cols[col * dim + row] as i128, 3 * FRAC_BITS)
            else {
                return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
            };
            let Some(res_y) = u_rc_f176.checked_sub(by_f176) else {
                return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
            };
            let Some(res_z) = u_rc_f176.checked_sub(btz_f176) else {
                return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
            };
            if !u256_le(res_y.mag, CAP_F176) || !u256_le(res_z.mag, CAP_F176) {
                return DenseWoodburyOutcome::Rejected(RepairReject::Cap);
            }
            let Some(next_ry) = u512_add(ry_sq_f352, u256_mul_wide(res_y.mag, res_y.mag)) else {
                return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
            };
            let Some(next_rz) = u512_add(rz_sq_f352, u256_mul_wide(res_z.mag, res_z.mag)) else {
                return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
            };
            if !u512_le(next_ry, CAP_SQ_F352) || !u512_le(next_rz, CAP_SQ_F352) {
                return DenseWoodburyOutcome::Rejected(RepairReject::Cap);
            }
            ry_sq_f352 = next_ry;
            rz_sq_f352 = next_rz;
            row += 1;
        }

        if beta_f44 != 0 {
            let mut pf = 0_usize;
            while pf < rank {
                let delta_pc = if pf == col { ONE_F132 } else { I256::ZERO };
                let Some(f_pc) = delta_pc.checked_sub(b_uy_f132[pf]) else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                b_uy_f132[pf] = f_pc;
                pf += 1;
            }
            let mut i = 0_usize;
            while i < rank {
                let mut tf_ic = I256::ZERO;
                let mut pp = 0_usize;
                while pp < rank {
                    let t_ip = t_cols[pp * rank + i];
                    let Some(term) = b_uy_f132[pp].mul_i64(t_ip) else {
                        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                    };
                    let Some(next_tf) = tf_ic.checked_add(term) else {
                        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                    };
                    tf_ic = next_tf;
                    pp += 1;
                }
                let delta_ic = if i == col { ONE_F176 } else { I256::ZERO };
                let Some(ef_ic) = delta_ic.checked_sub(tf_ic) else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                if !u256_le(ef_ic.mag, CAP_F176) {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Cap);
                }
                let Some(next_ef) = u512_add(ef_sq_f352, u256_mul_wide(ef_ic.mag, ef_ic.mag))
                else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                if !u512_le(next_ef, CAP_SQ_F352) {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Cap);
                }
                ef_sq_f352 = next_ef;
                i += 1;
            }
        } else {
            let mut i = 0_usize;
            while i < rank {
                let Some(t_ic) = I256::from_i128_shl(t_cols[col * rank + i] as i128, 3 * FRAC_BITS)
                else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                let delta_ic = if i == col { ONE_F176 } else { I256::ZERO };
                let Some(ef_ic) = delta_ic.checked_sub(t_ic) else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                if !u256_le(ef_ic.mag, CAP_F176) {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Cap);
                }
                let Some(next_ef) = u512_add(ef_sq_f352, u256_mul_wide(ef_ic.mag, ef_ic.mag))
                else {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
                };
                if !u512_le(next_ef, CAP_SQ_F352) {
                    return DenseWoodburyOutcome::Rejected(RepairReject::Cap);
                }
                ef_sq_f352 = next_ef;
                i += 1;
            }
        }
        col += 1;
    }

    // Exact ceiling of each Frobenius norm in F44 units:
    //   ceil(sqrt(S / 2^264)) == ceil(sqrt(ceil(S / 2^264))) for all integer S >= 0.
    let Some(ry_sq_f88) = u512_shr_264_ceil_u128(ry_sq_f352) else {
        return DenseWoodburyOutcome::Rejected(RepairReject::Cap);
    };
    let Some(rz_sq_f88) = u512_shr_264_ceil_u128(rz_sq_f352) else {
        return DenseWoodburyOutcome::Rejected(RepairReject::Cap);
    };
    let Some(ef_sq_f88) = u512_shr_264_ceil_u128(ef_sq_f352) else {
        return DenseWoodburyOutcome::Rejected(RepairReject::Cap);
    };

    let Some(y_res_u64) = ceil_sqrt_u128_checked(ry_sq_f88) else {
        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(z_res_u64) = ceil_sqrt_u128_checked(rz_sq_f88) else {
        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(defect_u64) = ceil_sqrt_u128_checked(ef_sq_f88) else {
        return DenseWoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    if y_res_u64 > (ENDPOINT_CAP as u64)
        || z_res_u64 > (ENDPOINT_CAP as u64)
        || defect_u64 > (ENDPOINT_CAP as u64)
    {
        return DenseWoodburyOutcome::Rejected(RepairReject::Cap);
    }

    let cert_in = WoodburyCertificateInput {
        m_lower_f44,
        beta_f44,
        u_norm_f44,
        y_norm_f44,
        z_norm_f44,
        t_norm_f44,
        y_residual_f44: y_res_u64 as i64,
        z_residual_f44: z_res_u64 as i64,
        coarse_defect_f44: defect_u64 as i64,
        gamma_lower_f44,
    };
    let cert = match verify_two_sided_woodbury_certificate(cert_in) {
        WoodburyOutcome::Accepted(s) => s,
        WoodburyOutcome::Rejected(e) => return DenseWoodburyOutcome::Rejected(e),
    };

    DenseWoodburyOutcome::Accepted(DenseWoodburySummary {
        assumed_m_lower_f44: m_lower_f44,
        beta_f44,
        u_norm_f44,
        y_norm_f44,
        z_norm_f44,
        t_norm_f44,
        y_residual_f44: y_res_u64 as i64,
        z_residual_f44: z_res_u64 as i64,
        coarse_defect_f44: defect_u64 as i64,
        cert,
    })
}
