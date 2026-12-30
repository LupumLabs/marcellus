//! Division-free two-sided symmetric rank-repair Woodbury-Schur certificate and
//! allocation-free Gram-Schur operator-norm upper bound.

use super::f44_interval::{ceil_sqrt_u128_checked, u256_from_u128, u256_le, u256_mul};
use super::{ENDPOINT_CAP, FRAC_BITS, MAX_GRAM_OPS, ONE_F44, RepairReject, U256};
use crate::exact_limbs::{
    u256_shl_to_u512, u256_sub, u512_add, u512_from_u256, u512_le, u512_mul_u128,
};

/// Parameterized inputs to the division-free two-sided symmetric rank-repair Woodbury-Schur
/// singular-value lower bound (`B = A_tilde + beta U U^T`, `Sym(B) >= m_lower * I`).
///
/// All values are nonnegative F44 integers (`raw / 2^44`), capped by `ENDPOINT_CAP`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WoodburyCertificateInput {
    /// Positive lower bound `m > 0` on `Sym(B)`.
    pub m_lower_f44: i64,
    /// Nonnegative rank-repair weight `beta >= 0`.
    pub beta_f44: i64,
    /// Upper bound `u >= ||U||_2`.
    pub u_norm_f44: i64,
    /// Upper bound `y >= ||Y||_2` for `Y ~ B^-1 U`.
    pub y_norm_f44: i64,
    /// Upper bound `z >= ||Z||_2` for `Z ~ B^-T U`.
    pub z_norm_f44: i64,
    /// Upper bound `r_t >= ||T||_2` for `T ~ (I - beta U^T Y)^-1`.
    pub t_norm_f44: i64,
    /// Upper bound `e_y >= ||U - B Y||_F`.
    pub y_residual_f44: i64,
    /// Upper bound `e_z >= ||U - B^T Z||_F`.
    pub z_residual_f44: i64,
    /// Upper bound `d >= ||I - T (I - beta U^T Y)||_F`.
    pub coarse_defect_f44: i64,
    /// Target certified positive singular-value lower bound `gamma_lower > 0` on `A_tilde`.
    pub gamma_lower_f44: i64,
}

/// Verified conditional diagnostics returned by [`verify_two_sided_woodbury_certificate`](super::super::verify_two_sided_woodbury_certificate).
///
/// The singular-value lower bound `gamma_lower_f44 / 2^44 <= sigma_min(A_tilde)` is conditional on
/// the caller's separate accretivity, norm, and residual premises in [`WoodburyCertificateInput`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WoodburyCertificateSummary {
    /// Positive singular-value lower bound `gamma_lower_f44 / 2^44` (conditional on premises).
    pub gamma_lower_f44: i64,
    /// Exact positive cleared contraction margin in `2^-176` units (zero rounding loss),
    /// computed directly from the raw F44 integer fields of [`WoodburyCertificateInput`] as:
    /// `m_lower_f44 * (ONE_F44 - coarse_defect_f44) * 2^88 - beta_f44 * t_norm_f44 * u_norm_f44 * y_residual_f44`.
    /// Dividing by `2^176` yields the real-valued margin
    /// `(m_lower_f44 / 2^44) * (1 - coarse_defect_f44 / 2^44) - (beta_f44 / 2^44) * (t_norm_f44 / 2^44) * (u_norm_f44 / 2^44) * (y_residual_f44 / 2^44)`.
    pub cleared_margin_f176: U256,
}

/// Kernel outcome used by [`verify_two_sided_woodbury_certificate`](super::super::verify_two_sided_woodbury_certificate).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WoodburyOutcome {
    /// Exact division-free inequality certifies `gamma_lower_f44 / 2^44 <= sigma_min(A_tilde)` conditional on premises.
    Accepted(WoodburyCertificateSummary),
    /// Certificate parameters, contraction margin, or target bound failed closed.
    Rejected(RepairReject),
}

/// Exact division-free verifier for the two-sided symmetric rank-repair Woodbury-Schur theorem
/// with zero rounding loss in exact `U256` / `U512` arithmetic.
///
/// Using raw F44 integer operands (`m = m_lower_f44`, `d = coarse_defect_f44`, `beta = beta_f44`,
/// `u = u_norm_f44`, `y = y_norm_f44`, `z = z_norm_f44`, `r_t = t_norm_f44`,
/// `e_y = y_residual_f44`, `e_z = z_residual_f44`, `gamma = gamma_lower_f44`, `ONE_F44 = 2^44`):
///
/// 1. Exact contraction margin in `2^-176` units:
///    `M_f176 = m * (ONE_F44 - d) * 2^88 - beta * r_t * u * e_y > 0`.
/// 2. Exact singular-value lower bound in `2^-308` units (`M_f264 = M_f176 << 88`):
///    `gamma * (M_f264 + beta * r_t * (m * y + e_y * ONE_F44) * (m * z + e_z * ONE_F44)) <= m * M_f264`.
///
/// Conditional on the caller's separate accretivity (`Sym(B) >= (m_lower_f44 / 2^44) * I`),
/// norm, and residual premises, acceptance proves `gamma_lower_f44 / 2^44 <= sigma_min(A_tilde)`.
pub const fn verify_two_sided_woodbury_certificate(
    input: WoodburyCertificateInput,
) -> WoodburyOutcome {
    if input.m_lower_f44 <= 0
        || input.m_lower_f44 > ENDPOINT_CAP
        || input.beta_f44 < 0
        || input.beta_f44 > ENDPOINT_CAP
        || input.u_norm_f44 < 0
        || input.u_norm_f44 > ENDPOINT_CAP
        || input.y_norm_f44 < 0
        || input.y_norm_f44 > ENDPOINT_CAP
        || input.z_norm_f44 < 0
        || input.z_norm_f44 > ENDPOINT_CAP
        || input.t_norm_f44 < 0
        || input.t_norm_f44 > ENDPOINT_CAP
        || input.y_residual_f44 < 0
        || input.y_residual_f44 > ENDPOINT_CAP
        || input.z_residual_f44 < 0
        || input.z_residual_f44 > ENDPOINT_CAP
        || input.coarse_defect_f44 < 0
        || input.coarse_defect_f44 > ENDPOINT_CAP
        || input.gamma_lower_f44 <= 0
        || input.gamma_lower_f44 > ENDPOINT_CAP
    {
        return WoodburyOutcome::Rejected(RepairReject::Cap);
    }
    if input.coarse_defect_f44 >= ONE_F44 {
        return WoodburyOutcome::Rejected(RepairReject::MarginFailed);
    }

    let m = input.m_lower_f44 as u128;
    let beta = input.beta_f44 as u128;
    let u = input.u_norm_f44 as u128;
    let y = input.y_norm_f44 as u128;
    let z = input.z_norm_f44 as u128;
    let r_t = input.t_norm_f44 as u128;
    let e_y = input.y_residual_f44 as u128;
    let e_z = input.z_residual_f44 as u128;
    let one_minus_d = (ONE_F44 - input.coarse_defect_f44) as u128;
    let gamma = input.gamma_lower_f44 as u128;
    let scale = ONE_F44 as u128;

    // Step 1: Exact contraction margin M_f176 = m * (1 - d) * 2^88 - beta * r_t * u * e_y > 0.
    let Some(m_1md) = m.checked_mul(one_minus_d) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(scale_sq) = scale.checked_mul(scale) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(lhs_m176) = u256_mul(u256_from_u128(m_1md), u256_from_u128(scale_sq)) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(br) = beta.checked_mul(r_t) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(ue) = u.checked_mul(e_y) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(rhs_m176) = u256_mul(u256_from_u128(br), u256_from_u128(ue)) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    if u256_le(lhs_m176, rhs_m176) {
        return WoodburyOutcome::Rejected(RepairReject::MarginFailed);
    }
    let Some(margin_f176) = u256_sub(lhs_m176, rhs_m176) else {
        return WoodburyOutcome::Rejected(RepairReject::MarginFailed);
    };

    // Step 2: Exact zero-rounding Woodbury comparison in 2^-308 units via U512:
    //   M_f264 = margin_f176 << 88,
    //   corr_f264 = (beta * r_t) * (m * y + e_y * 2^44) * (m * z + e_z * 2^44),
    //   gamma * (M_f264 + corr_f264) <= m * M_f264.
    let Some(margin_f264) = u256_shl_to_u512(margin_f176, 2 * FRAC_BITS) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(my) = m.checked_mul(y) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(ey_s) = e_y.checked_mul(scale) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(y_eff_f88) = my.checked_add(ey_s) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(mz) = m.checked_mul(z) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(ez_s) = e_z.checked_mul(scale) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(z_eff_f88) = mz.checked_add(ez_s) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(br_y_f176) = u512_mul_u128(u512_from_u256(u256_from_u128(br)), y_eff_f88) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(corr_f264) = u512_mul_u128(br_y_f176, z_eff_f88) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(den_f264) = u512_add(margin_f264, corr_f264) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(lhs_f308) = u512_mul_u128(den_f264, gamma) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    let Some(rhs_f308) = u512_mul_u128(margin_f264, m) else {
        return WoodburyOutcome::Rejected(RepairReject::Overflow);
    };
    if !u512_le(lhs_f308, rhs_f308) {
        return WoodburyOutcome::Rejected(RepairReject::BoundFailed);
    }

    WoodburyOutcome::Accepted(WoodburyCertificateSummary {
        gamma_lower_f44: input.gamma_lower_f44,
        cleared_margin_f176: margin_f176,
    })
}

/// Compute a certified outward F44 upper bound on `||M||_2` for a column-major `rows x cols`
/// matrix `M` (`M[col * rows + row]` in F44) via the symmetric Gram row-sum bound
/// `||M||_2 <= sqrt(||M^T M||_inf)` in `O(1)` stack memory.
///
/// Rejects shapes whose work `rows * cols * cols` exceeds [`MAX_GRAM_OPS`] before scanning.
pub const fn column_matrix_gram_norm_upper_f44(
    rows: usize,
    cols: usize,
    col_major: &[i64],
) -> Result<i64, RepairReject> {
    if rows == 0 || cols == 0 {
        return Err(RepairReject::Shape);
    }
    let Some(expected) = rows.checked_mul(cols) else {
        return Err(RepairReject::Shape);
    };
    let Some(ops) = expected.checked_mul(cols) else {
        return Err(RepairReject::Shape);
    };
    if ops > MAX_GRAM_OPS || col_major.len() != expected {
        return Err(RepairReject::Shape);
    }
    let mut k = 0_usize;
    while k < expected {
        let v = col_major[k];
        if v < -ENDPOINT_CAP || v > ENDPOINT_CAP {
            return Err(RepairReject::Cap);
        }
        k += 1;
    }

    // max_i sum_j |<M_i, M_j>| in 2^-88 units -> ceil_sqrt gives F44 upper bound on ||M||_2!
    let mut max_row_sum_f88 = 0_u128;
    let mut i = 0_usize;
    while i < cols {
        let mut row_sum_f88 = 0_u128;
        let mut j = 0_usize;
        while j < cols {
            let mut dot = 0_i128;
            let mut r = 0_usize;
            while r < rows {
                let a = col_major[i * rows + r] as i128;
                let b = col_major[j * rows + r] as i128;
                let Some(prod) = a.checked_mul(b) else {
                    return Err(RepairReject::Overflow);
                };
                let Some(next) = dot.checked_add(prod) else {
                    return Err(RepairReject::Overflow);
                };
                dot = next;
                r += 1;
            }
            let Some(next_sum) = row_sum_f88.checked_add(dot.unsigned_abs()) else {
                return Err(RepairReject::Overflow);
            };
            row_sum_f88 = next_sum;
            j += 1;
        }
        if row_sum_f88 > max_row_sum_f88 {
            max_row_sum_f88 = row_sum_f88;
        }
        i += 1;
    }

    let Some(norm_f44) = ceil_sqrt_u128_checked(max_row_sum_f88) else {
        return Err(RepairReject::Overflow);
    };
    if norm_f44 > (ENDPOINT_CAP as u64) {
        return Err(RepairReject::Cap);
    }
    Ok(norm_f44 as i64)
}
