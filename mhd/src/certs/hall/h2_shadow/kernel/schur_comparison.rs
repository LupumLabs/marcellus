//! Pure safe `core`-only Tier-1 kernels for `2 x 2` block-Schur mixed-inverse majorants,
//! triangular M-matrix comparison witnesses, and two-weight block-Schur spectral bounds.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit
//! `while` loops, zero closures, zero `?`, zero floats, and zero integer division or modulo.

use crate::exact_limbs::{
    U512, u256_add, u256_from_u128, u256_le, u256_mul, u256_mul_u64, u256_mul_wide, u512_add,
    u512_le, u512_mul_u256, u512_sub,
};

use super::ShadowCertReject;

/// Maximum matrix dimension for [`verify_triangular_m_matrix_comparison`](super::super::verify_triangular_m_matrix_comparison) and
/// [`verify_two_weight_block_schur`](super::super::verify_two_weight_block_schur).
pub const MAX_COMPARISON_DIM: usize = 512;

/// Input contract for [`verify_block_schur_mixed_inverse_majorant`](super::super::verify_block_schur_mixed_inverse_majorant) (`(P6)-(P7)`).
///
/// **Caller premises**: For an **orthogonal** block decomposition `V = V_L +_perp V_H` of
/// `B = A P^-1 = [[B_LL, B_LH], [B_HL, B_HH]]` with independently certified invertible high block
/// `H = B_HH^-1` and invertible Schur complement `T = B_LL - B_LH H B_HL`, given operator-norm
/// bounds `||T^-1||_2 <= a`, `||B_LH H||_2 <= b_0`, `||H B_HL||_2 <= c_0`, `||H||_2 <= h_0`
/// (all nonnegative, common denominator `den > 0`), the block-inverse spectral norm is majorized
/// by the `2 x 2` matrix `M = [[a, a * b_0], [c_0 * a, h_0 + c_0 * a * b_0]]` (with `det(M) = a * h_0`).
/// This kernel verifies only the scalar inequality `||M||_2 <= S_2 = s2_num / s2_den`
/// division-free via `S_2^2 I_2 - M^T M >= 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BlockSchurMajorantParams {
    /// Positive common denominator `D > 0` for `a, b_0, c_0, h_0`.
    pub den: u64,
    /// Positive numerator `a = a_num / D >= ||T^-1||_2`.
    pub a_num: u64,
    /// Nonnegative numerator `b_0 = b0_num / D >= ||B_LH H||_2`.
    pub b0_num: u64,
    /// Nonnegative numerator `c_0 = c0_num / D >= ||H B_HL||_2`.
    pub c0_num: u64,
    /// Positive numerator `h_0 = h0_num / D >= ||H||_2`.
    pub h0_num: u64,
    /// Claimed positive mixed-inverse bound numerator `S_2 = s2_num / s2_den`.
    pub s2_num: u64,
    /// Claimed positive mixed-inverse bound denominator `s2_den > 0`.
    pub s2_den: u64,
}

/// Verify `||M||_2 <= S_2` for the `2 x 2` block-Schur majorant `(P7)` division-free in `U512`.
///
/// Scaling `M` by `D^3` gives exact integers:
/// - `m00 = a * D^2`, `m01 = a * b_0 * D`,
/// - `m10 = c_0 * a * D`, `m11 = h_0 * D^2 + c_0 * a * b_0`,
/// - `det(D^3 M) = a * h_0 * D^4`.
///
/// Letting `S = S_2 * D^3 = s2_num * D^3 / s2_den`, Sylvester's criterion on
/// `S^2 I_2 - (D^3 M)^T (D^3 M) >= 0` is equivalent to:
/// 1. `S^2 >= m00^2 + m10^2` (1st diagonal minor),
/// 2. `S^2 >= m01^2 + m11^2` (2nd diagonal minor),
/// 3. `S^4 + det(D^3 M)^2 >= S^2 * (m00^2 + m01^2 + m10^2 + m11^2)` (determinant >= 0).
pub const fn verify_block_schur_mixed_inverse_majorant(
    p: BlockSchurMajorantParams,
) -> Result<(), ShadowCertReject> {
    if p.den == 0 || p.a_num == 0 || p.h0_num == 0 || p.s2_num == 0 || p.s2_den == 0 {
        return Err(ShadowCertReject::Domain);
    }
    let d = p.den as u128;
    let d2 = d * d;

    let Some(m00) = u256_mul_u64(u256_from_u128(d2), p.a_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let ab = (p.a_num as u128) * (p.b0_num as u128);
    let Some(m01) = u256_mul_u64(u256_from_u128(ab), p.den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let ca = (p.c0_num as u128) * (p.a_num as u128);
    let Some(m10) = u256_mul_u64(u256_from_u128(ca), p.den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(h0_d2) = u256_mul_u64(u256_from_u128(d2), p.h0_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(cab) = u256_mul_u64(u256_from_u128(ab), p.c0_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(m11) = u256_add(h0_d2, cab) else {
        return Err(ShadowCertReject::Overflow);
    };

    let Some(n00) = u256_mul_u64(m00, p.s2_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(n01) = u256_mul_u64(m01, p.s2_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(n10) = u256_mul_u64(m10, p.s2_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(n11) = u256_mul_u64(m11, p.s2_den) else {
        return Err(ShadowCertReject::MarginFailed);
    };

    let Some(d3) = u256_mul_u64(u256_from_u128(d2), p.den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(s_hat) = u256_mul_u64(d3, p.s2_num) else {
        return Err(ShadowCertReject::Overflow);
    };

    let s2_512 = u256_mul_wide(s_hat, s_hat);
    let n00_sq = u256_mul_wide(n00, n00);
    let n01_sq = u256_mul_wide(n01, n01);
    let n10_sq = u256_mul_wide(n10, n10);
    let n11_sq = u256_mul_wide(n11, n11);

    let Some(col0_sq) = u512_add(n00_sq, n10_sq) else {
        return Err(ShadowCertReject::MarginFailed);
    };
    let Some(col1_sq) = u512_add(n01_sq, n11_sq) else {
        return Err(ShadowCertReject::MarginFailed);
    };
    if !u512_le(col0_sq, s2_512) || !u512_le(col1_sq, s2_512) {
        return Err(ShadowCertReject::MarginFailed);
    }

    let Some(rem) = u512_sub(s2_512, col1_sq) else {
        return Err(ShadowCertReject::Overflow);
    };
    if u512_le(col0_sq, rem) {
        return Ok(());
    }
    let Some(diff) = u512_sub(col0_sq, rem) else {
        return Err(ShadowCertReject::Overflow);
    };

    let Some(ah0) = u256_mul_u64(u256_from_u128((p.a_num as u128) * (p.h0_num as u128)), 1) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(d4) = u256_mul_u64(d3, p.den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(s2d_sq) = u256_mul_u64(u256_from_u128(p.s2_den as u128), p.s2_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let det_part = u256_mul_wide(ah0, d4);
    let Some(det_n) = u512_mul_u256(det_part, s2d_sq) else {
        return Err(ShadowCertReject::Overflow);
    };

    let det_sq = u512_mul_wide(det_n, det_n);
    let rhs = u512_mul_wide(s2_512, diff);
    if u1024_le(rhs, det_sq) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}

/// Exact widening product `U512 * U512 -> [u64; 16]` (never overflows).
const fn u512_mul_wide(a: U512, b: U512) -> [u64; 16] {
    let mut out = [0_u64; 16];
    let mut i = 0_usize;
    while i < 8 {
        let mut carry = 0_u128;
        let mut j = 0_usize;
        while j < 8 {
            let prod = (a[i] as u128) * (b[j] as u128) + (out[i + j] as u128) + carry;
            out[i + j] = prod as u64;
            carry = prod >> 64;
            j += 1;
        }
        out[i + 8] = carry as u64;
        i += 1;
    }
    out
}

/// Exact `a <= b` on little-endian 1024-bit unsigned integers `[u64; 16]`.
const fn u1024_le(a: [u64; 16], b: [u64; 16]) -> bool {
    let mut i = 16_usize;
    while i > 0 {
        i -= 1;
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
    }
    true
}

/// Verify `(C5)` triangular M-matrix comparison witness in exact `U256`:
/// given nonnegative row-major scaled magnitude matrix `t_abs` (`dim * dim`), positive witness
/// vector `x` (`dim`), and positive scale `rhs_scale > 0`, verifies for every `i < dim`:
/// `t_abs[i, i] * x[i] >= rhs_scale + sum_{j != i} t_abs[i, j] * x[j]`.
///
/// **Scaling premise**: When encoding a rational matrix `T` with common positive denominator `D`,
/// callers must supply diagonal lower bounds `t_abs[i, i] <= D * |T_ii|` and off-diagonal upper
/// bounds `t_abs[i, j] >= D * |T_ij|` (`i != j`). Success certifies
/// `||T^-1||_inf <= D * max_i(x[i]) / rhs_scale` (or `||T^-1||_1` on `T^T`; `D = 1` for unscaled
/// integer entries) without any division or floating-point operations. Returns `max_i x[i]` on
/// success.
pub const fn verify_triangular_m_matrix_comparison(
    dim: usize,
    t_abs_row_major: &[u64],
    x: &[u64],
    rhs_scale: u128,
) -> Result<u64, ShadowCertReject> {
    if dim == 0
        || dim > MAX_COMPARISON_DIM
        || rhs_scale == 0
        || x.len() != dim
        || t_abs_row_major.len() != dim * dim
    {
        return Err(ShadowCertReject::Domain);
    }
    let mut max_x = 0_u64;
    let mut i = 0_usize;
    while i < dim {
        if x[i] == 0 {
            return Err(ShadowCertReject::Domain);
        }
        if x[i] > max_x {
            max_x = x[i];
        }
        i += 1;
    }

    let rhs_base = u256_from_u128(rhs_scale);
    let mut row = 0_usize;
    while row < dim {
        let diag = t_abs_row_major[row * dim + row];
        let lhs = u256_from_u128((diag as u128) * (x[row] as u128));
        let mut rhs = rhs_base;
        let mut col = 0_usize;
        while col < dim {
            if col != row {
                let term =
                    u256_from_u128((t_abs_row_major[row * dim + col] as u128) * (x[col] as u128));
                let Some(next) = u256_add(rhs, term) else {
                    return Err(ShadowCertReject::Overflow);
                };
                rhs = next;
            }
            col += 1;
        }
        if !u256_le(rhs, lhs) {
            return Err(ShadowCertReject::MarginFailed);
        }
        row += 1;
    }
    Ok(max_x)
}

/// Verify `(C2)` two-weight block-Schur spectral norm bound in exact `U256`:
/// given nonnegative `dim x dim` row-major block majorant `r_mat` (representing `R_ij / scale`),
/// positive weight vectors `u`, `v` (`dim`), claimed row/column bounds `row_bound / scale` and
/// `col_bound / scale`, and target contraction `delta_num / delta_den < 1`, checks:
/// 1. For every `i < dim`: `sum_j r_mat[i, j] * v[j] <= row_bound * u[i]`;
/// 2. For every `j < dim`: `sum_i r_mat[i, j] * u[i] <= col_bound * v[j]`;
/// 3. `(row_bound / scale) * (col_bound / scale) <= (delta_num / delta_den)^2 < 1`.
#[allow(clippy::too_many_arguments)]
pub const fn verify_two_weight_block_schur(
    dim: usize,
    r_mat_row_major: &[u64],
    u: &[u64],
    v: &[u64],
    row_bound: u64,
    col_bound: u64,
    scale: u64,
    delta_num: u64,
    delta_den: u64,
) -> Result<(), ShadowCertReject> {
    if dim == 0
        || dim > MAX_COMPARISON_DIM
        || scale == 0
        || delta_den == 0
        || delta_num >= delta_den
        || u.len() != dim
        || v.len() != dim
        || r_mat_row_major.len() != dim * dim
    {
        return Err(ShadowCertReject::Domain);
    }
    let mut k = 0_usize;
    while k < dim {
        if u[k] == 0 || v[k] == 0 {
            return Err(ShadowCertReject::Domain);
        }
        k += 1;
    }

    let mut i = 0_usize;
    while i < dim {
        let mut sum = [0_u64; 4];
        let mut j = 0_usize;
        while j < dim {
            let term = u256_from_u128((r_mat_row_major[i * dim + j] as u128) * (v[j] as u128));
            let Some(next) = u256_add(sum, term) else {
                return Err(ShadowCertReject::Overflow);
            };
            sum = next;
            j += 1;
        }
        let cap = u256_from_u128((row_bound as u128) * (u[i] as u128));
        if !u256_le(sum, cap) {
            return Err(ShadowCertReject::MarginFailed);
        }
        i += 1;
    }

    let mut j = 0_usize;
    while j < dim {
        let mut sum = [0_u64; 4];
        let mut i2 = 0_usize;
        while i2 < dim {
            let term = u256_from_u128((r_mat_row_major[i2 * dim + j] as u128) * (u[i2] as u128));
            let Some(next) = u256_add(sum, term) else {
                return Err(ShadowCertReject::Overflow);
            };
            sum = next;
            i2 += 1;
        }
        let cap = u256_from_u128((col_bound as u128) * (v[j] as u128));
        if !u256_le(sum, cap) {
            return Err(ShadowCertReject::MarginFailed);
        }
        j += 1;
    }

    let rc = u256_from_u128((row_bound as u128) * (col_bound as u128));
    let dd = u256_from_u128((delta_den as u128) * (delta_den as u128));
    let Some(lhs) = u256_mul(rc, dd) else {
        return Err(ShadowCertReject::Overflow);
    };
    let dn = u256_from_u128((delta_num as u128) * (delta_num as u128));
    let sc = u256_from_u128((scale as u128) * (scale as u128));
    let Some(rhs) = u256_mul(dn, sc) else {
        return Err(ShadowCertReject::Overflow);
    };

    if u256_le(lhs, rhs) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}
