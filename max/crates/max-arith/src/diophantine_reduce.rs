//! Exact integer Diophantine reduction, 3x3 adjugate lattice separation,
//! modular right-inverse rank certification, and sparse ramified `p`-adic log
//! tail certification.
//!
//! All checks use bounded integer arithmetic (`no_std`, zero floats, zero heap)
//! and validate structural preconditions (`Reject`) before reporting capacity
//! overflow (`Overflow`).

use crate::eisenstein_pell::is_prime_u64;
use crate::wide_uint::{S256, S384, U256, U384};
use crate::{CertVerdict, quotient_lmi::det3_i128};

/// Checked absolute value in `i128`.
const fn checked_abs(x: i128) -> Option<i128> {
    if x == i128::MIN {
        None
    } else if x < 0 {
        Some(-x)
    } else {
        Some(x)
    }
}

/// Checked `|x - y|` in `i128`.
const fn checked_abs_diff(x: i128, y: i128) -> Option<i128> {
    let Some(diff) = x.checked_sub(y) else {
        return None;
    };
    checked_abs(diff)
}

/// Checked exponentiation `base^exp` in `i128`.
const fn checked_pow_i128(mut base: i128, mut exp: u32) -> Option<i128> {
    let mut acc: i128 = 1;
    while exp > 0 {
        if exp & 1 == 1 {
            let Some(next) = acc.checked_mul(base) else {
                return None;
            };
            acc = next;
        }
        exp >>= 1;
        if exp > 0 {
            let Some(sq) = base.checked_mul(base) else {
                return None;
            };
            base = sq;
        }
    }
    Some(acc)
}

/// Parameters for an integer inhomogeneous Dujella-Petho reduction check on
/// `0 < |m * kappa - n + mu| < (a_num / a_den) * (b_num / b_den)^(-m)`,
/// `0 <= m <= m_bound`, with flat dyadic boxes `[k_lo/scale, k_hi/scale]` and
/// `[u_lo/scale, u_hi/scale]` (`scale > 0`).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InhomDpWitness {
    /// Positive shared flat denominator `S` (typically `2^W`).
    pub scale: i128,
    /// Lower numerator of `kappa * S`.
    pub k_lo: i128,
    /// Upper numerator of `kappa * S`.
    pub k_hi: i128,
    /// Lower numerator of `mu * S`.
    pub u_lo: i128,
    /// Upper numerator of `mu * S`.
    pub u_hi: i128,
    /// Upper bound `M >= 1` on `m`.
    pub m_bound: i128,
    /// Positive multiplier `q >= 1`.
    pub q: i128,
    /// Nearest integer `p` to `q * kappa`.
    pub p: i128,
    /// Nearest integer `r` to `q * mu`.
    pub r: i128,
    /// Numerator of `A = a_num / a_den > 0`.
    pub a_num: i128,
    /// Denominator of `A = a_num / a_den > 0`.
    pub a_den: i128,
    /// Numerator of `B = b_num / b_den > 1`.
    pub b_num: i128,
    /// Denominator of `B = b_num / b_den > 1`.
    pub b_den: i128,
    /// Proposed reduced bound `M_1` (`m <= M_1`).
    pub target_m1: u32,
}

/// Verifies an integer inhomogeneous Dujella-Petho reduction step.
///
/// Checks nearest-cell containment `2 * max(|q u_lo - r S|, |q u_hi - r S|) <= S`,
/// exact gap `G_Z = D_Z - M * E_Z > 0` (sharp factor `M`, not `2 M`), and the
/// cleared exponential inequality
/// `q * a_num * S * b_den^(M_1 + 1) <= G_Z * a_den * b_num^(M_1 + 1)`.
///
/// Returns `Accept(gap_z)` when verified, `Reject` for malformed or failing
/// witnesses, and `Overflow` if exact arithmetic exceeds `i128`.
#[must_use]
pub const fn verify_inhom_dp(w: &InhomDpWitness) -> CertVerdict<i128> {
    if w.scale <= 0
        || w.k_lo > w.k_hi
        || w.u_lo > w.u_hi
        || w.m_bound <= 0
        || w.q <= 0
        || w.a_num <= 0
        || w.a_den <= 0
        || w.b_den <= 0
        || w.b_num <= w.b_den
    {
        return CertVerdict::Reject;
    }
    let Some(exp) = w.target_m1.checked_add(1) else {
        return CertVerdict::Overflow;
    };

    let Some(qk_lo) = w.q.checked_mul(w.k_lo) else {
        return CertVerdict::Overflow;
    };
    let Some(qk_hi) = w.q.checked_mul(w.k_hi) else {
        return CertVerdict::Overflow;
    };
    let Some(ps) = w.p.checked_mul(w.scale) else {
        return CertVerdict::Overflow;
    };
    let Some(ek_lo) = checked_abs_diff(qk_lo, ps) else {
        return CertVerdict::Overflow;
    };
    let Some(ek_hi) = checked_abs_diff(qk_hi, ps) else {
        return CertVerdict::Overflow;
    };
    let e_z = if ek_lo >= ek_hi { ek_lo } else { ek_hi };

    let Some(qu_lo) = w.q.checked_mul(w.u_lo) else {
        return CertVerdict::Overflow;
    };
    let Some(qu_hi) = w.q.checked_mul(w.u_hi) else {
        return CertVerdict::Overflow;
    };
    let Some(rs) = w.r.checked_mul(w.scale) else {
        return CertVerdict::Overflow;
    };
    let Some(du_lo) = checked_abs_diff(qu_lo, rs) else {
        return CertVerdict::Overflow;
    };
    let Some(du_hi) = checked_abs_diff(qu_hi, rs) else {
        return CertVerdict::Overflow;
    };
    let max_du = if du_lo >= du_hi { du_lo } else { du_hi };
    let Some(two_max_du) = max_du.checked_mul(2) else {
        return CertVerdict::Overflow;
    };
    if two_max_du > w.scale {
        return CertVerdict::Reject;
    }

    let d_z = if qu_lo <= rs && rs <= qu_hi {
        0
    } else if du_lo <= du_hi {
        du_lo
    } else {
        du_hi
    };

    let Some(m_ez) = w.m_bound.checked_mul(e_z) else {
        return CertVerdict::Overflow;
    };
    let Some(g_z) = d_z.checked_sub(m_ez) else {
        return CertVerdict::Overflow;
    };
    if g_z <= 0 {
        return CertVerdict::Reject;
    }

    let Some(bd_pow) = checked_pow_i128(w.b_den, exp) else {
        return CertVerdict::Overflow;
    };
    let Some(bn_pow) = checked_pow_i128(w.b_num, exp) else {
        return CertVerdict::Overflow;
    };
    let Some(qa) = w.q.checked_mul(w.a_num) else {
        return CertVerdict::Overflow;
    };
    let Some(qas) = qa.checked_mul(w.scale) else {
        return CertVerdict::Overflow;
    };
    let Some(lhs) = qas.checked_mul(bd_pow) else {
        return CertVerdict::Overflow;
    };
    let Some(ga) = g_z.checked_mul(w.a_den) else {
        return CertVerdict::Overflow;
    };
    let Some(rhs) = ga.checked_mul(bn_pow) else {
        return CertVerdict::Overflow;
    };
    if lhs <= rhs {
        CertVerdict::Accept(g_z)
    } else {
        CertVerdict::Reject
    }
}

/// Parameters for a homogeneous scalar determinant reduction witness on
/// `0 < |a * theta - b| < (a_num / a_den) * (b_num / b_den)^(-a)`,
/// `1 <= a <= m_bound`, using a Bezout coprimality certificate `u * p + v * q = 1`
/// (no continued-fraction list needed).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct HomBezoutWitness {
    /// Positive shared flat denominator `S`.
    pub scale: i128,
    /// Lower numerator of `theta * S`.
    pub k_lo: i128,
    /// Upper numerator of `theta * S`.
    pub k_hi: i128,
    /// Upper bound `M >= 1` on `a`.
    pub m_bound: i128,
    /// Numerator `p` of approximating rational `p / q`.
    pub p: i128,
    /// Denominator `q > M` of approximating rational `p / q`.
    pub q: i128,
    /// Bezout coefficient `u` with `u * p + v * q = 1`.
    pub bezout_u: i128,
    /// Bezout coefficient `v` with `u * p + v * q = 1`.
    pub bezout_v: i128,
    /// Numerator of `A > 0`.
    pub a_num: i128,
    /// Denominator of `A > 0`.
    pub a_den: i128,
    /// Numerator of `B > 1`.
    pub b_num: i128,
    /// Denominator of `B > 1`.
    pub b_den: i128,
    /// Proposed reduced bound `M_1` (`a <= M_1`).
    pub target_m1: u32,
}

/// Verifies a homogeneous scalar determinant reduction witness.
///
/// Checks `u * p + v * q == 1`, `q > M >= 1`, `margin = S - M * E_Z > 0`, and
/// `q * a_num * S * b_den^(M_1 + 1) <= margin * a_den * b_num^(M_1 + 1)`.
#[must_use]
pub const fn verify_hom_bezout(w: &HomBezoutWitness) -> CertVerdict<i128> {
    if w.scale <= 0
        || w.k_lo > w.k_hi
        || w.m_bound <= 0
        || w.q <= w.m_bound
        || w.a_num <= 0
        || w.a_den <= 0
        || w.b_den <= 0
        || w.b_num <= w.b_den
    {
        return CertVerdict::Reject;
    }
    let Some(up) = w.bezout_u.checked_mul(w.p) else {
        return CertVerdict::Overflow;
    };
    let Some(vq) = w.bezout_v.checked_mul(w.q) else {
        return CertVerdict::Overflow;
    };
    let Some(bez) = up.checked_add(vq) else {
        return CertVerdict::Overflow;
    };
    if bez != 1 {
        return CertVerdict::Reject;
    }
    let Some(exp) = w.target_m1.checked_add(1) else {
        return CertVerdict::Overflow;
    };

    let Some(qk_lo) = w.q.checked_mul(w.k_lo) else {
        return CertVerdict::Overflow;
    };
    let Some(qk_hi) = w.q.checked_mul(w.k_hi) else {
        return CertVerdict::Overflow;
    };
    let Some(ps) = w.p.checked_mul(w.scale) else {
        return CertVerdict::Overflow;
    };
    let Some(ek_lo) = checked_abs_diff(qk_lo, ps) else {
        return CertVerdict::Overflow;
    };
    let Some(ek_hi) = checked_abs_diff(qk_hi, ps) else {
        return CertVerdict::Overflow;
    };
    let e_z = if ek_lo >= ek_hi { ek_lo } else { ek_hi };
    let Some(m_ez) = w.m_bound.checked_mul(e_z) else {
        return CertVerdict::Overflow;
    };
    let Some(margin) = w.scale.checked_sub(m_ez) else {
        return CertVerdict::Overflow;
    };
    if margin <= 0 {
        return CertVerdict::Reject;
    }

    let Some(bd_pow) = checked_pow_i128(w.b_den, exp) else {
        return CertVerdict::Overflow;
    };
    let Some(bn_pow) = checked_pow_i128(w.b_num, exp) else {
        return CertVerdict::Overflow;
    };
    let Some(qa) = w.q.checked_mul(w.a_num) else {
        return CertVerdict::Overflow;
    };
    let Some(qas) = qa.checked_mul(w.scale) else {
        return CertVerdict::Overflow;
    };
    let Some(lhs) = qas.checked_mul(bd_pow) else {
        return CertVerdict::Overflow;
    };
    let Some(ma) = margin.checked_mul(w.a_den) else {
        return CertVerdict::Overflow;
    };
    let Some(rhs) = ma.checked_mul(bn_pow) else {
        return CertVerdict::Overflow;
    };
    if lhs <= rhs {
        CertVerdict::Accept(margin)
    } else {
        CertVerdict::Reject
    }
}

const fn dot3_row_col(a: &[i128; 9], b: &[i128; 9], row: usize, col: usize) -> Option<i128> {
    let base = row * 3;
    let Some(p0) = a[base].checked_mul(b[col]) else {
        return None;
    };
    let Some(p1) = a[base + 1].checked_mul(b[3 + col]) else {
        return None;
    };
    let Some(p2) = a[base + 2].checked_mul(b[6 + col]) else {
        return None;
    };
    let Some(s01) = p0.checked_add(p1) else {
        return None;
    };
    s01.checked_add(p2)
}

/// Checked 3x3 matrix multiplication (row-major).
const fn matmul_3x3(a: &[i128; 9], b: &[i128; 9]) -> Option<[i128; 9]> {
    let mut out = [0i128; 9];
    let mut idx = 0;
    while idx < 9 {
        let Some(val) = dot3_row_col(a, b, idx / 3, idx % 3) else {
            return None;
        };
        out[idx] = val;
        idx += 1;
    }
    Some(out)
}

const fn is_identity_3x3(m: &[i128; 9]) -> bool {
    m[0] == 1
        && m[1] == 0
        && m[2] == 0
        && m[3] == 0
        && m[4] == 1
        && m[5] == 0
        && m[6] == 0
        && m[7] == 0
        && m[8] == 1
}

const fn det2_i128(a: i128, b: i128, c: i128, d: i128) -> Option<i128> {
    let Some(ad) = a.checked_mul(d) else {
        return None;
    };
    let Some(bc) = b.checked_mul(c) else {
        return None;
    };
    ad.checked_sub(bc)
}

const fn checked_neg_i128(x: i128) -> Option<i128> {
    0i128.checked_sub(x)
}

/// Computes the exact classical adjugate (transpose of cofactor matrix) of a
/// row-major 3x3 integer matrix.
#[must_use]
pub const fn adjugate_3x3(r: &[i128; 9]) -> CertVerdict<[i128; 9]> {
    let Some(c00) = det2_i128(r[4], r[5], r[7], r[8]) else {
        return CertVerdict::Overflow;
    };
    let Some(c01_raw) = det2_i128(r[3], r[5], r[6], r[8]) else {
        return CertVerdict::Overflow;
    };
    let Some(c01) = checked_neg_i128(c01_raw) else {
        return CertVerdict::Overflow;
    };
    let Some(c02) = det2_i128(r[3], r[4], r[6], r[7]) else {
        return CertVerdict::Overflow;
    };

    let Some(c10_raw) = det2_i128(r[1], r[2], r[7], r[8]) else {
        return CertVerdict::Overflow;
    };
    let Some(c10) = checked_neg_i128(c10_raw) else {
        return CertVerdict::Overflow;
    };
    let Some(c11) = det2_i128(r[0], r[2], r[6], r[8]) else {
        return CertVerdict::Overflow;
    };
    let Some(c12_raw) = det2_i128(r[0], r[1], r[6], r[7]) else {
        return CertVerdict::Overflow;
    };
    let Some(c12) = checked_neg_i128(c12_raw) else {
        return CertVerdict::Overflow;
    };

    let Some(c20) = det2_i128(r[1], r[2], r[4], r[5]) else {
        return CertVerdict::Overflow;
    };
    let Some(c21_raw) = det2_i128(r[0], r[2], r[3], r[5]) else {
        return CertVerdict::Overflow;
    };
    let Some(c21) = checked_neg_i128(c21_raw) else {
        return CertVerdict::Overflow;
    };
    let Some(c22) = det2_i128(r[0], r[1], r[3], r[4]) else {
        return CertVerdict::Overflow;
    };

    // Adjugate is the transpose of the cofactor matrix.
    CertVerdict::Accept([c00, c10, c20, c01, c11, c21, c02, c12, c22])
}

/// Verified 3x3 adjugate lattice lower bound: every nonzero integer vector
/// `x in Z^3 \ {0}` satisfies `||L x||_inf >= rho`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedLatticeBound3 {
    /// Positive `|det(R)| = |det(L)|`.
    pub abs_det: i128,
    /// Infinity operator norm `max_i sum_j |adj(R)_{ij}|`.
    pub adj_inf_norm: i128,
    /// Certified shortest-vector `l_inf` lower bound `ceil(|det R| / H_J)`.
    pub rho: i128,
}

/// Certifies a 3x3 integer lattice reduction `R = L * T` with unimodular
/// witness `T * V = V * T = I` and returns the adjugate `l_inf` separation
/// lower bound `rho = ceil(|det R| / H_J)`.
///
/// Rejects sublattices (`T * V != I`), mismatched `R != L * T`, singular
/// lattices (`det R == 0`), and margins failing the requested coordinate caps
/// `caps = [M_0, M_1, M_2]` (`rho <= max(M_0, M_1)` or `2 * rho <= M_0 + M_1 + M_2`).
#[must_use]
pub const fn verify_adjugate_lattice_3x3(
    l: &[i128; 9],
    t: &[i128; 9],
    v: &[i128; 9],
    r: &[i128; 9],
    caps: [i128; 3],
) -> CertVerdict<VerifiedLatticeBound3> {
    if caps[0] < 0 || caps[1] < 0 || caps[2] < 0 {
        return CertVerdict::Reject;
    }
    let Some(tv) = matmul_3x3(t, v) else {
        return CertVerdict::Overflow;
    };
    if !is_identity_3x3(&tv) {
        return CertVerdict::Reject;
    }
    let Some(vt) = matmul_3x3(v, t) else {
        return CertVerdict::Overflow;
    };
    if !is_identity_3x3(&vt) {
        return CertVerdict::Reject;
    }
    let Some(lt) = matmul_3x3(l, t) else {
        return CertVerdict::Overflow;
    };
    if lt[0] != r[0]
        || lt[1] != r[1]
        || lt[2] != r[2]
        || lt[3] != r[3]
        || lt[4] != r[4]
        || lt[5] != r[5]
        || lt[6] != r[6]
        || lt[7] != r[7]
        || lt[8] != r[8]
    {
        return CertVerdict::Reject;
    }

    let det = match det3_i128(r) {
        CertVerdict::Accept(val) => val,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    if det == 0 {
        return CertVerdict::Reject;
    }
    let Some(abs_det) = checked_abs(det) else {
        return CertVerdict::Overflow;
    };
    let adj = match adjugate_3x3(r) {
        CertVerdict::Accept(m) => m,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };

    let Some(r0) = row_l1_norm_3(&adj, 0) else {
        return CertVerdict::Overflow;
    };
    let Some(r1) = row_l1_norm_3(&adj, 1) else {
        return CertVerdict::Overflow;
    };
    let Some(r2) = row_l1_norm_3(&adj, 2) else {
        return CertVerdict::Overflow;
    };
    let r01 = if r0 >= r1 { r0 } else { r1 };
    let h_j = if r01 >= r2 { r01 } else { r2 };
    if h_j <= 0 {
        return CertVerdict::Reject;
    }
    // Ceiling division: ceil(abs_det / h_j) = (abs_det + h_j - 1) / h_j.
    let Some(num) = abs_det.checked_add(h_j - 1) else {
        return CertVerdict::Overflow;
    };
    let rho = num / h_j;

    let max_01 = if caps[0] >= caps[1] { caps[0] } else { caps[1] };
    let Some(c01) = caps[0].checked_add(caps[1]) else {
        return CertVerdict::Overflow;
    };
    let Some(cap_sum) = c01.checked_add(caps[2]) else {
        return CertVerdict::Overflow;
    };
    let Some(two_rho) = rho.checked_mul(2) else {
        return CertVerdict::Overflow;
    };
    if rho <= max_01 || two_rho <= cap_sum {
        return CertVerdict::Reject;
    }

    CertVerdict::Accept(VerifiedLatticeBound3 {
        abs_det,
        adj_inf_norm: h_j,
        rho,
    })
}

const fn row_l1_norm_3(m: &[i128; 9], row: usize) -> Option<i128> {
    let Some(a0) = checked_abs(m[row * 3]) else {
        return None;
    };
    let Some(a1) = checked_abs(m[row * 3 + 1]) else {
        return None;
    };
    let Some(a2) = checked_abs(m[row * 3 + 2]) else {
        return None;
    };
    let Some(s01) = a0.checked_add(a1) else {
        return None;
    };
    s01.checked_add(a2)
}

/// Nonnegative remainder in `[0, modulus)` for `modulus > 1`.
const fn rem_euclid_pos(x: i128, modulus: i128) -> i128 {
    let r = x % modulus;
    if r < 0 { r + modulus } else { r }
}

const fn mod_mul_add(acc: i128, x: i128, y: i128, modulus: i128) -> Option<i128> {
    let x_red = rem_euclid_pos(x, modulus);
    let y_red = rem_euclid_pos(y, modulus);
    let Some(prod) = x_red.checked_mul(y_red) else {
        return None;
    };
    let prod_red = rem_euclid_pos(prod, modulus);
    let Some(next) = acc.checked_add(prod_red) else {
        return None;
    };
    Some(rem_euclid_pos(next, modulus))
}

const fn dot3_mod(
    a: &[i128; 9],
    v: &[i128; 9],
    row: usize,
    col: usize,
    modulus: i128,
) -> Option<i128> {
    let base = row * 3;
    let Some(s0) = mod_mul_add(0, a[base], v[col], modulus) else {
        return None;
    };
    let Some(s1) = mod_mul_add(s0, a[base + 1], v[3 + col], modulus) else {
        return None;
    };
    mod_mul_add(s1, a[base + 2], v[6 + col], modulus)
}

/// Verifies a modular right-inverse `(A mod m) * V == I (mod m)` for a 3x3
/// integer matrix `A` and any modulus `m > 1` (primality is not required),
/// certifying `det(A) != 0` over `Z`.
#[must_use]
pub const fn verify_modular_right_inverse_3x3(
    a: &[i128; 9],
    v: &[i128; 9],
    modulus: i128,
) -> CertVerdict<()> {
    if modulus <= 1 {
        return CertVerdict::Reject;
    }
    let mut idx = 0;
    while idx < 9 {
        let row = idx / 3;
        let col = idx % 3;
        let Some(sum) = dot3_mod(a, v, row, col, modulus) else {
            return CertVerdict::Overflow;
        };
        let expected = if row == col { 1 } else { 0 };
        if sum != expected {
            return CertVerdict::Reject;
        }
        idx += 1;
    }
    CertVerdict::Accept(())
}

#[allow(clippy::manual_is_multiple_of)]
const fn ramified_tail_candidate(
    p: u64,
    e: u64,
    a: u64,
    n_start: u64,
    p_pow: u64,
    t: u64,
) -> Option<u64> {
    // k_t = ceil(n_start / p^t); if p | k_t then k_t += 1.
    let mut k_t = (n_start - 1) / p_pow + 1;
    if k_t % p == 0 {
        let Some(next_k) = k_t.checked_add(1) else {
            return None;
        };
        k_t = next_k;
    }
    let Some(n_t) = p_pow.checked_mul(k_t) else {
        return None;
    };
    let Some(an) = a.checked_mul(n_t) else {
        return None;
    };
    let Some(et) = e.checked_mul(t) else {
        return None;
    };
    an.checked_sub(et)
}

/// Exact sparse `(T + 2)`-point minimum of `a * n - e * v_p(n)` over all
/// integers `n >= n_start` for a ramified `p`-adic logarithm tail inside the
/// strict isometry disk `(p - 1) * a > e`.
///
/// Handles the non-monotonicity of `n -> a * n - e * v_p(n)` (for example
/// `p = 2, e = 2, a = 3, n_start = 7`: term 7 has order 21, while term 8 drops
/// to 18) in `O(log_p(n_start))` integer steps with zero floats.
#[must_use]
pub const fn min_ramified_log_tail(p: u64, e: u64, a: u64, n_start: u64) -> CertVerdict<u64> {
    if p < 2 || e == 0 || n_start == 0 {
        return CertVerdict::Reject;
    }
    let Some(pm1_a) = (p - 1).checked_mul(a) else {
        return CertVerdict::Overflow;
    };
    if pm1_a <= e {
        return CertVerdict::Reject;
    }

    let mut min_val = u64::MAX;
    let mut p_pow: u64 = 1;
    let mut t: u64 = 0;
    let mut overflow = false;
    while p_pow <= n_start && !overflow {
        if let Some(val) = ramified_tail_candidate(p, e, a, n_start, p_pow, t) {
            if val < min_val {
                min_val = val;
            }
            if let Some(next_pow) = p_pow.checked_mul(p) {
                p_pow = next_pow;
                t += 1;
            } else {
                overflow = true;
            }
        } else {
            overflow = true;
        }
    }
    if overflow {
        return CertVerdict::Overflow;
    }

    // Final candidate n = p^(T + 1) = p_pow with v_p(n) = t.
    let Some(an) = a.checked_mul(p_pow) else {
        return CertVerdict::Overflow;
    };
    let Some(et) = e.checked_mul(t) else {
        return CertVerdict::Overflow;
    };
    let Some(val) = an.checked_sub(et) else {
        return CertVerdict::Overflow;
    };
    if val < min_val {
        min_val = val;
    }
    CertVerdict::Accept(min_val)
}

/// Validated 3x3 modular-lattice kernel box-exclusion witness:
/// `L(q, r_1, r_2) cap ([-H_0, H_0] x [-H_1, H_1] x [-H_2, H_2]) = {0}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedModularBox3 {
    /// Positive lattice modulus `q == |det(B)| >= 2`.
    pub q: i128,
    /// Dual coordinate bounds `C_j = floor((sum_i H_i * |adj(B)_{ij}|) / q)`.
    pub dual_caps: [i128; 3],
    /// Total integer coefficient vectors `z in prod [-C_j, C_j]` inspected (including `0`).
    pub vectors_checked: u64,
}

const fn add_mod_u128(a: u128, b: u128, m: u128) -> u128 {
    let s = a + b;
    if s >= m { s - m } else { s }
}

/// Exact overflow-free modular multiplication `(a * b) % q` for `0 <= a, b < q`
/// and any `2 <= q <= i128::MAX` (uses `u128` shift-and-add; `2 * (q - 1) < u128::MAX`).
const fn mul_mod_pos_i128(a: i128, b: i128, q: i128) -> u128 {
    let m = q as u128;
    let mut x = rem_euclid_pos(a, q) as u128;
    let mut y = rem_euclid_pos(b, q) as u128;
    let mut acc = 0u128;
    while y != 0 {
        if (y & 1) != 0 {
            acc = add_mod_u128(acc, x, m);
        }
        x = add_mod_u128(x, x, m);
        y >>= 1;
    }
    acc
}

const fn basis_row_in_kernel(basis: &[i128; 9], row: usize, r1: i128, r2: i128, q: i128) -> bool {
    let m = q as u128;
    let base = row * 3;
    let t0 = mul_mod_pos_i128(r1, basis[base], q);
    let t1 = mul_mod_pos_i128(r2, basis[base + 1], q);
    let t2 = rem_euclid_pos(basis[base + 2], q) as u128;
    let lhs = add_mod_u128(t0, t1, m);
    lhs == t2
}

const fn dual_col_l1_bound(adj: &[i128; 9], box_caps: [i128; 3], col: usize) -> Option<i128> {
    let Some(a0) = checked_abs(adj[col]) else {
        return None;
    };
    let Some(a1) = checked_abs(adj[3 + col]) else {
        return None;
    };
    let Some(a2) = checked_abs(adj[6 + col]) else {
        return None;
    };
    let Some(p0) = box_caps[0].checked_mul(a0) else {
        return None;
    };
    let Some(p1) = box_caps[1].checked_mul(a1) else {
        return None;
    };
    let Some(p2) = box_caps[2].checked_mul(a2) else {
        return None;
    };
    let Some(s01) = p0.checked_add(p1) else {
        return None;
    };
    s01.checked_add(p2)
}

const fn vec_mul_basis_coord_escapes(
    z0: i128,
    z1: i128,
    z2: i128,
    basis: &[i128; 9],
    box_caps: [i128; 3],
    col: usize,
) -> CertVerdict<bool> {
    let Some(p0) = z0.checked_mul(basis[col]) else {
        return CertVerdict::Overflow;
    };
    let Some(p1) = z1.checked_mul(basis[3 + col]) else {
        return CertVerdict::Overflow;
    };
    let Some(p2) = z2.checked_mul(basis[6 + col]) else {
        return CertVerdict::Overflow;
    };
    let Some(s01) = p0.checked_add(p1) else {
        return CertVerdict::Overflow;
    };
    let Some(coord) = s01.checked_add(p2) else {
        return CertVerdict::Overflow;
    };
    let Some(abs_c) = checked_abs(coord) else {
        return CertVerdict::Overflow;
    };
    CertVerdict::Accept(abs_c > box_caps[col])
}

#[inline(never)]
const fn vec_mul_basis_escapes(
    z0: i128,
    z1: i128,
    z2: i128,
    basis: &[i128; 9],
    box_caps: [i128; 3],
) -> CertVerdict<bool> {
    match vec_mul_basis_coord_escapes(z0, z1, z2, basis, box_caps, 0) {
        CertVerdict::Accept(true) => return CertVerdict::Accept(true),
        CertVerdict::Accept(false) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    match vec_mul_basis_coord_escapes(z0, z1, z2, basis, box_caps, 1) {
        CertVerdict::Accept(true) => return CertVerdict::Accept(true),
        CertVerdict::Accept(false) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    vec_mul_basis_coord_escapes(z0, z1, z2, basis, box_caps, 2)
}

/// Pure-integer, Gram-Schmidt-free, LLL-trust-free 3x3 modular-lattice box
/// exclusion verifier.
///
/// Verifies that every vector `x = (x_0, x_1, x_2) in Z^3` satisfying
/// `r_1 * x_0 + r_2 * x_1 - x_2 == 0 (mod q)` and `|x_i| <= box_caps[i]` is
/// identically zero (`x == 0`), by checking:
/// 1. Each row of `basis` lies in `L(q, r_1, r_2)` via overflow-free `u128`
///    modular multiplication.
/// 2. `|det(basis)| == q` (proving `Z^3 * basis == L(q, r_1, r_2)`).
/// 3. Dual `L^1` bounds `C_j = floor((sum_i H_i * |adj(basis)_{ij}|) / q)` fit
///    within `max_vectors` (`prod_j (2 C_j + 1) <= max_vectors`).
/// 4. Every nonzero `z in prod_j [-C_j, C_j]` maps via `z * basis` outside
///    `prod_i [-H_i, H_i]`.
#[must_use]
pub const fn verify_modular_lattice_box_3x3(
    q: i128,
    r1: i128,
    r2: i128,
    basis: &[i128; 9],
    box_caps: [i128; 3],
    max_vectors: u64,
) -> CertVerdict<VerifiedModularBox3> {
    if q < 2 || box_caps[0] < 0 || box_caps[1] < 0 || box_caps[2] < 0 {
        return CertVerdict::Reject;
    }
    if !basis_row_in_kernel(basis, 0, r1, r2, q)
        || !basis_row_in_kernel(basis, 1, r1, r2, q)
        || !basis_row_in_kernel(basis, 2, r1, r2, q)
    {
        return CertVerdict::Reject;
    }
    let det = match det3_i128(basis) {
        CertVerdict::Accept(d) => d,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let Some(abs_det) = checked_abs(det) else {
        return CertVerdict::Overflow;
    };
    if abs_det != q {
        return CertVerdict::Reject;
    }
    let adj = match adjugate_3x3(basis) {
        CertVerdict::Accept(a) => a,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let Some(q0) = dual_col_l1_bound(&adj, box_caps, 0) else {
        return CertVerdict::Overflow;
    };
    let Some(q1) = dual_col_l1_bound(&adj, box_caps, 1) else {
        return CertVerdict::Overflow;
    };
    let Some(q2) = dual_col_l1_bound(&adj, box_caps, 2) else {
        return CertVerdict::Overflow;
    };
    let c0 = q0 / q;
    let c1 = q1 / q;
    let c2 = q2 / q;

    let Some(w0_2) = c0.checked_mul(2) else {
        return CertVerdict::Overflow;
    };
    let Some(w0) = w0_2.checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(w1_2) = c1.checked_mul(2) else {
        return CertVerdict::Overflow;
    };
    let Some(w1) = w1_2.checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(w2_2) = c2.checked_mul(2) else {
        return CertVerdict::Overflow;
    };
    let Some(w2) = w2_2.checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(w01) = w0.checked_mul(w1) else {
        return CertVerdict::Overflow;
    };
    let Some(total) = w01.checked_mul(w2) else {
        return CertVerdict::Overflow;
    };
    if total > max_vectors as i128 {
        return CertVerdict::Overflow;
    }

    let Some(w12) = w1.checked_mul(w2) else {
        return CertVerdict::Overflow;
    };
    let mut idx = 0i128;
    let mut status = 0u8;
    while idx < total && status == 0 {
        let z0 = (idx / w12) - c0;
        let rem = idx % w12;
        let z1 = (rem / w2) - c1;
        let z2 = (rem % w2) - c2;
        if z0 != 0 || z1 != 0 || z2 != 0 {
            match vec_mul_basis_escapes(z0, z1, z2, basis, box_caps) {
                CertVerdict::Accept(true) => {}
                CertVerdict::Accept(false) | CertVerdict::Reject => status = 1,
                CertVerdict::Overflow => status = 2,
            }
        }
        idx += 1;
    }
    if status == 1 {
        return CertVerdict::Reject;
    }
    if status == 2 {
        return CertVerdict::Overflow;
    }

    CertVerdict::Accept(VerifiedModularBox3 {
        q,
        dual_caps: [c0, c1, c2],
        vectors_checked: total as u64,
    })
}

/// Verifies the elementary fifth-exponent size reduction for
/// `2^a 3^b +/- 5^c 7^d +/- 11^e = 0` from upper bounds `(a_cap, b_cap, c_cap, d_cap)`
/// to `e <= e_cap` using the four exact strict base-11 inequalities
/// `2^31 < 11^9`, `3^24 < 11^11`, `5^61 < 11^41`, `7^16 < 11^13`.
///
/// Uses non-strict `<=` on the cleared rational upper bounds (`fa_num <= (e_cap + 1) * 744`
/// and `fb_num <= (e_cap + 1) * 30256`), fixing the strict-`<` completeness off-by-one
/// in the reference `fixed_lattice_check.cpp:375`: because each underlying base-11
/// power comparison is strict, `11^e <= 2 max(A, B) < 11^(e_cap + 1)` still implies
/// `e <= e_cap` even when `fa_num` or `fb_num` is an exact multiple of its denominator.
#[must_use]
pub const fn verify_e_power_bound(
    a_cap: u64,
    b_cap: u64,
    c_cap: u64,
    d_cap: u64,
    e_cap: u64,
) -> CertVerdict<()> {
    // 2 A = 2^(a + 1) * 3^b < 11^(9 * (a + 1) / 31 + 11 * b / 24)
    //     = 11^((216 * (a + 1) + 341 * b) / 744).
    let Some(ap1) = (a_cap as u128).checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(t_a) = ap1.checked_mul(216) else {
        return CertVerdict::Overflow;
    };
    let Some(t_b) = (b_cap as u128).checked_mul(341) else {
        return CertVerdict::Overflow;
    };
    let Some(fa_num) = t_a.checked_add(t_b) else {
        return CertVerdict::Overflow;
    };

    // 2 B = 2 * 5^c * 7^d < 11^(9 / 31 + 41 * c / 61 + 13 * d / 16)
    //     = 11^((8784 + 20336 * c + 24583 * d) / 30256).
    let Some(t_c) = (c_cap as u128).checked_mul(20_336) else {
        return CertVerdict::Overflow;
    };
    let Some(t_d) = (d_cap as u128).checked_mul(24_583) else {
        return CertVerdict::Overflow;
    };
    let Some(fb0) = 8_784u128.checked_add(t_c) else {
        return CertVerdict::Overflow;
    };
    let Some(fb_num) = fb0.checked_add(t_d) else {
        return CertVerdict::Overflow;
    };

    let Some(ep1) = (e_cap as u128).checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(rhs_a) = ep1.checked_mul(744) else {
        return CertVerdict::Overflow;
    };
    let Some(rhs_b) = ep1.checked_mul(30_256) else {
        return CertVerdict::Overflow;
    };

    if fa_num <= rhs_a && fb_num <= rhs_b {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

/// Parameters for a normalized principal-unit discrete-logarithm ratio witness
/// in `Z / p^k Z` under the coordinate group law `y * z = y + z + p^s y z (mod p^k)`
///.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrincipalUnitRatioWitnessU256 {
    /// Prime base `p`.
    pub p: u64,
    /// Precision exponent `k >= 1` (`q = p^k`).
    pub k: u32,
    /// Principal-unit valuation `s = v_p(reference_base^t - 1)` (`s >= 2` for `p == 2`, `s >= 1` for odd `p`).
    pub s: u32,
    /// Reference prime/base coprime to `p`.
    pub reference_base: u64,
    /// Exact integer coordinate `(reference_base^t - 1) / p^s` (coprime to `p`).
    pub ref_unit_coord: U256,
    /// Target base coprime to `p`.
    pub target_base: u64,
    /// Exact integer coordinate `(target_base^t - 1) / p^s`.
    pub target_unit_coord: U256,
    /// Claimed discrete-logarithm ratio `ratio < p^k`.
    pub ratio: U256,
}

/// Verified principal-unit group-law ratio witness over `Z / p^k Z`.
///
/// Fields are private so values can only be produced by
/// [`verify_principal_unit_group_ratio_u256`], keeping the prime `p`, precision `k`,
/// valuation `s`, modulus `q = p^k`, shared `reference_base`, `target_base`, and
/// verified `ratio` inseparably bound together.
///
/// NOTE: `verify_principal_unit_group_ratio_u256` certifies ONLY a single modular
/// discrete-logarithm ratio `r (mod p^k)` relative to `reference_base`. The
/// `conditional_pivot_cutoff` is NOT a standalone upper bound on `v_p(x - y)`:
/// callers MUST pass two verified ratios sharing the exact same `(p, k, s, reference_base)`
/// into [`verify_principal_unit_box_cutoff_3x3_u256`] (which binds `reference_base`
/// to the leading coordinate `x_0`, `r1.target_base()` to `x_1`, and
/// `r2.target_base()` to `x_2`, and verifies the matching 3x3 modular-lattice box
/// exclusion) before pruning solutions above the cutoff.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedPrincipalUnitU256 {
    p: u64,
    k: u32,
    s: u32,
    q: U256,
    reference_base: u64,
    target_base: u64,
    ratio: U256,
    conditional_pivot_cutoff: u64,
}

impl VerifiedPrincipalUnitU256 {
    /// Prime base `p`.
    #[must_use]
    pub const fn p(&self) -> u64 {
        self.p
    }

    /// Precision exponent `k >= 1`.
    #[must_use]
    pub const fn k(&self) -> u32 {
        self.k
    }

    /// Principal-unit valuation `s = v_p(reference_base^t - 1)`.
    #[must_use]
    pub const fn s(&self) -> u32 {
        self.s
    }

    /// Modulus `q = p^k`.
    #[must_use]
    pub const fn q(&self) -> U256 {
        self.q
    }

    /// Shared reference base assigned to the leading lattice coordinate `x_0`.
    #[must_use]
    pub const fn reference_base(&self) -> u64 {
        self.reference_base
    }

    /// Target base whose principal-unit discrete-log ratio is certified.
    #[must_use]
    pub const fn target_base(&self) -> u64 {
        self.target_base
    }

    /// Verified discrete-logarithm ratio `r < q` relative to `reference_base`.
    #[must_use]
    pub const fn ratio(&self) -> U256 {
        self.ratio
    }

    /// Conditional pivot cutoff `k + s - 2` (`p == 2`) or `k + s - 1` (`p >= 3`),
    /// valid as a pivot upper bound ONLY after [`verify_principal_unit_box_cutoff_3x3_u256`]
    /// rules out nonzero kernel vectors for the same `(p, k, s, reference_base)`.
    #[must_use]
    pub const fn conditional_pivot_cutoff(&self) -> u64 {
        self.conditional_pivot_cutoff
    }
}

/// Composed principal-unit 3x3 box-exclusion pivot cutoff witness.
///
/// Fields are private so values can only be produced by
/// [`verify_principal_unit_box_cutoff_3x3_u256`], keeping the verified exponent
/// caps `box_caps` inseparably bound to the certified cutoff.
///
/// Certifies that:
/// 1. Both target ratios share the exact same `(p, k, s, q = p^k, reference_base)`.
/// 2. With signed exponent vector `(x_0, x_1, x_2)` bound to
///    `(reference_base, target_bases[0], target_bases[1])`, the modular kernel
///    `x_0 + r_1 x_1 + r_2 x_2 == 0 (mod p^k)` intersects `prod_i [-box_caps[i], box_caps[i]]`
///    only at `(0, 0, 0)`.
/// 3. Consequently, `pivot_bound = k + s - 2` (`p == 2`) or `k + s - 1` (`p >= 3`)
///    is a sound upper bound for nonzero exponent vectors covered by `box_caps`
///    (checked via [`VerifiedPrincipalUnitCutoff3U256::pivot_bound_for`]).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedPrincipalUnitCutoff3U256 {
    p: u64,
    k: u32,
    s: u32,
    q: U256,
    reference_base: u64,
    target_bases: [u64; 2],
    box_caps: [U256; 3],
    pivot_bound: u64,
    box_exclusion: VerifiedModularBox3U256,
}

impl VerifiedPrincipalUnitCutoff3U256 {
    /// Prime base `p`.
    #[must_use]
    pub const fn p(&self) -> u64 {
        self.p
    }

    /// Precision exponent `k`.
    #[must_use]
    pub const fn k(&self) -> u32 {
        self.k
    }

    /// Principal-unit valuation `s`.
    #[must_use]
    pub const fn s(&self) -> u32 {
        self.s
    }

    /// Modulus `q = p^k`.
    #[must_use]
    pub const fn q(&self) -> U256 {
        self.q
    }

    /// Shared reference base bound to leading exponent coordinate `x_0`.
    #[must_use]
    pub const fn reference_base(&self) -> u64 {
        self.reference_base
    }

    /// Target bases bound to exponent coordinates `(x_1, x_2)`.
    #[must_use]
    pub const fn target_bases(&self) -> [u64; 2] {
        self.target_bases
    }

    /// Verified inclusive exponent-magnitude caps `[H_0, H_1, H_2]` over which the
    /// modular kernel exclusion holds.
    #[must_use]
    pub const fn box_caps(&self) -> [U256; 3] {
        self.box_caps
    }

    /// Verified pivot upper bound `k + s - 2` (`p == 2`) or `k + s - 1` (`p >= 3`)
    /// for nonzero exponent vectors within `box_caps`.
    #[must_use]
    pub const fn pivot_bound(&self) -> u64 {
        self.pivot_bound
    }

    /// Underlying verified 3x3 modular-lattice box exclusion summary.
    #[must_use]
    pub const fn box_exclusion(&self) -> VerifiedModularBox3U256 {
        self.box_exclusion
    }

    /// Returns `true` iff `abs_exponents` is a nonzero exponent-magnitude vector
    /// covered by the verified inclusive box `prod_i [0, box_caps[i]]`.
    #[must_use]
    pub const fn covers_nonzero_exponents(&self, abs_exponents: [U256; 3]) -> bool {
        let nonzero = !(abs_exponents[0].is_zero()
            && abs_exponents[1].is_zero()
            && abs_exponents[2].is_zero());
        nonzero
            && abs_exponents[0].cmp_u256(self.box_caps[0]) <= 0
            && abs_exponents[1].cmp_u256(self.box_caps[1]) <= 0
            && abs_exponents[2].cmp_u256(self.box_caps[2]) <= 0
    }

    /// Returns `Some(self.pivot_bound())` iff `abs_exponents` is nonzero and
    /// covered by `self.box_caps()`, or `None` if outside the verified box.
    #[must_use]
    pub const fn pivot_bound_for(&self, abs_exponents: [U256; 3]) -> Option<u64> {
        if self.covers_nonzero_exponents(abs_exponents) {
            Some(self.pivot_bound)
        } else {
            None
        }
    }
}

#[inline(never)]
const fn principal_unit_group_mul_u256(a: U256, b: U256, scale_mod: U256, q: U256) -> U256 {
    let ab = U256::mul_mod(a, b, q);
    let sab = U256::mul_mod(scale_mod, ab, q);
    let sum = U256::add_mod(a, b, q);
    U256::add_mod(sum, sab, q)
}

#[inline(never)]
const fn principal_unit_group_pow_u256(base: U256, exp: U256, scale_mod: U256, q: U256) -> U256 {
    let mut acc = U256::ZERO;
    let mut cur = base;
    let mut bit = 0u32;
    while bit < 256 {
        if exp.bit(bit) {
            acc = principal_unit_group_mul_u256(acc, cur, scale_mod, q);
        }
        cur = principal_unit_group_mul_u256(cur, cur, scale_mod, q);
        bit += 1;
    }
    acc
}

/// Verifies a normalized principal-unit discrete-logarithm ratio in `Z / p^k Z`
/// using the finite coordinate group law `y * z = y + z + p^s y z (mod p^k)`
///, completely eliminating infinite `p`-adic logarithms from online
/// lattice reduction and saving `s` bits of modulus width.
///
/// Checks:
/// 1. `p` is prime, `k >= 1`, `s >= 1` (`s >= 2` for `p == 2`), `t = if p == 2 { 2 } else { p - 1 }`.
/// 2. `q = p^k`, `scale = p^s`, `reference_base^t == 1 + scale * ref_unit_coord` with
///    `ref_unit_coord % p != 0` (proving `v_p(ref^t - 1) == s`).
/// 3. `target_base^t == 1 + scale * target_unit_coord` (proving `v_p(target^t - 1) >= s`).
/// 4. `ratio < q` and `(ref_unit_coord mod q)^{(* ratio)} == target_unit_coord mod q`.
///
/// Returns an unforgeable [`VerifiedPrincipalUnitU256`] witness carrying the
/// `(p, k, s, q, reference_base, target_base, ratio)` binding and the conditional
/// pivot cutoff `k + s - 2` (`p == 2`) or `k + s - 1` (odd `p`), generalizing the
/// hardcoded `k + (p == 2 ? 1: 0)` formula in the `lattice_wide.cpp:163`.
/// Callers MUST combine two verified ratios sharing the exact same `(p, k, s, reference_base)`
/// via [`verify_principal_unit_box_cutoff_3x3_u256`] (binding `reference_base` to
/// leading lattice coordinate `x_0` and the target bases to `x_1, x_2`) before
/// pruning solutions above the cutoff.
#[must_use]
#[allow(clippy::manual_is_multiple_of)]
pub const fn verify_principal_unit_group_ratio_u256(
    w: &PrincipalUnitRatioWitnessU256,
) -> CertVerdict<VerifiedPrincipalUnitU256> {
    if !is_prime_u64(w.p)
        || w.k == 0
        || w.s == 0
        || (w.p == 2 && w.s < 2)
        || w.reference_base <= 1
        || w.target_base <= 1
        || w.reference_base % w.p == 0
        || w.target_base % w.p == 0
    {
        return CertVerdict::Reject;
    }
    if w.ref_unit_coord.mod_small_u64(w.p) == 0 {
        return CertVerdict::Reject;
    }
    let Some(q) = U256::checked_pow_u64(w.p, w.k) else {
        return CertVerdict::Overflow;
    };
    if w.ratio.cmp_u256(q) >= 0 {
        return CertVerdict::Reject;
    }
    let Some(scale) = U256::checked_pow_u64(w.p, w.s) else {
        return CertVerdict::Overflow;
    };
    let t_u64 = if w.p == 2 { 2 } else { w.p - 1 };
    if t_u64 > u32::MAX as u64 {
        return CertVerdict::Overflow;
    }
    let t = t_u64 as u32;

    let Some(ref_pow) = U256::checked_pow_u64(w.reference_base, t) else {
        return CertVerdict::Overflow;
    };
    let Some(ref_scaled) = scale.checked_mul(w.ref_unit_coord) else {
        return CertVerdict::Overflow;
    };
    let Some(ref_check) = ref_scaled.checked_add(U256::ONE) else {
        return CertVerdict::Overflow;
    };
    if !ref_check.eq_u256(ref_pow) {
        return CertVerdict::Reject;
    }

    let Some(tgt_pow) = U256::checked_pow_u64(w.target_base, t) else {
        return CertVerdict::Overflow;
    };
    let Some(tgt_scaled) = scale.checked_mul(w.target_unit_coord) else {
        return CertVerdict::Overflow;
    };
    let Some(tgt_check) = tgt_scaled.checked_add(U256::ONE) else {
        return CertVerdict::Overflow;
    };
    if !tgt_check.eq_u256(tgt_pow) {
        return CertVerdict::Reject;
    }

    let scale_mod = U256::reduce_mod(scale, q);
    let base_mod = U256::reduce_mod(w.ref_unit_coord, q);
    let expected = U256::reduce_mod(w.target_unit_coord, q);
    let got = principal_unit_group_pow_u256(base_mod, w.ratio, scale_mod, q);
    if !got.eq_u256(expected) {
        return CertVerdict::Reject;
    }

    let conditional_pivot_cutoff = (w.k as u64) + (w.s as u64) - (if w.p == 2 { 2 } else { 1 });
    CertVerdict::Accept(VerifiedPrincipalUnitU256 {
        p: w.p,
        k: w.k,
        s: w.s,
        q,
        reference_base: w.reference_base,
        target_base: w.target_base,
        ratio: w.ratio,
        conditional_pivot_cutoff,
    })
}

/// Composes two verified principal-unit ratio witnesses with a 3x3 modular-lattice
/// box exclusion to produce a sound pivot upper bound.
///
/// Rejects unless `r1` and `r2` share the exact same `(p, k, s, q, reference_base)`
/// so mixed-reference ratios can never be combined into the same linear form
/// `x_0 + r_1 x_1 + r_2 x_2 == 0 (mod p^k)`. Binds `reference_base` to signed
/// exponent coordinate `x_0`, `r1.target_base()` to `x_1`, and `r2.target_base()`
/// to `x_2`, then delegates to [`verify_modular_lattice_box_3x3_u256`].
/// `max_vectors` is a work budget that must come from trusted caller policy.
#[must_use]
pub const fn verify_principal_unit_box_cutoff_3x3_u256(
    r1: &VerifiedPrincipalUnitU256,
    r2: &VerifiedPrincipalUnitU256,
    basis_rows: &[S256; 9],
    box_caps: [U256; 3],
    max_vectors: u64,
) -> CertVerdict<VerifiedPrincipalUnitCutoff3U256> {
    if r1.p != r2.p
        || r1.k != r2.k
        || r1.s != r2.s
        || !r1.q.eq_u256(r2.q)
        || r1.reference_base != r2.reference_base
        || r1.conditional_pivot_cutoff != r2.conditional_pivot_cutoff
    {
        return CertVerdict::Reject;
    }
    match verify_modular_lattice_box_3x3_u256(
        r1.q,
        [U256::ONE, r1.ratio, r2.ratio],
        basis_rows,
        box_caps,
        max_vectors,
    ) {
        CertVerdict::Accept(box_exclusion) => {
            CertVerdict::Accept(VerifiedPrincipalUnitCutoff3U256 {
                p: r1.p,
                k: r1.k,
                s: r1.s,
                q: r1.q,
                reference_base: r1.reference_base,
                target_bases: [r1.target_base, r2.target_base],
                box_caps,
                pivot_bound: r1.conditional_pivot_cutoff,
                box_exclusion,
            })
        }
        CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

/// Validated `U256` 3x3 modular-lattice kernel box-exclusion witness:
/// `{ x in Z^3 : c_0 x_0 + c_1 x_1 + c_2 x_2 == 0 (mod q) } cap prod_i [-H_i, H_i] = {0}`
///.
///
/// Fields are private so values can only be produced by
/// [`verify_modular_lattice_box_3x3_u256`], keeping the verified modulus `q >= 2`,
/// primitive kernel coefficients `kernel_coeffs`, and inclusive `box_caps`
/// inseparably bound to the exclusion witness.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedModularBox3U256 {
    q: U256,
    kernel_coeffs: [U256; 3],
    box_caps: [U256; 3],
    dual_caps: [u64; 3],
    vectors_checked: u64,
}

impl VerifiedModularBox3U256 {
    /// Positive lattice modulus `q == |det(B)| >= 2`.
    #[must_use]
    pub const fn q(&self) -> U256 {
        self.q
    }

    /// Verified primitive kernel coefficients `c = [1, c_1, c_2]` (`c_1, c_2 < q`).
    #[must_use]
    pub const fn kernel_coeffs(&self) -> [U256; 3] {
        self.kernel_coeffs
    }

    /// Verified inclusive box caps `[H_0, H_1, H_2]`.
    #[must_use]
    pub const fn box_caps(&self) -> [U256; 3] {
        self.box_caps
    }

    /// Dual coordinate bounds `C_j = floor((sum_i H_i * |adj(B)_{ij}|) / q)`.
    #[must_use]
    pub const fn dual_caps(&self) -> [u64; 3] {
        self.dual_caps
    }

    /// Total integer coefficient vectors `z in prod [-C_j, C_j]` inspected (including `0`).
    #[must_use]
    pub const fn vectors_checked(&self) -> u64 {
        self.vectors_checked
    }

    /// Returns `true` iff `abs_vec` is nonzero and covered by `self.box_caps()`,
    /// meaning `abs_vec` is certified not to lie in `ker(kernel_coeffs) mod q`.
    #[must_use]
    pub const fn excludes_nonzero(&self, abs_vec: [U256; 3]) -> bool {
        let nonzero = !(abs_vec[0].is_zero() && abs_vec[1].is_zero() && abs_vec[2].is_zero());
        nonzero
            && abs_vec[0].cmp_u256(self.box_caps[0]) <= 0
            && abs_vec[1].cmp_u256(self.box_caps[1]) <= 0
            && abs_vec[2].cmp_u256(self.box_caps[2]) <= 0
    }
}

#[inline(never)]
const fn s256_det2(a: S256, b: S256, c: S256, d: S256) -> Option<S256> {
    let Some(ad) = a.checked_mul(d) else {
        return None;
    };
    let Some(bc) = b.checked_mul(c) else {
        return None;
    };
    ad.checked_sub(bc)
}

#[inline(never)]
const fn s256_det3(m: &[S256; 9]) -> Option<S256> {
    let Some(c0) = s256_det2(m[4], m[5], m[7], m[8]) else {
        return None;
    };
    let Some(c1) = s256_det2(m[3], m[5], m[6], m[8]) else {
        return None;
    };
    let Some(c2) = s256_det2(m[3], m[4], m[6], m[7]) else {
        return None;
    };
    let Some(t0) = m[0].checked_mul(c0) else {
        return None;
    };
    let Some(t1) = m[1].checked_mul(c1) else {
        return None;
    };
    let Some(t2) = m[2].checked_mul(c2) else {
        return None;
    };
    let Some(d01) = t0.checked_sub(t1) else {
        return None;
    };
    d01.checked_add(t2)
}

#[inline(never)]
const fn s256_adjugate3(m: &[S256; 9]) -> Option<[S256; 9]> {
    let Some(a00) = s256_det2(m[4], m[5], m[7], m[8]) else {
        return None;
    };
    let Some(a01) = s256_det2(m[2], m[1], m[8], m[7]) else {
        return None;
    };
    let Some(a02) = s256_det2(m[1], m[2], m[4], m[5]) else {
        return None;
    };
    let Some(a10) = s256_det2(m[5], m[3], m[8], m[6]) else {
        return None;
    };
    let Some(a11) = s256_det2(m[0], m[2], m[6], m[8]) else {
        return None;
    };
    let Some(a12) = s256_det2(m[2], m[0], m[5], m[3]) else {
        return None;
    };
    let Some(a20) = s256_det2(m[3], m[4], m[6], m[7]) else {
        return None;
    };
    let Some(a21) = s256_det2(m[1], m[0], m[7], m[6]) else {
        return None;
    };
    let Some(a22) = s256_det2(m[0], m[1], m[3], m[4]) else {
        return None;
    };
    Some([a00, a01, a02, a10, a11, a12, a20, a21, a22])
}

#[inline(never)]
const fn basis_row_in_kernel_u256(basis: &[S256; 9], row: usize, c: [U256; 3], q: U256) -> bool {
    let base = row * 3;
    let t0 = basis[base].mul_mod_u256(c[0], q);
    let t1 = basis[base + 1].mul_mod_u256(c[1], q);
    let t2 = basis[base + 2].mul_mod_u256(c[2], q);
    let s01 = U256::add_mod(t0, t1, q);
    let tot = U256::add_mod(s01, t2, q);
    tot.is_zero()
}

const fn dual_col_l1_u256(adj: &[S256; 9], box_caps: [U256; 3], col: usize) -> Option<U256> {
    let Some(p0) = box_caps[0].checked_mul(adj[col].mag()) else {
        return None;
    };
    let Some(p1) = box_caps[1].checked_mul(adj[3 + col].mag()) else {
        return None;
    };
    let Some(p2) = box_caps[2].checked_mul(adj[6 + col].mag()) else {
        return None;
    };
    let Some(s01) = p0.checked_add(p1) else {
        return None;
    };
    s01.checked_add(p2)
}

#[inline(never)]
const fn shl1_with_bit_u256(x: U256, lo_bit: bool) -> (U256, bool) {
    let carry = (x.0[3] >> 63) != 0;
    let w3 = (x.0[3] << 1) | (x.0[2] >> 63);
    let w2 = (x.0[2] << 1) | (x.0[1] >> 63);
    let w1 = (x.0[1] << 1) | (x.0[0] >> 63);
    let w0 = (x.0[0] << 1) | (if lo_bit { 1 } else { 0 });
    (U256([w0, w1, w2, w3]), carry)
}

/// Computes `2^256 + next_rem - q` assuming `next_rem < q` and `q > 0` without
/// overflowing 256 bits: `(U256::MAX - (q - next_rem)) + 1`.
#[inline(never)]
const fn sub_with_256_borrow_u256(next_rem: U256, q: U256) -> U256 {
    let Some(diff) = q.checked_sub(next_rem) else {
        return U256::ZERO;
    };
    let Some(comp) = U256::MAX.checked_sub(diff) else {
        return U256::ZERO;
    };
    match comp.checked_add(U256::ONE) {
        Some(v) => v,
        None => U256::ZERO,
    }
}

/// Computes `floor(num / q)` in constant `O(256)` bit steps via restoring
/// shift-and-subtract (zero wide division, zero multiplication by `q`, zero
/// extra bits above `256`), returning `Overflow` if the quotient exceeds
/// `max_cap`. Fixes both the `q * (bound + 1)` 257-bit cliff's
/// `lattice_wide.cpp:160` and linear-time work blowup under huge `max_vectors`.
#[inline(never)]
const fn dual_cap_shift_sub(num: U256, q: U256, max_cap: u64) -> CertVerdict<u64> {
    if q.is_zero() {
        return CertVerdict::Reject;
    }
    let mut rem = U256::ZERO;
    let mut quot = 0u64;
    let mut exceeded = false;
    let mut idx = 256u32;
    while idx > 0 && !exceeded {
        idx -= 1;
        let (next_rem, carry) = shl1_with_bit_u256(rem, num.bit(idx));
        let set_bit = if carry {
            rem = sub_with_256_borrow_u256(next_rem, q);
            true
        } else if next_rem.cmp_u256(q) >= 0 {
            rem = match next_rem.checked_sub(q) {
                Some(v) => v,
                None => U256::ZERO,
            };
            true
        } else {
            rem = next_rem;
            false
        };
        if set_bit {
            if idx >= 64 {
                exceeded = true;
            } else {
                quot |= 1u64 << idx;
                if quot > max_cap {
                    exceeded = true;
                }
            }
        }
    }
    if exceeded {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(quot)
    }
}

/// Centers an unsigned mixed-radix offset `offset in [0, 2 * cap]` into
/// `[-cap, +cap]` using `i128` before narrowing to `i64`, avoiding `i64`
/// sign-wrap when `offset >= 2^63` (e.g. `cap = 2^62`, `offset = 2^63`).
#[inline(never)]
const fn center_scan_offset(offset: u64, cap: u64) -> i64 {
    ((offset as i128) - (cap as i128)) as i64
}

const fn vec_mul_basis_coord_escapes_u256(
    z0: i64,
    z1: i64,
    z2: i64,
    basis: &[S256; 9],
    box_caps: [U256; 3],
    col: usize,
) -> CertVerdict<bool> {
    let Some(p0) = basis[col].checked_mul_i64(z0) else {
        return CertVerdict::Overflow;
    };
    let Some(p1) = basis[3 + col].checked_mul_i64(z1) else {
        return CertVerdict::Overflow;
    };
    let Some(p2) = basis[6 + col].checked_mul_i64(z2) else {
        return CertVerdict::Overflow;
    };
    let Some(s01) = p0.checked_add(p1) else {
        return CertVerdict::Overflow;
    };
    let Some(coord) = s01.checked_add(p2) else {
        return CertVerdict::Overflow;
    };
    CertVerdict::Accept(coord.mag().cmp_u256(box_caps[col]) > 0)
}

#[inline(never)]
const fn vec_mul_basis_escapes_u256(
    z0: i64,
    z1: i64,
    z2: i64,
    basis: &[S256; 9],
    box_caps: [U256; 3],
) -> CertVerdict<bool> {
    match vec_mul_basis_coord_escapes_u256(z0, z1, z2, basis, box_caps, 0) {
        CertVerdict::Accept(true) => return CertVerdict::Accept(true),
        CertVerdict::Accept(false) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    match vec_mul_basis_coord_escapes_u256(z0, z1, z2, basis, box_caps, 1) {
        CertVerdict::Accept(true) => return CertVerdict::Accept(true),
        CertVerdict::Accept(false) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    vec_mul_basis_coord_escapes_u256(z0, z1, z2, basis, box_caps, 2)
}

/// Pure-integer, division-free `U256` 3x3 modular-lattice box-exclusion verifier
///.
///
/// Certifies `{ x in Z^3 : c_0 x_0 + c_1 x_1 + c_2 x_2 == 0 (mod q) } cap Box(H) = {0}`
/// for any modulus `q >= 2` up to full 256 bits (`5^110` fits with zero spare bits)
/// and primitive kernel vector `c` with `c[0] == 1` and `c[1], c[2] < q`:
/// 1. Each row of `basis` lies in `ker(c) mod q` via overflow-free `U256::mul_mod`.
/// 2. `|det(basis)| == q` in exact `S256` arithmetic.
/// 3. Dual `L^1` caps `C_j = floor((sum_i H_i |adj_{ij}|) / q)` are computed by
///    constant-time 256-bit restoring shift-and-subtract by `q` (eliminating the
///    `q * (bound + 1)` 257-bit cliff).
/// 4. Every nonzero `z in prod_j [-C_j, C_j]` (within `max_vectors`, which must
///    come from trusted caller policy) maps via `z * basis` outside `Box(H)`.
#[must_use]
pub const fn verify_modular_lattice_box_3x3_u256(
    q: U256,
    c: [U256; 3],
    basis: &[S256; 9],
    box_caps: [U256; 3],
    max_vectors: u64,
) -> CertVerdict<VerifiedModularBox3U256> {
    if q.cmp_u256(U256::from_u64(2)) < 0
        || !c[0].eq_u256(U256::ONE)
        || c[1].cmp_u256(q) >= 0
        || c[2].cmp_u256(q) >= 0
    {
        return CertVerdict::Reject;
    }
    if !basis_row_in_kernel_u256(basis, 0, c, q)
        || !basis_row_in_kernel_u256(basis, 1, c, q)
        || !basis_row_in_kernel_u256(basis, 2, c, q)
    {
        return CertVerdict::Reject;
    }
    let Some(det) = s256_det3(basis) else {
        return CertVerdict::Overflow;
    };
    if !det.mag().eq_u256(q) {
        return CertVerdict::Reject;
    }
    let Some(adj) = s256_adjugate3(basis) else {
        return CertVerdict::Overflow;
    };
    let Some(num0) = dual_col_l1_u256(&adj, box_caps, 0) else {
        return CertVerdict::Overflow;
    };
    let Some(num1) = dual_col_l1_u256(&adj, box_caps, 1) else {
        return CertVerdict::Overflow;
    };
    let Some(num2) = dual_col_l1_u256(&adj, box_caps, 2) else {
        return CertVerdict::Overflow;
    };

    let cap_limit = if max_vectors == 0 {
        return CertVerdict::Overflow;
    } else {
        (max_vectors - 1) / 2
    };
    let c0 = match dual_cap_shift_sub(num0, q, cap_limit) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let c1 = match dual_cap_shift_sub(num1, q, cap_limit) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let c2 = match dual_cap_shift_sub(num2, q, cap_limit) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };

    let Some(w0_2) = c0.checked_mul(2) else {
        return CertVerdict::Overflow;
    };
    let Some(w0) = w0_2.checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(w1_2) = c1.checked_mul(2) else {
        return CertVerdict::Overflow;
    };
    let Some(w1) = w1_2.checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(w2_2) = c2.checked_mul(2) else {
        return CertVerdict::Overflow;
    };
    let Some(w2) = w2_2.checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(w12) = w1.checked_mul(w2) else {
        return CertVerdict::Overflow;
    };
    let Some(total) = w0.checked_mul(w12) else {
        return CertVerdict::Overflow;
    };
    if total > max_vectors || c0 > i64::MAX as u64 || c1 > i64::MAX as u64 || c2 > i64::MAX as u64 {
        return CertVerdict::Overflow;
    }

    let mut idx = 0u64;
    let mut status = 0u8;
    while idx < total && status == 0 {
        let z0 = center_scan_offset(idx / w12, c0);
        let rem = idx % w12;
        let z1 = center_scan_offset(rem / w2, c1);
        let z2 = center_scan_offset(rem % w2, c2);
        if z0 != 0 || z1 != 0 || z2 != 0 {
            match vec_mul_basis_escapes_u256(z0, z1, z2, basis, box_caps) {
                CertVerdict::Accept(true) => {}
                CertVerdict::Accept(false) | CertVerdict::Reject => status = 1,
                CertVerdict::Overflow => status = 2,
            }
        }
        idx += 1;
    }
    if status == 1 {
        return CertVerdict::Reject;
    }
    if status == 2 {
        return CertVerdict::Overflow;
    }
    CertVerdict::Accept(VerifiedModularBox3U256 {
        q,
        kernel_coeffs: c,
        box_caps,
        dual_caps: [c0, c1, c2],
        vectors_checked: total,
    })
}

/// Verifies the elementary sixth-exponent size reduction for
/// `2^a 3^b 5^c +/- 7^d 11^e +/- 13^f = 0` from upper bounds `(a_cap..e_cap)`
/// to `f <= f_cap` using the five exact strict base-13 inequalities
/// `2^37 < 13^10`, `3^7 < 13^3`, `5^43 < 13^27`, `7^25 < 13^19`, `11^31 < 13^29`
///.
///
/// Uses factored separate LCM denominators `11_137 = 37 * 7 * 43` and
/// `28_675 = 37 * 25 * 31` with non-strict `<=` (matching `verify_e_power_bound`).
#[must_use]
pub const fn verify_f_power_bound_6prime(
    a_cap: u64,
    b_cap: u64,
    c_cap: u64,
    d_cap: u64,
    e_cap: u64,
    f_cap: u64,
) -> CertVerdict<()> {
    // 2 A = 2^(a + 1) * 3^b * 5^c < 13^(10 (a + 1)/37 + 3 b / 7 + 27 c / 43)
    //     = 13^((3010 (a + 1) + 4773 b + 6993 c) / 11137).
    let Some(ap1) = (a_cap as u128).checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(ta) = ap1.checked_mul(3_010) else {
        return CertVerdict::Overflow;
    };
    let Some(tb) = (b_cap as u128).checked_mul(4_773) else {
        return CertVerdict::Overflow;
    };
    let Some(tc) = (c_cap as u128).checked_mul(6_993) else {
        return CertVerdict::Overflow;
    };
    let Some(fa0) = ta.checked_add(tb) else {
        return CertVerdict::Overflow;
    };
    let Some(fa_num) = fa0.checked_add(tc) else {
        return CertVerdict::Overflow;
    };

    // 2 B = 2 * 7^d * 11^e < 13^(10/37 + 19 d / 25 + 29 e / 31)
    //     = 13^((7750 + 21793 d + 26825 e) / 28675).
    let Some(td) = (d_cap as u128).checked_mul(21_793) else {
        return CertVerdict::Overflow;
    };
    let Some(te) = (e_cap as u128).checked_mul(26_825) else {
        return CertVerdict::Overflow;
    };
    let Some(fb0) = 7_750u128.checked_add(td) else {
        return CertVerdict::Overflow;
    };
    let Some(fb_num) = fb0.checked_add(te) else {
        return CertVerdict::Overflow;
    };

    let Some(fp1) = (f_cap as u128).checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(rhs_a) = fp1.checked_mul(11_137) else {
        return CertVerdict::Overflow;
    };
    let Some(rhs_b) = fp1.checked_mul(28_675) else {
        return CertVerdict::Overflow;
    };
    if fa_num <= rhs_a && fb_num <= rhs_b {
        CertVerdict::Accept(())
    } else {
        CertVerdict::Reject
    }
}

/// Witness for a normalized `U384` principal-unit discrete-logarithm ratio
/// `target_base^t == (reference_base^t)^ratio (mod p^(k + s))` in the coordinate
/// group `y * z = y + z + p^s y z (mod p^k)` ( H2a, upgraded to `U384` for
/// the `M < 10^30` five-prime S-unit ceiling).
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct PrincipalUnitRatioWitnessU384 {
    /// Prime modulus `p` (`p == 2` requires `s >= 2`; odd prime `p` requires `s >= 1`).
    pub p: u64,
    /// Quotient precision `k >= 1` (`q = p^k` fits in `U384`).
    pub k: u32,
    /// Uniform principal-unit depth `s` (`v_p(reference_base^t - 1) == s`,
    /// `v_p(target_base^t - 1) >= s`).
    pub s: u32,
    /// Positive integer reference base `> 1`, coprime to `p`.
    pub reference_base: u64,
    /// Positive integer target base `> 1`, coprime to `p`.
    pub target_base: u64,
    /// Exact normalized coordinate `(reference_base^t - 1) / p^s` (must satisfy `mod p != 0`).
    pub ref_unit_coord: U384,
    /// Exact normalized coordinate `(target_base^t - 1) / p^s`.
    pub target_unit_coord: U384,
    /// Candidate discrete-log ratio `0 <= ratio < p^k`.
    pub ratio: U384,
}

/// Unforgeable verified `U384` principal-unit discrete-log ratio witness.
///
/// Certifies ONLY a single modular discrete-logarithm ratio `ratio < p^k`
/// relative to `reference_base` in `Z / p^k Z`. Its internal cutoff `k + s - 2`
/// (`p == 2`) or `k + s - 1` (odd `p`) is intentionally kept private and is NOT
/// exposed directly: callers MUST compose two verified ratios sharing the exact
/// same `(p, k, s, reference_base)` through
/// [`verify_principal_unit_box_cutoff_3x3_u384`] and query
/// [`VerifiedPrincipalUnitCutoff3U384::pivot_bound_for`] so the pivot bound can
/// only be retrieved after verifying 3x3 modular-lattice box exclusion.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedPrincipalUnitU384 {
    p: u64,
    k: u32,
    s: u32,
    q: U384,
    reference_base: u64,
    target_base: u64,
    ratio: U384,
    conditional_pivot_cutoff: u64,
}

impl VerifiedPrincipalUnitU384 {
    /// Prime `p`.
    #[must_use]
    pub const fn p(&self) -> u64 {
        self.p
    }

    /// Quotient precision `k >= 1`.
    #[must_use]
    pub const fn k(&self) -> u32 {
        self.k
    }

    /// Principal-unit depth `s`.
    #[must_use]
    pub const fn s(&self) -> u32 {
        self.s
    }

    /// Verified modulus `q = p^k`.
    #[must_use]
    pub const fn q(&self) -> U384 {
        self.q
    }

    /// Reference base bound to coordinate `x_0`.
    #[must_use]
    pub const fn reference_base(&self) -> u64 {
        self.reference_base
    }

    /// Target base bound to this ratio.
    #[must_use]
    pub const fn target_base(&self) -> u64 {
        self.target_base
    }

    /// Verified ratio `0 <= ratio < p^k`.
    #[must_use]
    pub const fn ratio(&self) -> U384 {
        self.ratio
    }
}

/// Validated `U384` 3x3 modular-lattice kernel box-exclusion witness:
/// `{ x in Z^3 : c_0 x_0 + c_1 x_1 + c_2 x_2 == 0 (mod q) } cap prod_i [-H_i, H_i] = {0}`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedModularBox3U384 {
    q: U384,
    kernel_coeffs: [U384; 3],
    box_caps: [U384; 3],
    dual_caps: [u64; 3],
    vectors_checked: u64,
}

impl VerifiedModularBox3U384 {
    /// Positive lattice modulus `q == |det(B)| >= 2`.
    #[must_use]
    pub const fn q(&self) -> U384 {
        self.q
    }

    /// Verified primitive kernel coefficients `c = [1, c_1, c_2]` (`c_1, c_2 < q`).
    #[must_use]
    pub const fn kernel_coeffs(&self) -> [U384; 3] {
        self.kernel_coeffs
    }

    /// Verified inclusive box caps `[H_0, H_1, H_2]`.
    #[must_use]
    pub const fn box_caps(&self) -> [U384; 3] {
        self.box_caps
    }

    /// Dual coordinate bounds `C_j = floor((sum_i H_i * |adj(B)_{ij}|) / q)`.
    #[must_use]
    pub const fn dual_caps(&self) -> [u64; 3] {
        self.dual_caps
    }

    /// Total integer coefficient vectors `z in prod [-C_j, C_j]` inspected (including `0`).
    #[must_use]
    pub const fn vectors_checked(&self) -> u64 {
        self.vectors_checked
    }

    /// Returns `true` iff `abs_vec` is nonzero and covered by `self.box_caps()`.
    #[must_use]
    pub const fn excludes_nonzero(&self, abs_vec: [U384; 3]) -> bool {
        let nonzero = !(abs_vec[0].is_zero() && abs_vec[1].is_zero() && abs_vec[2].is_zero());
        nonzero
            && abs_vec[0].cmp_u384(self.box_caps[0]) <= 0
            && abs_vec[1].cmp_u384(self.box_caps[1]) <= 0
            && abs_vec[2].cmp_u384(self.box_caps[2]) <= 0
    }
}

/// Composed `U384` principal-unit 3x3 lattice box cutoff witness.
///
/// For any nonzero signed integer exponent vector `(x_0, x_1, x_2)` whose coordinate
/// magnitudes `abs_exponents = [|x_0|, |x_1|, |x_2|]` lie within `box_caps`, define
/// the rational power product
/// `R = reference_base^{x_0} * target_bases[0]^{x_1} * target_bases[1]^{x_2}`.
///
/// Excluding `x_0 + r_1 x_1 + r_2 x_2 == 0 (mod p^k)` on `box_caps \ {0}` certifies
/// `v_p(R^t - 1) <= k + s - 1` (where `t = 2` for `p == 2`, `t = p - 1` for odd `p`).
/// Consequently, for every sign `sigma in {+1, -1}`:
/// - For odd `p`, `v_p(R - sigma) <= v_p(R^{p - 1} - 1) <= k + s - 1`.
/// - For `p == 2`, squaring (`t = 2`) yields `R^2 - 1 = (R - 1)(R + 1)`; for odd `R`,
///   `min(v_2(R - 1), v_2(R + 1)) = 1`, so for both signs `sigma in {+1, -1}`,
///   `v_2(R - sigma) <= v_2(R^2 - 1) - 1 <= k + s - 2`.
///
/// Query the certified bound through [`VerifiedPrincipalUnitCutoff3U384::pivot_bound_for`].
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedPrincipalUnitCutoff3U384 {
    p: u64,
    k: u32,
    s: u32,
    q: U384,
    reference_base: u64,
    target_bases: [u64; 2],
    box_caps: [U384; 3],
    pivot_bound: u64,
    box_exclusion: VerifiedModularBox3U384,
}

impl VerifiedPrincipalUnitCutoff3U384 {
    /// Prime `p`.
    #[must_use]
    pub const fn p(&self) -> u64 {
        self.p
    }

    /// Quotient precision `k`.
    #[must_use]
    pub const fn k(&self) -> u32 {
        self.k
    }

    /// Principal-unit depth `s`.
    #[must_use]
    pub const fn s(&self) -> u32 {
        self.s
    }

    /// Verified modulus `q = p^k`.
    #[must_use]
    pub const fn q(&self) -> U384 {
        self.q
    }

    /// Reference base bound to coordinate `x_0`.
    #[must_use]
    pub const fn reference_base(&self) -> u64 {
        self.reference_base
    }

    /// Target bases bound to coordinates `[x_1, x_2]`.
    #[must_use]
    pub const fn target_bases(&self) -> [u64; 2] {
        self.target_bases
    }

    /// Verified inclusive box caps `[H_0, H_1, H_2]`.
    #[must_use]
    pub const fn box_caps(&self) -> [U384; 3] {
        self.box_caps
    }

    /// Underlying 3x3 modular-lattice box-exclusion witness.
    #[must_use]
    pub const fn box_exclusion(&self) -> VerifiedModularBox3U384 {
        self.box_exclusion
    }

    /// Returns `true` iff `abs_exponents` is nonzero and covered by `self.box_caps()`.
    #[must_use]
    pub const fn covers_nonzero_exponents(&self, abs_exponents: [U384; 3]) -> bool {
        self.box_exclusion.excludes_nonzero(abs_exponents)
    }

    /// Returns `Some(pivot_bound)` iff `abs_exponents = [|x_0|, |x_1|, |x_2|]` is nonzero
    /// and covered by `self.box_caps()`.
    ///
    /// For `R = reference_base^{x_0} * target_bases[0]^{x_1} * target_bases[1]^{x_2}` and
    /// `sigma in {+1, -1}`, the returned bound certifies `v_p(R - sigma) <= pivot_bound`,
    /// where `pivot_bound = k + s - 1` for odd `p` and `pivot_bound = k + s - 2` for `p == 2`
    /// (since `min(v_2(R - 1), v_2(R + 1)) = 1` implies `v_2(R - sigma) <= v_2(R^2 - 1) - 1`).
    #[must_use]
    pub const fn pivot_bound_for(&self, abs_exponents: [U384; 3]) -> Option<u64> {
        if self.covers_nonzero_exponents(abs_exponents) {
            Some(self.pivot_bound)
        } else {
            None
        }
    }
}

#[inline(never)]
const fn principal_unit_group_mul_u384(a: U384, b: U384, scale_mod: U384, q: U384) -> U384 {
    let ab = U384::mul_mod(a, b, q);
    let sab = U384::mul_mod(scale_mod, ab, q);
    let sum = U384::add_mod(a, b, q);
    U384::add_mod(sum, sab, q)
}

#[inline(never)]
const fn principal_unit_group_pow_u384(base: U384, exp: U384, scale_mod: U384, q: U384) -> U384 {
    let mut acc = U384::ZERO;
    let mut cur = base;
    let mut bit = 0u32;
    while bit < 384 {
        if exp.bit(bit) {
            acc = principal_unit_group_mul_u384(acc, cur, scale_mod, q);
        }
        cur = principal_unit_group_mul_u384(cur, cur, scale_mod, q);
        bit += 1;
    }
    acc
}

/// Verifies a normalized `U384` principal-unit discrete-logarithm ratio in `Z / p^k Z`
/// using the finite coordinate group law `y * z = y + z + p^s y z (mod p^k)`.
///
/// Mirrors [`verify_principal_unit_group_ratio_u256`] at 384-bit width so's
/// `M < 10^30` (`M^3 ~ 2^299`) reduction stage runs without wide division or floats.
///
/// Intermediate width contract: `q = p^k`, `p^s`, `reference_base^t`, and `target_base^t`
/// (where `t = 2` for `p == 2` and `t = p - 1` for odd `p`) must fit in `U384`; the
/// verifier returns `CertVerdict::Overflow` whenever any of these exact powers exceeds
/// 384 bits (even if the normalized coordinates `(base^t - 1) / p^s` fit in `U384`).
#[must_use]
#[allow(clippy::manual_is_multiple_of)]
pub fn verify_principal_unit_group_ratio_u384(
    w: &PrincipalUnitRatioWitnessU384,
) -> CertVerdict<VerifiedPrincipalUnitU384> {
    if !is_prime_u64(w.p)
        || w.k == 0
        || w.s == 0
        || (w.p == 2 && w.s < 2)
        || w.reference_base <= 1
        || w.target_base <= 1
        || w.reference_base % w.p == 0
        || w.target_base % w.p == 0
    {
        return CertVerdict::Reject;
    }
    if w.ref_unit_coord.mod_small_u64(w.p) == 0 {
        return CertVerdict::Reject;
    }
    let Some(q) = U384::checked_pow_u64(w.p, w.k) else {
        return CertVerdict::Overflow;
    };
    if w.ratio.cmp_u384(q) >= 0 {
        return CertVerdict::Reject;
    }
    let Some(scale) = U384::checked_pow_u64(w.p, w.s) else {
        return CertVerdict::Overflow;
    };
    let t_u64 = if w.p == 2 { 2 } else { w.p - 1 };
    if t_u64 > u32::MAX as u64 {
        return CertVerdict::Overflow;
    }
    let t = t_u64 as u32;

    let Some(ref_pow) = U384::checked_pow_u64(w.reference_base, t) else {
        return CertVerdict::Overflow;
    };
    let Some(ref_scaled) = scale.checked_mul(w.ref_unit_coord) else {
        return CertVerdict::Overflow;
    };
    let Some(ref_check) = ref_scaled.checked_add(U384::ONE) else {
        return CertVerdict::Overflow;
    };
    if !ref_check.eq_u384(ref_pow) {
        return CertVerdict::Reject;
    }

    let Some(tgt_pow) = U384::checked_pow_u64(w.target_base, t) else {
        return CertVerdict::Overflow;
    };
    let Some(tgt_scaled) = scale.checked_mul(w.target_unit_coord) else {
        return CertVerdict::Overflow;
    };
    let Some(tgt_check) = tgt_scaled.checked_add(U384::ONE) else {
        return CertVerdict::Overflow;
    };
    if !tgt_check.eq_u384(tgt_pow) {
        return CertVerdict::Reject;
    }

    let scale_mod = U384::reduce_mod(scale, q);
    let base_mod = U384::reduce_mod(w.ref_unit_coord, q);
    let expected = U384::reduce_mod(w.target_unit_coord, q);
    let got = principal_unit_group_pow_u384(base_mod, w.ratio, scale_mod, q);
    if !got.eq_u384(expected) {
        return CertVerdict::Reject;
    }

    let conditional_pivot_cutoff = (w.k as u64) + (w.s as u64) - (if w.p == 2 { 2 } else { 1 });
    CertVerdict::Accept(VerifiedPrincipalUnitU384 {
        p: w.p,
        k: w.k,
        s: w.s,
        q,
        reference_base: w.reference_base,
        target_base: w.target_base,
        ratio: w.ratio,
        conditional_pivot_cutoff,
    })
}

#[inline(never)]
const fn s384_det2(a: S384, b: S384, c: S384, d: S384) -> Option<S384> {
    let Some(ad) = a.checked_mul(d) else {
        return None;
    };
    let Some(bc) = b.checked_mul(c) else {
        return None;
    };
    ad.checked_sub(bc)
}

#[inline(never)]
const fn s384_det3(m: &[S384; 9]) -> Option<S384> {
    let Some(c0) = s384_det2(m[4], m[5], m[7], m[8]) else {
        return None;
    };
    let Some(c1) = s384_det2(m[3], m[5], m[6], m[8]) else {
        return None;
    };
    let Some(c2) = s384_det2(m[3], m[4], m[6], m[7]) else {
        return None;
    };
    let Some(t0) = m[0].checked_mul(c0) else {
        return None;
    };
    let Some(t1) = m[1].checked_mul(c1) else {
        return None;
    };
    let Some(t2) = m[2].checked_mul(c2) else {
        return None;
    };
    let Some(d01) = t0.checked_sub(t1) else {
        return None;
    };
    d01.checked_add(t2)
}

#[inline(never)]
const fn s384_adjugate3(m: &[S384; 9]) -> Option<[S384; 9]> {
    let Some(a00) = s384_det2(m[4], m[5], m[7], m[8]) else {
        return None;
    };
    let Some(a01) = s384_det2(m[2], m[1], m[8], m[7]) else {
        return None;
    };
    let Some(a02) = s384_det2(m[1], m[2], m[4], m[5]) else {
        return None;
    };
    let Some(a10) = s384_det2(m[5], m[3], m[8], m[6]) else {
        return None;
    };
    let Some(a11) = s384_det2(m[0], m[2], m[6], m[8]) else {
        return None;
    };
    let Some(a12) = s384_det2(m[2], m[0], m[5], m[3]) else {
        return None;
    };
    let Some(a20) = s384_det2(m[3], m[4], m[6], m[7]) else {
        return None;
    };
    let Some(a21) = s384_det2(m[1], m[0], m[7], m[6]) else {
        return None;
    };
    let Some(a22) = s384_det2(m[0], m[1], m[3], m[4]) else {
        return None;
    };
    Some([a00, a01, a02, a10, a11, a12, a20, a21, a22])
}

#[inline(never)]
const fn basis_row_in_kernel_u384(basis: &[S384; 9], row: usize, c: [U384; 3], q: U384) -> bool {
    let base = row * 3;
    let t0 = basis[base].mul_mod_u384(c[0], q);
    let t1 = basis[base + 1].mul_mod_u384(c[1], q);
    let t2 = basis[base + 2].mul_mod_u384(c[2], q);
    let s01 = U384::add_mod(t0, t1, q);
    let tot = U384::add_mod(s01, t2, q);
    tot.is_zero()
}

#[inline(never)]
const fn dual_col_l1_u384(adj: &[S384; 9], box_caps: [U384; 3], col: usize) -> Option<U384> {
    let Some(p0) = box_caps[0].checked_mul(adj[col].mag()) else {
        return None;
    };
    let Some(p1) = box_caps[1].checked_mul(adj[3 + col].mag()) else {
        return None;
    };
    let Some(p2) = box_caps[2].checked_mul(adj[6 + col].mag()) else {
        return None;
    };
    let Some(s01) = p0.checked_add(p1) else {
        return None;
    };
    s01.checked_add(p2)
}

#[inline(never)]
const fn shl1_with_bit_u384(x: U384, lo_bit: bool) -> (U384, bool) {
    let carry = (x.0[5] >> 63) != 0;
    let w5 = (x.0[5] << 1) | (x.0[4] >> 63);
    let w4 = (x.0[4] << 1) | (x.0[3] >> 63);
    let w3 = (x.0[3] << 1) | (x.0[2] >> 63);
    let w2 = (x.0[2] << 1) | (x.0[1] >> 63);
    let w1 = (x.0[1] << 1) | (x.0[0] >> 63);
    let w0 = (x.0[0] << 1) | (if lo_bit { 1 } else { 0 });
    (U384([w0, w1, w2, w3, w4, w5]), carry)
}

#[inline(never)]
const fn sub_with_384_borrow_u384(next_rem: U384, q: U384) -> U384 {
    let Some(diff) = q.checked_sub(next_rem) else {
        return U384::ZERO;
    };
    let Some(comp) = U384::MAX.checked_sub(diff) else {
        return U384::ZERO;
    };
    match comp.checked_add(U384::ONE) {
        Some(v) => v,
        None => U384::ZERO,
    }
}

#[inline(never)]
const fn dual_cap_shift_sub_u384(num: U384, q: U384, max_cap: u64) -> CertVerdict<u64> {
    if q.is_zero() {
        return CertVerdict::Reject;
    }
    let mut rem = U384::ZERO;
    let mut quot = 0u64;
    let mut exceeded = false;
    let mut idx = 384u32;
    while idx > 0 && !exceeded {
        idx -= 1;
        let (next_rem, carry) = shl1_with_bit_u384(rem, num.bit(idx));
        let set_bit = if carry {
            rem = sub_with_384_borrow_u384(next_rem, q);
            true
        } else if next_rem.cmp_u384(q) >= 0 {
            rem = match next_rem.checked_sub(q) {
                Some(v) => v,
                None => U384::ZERO,
            };
            true
        } else {
            rem = next_rem;
            false
        };
        if set_bit {
            if idx >= 64 {
                exceeded = true;
            } else {
                quot |= 1u64 << idx;
                if quot > max_cap {
                    exceeded = true;
                }
            }
        }
    }
    if exceeded {
        CertVerdict::Overflow
    } else {
        CertVerdict::Accept(quot)
    }
}

#[inline(never)]
const fn vec_mul_basis_coord_escapes_u384(
    z0: i64,
    z1: i64,
    z2: i64,
    basis: &[S384; 9],
    box_caps: [U384; 3],
    col: usize,
) -> CertVerdict<bool> {
    let Some(p0) = basis[col].checked_mul_i64(z0) else {
        return CertVerdict::Overflow;
    };
    let Some(p1) = basis[3 + col].checked_mul_i64(z1) else {
        return CertVerdict::Overflow;
    };
    let Some(p2) = basis[6 + col].checked_mul_i64(z2) else {
        return CertVerdict::Overflow;
    };
    let Some(s01) = p0.checked_add(p1) else {
        return CertVerdict::Overflow;
    };
    let Some(coord) = s01.checked_add(p2) else {
        return CertVerdict::Overflow;
    };
    CertVerdict::Accept(coord.mag().cmp_u384(box_caps[col]) > 0)
}

#[inline(never)]
const fn vec_mul_basis_escapes_u384(
    z0: i64,
    z1: i64,
    z2: i64,
    basis: &[S384; 9],
    box_caps: [U384; 3],
) -> CertVerdict<bool> {
    match vec_mul_basis_coord_escapes_u384(z0, z1, z2, basis, box_caps, 0) {
        CertVerdict::Accept(true) => return CertVerdict::Accept(true),
        CertVerdict::Accept(false) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    match vec_mul_basis_coord_escapes_u384(z0, z1, z2, basis, box_caps, 1) {
        CertVerdict::Accept(true) => return CertVerdict::Accept(true),
        CertVerdict::Accept(false) => {}
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }
    vec_mul_basis_coord_escapes_u384(z0, z1, z2, basis, box_caps, 2)
}

/// Pure-integer, wide-division-free `U384` 3x3 modular-lattice box-exclusion verifier.
///
/// Certifies `{ x in Z^3 : c_0 x_0 + c_1 x_1 + c_2 x_2 == 0 (mod q) } cap Box(H) = {0}`
/// for any modulus `q >= 2` representable in `U384` (covering the `M < 10^30`,
/// `q ~ M^3 = 10^90 ~ 2^299` regime with ~85 bits of headroom).
///
/// Intermediate width contract: `det(basis)`, every entry of `adj(basis)`, each
/// dual `L^1` numerator `sum_i box_caps[i] * |adj(basis)_{ij}|`, and each scanned
/// coordinate `(z * basis)_col` are evaluated in checked 384-bit width (`S384`/`U384`);
/// the verifier returns `CertVerdict::Overflow` whenever any intermediate exceeds 384 bits
/// (even if the exact quotient `floor(num_j / q)` would fit in `u64`).
///
/// `max_vectors` bounds the total dual-box integer vectors scanned and MUST be a
/// practical work limit supplied by trusted caller policy (never forwarded unchecked
/// from untrusted witnesses, because an adversarial basis can trigger up to
/// `max_vectors` iterations before finishing).
#[must_use]
pub fn verify_modular_lattice_box_3x3_u384(
    q: U384,
    c: [U384; 3],
    basis: &[S384; 9],
    box_caps: [U384; 3],
    max_vectors: u64,
) -> CertVerdict<VerifiedModularBox3U384> {
    if q.cmp_u384(U384::from_u64(2)) < 0
        || !c[0].eq_u384(U384::ONE)
        || c[1].cmp_u384(q) >= 0
        || c[2].cmp_u384(q) >= 0
    {
        return CertVerdict::Reject;
    }
    if !basis_row_in_kernel_u384(basis, 0, c, q)
        || !basis_row_in_kernel_u384(basis, 1, c, q)
        || !basis_row_in_kernel_u384(basis, 2, c, q)
    {
        return CertVerdict::Reject;
    }
    let Some(det) = s384_det3(basis) else {
        return CertVerdict::Overflow;
    };
    if !det.mag().eq_u384(q) {
        return CertVerdict::Reject;
    }
    let Some(adj) = s384_adjugate3(basis) else {
        return CertVerdict::Overflow;
    };
    let Some(num0) = dual_col_l1_u384(&adj, box_caps, 0) else {
        return CertVerdict::Overflow;
    };
    let Some(num1) = dual_col_l1_u384(&adj, box_caps, 1) else {
        return CertVerdict::Overflow;
    };
    let Some(num2) = dual_col_l1_u384(&adj, box_caps, 2) else {
        return CertVerdict::Overflow;
    };

    let cap_limit = if max_vectors == 0 {
        return CertVerdict::Overflow;
    } else {
        (max_vectors - 1) / 2
    };
    let c0 = match dual_cap_shift_sub_u384(num0, q, cap_limit) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let c1 = match dual_cap_shift_sub_u384(num1, q, cap_limit) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };
    let c2 = match dual_cap_shift_sub_u384(num2, q, cap_limit) {
        CertVerdict::Accept(v) => v,
        CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    };

    let Some(w0_2) = c0.checked_mul(2) else {
        return CertVerdict::Overflow;
    };
    let Some(w0) = w0_2.checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(w1_2) = c1.checked_mul(2) else {
        return CertVerdict::Overflow;
    };
    let Some(w1) = w1_2.checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(w2_2) = c2.checked_mul(2) else {
        return CertVerdict::Overflow;
    };
    let Some(w2) = w2_2.checked_add(1) else {
        return CertVerdict::Overflow;
    };
    let Some(w12) = w1.checked_mul(w2) else {
        return CertVerdict::Overflow;
    };
    let Some(total) = w0.checked_mul(w12) else {
        return CertVerdict::Overflow;
    };
    if total > max_vectors || c0 > i64::MAX as u64 || c1 > i64::MAX as u64 || c2 > i64::MAX as u64 {
        return CertVerdict::Overflow;
    }

    let mut idx = 0u64;
    let mut status = 0u8;
    while idx < total && status == 0 {
        let z0 = center_scan_offset(idx / w12, c0);
        let rem = idx % w12;
        let z1 = center_scan_offset(rem / w2, c1);
        let z2 = center_scan_offset(rem % w2, c2);
        if z0 != 0 || z1 != 0 || z2 != 0 {
            match vec_mul_basis_escapes_u384(z0, z1, z2, basis, box_caps) {
                CertVerdict::Accept(true) => {}
                CertVerdict::Accept(false) | CertVerdict::Reject => status = 1,
                CertVerdict::Overflow => status = 2,
            }
        }
        idx += 1;
    }
    if status == 1 {
        return CertVerdict::Reject;
    }
    if status == 2 {
        return CertVerdict::Overflow;
    }
    CertVerdict::Accept(VerifiedModularBox3U384 {
        q,
        kernel_coeffs: c,
        box_caps,
        dual_caps: [c0, c1, c2],
        vectors_checked: total,
    })
}

/// Composes two verified `U384` principal-unit ratio witnesses with a 3x3
/// modular-lattice box exclusion to produce a sound pivot upper bound, accessible
/// via [`VerifiedPrincipalUnitCutoff3U384::pivot_bound_for`].
///
/// Intermediate determinants, adjugates, dual `L^1` numerators, and scanned lattice
/// coordinates must fit in checked 384-bit width (`S384`/`U384`), returning
/// `CertVerdict::Overflow` otherwise. `max_vectors` bounds the total dual-box integer
/// vectors scanned and MUST be a practical work limit supplied by trusted caller policy
/// before evaluating a witness.
#[must_use]
pub fn verify_principal_unit_box_cutoff_3x3_u384(
    r1: &VerifiedPrincipalUnitU384,
    r2: &VerifiedPrincipalUnitU384,
    basis_rows: &[S384; 9],
    box_caps: [U384; 3],
    max_vectors: u64,
) -> CertVerdict<VerifiedPrincipalUnitCutoff3U384> {
    if r1.p != r2.p
        || r1.k != r2.k
        || r1.s != r2.s
        || !r1.q.eq_u384(r2.q)
        || r1.reference_base != r2.reference_base
        || r1.conditional_pivot_cutoff != r2.conditional_pivot_cutoff
    {
        return CertVerdict::Reject;
    }
    match verify_modular_lattice_box_3x3_u384(
        r1.q,
        [U384::ONE, r1.ratio, r2.ratio],
        basis_rows,
        box_caps,
        max_vectors,
    ) {
        CertVerdict::Accept(box_exclusion) => {
            CertVerdict::Accept(VerifiedPrincipalUnitCutoff3U384 {
                p: r1.p,
                k: r1.k,
                s: r1.s,
                q: r1.q,
                reference_base: r1.reference_base,
                target_bases: [r1.target_base, r2.target_base],
                box_caps,
                pivot_bound: r1.conditional_pivot_cutoff,
                box_exclusion,
            })
        }
        CertVerdict::Reject => CertVerdict::Reject,
        CertVerdict::Overflow => CertVerdict::Overflow,
    }
}

/// Parameters for verifying an `r = 4` five-prime S-unit closure budget for
/// `X + sigma * Y = W`, where `X = 2^a 3^b`, `Y = 5^c 7^d`, `W = 11^e`,
/// `sigma in {+1, -1}`, `M = max(a, b, c, d, e)`, and `log` denotes the natural
/// logarithm.
///
/// The four valuation premises are `a = v_2(W / Y - sigma) < A_2 (log M)^4`,
/// `b = v_3(W / Y - sigma) < A_3 (log M)^4`, `c = v_5(W / X - 1) < A_5 (log M)^4`,
/// and `d = v_7(W / X - 1) < A_7 (log M)^4` on `[min_m, inf)`.
///
/// All logarithm and archimedean bounds are derived internally from exact integer
/// inequalities (`2^17 < 11^5`, `3^13 < 11^6`, `5^67 < 11^45`, `7^16 < 11^13`,
/// `log(2) < 693148 / 1000000`, `64 > e^4`); callers supply zero floating-point
/// or unverified logarithm inputs.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FivePrimeR4BudgetWitness {
    /// Premise `p = 2` coefficient `A_2 > 0` for `v_2(W / Y - sigma) < A_2 (log M)^4`.
    pub a2_cap: u128,
    /// Premise `p = 3` coefficient `A_3 > 0` for `v_3(W / Y - sigma) < A_3 (log M)^4`.
    pub a3_cap: u128,
    /// Premise `p = 5` coefficient `A_5 > 0` for `v_5(W / X - 1) < A_5 (log M)^4`.
    pub a5_cap: u128,
    /// Premise `p = 7` coefficient `A_7 > 0` for `v_7(W / X - 1) < A_7 (log M)^4`.
    pub a7_cap: u128,
    /// Claimed archimedean `p = 11` transfer coefficient `E > 0` for `e < E (log M)^4`.
    pub e_cap: u128,
    /// Lower range endpoint `min_m` (`2 <= min_m <= ceiling_t`) on which the caps hold.
    pub min_m: U384,
    /// Target exclusion ceiling `T >= 64` (e.g. `10^30` for `U384`, `10^45` for `U512`).
    pub ceiling_t: U384,
}

/// Unforgeable verified `r = 4` five-prime closure-budget witness.
///
/// Preserves the individual caller-supplied valuation caps `a2_cap..a7_cap` alongside
/// `e_cap`, `min_m`, and `ceiling_t`. For coprime `X + sigma * Y = W` with
/// `X = 2^a 3^b`, `Y = 5^c 7^d`, `W = 11^e`, `sigma in {+1, -1}`, `M = max(a, b, c, d, e)`,
/// and natural logarithm `log`, the implied exclusion `M < ceiling_t` on `[min_m, inf)`
/// is conditional on independently establishing `v_2(W / Y - sigma) < A_2 (log M)^4`,
/// `v_3(W / Y - sigma) < A_3 (log M)^4`, `v_5(W / X - 1) < A_5 (log M)^4`, and
/// `v_7(W / X - 1) < A_7 (log M)^4` on `[min_m, inf)`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedFivePrimeR4Closure {
    a2_cap: u128,
    a3_cap: u128,
    a5_cap: u128,
    a7_cap: u128,
    c_eff: u128,
    e_cap: u128,
    min_m: U384,
    ceiling_t: U384,
    ceiling_bits: u32,
}

impl VerifiedFivePrimeR4Closure {
    /// Checked `p = 2` premise coefficient `A_2` (must match an independent proof on `[min_m, inf)`).
    #[must_use]
    pub const fn a2_cap(&self) -> u128 {
        self.a2_cap
    }

    /// Checked `p = 3` premise coefficient `A_3` (must match an independent proof on `[min_m, inf)`).
    #[must_use]
    pub const fn a3_cap(&self) -> u128 {
        self.a3_cap
    }

    /// Checked `p = 5` premise coefficient `A_5` (must match an independent proof on `[min_m, inf)`).
    #[must_use]
    pub const fn a5_cap(&self) -> u128 {
        self.a5_cap
    }

    /// Checked `p = 7` premise coefficient `A_7` (must match an independent proof on `[min_m, inf)`).
    #[must_use]
    pub const fn a7_cap(&self) -> u128 {
        self.a7_cap
    }

    /// Verified effective constant `C_eff = max(A_2, A_3, A_5, A_7, E)`.
    #[must_use]
    pub const fn c_eff(&self) -> u128 {
        self.c_eff
    }

    /// Verified archimedean transfer constant `E`.
    #[must_use]
    pub const fn e_cap(&self) -> u128 {
        self.e_cap
    }

    /// Range lower bound `min_m` on which the premise caps must hold.
    #[must_use]
    pub const fn min_m(&self) -> U384 {
        self.min_m
    }

    /// Conditional strict upper bound `T`: implies `M < T` for every solution with
    /// `M >= min_m` whenever the preserved valuation caps `a2_cap..a7_cap` are
    /// independently established for `2^a 3^b +/- 5^c 7^d = 11^e` on `[min_m, inf)`.
    #[must_use]
    pub const fn ceiling_t(&self) -> U384 {
        self.ceiling_t
    }

    /// Exact bit-length `b` (`ceiling_t < 2^b`) used for `log(T) < b * 693148 / 1000000`.
    #[must_use]
    pub const fn ceiling_bits(&self) -> u32 {
        self.ceiling_bits
    }
}

#[inline(never)]
const fn bit_len_u384(x: U384) -> u32 {
    let mut bit = 384u32;
    let mut found = false;
    while bit > 0 && !found {
        if x.bit(bit - 1) {
            found = true;
        } else {
            bit -= 1;
        }
    }
    bit
}

#[inline(never)]
const fn max_u128(a: u128, b: u128) -> u128 {
    if a >= b { a } else { b }
}

/// Verifies an `r = 4` five-prime S-unit closure budget in pure `U384` integer
/// arithmetic with zero floating point and zero untrusted logarithm parameters.
///
/// Here `X = 2^a 3^b`, `Y = 5^c 7^d`, `W = 11^e`, `X + sigma * Y = W` with
/// `sigma in {+1, -1}`, `M = max(a, b, c, d, e)`, and `log` is the natural logarithm.
/// This verifies ONLY the arithmetic transfer and barrier implication from the
/// caller-supplied valuation caps `A_2, A_3, A_5, A_7`: callers MUST independently
/// establish `v_p(W / Y - sigma) < A_p (log M)^4` for `p in {2, 3}` and
/// `v_p(W / X - 1) < A_p (log M)^4` for `p in {5, 7}` on `[min_m, inf)` before
/// concluding `M < ceiling_t`.
///
/// Checks:
/// 1. All caps positive, `2 <= min_m <= ceiling_t`, and `ceiling_t >= 64 > e^4`
///    (guaranteeing `x / (log x)^4` is strictly increasing on `[ceiling_t, inf)`).
/// 2. Both exact integer base-11 archimedean transfers (`2^17 < 11^5`, `3^13 < 11^6`,
///    `5^67 < 11^45`, `7^16 < 11^13`) with conservative additive margin `16` (`min_m >= 2`,
///    since `(log 2)^4 > 1/16`) or `1` (`min_m >= 64`, since `(log 64)^4 > 256`):
///    `65 A_2 + 102 A_3 + 221 * margin <= 221 E` and
///    `720 A_5 + 871 A_7 + 1072 * margin <= 1072 E`.
/// 3. Strict barrier inequality `C_eff * (bits * 693148)^4 < ceiling_t * 10^24`,
///    where `ceiling_t < 2^bits` and `log 2 < 693148 / 10^6`.
#[must_use]
pub const fn verify_five_prime_r4_closure_budget(
    w: &FivePrimeR4BudgetWitness,
) -> CertVerdict<VerifiedFivePrimeR4Closure> {
    if w.a2_cap == 0
        || w.a3_cap == 0
        || w.a5_cap == 0
        || w.a7_cap == 0
        || w.e_cap == 0
        || w.min_m.cmp_u384(U384::from_u64(2)) < 0
        || w.ceiling_t.cmp_u384(U384::from_u64(64)) < 0
        || w.min_m.cmp_u384(w.ceiling_t) > 0
    {
        return CertVerdict::Reject;
    }

    let add_margin: u64 = if w.min_m.cmp_u384(U384::from_u64(64)) >= 0 {
        1
    } else {
        16
    };

    // Transfer 1: (5/17) A_2 + (6/13) A_3 + margin <= E  <=>  65 A_2 + 102 A_3 + 221 margin <= 221 E.
    let Some(t2) = U384::from_u128(w.a2_cap).checked_mul_u64(65) else {
        return CertVerdict::Overflow;
    };
    let Some(t3) = U384::from_u128(w.a3_cap).checked_mul_u64(102) else {
        return CertVerdict::Overflow;
    };
    let Some(s23) = t2.checked_add(t3) else {
        return CertVerdict::Overflow;
    };
    let Some(lhs1) = s23.checked_add(U384::from_u64(221 * add_margin)) else {
        return CertVerdict::Overflow;
    };
    let Some(rhs1) = U384::from_u128(w.e_cap).checked_mul_u64(221) else {
        return CertVerdict::Overflow;
    };
    if lhs1.cmp_u384(rhs1) > 0 {
        return CertVerdict::Reject;
    }

    // Transfer 2: (45/67) A_5 + (13/16) A_7 + margin <= E  <=>  720 A_5 + 871 A_7 + 1072 margin <= 1072 E.
    let Some(t5) = U384::from_u128(w.a5_cap).checked_mul_u64(720) else {
        return CertVerdict::Overflow;
    };
    let Some(t7) = U384::from_u128(w.a7_cap).checked_mul_u64(871) else {
        return CertVerdict::Overflow;
    };
    let Some(s57) = t5.checked_add(t7) else {
        return CertVerdict::Overflow;
    };
    let Some(lhs2) = s57.checked_add(U384::from_u64(1072 * add_margin)) else {
        return CertVerdict::Overflow;
    };
    let Some(rhs2) = U384::from_u128(w.e_cap).checked_mul_u64(1072) else {
        return CertVerdict::Overflow;
    };
    if lhs2.cmp_u384(rhs2) > 0 {
        return CertVerdict::Reject;
    }

    let c_eff = max_u128(
        max_u128(max_u128(w.a2_cap, w.a3_cap), max_u128(w.a5_cap, w.a7_cap)),
        w.e_cap,
    );

    let bits = bit_len_u384(w.ceiling_t);
    let log_hi_num = U384::from_u64((bits as u64) * 693_148);
    let Some(log_hi_2) = log_hi_num.checked_mul(log_hi_num) else {
        return CertVerdict::Overflow;
    };
    let Some(log_hi_4) = log_hi_2.checked_mul(log_hi_2) else {
        return CertVerdict::Overflow;
    };
    let Some(lhs) = U384::from_u128(c_eff).checked_mul(log_hi_4) else {
        return CertVerdict::Overflow;
    };
    let den_4 = U384::from_u128(1_000_000_000_000_000_000_000_000u128);
    // `lhs` already fit in `U384` (`< 2^384`), so if `ceiling_t * 10^24 >= 2^384`
    // overflows `U384`, the strict inequality `lhs < ceiling_t * 10^24` holds.
    let barrier_passes = match w.ceiling_t.checked_mul(den_4) {
        Some(rhs) => lhs.cmp_u384(rhs) < 0,
        None => true,
    };
    if barrier_passes {
        CertVerdict::Accept(VerifiedFivePrimeR4Closure {
            a2_cap: w.a2_cap,
            a3_cap: w.a3_cap,
            a5_cap: w.a5_cap,
            a7_cap: w.a7_cap,
            c_eff,
            e_cap: w.e_cap,
            min_m: w.min_m,
            ceiling_t: w.ceiling_t,
            ceiling_bits: bits,
        })
    } else {
        CertVerdict::Reject
    }
}

/// Verified cube-projection short-relation elimination and double-pivot
/// height-transfer witness:
/// `a . c == 0`, `a` primitive with `a_3 != 0`, `|a|_inf <= a_inf_cap`, and
/// `|a|_inf * (h_gamma_caps[0] + h_gamma_caps[1] + 2 * h_gamma_caps[2]) <= max_eta_height_sum`.
///
/// Conditional height semantics: `eta_height_sum_bound()` upper-bounds
/// `h(eta_1) + h(eta_2)` for `eta_1 = gamma_1^{a_3} gamma_3^{-a_1}`,
/// `eta_2 = gamma_2^{a_3} gamma_3^{-a_2}` ONLY when the preserved `h_gamma_caps`
/// have been independently established as upper bounds on
/// `(h(gamma_1), h(gamma_2), h(gamma_3))` at a common scale for nonzero algebraic
/// bases `gamma_1, gamma_2, gamma_3`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct VerifiedShortRelationTransfer {
    c: [i128; 3],
    a: [i128; 3],
    h_gamma_caps: [u128; 3],
    a_inf_norm: u128,
    double_pivot_base_sum: u128,
    eta_height_sum_bound: u128,
}

impl VerifiedShortRelationTransfer {
    /// Checked nonzero exponent vector `c` orthogonal to `a`.
    #[must_use]
    pub const fn c(&self) -> [i128; 3] {
        self.c
    }

    /// Checked primitive short relation vector `a` with `a[2] != 0`.
    #[must_use]
    pub const fn a(&self) -> [i128; 3] {
        self.a
    }

    /// Checked caller-supplied base-height caps `[h_1, h_2, h_3]` (at a common scale).
    #[must_use]
    pub const fn h_gamma_caps(&self) -> [u128; 3] {
        self.h_gamma_caps
    }

    /// Verified infinity norm `A = max(|a_1|, |a_2|, |a_3|)`.
    #[must_use]
    pub const fn a_inf_norm(&self) -> u128 {
        self.a_inf_norm
    }

    /// Verified double-pivot base-height cap sum `h_1 + h_2 + 2 h_3`.
    #[must_use]
    pub const fn double_pivot_base_sum(&self) -> u128 {
        self.double_pivot_base_sum
    }

    /// Conditional two-log base-height upper bound `A * (h_1 + h_2 + 2 h_3)` at the
    /// common scale of `h_gamma_caps`, valid when `h_gamma_caps` independently upper-bound
    /// `(h(gamma_1), h(gamma_2), h(gamma_3))` for the corresponding nonzero algebraic bases.
    #[must_use]
    pub const fn eta_height_sum_bound(&self) -> u128 {
        self.eta_height_sum_bound
    }
}

#[inline(never)]
pub(crate) const fn abs_i128_u128(v: i128) -> u128 {
    if v == i128::MIN {
        1u128 << 127
    } else if v < 0 {
        (0i128.wrapping_sub(v)) as u128
    } else {
        v as u128
    }
}

#[inline(never)]
const fn dot3_eq_zero_s384(a: [i128; 3], c: [i128; 3]) -> CertVerdict<bool> {
    let Some(p0) = S384::from_i128(a[0]).checked_mul(S384::from_i128(c[0])) else {
        return CertVerdict::Overflow;
    };
    let Some(p1) = S384::from_i128(a[1]).checked_mul(S384::from_i128(c[1])) else {
        return CertVerdict::Overflow;
    };
    let Some(p2) = S384::from_i128(a[2]).checked_mul(S384::from_i128(c[2])) else {
        return CertVerdict::Overflow;
    };
    let Some(s01) = p0.checked_add(p1) else {
        return CertVerdict::Overflow;
    };
    let Some(dot) = s01.checked_add(p2) else {
        return CertVerdict::Overflow;
    };
    CertVerdict::Accept(dot.mag().is_zero())
}

#[inline(never)]
pub(crate) const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Verifies an cube-projection short orthogonal relation `a. c == 0`
/// and its mandatory double-counted pivot base-height transfer arithmetic
/// `A * (h_gamma_caps[0] + h_gamma_caps[1] + 2 * h_gamma_caps[2]) <= max_eta_height_sum`.
///
/// Conditional height semantics: the returned `eta_height_sum_bound()` upper-bounds
/// `h(eta_1) + h(eta_2)` for `eta_1 = gamma_1^{a_3} gamma_3^{-a_1}`,
/// `eta_2 = gamma_2^{a_3} gamma_3^{-a_2}` ONLY when the caller has independently
/// established `h(gamma_i) <= h_gamma_caps[i]` at a common scale for nonzero
/// algebraic bases `gamma_1, gamma_2, gamma_3`.
///
/// Uses exact `S384` for `a . c == 0` so `10^30`-scale exponent vectors never overflow,
/// enforces primitivity `gcd(|a_1|, |a_2|, |a_3|) == 1` and pivot `a_3 != 0`
/// (guaranteeing `(c_1, c_2) != (0, 0)`), and rejects single-pivot bounds that omit
/// the second occurrence of `h_3`.
#[must_use]
pub const fn verify_short_relation_height_transfer(
    c: [i128; 3],
    a: [i128; 3],
    h_gamma_caps: [u128; 3],
    a_inf_cap: u128,
    max_eta_height_sum: u128,
) -> CertVerdict<VerifiedShortRelationTransfer> {
    if (c[0] == 0 && c[1] == 0 && c[2] == 0) || a[2] == 0 || a_inf_cap == 0 {
        return CertVerdict::Reject;
    }
    let a0_abs = abs_i128_u128(a[0]);
    let a1_abs = abs_i128_u128(a[1]);
    let a2_abs = abs_i128_u128(a[2]);
    let g = gcd_u128(gcd_u128(a0_abs, a1_abs), a2_abs);
    if g != 1 {
        return CertVerdict::Reject;
    }

    // Exact orthogonality `a . c == 0` in `S384` (cannot overflow for any `i128` inputs).
    match dot3_eq_zero_s384(a, c) {
        CertVerdict::Accept(true) => {}
        CertVerdict::Accept(false) | CertVerdict::Reject => return CertVerdict::Reject,
        CertVerdict::Overflow => return CertVerdict::Overflow,
    }

    let a_inf = max_u128(max_u128(a0_abs, a1_abs), a2_abs);
    if a_inf > a_inf_cap {
        return CertVerdict::Reject;
    }

    let Some(h12) = h_gamma_caps[0].checked_add(h_gamma_caps[1]) else {
        return CertVerdict::Overflow;
    };
    let Some(h3_2) = h_gamma_caps[2].checked_mul(2) else {
        return CertVerdict::Overflow;
    };
    let Some(double_pivot_base_sum) = h12.checked_add(h3_2) else {
        return CertVerdict::Overflow;
    };
    let Some(eta_bound) = a_inf.checked_mul(double_pivot_base_sum) else {
        return CertVerdict::Overflow;
    };
    if eta_bound > max_eta_height_sum {
        return CertVerdict::Reject;
    }

    CertVerdict::Accept(VerifiedShortRelationTransfer {
        c,
        a,
        h_gamma_caps,
        a_inf_norm: a_inf,
        double_pivot_base_sum,
        eta_height_sum_bound: eta_bound,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inhom_dp_sharp_factor_m_and_reject_before_overflow() {
        // Exact witness: scale = 1024, kappa in [512/1024, 513/1024], mu in [250/1024, 251/1024].
        // q = 2, p = 1, r = 0 => 2*max_du = 1004 <= 1024, E_Z = 2, D_Z = 500, M = 200 =>
        // G_Z = 500 - 400 = 100 > 0 (note 2*M*E_Z = 800 > D_Z, so sharp factor M wins).
        let w = InhomDpWitness {
            scale: 1024,
            k_lo: 512,
            k_hi: 513,
            u_lo: 250,
            u_hi: 251,
            m_bound: 200,
            q: 2,
            p: 1,
            r: 0,
            a_num: 1,
            a_den: 1,
            b_num: 2,
            b_den: 1,
            target_m1: 10,
        };
        assert_eq!(verify_inhom_dp(&w), CertVerdict::Accept(100));

        // Crossing box (mu contains r/q = 0) yields D_Z = 0 -> Reject.
        let mut crossing = w;
        crossing.u_lo = -1;
        assert_eq!(verify_inhom_dp(&crossing), CertVerdict::Reject);

        // Malformed witness rejects even when target_m1 == u32::MAX.
        let mut bad = w;
        bad.k_lo = 600;
        bad.target_m1 = u32::MAX;
        assert_eq!(verify_inhom_dp(&bad), CertVerdict::Reject);
    }

    #[test]
    fn hom_bezout_witness_and_coprimality_guard() {
        // Rational approximation 19/12 to log(3)/log(2) ~ 1.5849625:
        // scale = 1_000_000, k in [1_584_962, 1_584_963], q = 12, p = 19.
        // Bezout: (-5)*19 + 8*12 = 1. E_Z = |12*1_584_963 - 19*1_000_000| = 19_556.
        // M = 5 => M*E_Z = 97_780 < 1_000_000 => margin = 902_220.
        let w = HomBezoutWitness {
            scale: 1_000_000,
            k_lo: 1_584_962,
            k_hi: 1_584_963,
            m_bound: 5,
            p: 19,
            q: 12,
            bezout_u: -5,
            bezout_v: 8,
            a_num: 1,
            a_den: 1,
            b_num: 2,
            b_den: 1,
            target_m1: 10,
        };
        assert_eq!(verify_hom_bezout(&w), CertVerdict::Accept(902_220));

        // Bad Bezout witness rejected.
        let mut bad = w;
        bad.bezout_u = 0;
        assert_eq!(verify_hom_bezout(&bad), CertVerdict::Reject);
    }

    #[test]
    fn adjugate_lattice_3x3_accepts_reduced_and_rejects_traps() {
        // Diagonal reduced lattice R = L = diag(100, 100, 100), T = V = I:
        // det = 10^6, adj = diag(10^4, 10^4, 10^4), H_J = 10^4, rho = 100.
        let id = [1, 0, 0, 0, 1, 0, 0, 0, 1];
        let l = [100, 0, 0, 0, 100, 0, 0, 0, 100];
        assert_eq!(
            verify_adjugate_lattice_3x3(&l, &id, &id, &l, [50, 50, 50]),
            CertVerdict::Accept(VerifiedLatticeBound3 {
                abs_det: 1_000_000,
                adj_inf_norm: 10_000,
                rho: 100,
            })
        );

        // trap: R = diag(100, 1, 1) has ||b_1|| = 100 but adjugate rho = 1!
        let unreduced = [100, 0, 0, 0, 1, 0, 0, 0, 1];
        assert_eq!(
            verify_adjugate_lattice_3x3(&unreduced, &id, &id, &unreduced, [10, 10, 10]),
            CertVerdict::Reject
        );

        // trap: sublattice R = diag(2, 1, 1) with L = I fails R == L * T.
        let sub = [2, 0, 0, 0, 1, 0, 0, 0, 1];
        assert_eq!(
            verify_adjugate_lattice_3x3(&id, &id, &id, &sub, [0, 0, 0]),
            CertVerdict::Reject
        );

        // trap: non-unimodular T = diag(2, 1, 1) has no integer inverse V.
        assert_eq!(
            verify_adjugate_lattice_3x3(&id, &sub, &id, &sub, [0, 0, 0]),
            CertVerdict::Reject
        );
    }

    #[test]
    fn modular_right_inverse_works_for_composite_modulus() {
        // Composite modulus m = 15 (not prime): A = [[2, 1, 0], [0, 1, 0], [0, 0, 1]], det = 2.
        // Inverse mod 15: 2 * 8 == 1 mod 15 => V = [[8, 7, 0], [0, 1, 0], [0, 0, 1]].
        let a = [2, 1, 0, 0, 1, 0, 0, 0, 1];
        let v = [8, 7, 0, 0, 1, 0, 0, 0, 1];
        assert_eq!(
            verify_modular_right_inverse_3x3(&a, &v, 15),
            CertVerdict::Accept(())
        );
        // Singular matrix rejected.
        let sing = [1, 2, 3, 2, 4, 6, 0, 0, 1];
        assert_eq!(
            verify_modular_right_inverse_3x3(&sing, &v, 15),
            CertVerdict::Reject
        );
    }

    #[test]
    fn ramified_log_tail_catches_non_monotone_drop() {
        // Trap #9: p = 2, e = 2, a = 3, N = 7 => n = 7 gives 21, n = 8 drops to 18!
        assert_eq!(min_ramified_log_tail(2, 2, 3, 7), CertVerdict::Accept(18));
        // Worked Q_2(sqrt(2)): p = 2, e = 2, a = 5, N = 410 => min = 2048.
        assert_eq!(
            min_ramified_log_tail(2, 2, 5, 410),
            CertVerdict::Accept(2048)
        );
        // Worked Q_3(sqrt(3)): p = 3, e = 2, a = 3, N = 683 => min = 2048 (at n = 684).
        assert_eq!(
            min_ramified_log_tail(3, 2, 3, 683),
            CertVerdict::Accept(2048)
        );
        // Boundary (p - 1) * a == e rejected (not strictly inside D_iso).
        assert_eq!(min_ramified_log_tail(2, 2, 2, 1), CertVerdict::Reject);
    }

    #[test]
    fn modular_lattice_box_and_e_power_bound() {
        // Synthetic 3x3 modular kernel L(1009, 37, 53) = {x : 37 x0 + 53 x1 - x2 = 0 (mod 1009)}.
        // Start from canonical basis C0 = [[1,0,37],[0,1,53],[0,0,1009]] and apply unimodular
        // row ops giving short rows with |det B| = 1009.
        // Row0 = (1, 0, 37); Row1 = (0, 1, 53); Row2 = (0, 0, 1009) - 19*Row1 = (0, -19, 2).
        // Wait: better reduced basis:
        // Row0 = (1, -1, -16) -> 37 - 53 - (-16) = 0 (mod 1009).
        // Row1 = (2, 1, 127) -> 74 + 53 - 127 = 0.
        // Row2 = (-14, -7, 120) -> -518 - 371 - 120 = -1009 == 0 (mod 1009).
        // Check det:
        // | 1  -1  -16 |
        // | 2   1  127 |
        // |-14 -7  120 |
        // = 1*(120 + 889) - (-1)*(240 + 1778) + (-16)*(-14 + 14) = 1009 + 2018 = 3027 (det 3*1009).
        // Use unimodular basis instead:
        // C0 = [[1,0,37],[0,1,53],[0,0,1009]], T = [[1,-1,0],[3,-2,0],[0,-19,1]] (det T = 1):
        // B = T * C0 = [[1,-1,-16], [3,-2,5], [0,-19,2]] -> det B = 1009!
        // Check box H = [1, 1, 4]: every nonzero vector in L(1009, 37, 53) escapes [-1,1]x[-1,1]x[-4,4]
        // since |37 x0 + 53 x1| for |x0|,|x1| <= 1 is in {0, 16, 37, 53, 90} (all > 4 when nonzero!).
        let basis = [1, -1, -16, 3, -2, 5, 0, -19, 2];
        let res = verify_modular_lattice_box_3x3(1009, 37, 53, &basis, [1, 1, 4], 27);
        let CertVerdict::Accept(v) = res else {
            panic!("expected Accept, got {res:?}");
        };
        assert_eq!(v.q, 1009);
        assert!(v.vectors_checked <= 27);

        // Nonzero dual-cap fixture: for H = [2, 2, 15], every nonzero (x0, x1) in [-2, 2]^2
        // has |37 x0 + 53 x1| >= 16 > 15, while dual_caps has nonzero entries, exercising
        // full completion of the nonzero candidate scan loop.
        let nonzero_scan = verify_modular_lattice_box_3x3(1009, 37, 53, &basis, [2, 2, 15], 27);
        let CertVerdict::Accept(v_scan) = nonzero_scan else {
            panic!("expected Accept on nonzero dual-cap scan, got {nonzero_scan:?}");
        };
        assert!(v_scan.dual_caps[0] > 0 || v_scan.dual_caps[1] > 0 || v_scan.dual_caps[2] > 0);
        assert!(v_scan.vectors_checked > 1);

        // Enlarging box to H = [1, 1, 16] admits nonzero (1, -1, -16) in kernel => Reject!
        assert_eq!(
            verify_modular_lattice_box_3x3(1009, 37, 53, &basis, [1, 1, 16], 125),
            CertVerdict::Reject
        );
        // Sublattice (det = 2 * q) must Reject!
        let mut sub_basis = basis;
        sub_basis[0] *= 2;
        sub_basis[1] *= 2;
        sub_basis[2] *= 2;
        assert_eq!(
            verify_modular_lattice_box_3x3(1009, 37, 53, &sub_basis, [1, 1, 4], 27),
            CertVerdict::Reject
        );
        // Tight work budget (including max_vectors == 0 on a valid witness) returns Overflow.
        let big_box = verify_modular_lattice_box_3x3(1009, 37, 53, &basis, [500, 500, 500], 1);
        assert_eq!(big_box, CertVerdict::Overflow);
        let diag_valid = [1, 0, 0, 0, 1, 0, 0, 0, 2];
        assert_eq!(
            verify_modular_lattice_box_3x3(2, 0, 0, &diag_valid, [0, 0, 0], 0),
            CertVerdict::Overflow
        );
        // Determinant-correct basis with a row outside the modular kernel must Reject:
        // q = 5, r1 = r2 = 0, diag(5, 1, 1) has |det| = 5 and dual_caps = [0, 0, 0] for
        // caps [1, 0, 0], yet row (0, 0, 1) fails -x2 == 0 (mod 5) and (1, 0, 0) lies in kernel.
        let bad_kernel_basis = [5, 0, 0, 0, 1, 0, 0, 0, 1];
        assert_eq!(
            verify_modular_lattice_box_3x3(5, 0, 0, &bad_kernel_basis, [1, 0, 0], 27),
            CertVerdict::Reject
        );

        // Stage-1 and Stage-2 fifth-exponent reductions:
        // Stage 1: (184, 115, 80, 66) -> e <= 107 (and 106 rejected).
        assert_eq!(
            verify_e_power_bound(184, 115, 80, 66, 107),
            CertVerdict::Accept(())
        );
        assert_eq!(
            verify_e_power_bound(184, 115, 80, 66, 106),
            CertVerdict::Reject
        );
        // Stage 2: (22, 13, 11, 9) -> e <= 14 (and 13 rejected).
        assert_eq!(
            verify_e_power_bound(22, 13, 11, 9, 14),
            CertVerdict::Accept(())
        );
        assert_eq!(verify_e_power_bound(22, 13, 11, 9, 13), CertVerdict::Reject);
        // Exact-multiple boundary fixing fixed_lattice_check.cpp:375:
        // a_cap = 30, b_cap = 24 -> fa_num = 216*31 + 341*24 = 6696 + 8184 = 14880 == 20 * 744.
        // Non-strict <= accepts e_cap = 19 (since 2^31 < 11^9 and 3^24 < 11^11 are strict!).
        assert_eq!(
            verify_e_power_bound(30, 24, 0, 0, 19),
            CertVerdict::Accept(())
        );
        assert_eq!(verify_e_power_bound(30, 24, 0, 0, 18), CertVerdict::Reject);
    }

    #[test]
    fn u256_peak_5_110_principal_unit_and_modular_lattice_box() {
        use crate::wide_uint::test_util::{parse_s256, parse_u256};

        // Exact peak-256-bit Stage-1 certificate at p = 5, k = 110, M = 10^25
        // (from lattice_wide_256.txt lines 23-32):
        // q = 5^110 (full 256 bits), s = 1, t = 4, ref = 11 (11^4 = 14641 = 1 + 5 * 2928).
        // Base 2: 2^4 = 16 = 1 + 5 * 3, ratio_2 = 43940662578783669374127570848520423858199178324768342423838464686355085417901.
        // Base 3: 3^4 = 81 = 1 + 5 * 16, ratio_3 = 14214308536525968269973961063965438847587580319344320103136347188191408039032.
        let q5 = parse_u256(
            "77037197775489434122239117703397092741524065928615527809597551822662353515625",
        );
        let ratio2 = parse_u256(
            "43940662578783669374127570848520423858199178324768342423838464686355085417901",
        );
        let ratio3 = parse_u256(
            "14214308536525968269973961063965438847587580319344320103136347188191408039032",
        );
        let CertVerdict::Accept(wit_r2) =
            verify_principal_unit_group_ratio_u256(&PrincipalUnitRatioWitnessU256 {
                p: 5,
                k: 110,
                s: 1,
                reference_base: 11,
                ref_unit_coord: U256::from_u64(2_928),
                target_base: 2,
                target_unit_coord: U256::from_u64(3),
                ratio: ratio2,
            })
        else {
            panic!("valid ratio2 witness");
        };
        assert_eq!(wit_r2.q(), q5);
        assert_eq!(wit_r2.reference_base(), 11);
        assert_eq!(wit_r2.target_base(), 2);
        assert_eq!(wit_r2.ratio(), ratio2);
        assert_eq!(wit_r2.conditional_pivot_cutoff(), 110);

        let CertVerdict::Accept(wit_r3) =
            verify_principal_unit_group_ratio_u256(&PrincipalUnitRatioWitnessU256 {
                p: 5,
                k: 110,
                s: 1,
                reference_base: 11,
                ref_unit_coord: U256::from_u64(2_928),
                target_base: 3,
                target_unit_coord: U256::from_u64(16),
                ratio: ratio3,
            })
        else {
            panic!("valid ratio3 witness");
        };
        assert_eq!(wit_r3.q(), q5);
        assert_eq!(wit_r3.conditional_pivot_cutoff(), 110);

        // Generalized conditional pivot cutoff check (generalizing lattice_wide.cpp:163):
        // p = 2, k = 10, s = 5, ref = 17 (17^2 = 289 = 1 + 32 * 9), target = 17 (ratio = 1)
        // yields conditional_pivot_cutoff = k + s - 2 = 13 (NOT k + 1 = 11!).
        let CertVerdict::Accept(wit_p2) =
            verify_principal_unit_group_ratio_u256(&PrincipalUnitRatioWitnessU256 {
                p: 2,
                k: 10,
                s: 5,
                reference_base: 17,
                ref_unit_coord: U256::from_u64(9),
                target_base: 17,
                target_unit_coord: U256::from_u64(9),
                ratio: U256::ONE,
            })
        else {
            panic!("valid p=2 s=5 witness");
        };
        assert_eq!(wit_p2.q(), U256::from_u64(1024));
        assert_eq!(wit_p2.conditional_pivot_cutoff(), 13);

        // Kernel-vector counterexample regression:
        // p = 2, k = 1, s = 3, ref = 13 (13^2 = 1 + 8 * 21), targets 7 (7^2 = 1 + 8 * 6, ratio 0)
        // and 11 (11^2 = 1 + 8 * 15, ratio 1) both accept with conditional_pivot_cutoff = 2,
        // yet 7^2 * 11^2 - 13^2 = 5760 = 2^7 * 3^2 * 5 has pivot exponent 7 > 2 because
        // exponent vector (2, 2, 2) lies in the modular kernel x_0 + 0*x_1 + 1*x_2 == 0 (mod 2).
        // The composed cutoff verifier MUST reject any box containing (2, 2, 2).
        let CertVerdict::Accept(wit_k7) =
            verify_principal_unit_group_ratio_u256(&PrincipalUnitRatioWitnessU256 {
                p: 2,
                k: 1,
                s: 3,
                reference_base: 13,
                ref_unit_coord: U256::from_u64(21),
                target_base: 7,
                target_unit_coord: U256::from_u64(6),
                ratio: U256::ZERO,
            })
        else {
            panic!("valid kernel-trap ratio 7");
        };
        let CertVerdict::Accept(wit_k11) =
            verify_principal_unit_group_ratio_u256(&PrincipalUnitRatioWitnessU256 {
                p: 2,
                k: 1,
                s: 3,
                reference_base: 13,
                ref_unit_coord: U256::from_u64(21),
                target_base: 11,
                target_unit_coord: U256::from_u64(15),
                ratio: U256::ONE,
            })
        else {
            panic!("valid kernel-trap ratio 11");
        };
        assert_eq!(wit_k7.conditional_pivot_cutoff(), 2);
        assert_eq!(wit_k11.conditional_pivot_cutoff(), 2);
        // Basis for kernel x_0 + 0*x_1 + 1*x_2 == 0 (mod 2): rows (2, 0, 0), (0, 1, 0), (-1, 0, 1).
        let kern_basis_mod2 = [
            S256::from_i64(2),
            S256::ZERO,
            S256::ZERO,
            S256::ZERO,
            S256::from_i64(1),
            S256::ZERO,
            S256::from_i64(-1),
            S256::ZERO,
            S256::from_i64(1),
        ];
        assert_eq!(
            verify_principal_unit_box_cutoff_3x3_u256(
                &wit_k7,
                &wit_k11,
                &kern_basis_mod2,
                [U256::from_u64(2), U256::from_u64(2), U256::from_u64(2)],
                125,
            ),
            CertVerdict::Reject
        );

        // Mixed-reference-base counterexample regression:
        // p = 5, k = 1, s = 1: target 127 relative to ref 3 has ratio 3
        // (127^4 = 1 + 5 * 52_028_928, 3^4 = 1 + 5 * 16; 16 * 3 = 48 == 3 == 52_028_928 mod 5),
        // while target 7 relative to ref 2 has ratio 0 (7^4 = 1 + 5 * 480, 2^4 = 1 + 5 * 3).
        // Even though the standalone lattice box for c = [1, 3, 0] with rows (5, 0, 0),
        // (-3, 1, 0), (0, 0, 1) and box [1, 1, 0] passes, applying cutoff 1 with ref 2 would
        // prune 127 - 2 = 125 (v_5 = 3 > 1).
        // `verify_principal_unit_box_cutoff_3x3_u256` MUST reject mixed reference bases,
        // while accepting the same-reference pair (both ref 3) and keeping `box_caps` sealed!
        let CertVerdict::Accept(wit_mix1) =
            verify_principal_unit_group_ratio_u256(&PrincipalUnitRatioWitnessU256 {
                p: 5,
                k: 1,
                s: 1,
                reference_base: 3,
                ref_unit_coord: U256::from_u64(16),
                target_base: 127,
                target_unit_coord: U256::from_u64(52_028_928),
                ratio: U256::from_u64(3),
            })
        else {
            panic!("valid mixed-ref witness 1");
        };
        let CertVerdict::Accept(wit_mix2) =
            verify_principal_unit_group_ratio_u256(&PrincipalUnitRatioWitnessU256 {
                p: 5,
                k: 1,
                s: 1,
                reference_base: 2,
                ref_unit_coord: U256::from_u64(3),
                target_base: 7,
                target_unit_coord: U256::from_u64(480),
                ratio: U256::ZERO,
            })
        else {
            panic!("valid mixed-ref witness 2");
        };
        let CertVerdict::Accept(wit_same_ref2) =
            verify_principal_unit_group_ratio_u256(&PrincipalUnitRatioWitnessU256 {
                p: 5,
                k: 1,
                s: 1,
                reference_base: 3,
                ref_unit_coord: U256::from_u64(16),
                target_base: 7,
                target_unit_coord: U256::from_u64(480),
                ratio: U256::ZERO,
            })
        else {
            panic!("valid same-ref witness 2");
        };
        let mix_basis = [
            S256::from_i64(5),
            S256::ZERO,
            S256::ZERO,
            S256::from_i64(-3),
            S256::from_i64(1),
            S256::ZERO,
            S256::ZERO,
            S256::ZERO,
            S256::from_i64(1),
        ];
        assert_eq!(
            verify_principal_unit_box_cutoff_3x3_u256(
                &wit_mix1,
                &wit_mix2,
                &mix_basis,
                [U256::ONE, U256::ONE, U256::ZERO],
                27,
            ),
            CertVerdict::Reject
        );
        let CertVerdict::Accept(composed_ok) = verify_principal_unit_box_cutoff_3x3_u256(
            &wit_mix1,
            &wit_same_ref2,
            &mix_basis,
            [U256::ONE, U256::ONE, U256::ZERO],
            27,
        ) else {
            panic!("matching shared reference_base must Accept");
        };
        assert_eq!(composed_ok.p(), 5);
        assert_eq!(composed_ok.k(), 1);
        assert_eq!(composed_ok.s(), 1);
        assert_eq!(composed_ok.q(), U256::from_u64(5));
        assert_eq!(composed_ok.reference_base(), 3);
        assert_eq!(composed_ok.target_bases(), [127, 7]);
        assert_eq!(composed_ok.box_caps(), [U256::ONE, U256::ONE, U256::ZERO]);
        assert_eq!(composed_ok.pivot_bound(), 1);
        // Box-coverage guard prevents applying cutoff 1 to (0, 0, 4) (where 7^4 - 1 = 2400 has v_5 = 2 > 1).
        assert_eq!(
            composed_ok.pivot_bound_for([U256::ONE, U256::ONE, U256::ZERO]),
            Some(1)
        );
        assert_eq!(
            composed_ok.pivot_bound_for([U256::ZERO, U256::ZERO, U256::from_u64(4)]),
            None
        );
        assert_eq!(
            composed_ok.pivot_bound_for([U256::ZERO, U256::ZERO, U256::ZERO]),
            None
        );
        // Tampered ratio must Reject.
        assert_eq!(
            verify_principal_unit_group_ratio_u256(&PrincipalUnitRatioWitnessU256 {
                p: 5,
                k: 110,
                s: 1,
                reference_base: 11,
                ref_unit_coord: U256::from_u64(2_928),
                target_base: 2,
                target_unit_coord: U256::from_u64(3),
                ratio: ratio2.checked_add(U256::ONE).unwrap(),
            }),
            CertVerdict::Reject
        );

        // Full 256-bit modular-lattice box exclusion for p = 5, k = 110, M = 10^25.
        // Transpose lattice_wide_256.txt's column-oriented matrix into Max's row-oriented basis.
        let c5 = [
            U256::ONE,
            parse_u256(
                "33096535196705764748111546854876668883324887603847185385759087136307268097724",
            ),
            parse_u256(
                "62822889238963465852265156639431653893936485609271207706461204634470945476593",
            ),
        ];
        let basis5 = [
            parse_s256("-10957086136514643957950150"),
            parse_s256("-18115451270680714780627950"),
            parse_s256("7142861140895371533394775"),
            parse_s256("15204759524458343330716788"),
            parse_s256("8825391967759207823504567"),
            parse_s256("25133964525123352403398603"),
            parse_s256("95388759039992052879097397"),
            parse_s256("-61274064048321100027422714"),
            parse_s256("-22731306181081032721187677"),
        ];
        let m25 = parse_u256("10000000000000000000000000");
        let CertVerdict::Accept(box5_wit) =
            verify_modular_lattice_box_3x3_u256(q5, c5, &basis5, [m25, m25, m25], 27)
        else {
            panic!("full 256-bit 5^110 box exclusion must Accept");
        };
        assert_eq!(box5_wit.q(), q5);
        assert_eq!(box5_wit.kernel_coeffs(), c5);
        assert_eq!(box5_wit.box_caps(), [m25, m25, m25]);
        assert_eq!(box5_wit.dual_caps(), [0, 0, 0]);
        assert_eq!(box5_wit.vectors_checked(), 1);
        assert!(box5_wit.excludes_nonzero([m25, U256::ZERO, U256::ZERO]));
        assert!(!box5_wit.excludes_nonzero([U256::ZERO, U256::ZERO, U256::ZERO]));
        // Negating columns 1 and 2 of `basis5` aligns `c5 = [1, -ratio2, -ratio3]`
        // with `[1, ratio2, ratio3]` so `verify_principal_unit_box_cutoff_3x3_u256`
        // certifies the full 256-bit `p = 5, k = 110, M = 10^25` composed cutoff end-to-end.
        let basis5_signed = [
            basis5[0],
            S256::new(basis5[1].mag(), !basis5[1].is_neg()),
            S256::new(basis5[2].mag(), !basis5[2].is_neg()),
            basis5[3],
            S256::new(basis5[4].mag(), !basis5[4].is_neg()),
            S256::new(basis5[5].mag(), !basis5[5].is_neg()),
            basis5[6],
            S256::new(basis5[7].mag(), !basis5[7].is_neg()),
            S256::new(basis5[8].mag(), !basis5[8].is_neg()),
        ];
        let CertVerdict::Accept(composed_5_110) = verify_principal_unit_box_cutoff_3x3_u256(
            &wit_r2,
            &wit_r3,
            &basis5_signed,
            [m25, m25, m25],
            27,
        ) else {
            panic!("full 256-bit 5^110 composed cutoff must Accept");
        };
        assert_eq!(composed_5_110.q(), q5);
        assert_eq!(composed_5_110.reference_base(), 11);
        assert_eq!(composed_5_110.target_bases(), [2, 3]);
        assert_eq!(composed_5_110.pivot_bound(), 110);
        assert_eq!(composed_5_110.pivot_bound_for([m25, m25, m25]), Some(110));
        assert_eq!(
            composed_5_110.pivot_bound_for([
                m25.checked_add(U256::ONE).unwrap(),
                U256::ZERO,
                U256::ZERO
            ]),
            None
        );

        // Round-2 p = 2, k = 23 certificate from lattice_wide_256.txt (lines 45-54) has
        // nonzero dual_caps [1, 0, 0] and scans 3 vectors, exercising the nonzero scan loop!
        let q2 = U256::from_u64(8_388_608);
        let c2 = [
            U256::ONE,
            U256::from_u64(7_734_147),
            U256::from_u64(6_762_334),
        ];
        let basis2 = [
            S256::from_i64(49),
            S256::from_i64(113),
            S256::from_i64(-30),
            S256::from_i64(172),
            S256::from_i64(-56),
            S256::from_i64(-158),
            S256::from_i64(225),
            S256::from_i64(-9),
            S256::from_i64(179),
        ];
        let box2 = [U256::from_u64(153), U256::from_u64(110), U256::from_u64(90)];
        let CertVerdict::Accept(box2_wit) =
            verify_modular_lattice_box_3x3_u256(q2, c2, &basis2, box2, 27)
        else {
            panic!("round-2 p=2 k=23 box exclusion must Accept");
        };
        assert_eq!(box2_wit.q(), q2);
        assert_eq!(box2_wit.kernel_coeffs(), c2);
        assert_eq!(box2_wit.box_caps(), box2);
        assert_eq!(box2_wit.dual_caps(), [1, 0, 0]);
        assert_eq!(box2_wit.vectors_checked(), 3);
        assert!(box2_wit.excludes_nonzero(box2));
        assert!(!box2_wit.excludes_nonzero([U256::from_u64(154), U256::ZERO, U256::ZERO]));

        // Non-primitive c[0] != 1 must Reject.
        let trap_basis = [
            S256::from_i64(4),
            S256::ZERO,
            S256::ZERO,
            S256::ZERO,
            S256::from_i64(1),
            S256::ZERO,
            S256::ZERO,
            S256::ZERO,
            S256::from_i64(1),
        ];
        assert_eq!(
            verify_modular_lattice_box_3x3_u256(
                U256::from_u64(4),
                [U256::from_u64(2), U256::ZERO, U256::ZERO],
                &trap_basis,
                [U256::from_u64(2), U256::ZERO, U256::ZERO],
                27
            ),
            CertVerdict::Reject
        );

        // 6-prime base-13 f-power bound check:
        // Left: 10*38/37 + 3 + 27 = 40.27; Right: 10/37 + 19 + 29 = 48.27 -> f_cap = 48 passes, 47 fails.
        assert_eq!(
            verify_f_power_bound_6prime(37, 7, 43, 25, 31, 48),
            CertVerdict::Accept(())
        );
        assert_eq!(
            verify_f_power_bound_6prime(37, 7, 43, 25, 31, 47),
            CertVerdict::Reject
        );

        // Regression test 1: constant-time O(256) shift-and-subtract dual cap returns Overflow
        // instantaneously even under max_vectors = u64::MAX when box_caps = [0, 2^62, 2^62].
        let diag2 = [
            S256::from_i64(2),
            S256::ZERO,
            S256::ZERO,
            S256::ZERO,
            S256::from_i64(1),
            S256::ZERO,
            S256::ZERO,
            S256::ZERO,
            S256::from_i64(1),
        ];
        assert_eq!(
            verify_modular_lattice_box_3x3_u256(
                U256::from_u64(2),
                [U256::ONE, U256::ZERO, U256::ZERO],
                &diag2,
                [
                    U256::ZERO,
                    U256::from_u64(1u64 << 62),
                    U256::from_u64(1u64 << 62)
                ],
                u64::MAX,
            ),
            CertVerdict::Overflow
        );
        // Full 256-bit q5 shift-and-subtract exact boundary: (3 * q5 - 1) / q5 == 2, (3 * q5) / q5 == 3 (fits in U256? Use q_hi = 2^254 + 7).
        let q_hi = U256([7, 0, 0, 1u64 << 62]);
        let num_hi = q_hi.checked_mul_u64(3).unwrap();
        assert_eq!(dual_cap_shift_sub(num_hi, q_hi, 10), CertVerdict::Accept(3));
        assert_eq!(
            dual_cap_shift_sub(num_hi.checked_sub(U256::ONE).unwrap(), q_hi, 10),
            CertVerdict::Accept(2)
        );
        // Full 256-bit modulus with top bit set (carry path in shift-and-subtract):
        // q_top = 2^255 + 19, num = 2^255 + 19 => quotient 1; num = 2^255 + 18 => quotient 0.
        let q_top = U256([19, 0, 0, 1u64 << 63]);
        assert_eq!(dual_cap_shift_sub(q_top, q_top, 10), CertVerdict::Accept(1));
        assert_eq!(
            dual_cap_shift_sub(q_top.checked_sub(U256::ONE).unwrap(), q_top, 10),
            CertVerdict::Accept(0)
        );
        assert_eq!(
            dual_cap_shift_sub(U256::MAX, q_top, 10),
            CertVerdict::Accept(1)
        );

        // Regression test 2: centered coordinate conversion does not overflow at cap = 2^62, offset = 2^63.
        let big_cap = 1u64 << 62;
        assert_eq!(center_scan_offset(0, big_cap), -(1i64 << 62));
        assert_eq!(center_scan_offset(big_cap, big_cap), 0);
        assert_eq!(center_scan_offset(1u64 << 63, big_cap), 1i64 << 62);

        // Regression test 3: valid basis with a nonzero kernel vector lying EXACTLY on the
        // inclusive box boundary |x_i| == box_caps[i] must Reject during the nonzero scan.
        // In basis2 above, row 0 = (49, 113, -30) is a nonzero kernel vector; setting
        // box_caps = [49, 113, 30] puts row 0 right on the inclusive box face -> Reject!
        let face_box = [U256::from_u64(49), U256::from_u64(113), U256::from_u64(30)];
        assert_eq!(
            verify_modular_lattice_box_3x3_u256(q2, c2, &basis2, face_box, 27),
            CertVerdict::Reject
        );
    }

    #[test]
    fn u384_principal_unit_and_box_exclusion_at_five_prime_scale() {
        use crate::wide_uint::test_util::{parse_s384, parse_u384};

        // 1. Verify p = 2 principal-unit coordinate group law at s = 3 (1 + 8 Z_2, bases 5, 7, 11)
        //    over q = 2^60 (fits in U384, and verify p = 2 with s = 1 is strictly Rejected!).
        //    5^2 = 25 = 1 + 8 * 3 -> ref_unit_coord = 3 (odd!).
        //    7^2 = 49 = 1 + 8 * 6 -> target_unit_coord = 6.
        //    In G_3 = (1 + 8 Z_2) / (1 + 8 * 2^4 Z_2), 5^2 = 25 = 1 + 8*3, (5^2)^2 = 625 = 1 + 8*78 = 1 + 8*14 (mod 128),
        //    Check small exact discrete log mod 2^4 = 16:
        //    25^k mod 128: k=1 -> 25 (3), k=2 -> 113 (14), k=3 -> 9 (1), k=4 -> 97 (12),
        //    k=5 -> 121 (15), k=6 -> 81 (10), k=7 -> 105 (13), k=8 -> 65 (8),
        //    k=9 -> 89 (11), k=10 -> 49 (6)!! So ratio = 10 mod 16!
        let w2_ok = PrincipalUnitRatioWitnessU384 {
            p: 2,
            k: 4,
            s: 3,
            reference_base: 5,
            target_base: 7,
            ref_unit_coord: U384::from_u64(3),
            target_unit_coord: U384::from_u64(6),
            ratio: U384::from_u64(10),
        };
        let CertVerdict::Accept(v_ok) = verify_principal_unit_group_ratio_u384(&w2_ok) else {
            panic!("expected Accept for exact p=2 s=3 U384 ratio");
        };
        assert_eq!(v_ok.p(), 2);
        assert_eq!(v_ok.k(), 4);
        assert_eq!(v_ok.s(), 3);
        assert!(v_ok.ratio().eq_u384(U384::from_u64(10)));

        // Second ratio at same (p=2, k=4, s=3, reference_base=5): target_base = 11.
        // (11^2 - 1) / 8 = 15; in coordinate group (mod 16), 3^(5) = 15 (mod 16).
        let w2_target2 = PrincipalUnitRatioWitnessU384 {
            target_base: 11,
            target_unit_coord: U384::from_u64(15),
            ratio: U384::from_u64(5),
            ..w2_ok
        };
        let CertVerdict::Accept(v_ok2) = verify_principal_unit_group_ratio_u384(&w2_target2) else {
            panic!("expected Accept for second exact p=2 s=3 U384 ratio");
        };

        // Compose both ratios via verify_principal_unit_box_cutoff_3x3_u384 for
        // ker([1, 10, 5] mod 16) with unimodular-index basis rows (1, 1, 1), (0, 1, -2), (-5, 0, 1)
        // of exact det = 16.
        let small_basis = [
            S384::from_i64(1),
            S384::from_i64(1),
            S384::from_i64(1),
            S384::ZERO,
            S384::from_i64(1),
            S384::from_i64(-2),
            S384::from_i64(-5),
            S384::ZERO,
            S384::from_i64(1),
        ];
        // Box [1, 1, 1] contains the nonzero kernel vector (1, 1, 1) -> MUST Reject!
        assert_eq!(
            verify_principal_unit_box_cutoff_3x3_u384(
                &v_ok,
                &v_ok2,
                &small_basis,
                [U384::ONE, U384::ONE, U384::ONE],
                256
            ),
            CertVerdict::Reject
        );
        // Box [2, 0, 2] contains no nonzero kernel vector -> Accept, with cutoff k + s - 2 = 5
        // ONLY for nonzero vectors inside [2, 0, 2]!
        let CertVerdict::Accept(cutoff) = verify_principal_unit_box_cutoff_3x3_u384(
            &v_ok,
            &v_ok2,
            &small_basis,
            [U384::from_u64(2), U384::ZERO, U384::from_u64(2)],
            256,
        ) else {
            panic!("expected Accept for composed U384 principal-unit box cutoff");
        };
        assert_eq!(cutoff.target_bases(), [7, 11]);
        assert_eq!(
            cutoff.pivot_bound_for([U384::from_u64(1), U384::ZERO, U384::from_u64(2)]),
            Some(5)
        );
        assert_eq!(
            cutoff.pivot_bound_for([U384::ZERO, U384::ZERO, U384::ZERO]),
            None
        );
        assert_eq!(
            cutoff.pivot_bound_for([U384::from_u64(3), U384::ZERO, U384::ZERO]),
            None
        );
        assert_eq!(
            cutoff.pivot_bound_for([U384::ONE, U384::ONE, U384::ONE]),
            None
        );

        // 1a. Odd-prime U384 composition (p = 3, k = 2, s = 1, q = 9, t = 2):
        //     reference_base = 2 ((2^2 - 1)/3 = 1), target_base = 5 ((5^2 - 1)/3 = 8, ratio 5),
        //     target_base = 7 ((7^2 - 1)/3 = 16, ratio 7). Must yield odd-prime cutoff k + s - 1 = 2!
        let w3_5 = PrincipalUnitRatioWitnessU384 {
            p: 3,
            k: 2,
            s: 1,
            reference_base: 2,
            target_base: 5,
            ref_unit_coord: U384::from_u64(1),
            target_unit_coord: U384::from_u64(8),
            ratio: U384::from_u64(5),
        };
        let w3_7 = PrincipalUnitRatioWitnessU384 {
            target_base: 7,
            target_unit_coord: U384::from_u64(16),
            ratio: U384::from_u64(7),
            ..w3_5
        };
        let CertVerdict::Accept(v3_5) = verify_principal_unit_group_ratio_u384(&w3_5) else {
            panic!("expected Accept for odd-prime p=3 U384 ratio (base 5)");
        };
        let CertVerdict::Accept(v3_7) = verify_principal_unit_group_ratio_u384(&w3_7) else {
            panic!("expected Accept for odd-prime p=3 U384 ratio (base 7)");
        };
        // Basis for ker([1, 5, 7] mod 9): (-2, -1, 1), (2, 0, 1), (1, -2, 0) with |det| = 9.
        let basis_p3 = [
            S384::from_i64(-2),
            S384::from_i64(-1),
            S384::from_i64(1),
            S384::from_i64(2),
            S384::ZERO,
            S384::from_i64(1),
            S384::from_i64(1),
            S384::from_i64(-2),
            S384::ZERO,
        ];
        let CertVerdict::Accept(cutoff_p3) = verify_principal_unit_box_cutoff_3x3_u384(
            &v3_5,
            &v3_7,
            &basis_p3,
            [U384::ONE, U384::ONE, U384::ZERO],
            256,
        ) else {
            panic!("expected Accept for odd-prime p=3 U384 composed cutoff");
        };
        assert_eq!(
            cutoff_p3.pivot_bound_for([U384::ONE, U384::ZERO, U384::ZERO]),
            Some(2) // exact odd-prime cutoff k + s - 1 = 2 + 1 - 1 = 2 (not k + s - 2 = 1)
        );
        // Composing two valid ratios with DIFFERENT reference bases MUST Reject!
        let w3_other_ref = PrincipalUnitRatioWitnessU384 {
            p: 3,
            k: 2,
            s: 1,
            reference_base: 5,
            target_base: 2,
            ref_unit_coord: U384::from_u64(8),
            target_unit_coord: U384::from_u64(1),
            ratio: U384::from_u64(2),
        };
        let CertVerdict::Accept(v3_other_ref) =
            verify_principal_unit_group_ratio_u384(&w3_other_ref)
        else {
            panic!("expected Accept for odd-prime p=3 U384 ratio with reference_base=5");
        };
        assert_eq!(
            verify_principal_unit_box_cutoff_3x3_u384(
                &v3_5,
                &v3_other_ref,
                &basis_p3,
                [U384::ONE, U384::ONE, U384::ZERO],
                256
            ),
            CertVerdict::Reject
        );

        // Reject p = 2 with s = 1.
        let w2_bad_s = PrincipalUnitRatioWitnessU384 { s: 1, ..w2_ok };
        assert_eq!(
            verify_principal_unit_group_ratio_u384(&w2_bad_s),
            CertVerdict::Reject
        );

        // Forged target/reference coordinate guard at p = 2, k = 1, s = 3, bases 5 and 7:
        // exact target_unit_coord is (7^2 - 1)/8 = 6 (ratio 0 mod 2 -> Accept);
        // forging target_unit_coord = 3 with ratio 1 satisfies the mod-2 group law yet
        // disagrees with base 7 -> MUST Reject! Same for forged ref_unit_coord.
        let w2_exact_k1 = PrincipalUnitRatioWitnessU384 {
            p: 2,
            k: 1,
            s: 3,
            reference_base: 5,
            target_base: 7,
            ref_unit_coord: U384::from_u64(3),
            target_unit_coord: U384::from_u64(6),
            ratio: U384::ZERO,
        };
        assert!(matches!(
            verify_principal_unit_group_ratio_u384(&w2_exact_k1),
            CertVerdict::Accept(_)
        ));
        let w2_forged_target = PrincipalUnitRatioWitnessU384 {
            target_unit_coord: U384::from_u64(3),
            ratio: U384::ONE,
            ..w2_exact_k1
        };
        assert_eq!(
            verify_principal_unit_group_ratio_u384(&w2_forged_target),
            CertVerdict::Reject
        );
        let w2_forged_ref = PrincipalUnitRatioWitnessU384 {
            ref_unit_coord: U384::from_u64(5),
            ..w2_exact_k1
        };
        assert_eq!(
            verify_principal_unit_group_ratio_u384(&w2_forged_ref),
            CertVerdict::Reject
        );

        // 1b. Genuine 300-bit U384 principal-unit ratio (bits set above bit 255):
        //     p = 2, k = 300, s = 3, q = 2^300, 25^ratio == 49 (mod 2^303),
        //     ref_unit_coord = (25 - 1)/8 = 3, target_unit_coord = (49 - 1)/8 = 6.
        let r300 = U384([
            16_790_437_675_116_515_018,
            6_209_227_902_897_484_607,
            17_187_566_465_119_040_305,
            14_836_376_064_522_368_055,
            17_510_184_217_380,
            0,
        ]);
        assert!(r300.bit(299)); // confirms set bit well above bit 255
        let w300_ok = PrincipalUnitRatioWitnessU384 {
            p: 2,
            k: 300,
            s: 3,
            reference_base: 5,
            target_base: 7,
            ref_unit_coord: U384::from_u64(3),
            target_unit_coord: U384::from_u64(6),
            ratio: r300,
        };
        let CertVerdict::Accept(v300_ok) = verify_principal_unit_group_ratio_u384(&w300_ok) else {
            panic!("expected Accept for exact 300-bit U384 principal-unit ratio");
        };
        assert!(v300_ok.ratio().eq_u384(r300));
        // Toggling bit 260 (above bit 255) MUST cause rejection.
        let mut r300_bad = r300;
        r300_bad.0[4] ^= 1u64 << (260 - 256);
        let w300_bad = PrincipalUnitRatioWitnessU384 {
            ratio: r300_bad,
            ..w300_ok
        };
        assert_eq!(
            verify_principal_unit_group_ratio_u384(&w300_bad),
            CertVerdict::Reject
        );

        // 1c. Intermediate width boundary: p = 193, k = s = 1, bases 2 and 4, ratio = 2.
        //     Both normalized coordinates fit in U384, but target_base^(p - 1) = 4^192 = 2^384
        //     exceeds U384 -> MUST return CertVerdict::Overflow.
        let w193_ovf = PrincipalUnitRatioWitnessU384 {
            p: 193,
            k: 1,
            s: 1,
            reference_base: 2,
            target_base: 4,
            ref_unit_coord: parse_u384("32523843188532024683086991830091535834727230282197070015"),
            target_unit_coord: parse_u384(
                "204155472520178648768285181866029087072952016945416822113721727483138454774596946173130913237745676895371129483455",
            ),
            ratio: U384::from_u64(2),
        };
        assert_eq!(
            verify_principal_unit_group_ratio_u384(&w193_ovf),
            CertVerdict::Overflow
        );

        // 1d. Full end-to-end M <= 10^30 2-adic reduction stage (p = 2, k = 304, s = 3):
        //     q = 2^304, reference_base = 5 ((5^2 - 1)/8 = 3), target_bases = [7, 11]
        //     ((7^2 - 1)/8 = 6, (11^2 - 1)/8 = 15), exact LLL basis with |det| = 2^304 and
        //     dual_caps = [0, 0, 0] over [-10^30, 10^30]^3 -> pivot_bound = 304 + 3 - 2 = 305!
        let r1_304 = parse_u384(
            "28509008505809122857386215857830843062177395855031880637948136366966031190323614600468614858",
        );
        let r2_304 = parse_u384(
            "11742396870942935182675648255998099207105815098646388564586547200009985232156949984393321685",
        );
        let w304_7 = PrincipalUnitRatioWitnessU384 {
            p: 2,
            k: 304,
            s: 3,
            reference_base: 5,
            target_base: 7,
            ref_unit_coord: U384::from_u64(3),
            target_unit_coord: U384::from_u64(6),
            ratio: r1_304,
        };
        let w304_11 = PrincipalUnitRatioWitnessU384 {
            target_base: 11,
            target_unit_coord: U384::from_u64(15),
            ratio: r2_304,
            ..w304_7
        };
        let CertVerdict::Accept(v304_7) = verify_principal_unit_group_ratio_u384(&w304_7) else {
            panic!("expected Accept for 304-bit ratio (5 -> 7)");
        };
        let CertVerdict::Accept(v304_11) = verify_principal_unit_group_ratio_u384(&w304_11) else {
            panic!("expected Accept for 304-bit ratio (5 -> 11)");
        };
        let basis_304 = [
            parse_s384("264643275083831141827600363450"),
            parse_s384("1827184961542727519223325577206"),
            parse_s384("259394739928861928905932775554"),
            parse_s384("1633873658714913459511327206845"),
            parse_s384("-198857096484783006916846862499"),
            parse_s384("-2166291115476802301365020199459"),
            parse_s384("5514282990145612476943435683012"),
            parse_s384("-1460281702624817300919781439775"),
            parse_s384("3158060042923823836874823664106"),
        ];
        let cap_1e30_e2e = parse_u384("1000000000000000000000000000000");
        let cap_1e30_plus1 = cap_1e30_e2e.checked_add(U384::ONE).unwrap();
        let CertVerdict::Accept(cutoff_304) = verify_principal_unit_box_cutoff_3x3_u384(
            &v304_7,
            &v304_11,
            &basis_304,
            [cap_1e30_e2e, cap_1e30_e2e, cap_1e30_e2e],
            27,
        ) else {
            panic!("expected Accept for end-to-end 304-bit M <= 10^30 cutoff");
        };
        assert_eq!(cutoff_304.box_exclusion().dual_caps(), [0, 0, 0]);
        assert_eq!(
            cutoff_304.pivot_bound_for([cap_1e30_e2e, cap_1e30_e2e, cap_1e30_e2e]),
            Some(305)
        );
        assert_eq!(
            cutoff_304.pivot_bound_for([cap_1e30_plus1, U384::ZERO, U384::ZERO]),
            None
        );

        // 2. Genuine 10^30-scale U384 3x3 modular-lattice box exclusion (EXCEEDS U256: M^3 = 10^90 ~ 2^299):
        //    Take M = 10^30, B_row0 = (10^30 + 1, 0, 0), B_row1 = (0, 10^30 + 1, 0), B_row2 = (0, 0, 10^30 + 1)?
        //    No, we need primitive kernel c = [1, c1, c2] mod q with |det(B)| = q!
        //    Take a genuine full-rank diagonal-sheared basis of det q = (10^30 + 1)^3 (~300 bits > 256 bits):
        //    Wait: if B = [[d, 0, 0], [0, d, 0], [0, 0, d]] then det = d^3, and c_0 x_0 + c_1 x_1 + c_2 x_2 = 0 mod d^3
        //    holds only if d | c_i? Wait: for kernel of [1, c1, c2] mod q, row 0 = [q_0, ...] must have
        //    r_0 + c1 r_1 + c2 r_2 == 0 (mod q), so gcd(r_0, r_1, r_2, q) is unconstrained, AND
        //    a unimodularly generated basis for ker([1, d, d^2] mod d^3) is:
        //      row 0 = (-d, 1, 0)       -> -d + d*1 + d^2*0 = 0 (mod d^3)
        //      row 1 = (0, -d, 1)       -> 0 - d^2 + d^2 = 0 (mod d^3)
        //      row 2 = (d^3, 0, 0)      -> d^3 = 0 (mod d^3) -> wait, det = d^3!
        //    Even better: to make ALL THREE basis rows have entries >= 10^30 + 1 (like an LLL-reduced
        //    basis at M = 10^30!), take d = 10^30 + 1 and kernel c = [1, d, d^2] mod q with q = d^3 + 1:
        //      row 0 = (d, -1, 0) -- no, we want ALL 3 coordinates large (~d):
        //      Start with row 0 = (d, 1, 0), row 1 = (0, d, 1), row 2 = (1, 0, d)!
        //      Check det([[d, 1, 0], [0, d, 1], [1, 0, d]]) = d^3 + 1 = q!
        //      Check kernel vector c = [1, c1, c2] mod q:
        //        row 0: 1*d + c1*1 == 0 (mod q)  => c1 = q - d = d^3 + 1 - d
        //        row 1: c1*d + c2*1 == 0 (mod q) => c2 = d^2 (since (d^3+1-d)*d + d^2 = d*q == 0 mod q!)
        //        row 2: 1*1 + c2*d == 1 + d^3 = q == 0 (mod q)!!
        //      EXACT!! Every single row has max norm d = 10^30 + 1, det = q = d^3 + 1 (~300 bits > 256 bits),
        //      and for box_caps = [d - 1, d - 1, d - 1] (i.e. [10^30, 10^30, 10^30]):
        //        adj(B) = [[d^2, -d, 1], [1, d^2, -d], [-d, 1, d^2]],
        //        dual col L^1 norm = (d - 1) * (d^2 + d + 1) = d^3 - 1 < d^3 + 1 = q,
        //        so dual_caps = [0, 0, 0]!! Every nonzero lattice vector escapes [-10^30, 10^30]^3!
        let d = parse_u384("1000000000000000000000000000001"); // 10^30 + 1
        let d2 = d.checked_mul(d).unwrap();
        let d3 = d2.checked_mul(d).unwrap();
        let q = d3.checked_add(U384::ONE).unwrap(); // (10^30 + 1)^3 + 1 (~300 bits!)
        let c1 = q.checked_sub(d).unwrap();
        let c2 = d2;
        let sd = S384::new(d, false);
        let s1 = S384::from_i64(1);
        let basis = [sd, s1, S384::ZERO, S384::ZERO, sd, s1, s1, S384::ZERO, sd];
        let cap_1e30 = parse_u384("1000000000000000000000000000000"); // 10^30
        let box_caps = [cap_1e30, cap_1e30, cap_1e30];
        let CertVerdict::Accept(verified) =
            verify_modular_lattice_box_3x3_u384(q, [U384::ONE, c1, c2], &basis, box_caps, 27)
        else {
            panic!("expected Accept for 300-bit 10^30-scale U384 lattice box exclusion");
        };
        assert!(verified.q().eq_u384(q));
        assert_eq!(verified.dual_caps(), [0, 0, 0]);
        assert!(verified.excludes_nonzero(box_caps));
        assert!(!verified.excludes_nonzero([U384::ZERO, U384::ZERO, U384::ZERO]));

        // Unimodularly shear row 0 -> row 0 + row 1 + row 2 = (d + 1, d + 1, d + 1):
        // preserves the lattice and |det| = q, yields nontrivial dual_caps = [0, 1, 1] (9 vectors).
        let sdp1 = S384::new(d.checked_add(U384::ONE).unwrap(), false);
        let basis_sheared = [sdp1, sdp1, sdp1, S384::ZERO, sd, s1, s1, S384::ZERO, sd];
        let CertVerdict::Accept(verified_sheared) = verify_modular_lattice_box_3x3_u384(
            q,
            [U384::ONE, c1, c2],
            &basis_sheared,
            box_caps,
            9,
        ) else {
            panic!("expected Accept for sheared 300-bit U384 lattice with exact budget 9");
        };
        assert_eq!(verified_sheared.dual_caps(), [0, 1, 1]);
        assert_eq!(verified_sheared.vectors_checked(), 9);
        assert_eq!(
            verify_modular_lattice_box_3x3_u384(
                q,
                [U384::ONE, c1, c2],
                &basis_sheared,
                box_caps,
                8
            ),
            CertVerdict::Overflow
        );

        // Enlarging the box to [d, d, d] puts row 0 = (d, 1, 0) inside the box -> must Reject!
        assert_eq!(
            verify_modular_lattice_box_3x3_u384(q, [U384::ONE, c1, c2], &basis, [d, d, d], 27),
            CertVerdict::Reject
        );

        // Isolate row-membership guard vs determinant guard at q = 8, c = [1, 0, 0], caps = [0, 1, 0]
        // (box contains kernel vector (0, 1, 0)):
        let q8 = U384::from_u64(8);
        let c_100 = [U384::ONE, U384::ZERO, U384::ZERO];
        let caps_010 = [U384::ZERO, U384::ONE, U384::ZERO];
        // diag(1, 8, 1) has |det| = 8 == q, fails ONLY row-membership (row 0 = (1, 0, 0)).
        let bad_row_basis = [
            S384::from_i64(1),
            S384::ZERO,
            S384::ZERO,
            S384::ZERO,
            S384::from_i64(8),
            S384::ZERO,
            S384::ZERO,
            S384::ZERO,
            S384::from_i64(1),
        ];
        assert_eq!(
            verify_modular_lattice_box_3x3_u384(q8, c_100, &bad_row_basis, caps_010, 9),
            CertVerdict::Reject
        );
        // diag(8, 2, 1) has all rows in ker([1, 0, 0] mod 8), fails ONLY |det| == q (16 != 8).
        let bad_det_basis = [
            S384::from_i64(8),
            S384::ZERO,
            S384::ZERO,
            S384::ZERO,
            S384::from_i64(2),
            S384::ZERO,
            S384::ZERO,
            S384::ZERO,
            S384::from_i64(1),
        ];
        assert_eq!(
            verify_modular_lattice_box_3x3_u384(q8, c_100, &bad_det_basis, caps_010, 9),
            CertVerdict::Reject
        );

        // Full 384-bit top-bit modulus comparison and quotient boundaries in dual_cap_shift_sub_u384.
        let q_top = U384([19, 0, 0, 0, 0, 1u64 << 63]);
        assert_eq!(
            dual_cap_shift_sub_u384(q_top, q_top, 10),
            CertVerdict::Accept(1)
        );
        assert_eq!(
            dual_cap_shift_sub_u384(q_top.checked_sub(U384::ONE).unwrap(), q_top, 10),
            CertVerdict::Accept(0)
        );
        assert_eq!(
            dual_cap_shift_sub_u384(U384::MAX, q_top, 10),
            CertVerdict::Accept(1)
        );
        let _ = parse_s384("-1000000000000000000000000000000");
    }

    #[test]
    fn five_prime_r4_closure_budget_and_short_relation_transfer() {
        use crate::wide_uint::test_util::parse_u384;

        let t25 = parse_u384("10000000000000000000000000"); // 10^25 (U256)
        let t30 = parse_u384("1000000000000000000000000000000"); // 10^30 (U384)
        let t45 = parse_u384("1000000000000000000000000000000000000000000000"); // 10^45 (U512)

        // global certificate (M >= 2): A2 = 12e21, A3=A5=A7 = 4e21, E = 6.1e21.
        let global_u384 = FivePrimeR4BudgetWitness {
            a2_cap: 12_000_000_000_000_000_000_000,
            a3_cap: 4_000_000_000_000_000_000_000,
            a5_cap: 4_000_000_000_000_000_000_000,
            a7_cap: 4_000_000_000_000_000_000_000,
            e_cap: 6_100_000_000_000_000_000_000,
            min_m: U384::from_u64(2),
            ceiling_t: t30,
        };
        let CertVerdict::Accept(ok_global) = verify_five_prime_r4_closure_budget(&global_u384)
        else {
            panic!(" global certificate must pass U384 ceiling 10^30");
        };
        assert_eq!(ok_global.a2_cap(), 12_000_000_000_000_000_000_000);
        assert_eq!(ok_global.a3_cap(), 4_000_000_000_000_000_000_000);
        assert_eq!(ok_global.a5_cap(), 4_000_000_000_000_000_000_000);
        assert_eq!(ok_global.a7_cap(), 4_000_000_000_000_000_000_000);
        assert_eq!(ok_global.c_eff(), 12_000_000_000_000_000_000_000);
        assert_eq!(ok_global.ceiling_bits(), 100);

        // Same global certificate passes U512 (10^45) and fails U256 (10^25).
        let global_u512 = FivePrimeR4BudgetWitness {
            ceiling_t: t45,
            ..global_u384
        };
        assert!(matches!(
            verify_five_prime_r4_closure_budget(&global_u512),
            CertVerdict::Accept(_)
        ));
        let global_u256 = FivePrimeR4BudgetWitness {
            ceiling_t: t25,
            ..global_u384
        };
        assert_eq!(
            verify_five_prime_r4_closure_budget(&global_u256),
            CertVerdict::Reject
        );

        // barrier-specific certificate (M >= 10^30) including conservative p = 5 doubled cap 3.11e21.
        let barrier_u384 = FivePrimeR4BudgetWitness {
            a2_cap: 9_000_000_000_000_000_000_000,
            a3_cap: 3_000_000_000_000_000_000_000,
            a5_cap: 3_110_000_000_000_000_000_000,
            a7_cap: 3_000_000_000_000_000_000_000,
            e_cap: 4_530_000_000_000_000_000_000,
            min_m: t30,
            ceiling_t: t30,
        };
        let CertVerdict::Accept(ok_barrier) = verify_five_prime_r4_closure_budget(&barrier_u384)
        else {
            panic!(" barrier certificate with A5'=3.11e21 must pass U384");
        };
        assert_eq!(ok_barrier.c_eff(), 9_000_000_000_000_000_000_000);

        // Reject under-reported E cap (violating archimedean transfer).
        let bad_e = FivePrimeR4BudgetWitness {
            e_cap: 4_000_000_000_000_000_000_000,
            ..barrier_u384
        };
        assert_eq!(
            verify_five_prime_r4_closure_budget(&bad_e),
            CertVerdict::Reject
        );

        // Isolate Transfer 1 vs Transfer 2 independently (both pass the barrier at T = 10^12):
        let t12 = parse_u384("1000000000000");
        let fail_transfer_1_only = FivePrimeR4BudgetWitness {
            a2_cap: 100,
            a3_cap: 1,
            a5_cap: 1,
            a7_cap: 1,
            e_cap: 3,
            min_m: U384::from_u64(64),
            ceiling_t: t12,
        };
        assert_eq!(
            verify_five_prime_r4_closure_budget(&fail_transfer_1_only),
            CertVerdict::Reject
        );
        let fail_transfer_2_only = FivePrimeR4BudgetWitness {
            a2_cap: 1,
            a3_cap: 1,
            a5_cap: 100,
            a7_cap: 1,
            e_cap: 3,
            min_m: U384::from_u64(64),
            ceiling_t: t12,
        };
        assert_eq!(
            verify_five_prime_r4_closure_budget(&fail_transfer_2_only),
            CertVerdict::Reject
        );

        // Valid ceiling_t = U384::MAX where ceiling_t * 10^24 overflows U384 while lhs fits:
        // exact RHS >= 2^384 > lhs, so the strict barrier holds (must Accept, not Overflow).
        let huge_t = FivePrimeR4BudgetWitness {
            a2_cap: 1,
            a3_cap: 1,
            a5_cap: 1,
            a7_cap: 1,
            e_cap: 3,
            min_m: U384::from_u64(64),
            ceiling_t: U384::MAX,
        };
        let CertVerdict::Accept(ok_huge) = verify_five_prime_r4_closure_budget(&huge_t) else {
            panic!("ceiling_t = U384::MAX with small lhs must Accept, not Overflow");
        };
        assert!(ok_huge.ceiling_t().eq_u384(U384::MAX));
        assert_eq!(ok_huge.ceiling_bits(), 384);

        // Reject ceiling_t < 64 (below e^4 monotonicity threshold).
        let bad_t = FivePrimeR4BudgetWitness {
            min_m: U384::from_u64(2),
            ceiling_t: U384::from_u64(50),
            ..global_u384
        };
        assert_eq!(
            verify_five_prime_r4_closure_budget(&bad_t),
            CertVerdict::Reject
        );

        // Short-relation double-pivot height transfer:
        // c = (10^30, 10^30, -2 * 10^30), primitive a = (1, 1, 1) -> a . c == 0, A = 1.
        // Base height caps (5, 7, 14) (sum 26, double-pivot sum = 5 + 7 + 28 = 40).
        let m30 = 1_000_000_000_000_000_000_000_000_000_000i128;
        let CertVerdict::Accept(ok_rel) = verify_short_relation_height_transfer(
            [m30, m30, -2 * m30],
            [1, 1, 1],
            [5, 7, 14],
            500,
            52,
        ) else {
            panic!("expected Accept for primitive orthogonal relation with double-pivot cap");
        };
        assert_eq!(ok_rel.c(), [m30, m30, -2 * m30]);
        assert_eq!(ok_rel.a(), [1, 1, 1]);
        assert_eq!(ok_rel.h_gamma_caps(), [5, 7, 14]);
        assert_eq!(ok_rel.a_inf_norm(), 1);
        assert_eq!(ok_rel.double_pivot_base_sum(), 40);
        assert_eq!(ok_rel.eta_height_sum_bound(), 40);

        // Zero height cap (e.g., base gamma_1 = 1 with h(1) = 0) must be accepted cleanly:
        // double-pivot sum = 0 + 7 + 2 * 14 = 35.
        let CertVerdict::Accept(ok_zero_h) =
            verify_short_relation_height_transfer([1, 1, -2], [1, 1, 1], [0, 7, 14], 10, 35)
        else {
            panic!("expected Accept for zero-height base cap");
        };
        assert_eq!(ok_zero_h.double_pivot_base_sum(), 35);
        assert_eq!(ok_zero_h.eta_height_sum_bound(), 35);

        // Primitive orthogonal relation with |a|_inf = 2 > 1 exercises the infinity-norm multiplier:
        // a . c = 1*1 + 1*1 + 2*(-1) = 0, double-pivot sum = 40, scaled bound = 2 * 40 = 80.
        let CertVerdict::Accept(ok_scale2) =
            verify_short_relation_height_transfer([1, 1, -1], [1, 1, 2], [5, 7, 14], 2, 80)
        else {
            panic!("expected Accept for primitive |a|_inf = 2 relation at budget 80");
        };
        assert_eq!(ok_scale2.a_inf_norm(), 2);
        assert_eq!(ok_scale2.double_pivot_base_sum(), 40);
        assert_eq!(ok_scale2.eta_height_sum_bound(), 80);
        assert_eq!(
            verify_short_relation_height_transfer([1, 1, -1], [1, 1, 2], [5, 7, 14], 2, 79),
            CertVerdict::Reject
        );

        // S384 orthogonality check beyond i128 range (2 * i128::MIN overflows i128):
        // exact dot product is 0 for c = [i128::MIN, 0, i128::MIN] (Accept) and
        // 1 for c = [i128::MIN, 1, i128::MIN] (Reject).
        let CertVerdict::Accept(ok_wide_dot) = verify_short_relation_height_transfer(
            [i128::MIN, 0, i128::MIN],
            [2, 1, -2],
            [5, 7, 14],
            2,
            80,
        ) else {
            panic!("expected Accept for exact S384 zero dot product beyond i128");
        };
        assert_eq!(ok_wide_dot.eta_height_sum_bound(), 80);
        assert_eq!(
            verify_short_relation_height_transfer(
                [i128::MIN, 1, i128::MIN],
                [2, 1, -2],
                [5, 7, 14],
                2,
                80
            ),
            CertVerdict::Reject
        );

        // Reject naive single-pivot height budget 26 (< 40): Z6 trap!
        assert_eq!(
            verify_short_relation_height_transfer(
                [m30, m30, -2 * m30],
                [1, 1, 1],
                [5, 7, 14],
                500,
                26
            ),
            CertVerdict::Reject
        );
        // Reject non-primitive a = (2, 2, 2).
        assert_eq!(
            verify_short_relation_height_transfer(
                [m30, m30, -2 * m30],
                [2, 2, 2],
                [5, 7, 14],
                500,
                100
            ),
            CertVerdict::Reject
        );
        // Reject zero pivot a_3 = 0.
        assert_eq!(
            verify_short_relation_height_transfer([m30, -m30, 0], [1, 1, 0], [5, 7, 14], 500, 100),
            CertVerdict::Reject
        );
    }
}
