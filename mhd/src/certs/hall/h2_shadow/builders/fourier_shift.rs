//! Exact grouped modulo-`n` `3 x 3` Fourier-shift residual contract (`(C1)-(C2)`),
//! with explicit `P`-`Pi` commutation, subspace invariance, and sparse two-weight `U256`/`U832`
//! Schur contraction verification.

use crate::certs::shock_stokes_spline::graph_wall::I256;
use crate::exact_limbs::{
    U256, U512, u256_add, u256_bit_len, u256_from_u128, u256_is_zero, u256_le, u256_mul_u64,
    u256_mul_wide, u256_shl_checked, u256_sub, u512_add, u512_from_u256, u512_lt, u512_mul_u64,
};

use super::super::kernel::MAX_COMPARISON_DIM;
use super::q2_upper::ceil_sqrt_u128;
use super::{
    MAX_FOURIER_SHIFT_BLOCK_PRODUCTS, ShadowBuilderError, try_push, try_vec_filled,
    try_vec_with_capacity,
};

/// Fixed extra binary fractional bits (`48`) attached to `reduced_den` in
/// [`verify_fourier_shift_contract`] so every rational Frobenius norm is exact and every
/// irrational Frobenius norm has at least 48 bits of precision beyond `1 / reduced_den`.
const FOURIER_EXTRA_FRAC_BITS: u32 = 48;

/// Little-endian 832-bit unsigned integer (`13 * u64`) for exact weighted-Schur comparisons.
type U832 = [u64; 13];

fn u832_from_u512(a: U512) -> U832 {
    [
        a[0], a[1], a[2], a[3], a[4], a[5], a[6], a[7], 0, 0, 0, 0, 0,
    ]
}

fn u832_le(a: U832, b: U832) -> bool {
    for i in (0..13).rev() {
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
    }
    true
}

fn u512_mul_u512_to_u832(a: U512, b: U512) -> Option<U832> {
    let mut out = [0_u64; 13];
    for (i, &ai) in a.iter().enumerate() {
        if ai == 0 {
            continue;
        }
        let mut carry = 0_u128;
        for (j, &bj) in b.iter().enumerate() {
            let idx = i + j;
            let prod = (ai as u128) * (bj as u128) + carry;
            if idx < 13 {
                let sum = (out[idx] as u128) + (prod as u64 as u128);
                out[idx] = sum as u64;
                carry = (prod >> 64) + (sum >> 64);
            } else if prod != 0 {
                return None;
            }
        }
        let mut k = i + 8;
        while carry != 0 {
            if k >= 13 {
                return None;
            }
            let sum = (out[k] as u128) + carry;
            out[k] = sum as u64;
            carry = sum >> 64;
            k += 1;
        }
    }
    Some(out)
}

fn u832_mul_u128(a: U832, b: u128) -> Option<U832> {
    let bb = [b as u64, (b >> 64) as u64];
    let mut out = [0_u64; 13];
    for (i, &ai) in a.iter().enumerate() {
        if ai == 0 {
            continue;
        }
        let mut carry = 0_u128;
        for (j, &bj) in bb.iter().enumerate() {
            let idx = i + j;
            let prod = (ai as u128) * (bj as u128) + carry;
            if idx < 13 {
                let sum = (out[idx] as u128) + (prod as u64 as u128);
                out[idx] = sum as u64;
                carry = (prod >> 64) + (sum >> 64);
            } else if prod != 0 {
                return None;
            }
        }
        let mut k = i + 2;
        while carry != 0 {
            if k >= 13 {
                return None;
            }
            let sum = (out[k] as u128) + carry;
            out[k] = sum as u64;
            carry = sum >> 64;
            k += 1;
        }
    }
    Some(out)
}

/// Checked exact left shift `a << 96` on `U512` (exact for `frob_sq < 2^408`).
fn u512_shl_96(a: U512) -> Option<U512> {
    if a[7] != 0 || (a[6] >> 32) != 0 {
        return None;
    }
    let mut out = [0_u64; 8];
    out[1] = a[0] << 32;
    for i in 2..8 {
        out[i] = (a[i - 1] << 32) | (a[i - 2] >> 32);
    }
    Some(out)
}

/// Exact `ceil(sqrt(x))` in `U256` for any `x: U512` (returns `None` iff `x > (2^256 - 1)^2`).
///
/// Uses a multiplication-free 5-limb binary restoring square-root algorithm (starting at the
/// highest nonzero bit pair of `x`, with a `u128::isqrt` fast path when `x < 2^128`), so
/// exact remainder inspection yields `floor(sqrt(x))` when `x` is a perfect square and
/// `floor(sqrt(x)) + 1` otherwise without any full-width squarings.
pub(in crate::certs::hall::h2_shadow) fn ceil_sqrt_u512_to_u256(x: U512) -> Option<U256> {
    if x[2] == 0 && x[3] == 0 && x[4] == 0 && x[5] == 0 && x[6] == 0 && x[7] == 0 {
        let v = (x[0] as u128) | ((x[1] as u128) << 64);
        let r = ceil_sqrt_u128(v);
        return Some([r as u64, (r >> 64) as u64, 0, 0]);
    }
    let mut hi_limb = 7_usize;
    while x[hi_limb] == 0 {
        hi_limb -= 1;
    }
    let top_bit = (hi_limb as u32) * 64 + (63 - x[hi_limb].leading_zeros());
    let top_pair = top_bit / 2;

    let mut rem = [0_u64; 5];
    let mut root = [0_u64; 4];
    for pair in (0..=top_pair).rev() {
        let bit_pos = pair * 2;
        let limb_idx = (bit_pos / 64) as usize;
        let bit_off = bit_pos % 64;
        let bits2 = (x[limb_idx] >> bit_off) & 3;

        rem[4] = (rem[4] << 2) | (rem[3] >> 62);
        rem[3] = (rem[3] << 2) | (rem[2] >> 62);
        rem[2] = (rem[2] << 2) | (rem[1] >> 62);
        rem[1] = (rem[1] << 2) | (rem[0] >> 62);
        rem[0] = (rem[0] << 2) | bits2;

        let trial = [
            (root[0] << 2) | 1,
            (root[1] << 2) | (root[0] >> 62),
            (root[2] << 2) | (root[1] >> 62),
            (root[3] << 2) | (root[2] >> 62),
            root[3] >> 62,
        ];

        root[3] = (root[3] << 1) | (root[2] >> 63);
        root[2] = (root[2] << 1) | (root[1] >> 63);
        root[1] = (root[1] << 1) | (root[0] >> 63);
        root[0] <<= 1;

        let mut ge = true;
        for i in (0..5).rev() {
            if rem[i] != trial[i] {
                ge = rem[i] > trial[i];
                break;
            }
        }
        if ge {
            let mut borrow = 0_u64;
            for i in 0..5 {
                let (d1, b1) = rem[i].overflowing_sub(trial[i]);
                let (d2, b2) = d1.overflowing_sub(borrow);
                rem[i] = d2;
                borrow = u64::from(b1 || b2);
            }
            root[0] |= 1;
        }
    }
    if rem == [0; 5] {
        Some(root)
    } else {
        u256_add(root, [1, 0, 0, 0])
    }
}

/// Rational `3 x 3` matrix with a shared positive integer denominator `den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ScaledMat3 {
    /// Row-major `3 x 3` signed numerator entries (`entry / den`).
    pub entries: [[i64; 3]; 3],
    /// Positive common denominator `den > 0`.
    pub den: u64,
}

impl ScaledMat3 {
    /// Exact zero matrix with denominator `1`.
    pub const ZERO: Self = Self {
        entries: [[0; 3]; 3],
        den: 1,
    };

    /// Exact identity matrix with denominator `1`.
    pub const IDENTITY: Self = Self {
        entries: [[1, 0, 0], [0, 1, 0], [0, 0, 1]],
        den: 1,
    };
}

/// Sparse shift-diagonal `3 x 3` Fourier-shift operator `A = sum_{shift} diag(coeff(k)) T_{shift}`
/// on `Z_dim` (`dim` modes, with `(T_s x)(k) = x((k - s) mod dim)`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct FourierShiftOperator {
    /// Mode count `1 <= dim <= MAX_COMPARISON_DIM`.
    pub dim: usize,
    /// Shared positive denominator for all `3 x 3` blocks.
    pub den: u64,
    /// `(shift, blocks)` pairs where `0 <= shift < dim` and `blocks.len() == dim`.
    pub terms: Vec<(usize, Vec<[[i64; 3]; 3]>)>,
}

/// Verified summary of [`verify_fourier_shift_contract`].
///
/// The certified two-weight Schur bounds are exact rationals:
/// - `R = row_num / (row_weight_den * scale)`,
/// - `C = col_num / (col_weight_den * scale)`.
///
/// Here `scale = reduced_den * 2^48` (`U256`), so every rational Frobenius block norm is
/// represented with zero rounding error and every irrational Frobenius block norm has at least
/// 48 bits of precision beyond `1 / reduced_den`. Satisfies `R * C <= (delta_num / delta_den)^2`
/// in exact `U832` without intermediate weight-division rounding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FourierShiftContractSummary {
    /// Mode count `dim`.
    pub dim: usize,
    /// Exact two-weight Schur row bound numerator (`[u64; 8]` little-endian `U512`).
    pub row_num: [u64; 8],
    /// Positive row weight denominator `row_weight_den = u_weights[k*]`.
    pub row_weight_den: u64,
    /// Exact two-weight Schur column bound numerator (`[u64; 8]` little-endian `U512`).
    pub col_num: [u64; 8],
    /// Positive column weight denominator `col_weight_den = v_weights[j*]`.
    pub col_weight_den: u64,
    /// Canonical block-majorant denominator `scale = reduced_den * 2^48` (`U256`).
    pub scale: U256,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn gcd_mat3(mut g: u128, blk: [[i64; 3]; 3]) -> u128 {
    for row in blk {
        for v in row {
            let av = v.unsigned_abs() as u128;
            if av != 0 {
                g = gcd_u128(g, av);
                if g == 1 {
                    return 1;
                }
            }
        }
    }
    g
}

fn div_mat3_exact(blk: [[i64; 3]; 3], g: u128) -> [[i64; 3]; 3] {
    if g <= 1 {
        return blk;
    }
    let gi = g as i128;
    let mut out = [[0_i64; 3]; 3];
    for i in 0..3 {
        for j in 0..3 {
            out[i][j] = (blk[i][j] as i128 / gi) as i64;
        }
    }
    out
}

fn u256_shr1(a: U256) -> U256 {
    [
        (a[0] >> 1) | (a[1] << 63),
        (a[1] >> 1) | (a[2] << 63),
        (a[2] >> 1) | (a[3] << 63),
        a[3] >> 1,
    ]
}

fn gcd_u256(mut a: U256, mut b: U256) -> U256 {
    if u256_is_zero(a) {
        return b;
    }
    if u256_is_zero(b) {
        return a;
    }
    let mut shift = 0_u32;
    while ((a[0] | b[0]) & 1) == 0 {
        a = u256_shr1(a);
        b = u256_shr1(b);
        shift += 1;
    }
    while (a[0] & 1) == 0 {
        a = u256_shr1(a);
    }
    while !u256_is_zero(b) {
        while (b[0] & 1) == 0 {
            b = u256_shr1(b);
        }
        if u256_le(a, b) {
            b = u256_sub(b, a).expect("a <= b");
        } else {
            let tmp = a;
            a = b;
            b = u256_sub(tmp, b).expect("b < a");
        }
    }
    u256_shl_checked(a, shift).expect("gcd fits within original inputs")
}

/// Exact quotient and remainder `(num / den, num % den)` for positive `den < 2^255`.
fn div_rem_u256(num: U256, den: U256) -> (U256, U256) {
    debug_assert!(!u256_is_zero(den));
    let mut q = [0_u64; 4];
    let mut rem = [0_u64; 4];
    let bits = u256_bit_len(num);
    for bit in (0..bits).rev() {
        rem = u256_shl_checked(rem, 1).expect("rem < den < 2^255");
        let limb = (bit / 64) as usize;
        let off = bit % 64;
        if ((num[limb] >> off) & 1) != 0 {
            rem[0] |= 1;
        }
        if u256_le(den, rem) {
            rem = u256_sub(rem, den).expect("den <= rem");
            q[limb] |= 1_u64 << off;
        }
    }
    (q, rem)
}

/// Exact ceiling quotient `ceil(num / den)` for positive `den < 2^255`.
fn div_ceil_u256(num: U256, den: U256) -> Option<U256> {
    let (q, rem) = div_rem_u256(num, den);
    if u256_is_zero(rem) {
        Some(q)
    } else {
        u256_add(q, [1, 0, 0, 0])
    }
}

fn accumulate_schur_bounds(
    dim: usize,
    nonzero_blocks: &[(usize, usize, U512)],
    u_weights: &[u64],
    v_weights: &[u64],
    entry_gcd: U256,
) -> Result<(U512, u64, U512, u64), ShadowBuilderError> {
    let mut row_sums = try_vec_filled(dim, [0_u64; 8])?;
    let mut col_sums = try_vec_filled(dim, [0_u64; 8])?;
    for &(k, col, frob_sq) in nonzero_blocks {
        let shifted = u512_shl_96(frob_sq).ok_or(ShadowBuilderError::Overflow)?;
        let s_ceil = ceil_sqrt_u512_to_u256(shifted).ok_or(ShadowBuilderError::Overflow)?;
        let r_val = div_ceil_u256(s_ceil, entry_gcd).ok_or(ShadowBuilderError::Overflow)?;
        if !u256_is_zero(r_val) {
            let r_term = u512_mul_u64(u512_from_u256(r_val), v_weights[col])
                .ok_or(ShadowBuilderError::Overflow)?;
            row_sums[k] = u512_add(row_sums[k], r_term).ok_or(ShadowBuilderError::Overflow)?;
            let c_term = u512_mul_u64(u512_from_u256(r_val), u_weights[k])
                .ok_or(ShadowBuilderError::Overflow)?;
            col_sums[col] = u512_add(col_sums[col], c_term).ok_or(ShadowBuilderError::Overflow)?;
        }
    }
    let mut best_row_num = row_sums[0];
    let mut best_row_den = u_weights[0];
    let mut best_col_num = col_sums[0];
    let mut best_col_den = v_weights[0];
    for j in 1..dim {
        let lhs_r = u512_mul_u64(row_sums[j], best_row_den).ok_or(ShadowBuilderError::Overflow)?;
        let rhs_r = u512_mul_u64(best_row_num, u_weights[j]).ok_or(ShadowBuilderError::Overflow)?;
        if u512_lt(rhs_r, lhs_r) {
            best_row_num = row_sums[j];
            best_row_den = u_weights[j];
        }
        let lhs_c = u512_mul_u64(col_sums[j], best_col_den).ok_or(ShadowBuilderError::Overflow)?;
        let rhs_c = u512_mul_u64(best_col_num, v_weights[j]).ok_or(ShadowBuilderError::Overflow)?;
        if u512_lt(rhs_c, lhs_c) {
            best_col_num = col_sums[j];
            best_col_den = v_weights[j];
        }
    }
    Ok((best_row_num, best_row_den, best_col_num, best_col_den))
}

fn mat3_mul_add_i256(
    acc: &mut [[I256; 3]; 3],
    a: [[i64; 3]; 3],
    b: [[i64; 3]; 3],
) -> Result<(), ShadowBuilderError> {
    for i in 0..3 {
        for j in 0..3 {
            for r in 0..3 {
                let prod = (a[i][r] as i128) * (b[r][j] as i128);
                acc[i][j] = acc[i][j]
                    .checked_add(I256::from_i128(prod))
                    .ok_or(ShadowBuilderError::Overflow)?;
            }
        }
    }
    Ok(())
}

fn mat3_mul_i256(a: [[i64; 3]; 3], b: [[i64; 3]; 3]) -> Result<[[I256; 3]; 3], ShadowBuilderError> {
    let mut out = [[I256::ZERO; 3]; 3];
    mat3_mul_add_i256(&mut out, a, b)?;
    Ok(out)
}

/// Verify the grouped modulo-`dim` `3 x 3` Fourier-shift residual contract `(C1)-(C2)` on one
/// cyclic shift orbit `Z_dim`:
///
/// **Caller premises for full-operator transfer**: This function certifies the **exact supplied
/// rational operators** `(a, m)` against the **supplied projector** `pi_blocks` on one cyclic
/// orbit `Z_dim`. Before feeding the resulting defect `delta` into
/// [`crate::certs::hall::h2_shadow::verify_preconditioned_x2_radii_gate`] for a full 3D Hall
/// Jacobian (whose exact Fourier multipliers such as `1 + 16 sin^2(pi / 16)` can be irrational),
/// callers must cover every invariant orbit, independently establish that `pi_blocks` acts as the
/// exact identity on the target invariant subspace `V` (or, if `Pi` itself is approximated,
/// include the projector mismatch `||Pi_exact - Pi||` in the certified defect bound) and that the
/// true operators preserve `V`, and add any separately certified coefficient-representation error
/// allowance (`(C3)-(C4)`: `||E_A M_s|| + ||A_s E_M|| + ||E_A E_M||`) to `delta` whenever
/// either supplied operator (`a` or `m`) differs from the corresponding target operator (whether
/// due to approximating irrational multipliers or rounding rational coefficients).
///
/// Checks performed:
/// 1. Explicit uniqueness of shifts (`terms.len() <= dim`, no duplicate shifts);
/// 2. Explicit `P`-`Pi` commutation `p_blocks[k] * pi_blocks[k] == pi_blocks[k] * p_blocks[k]`,
///    shared positive denominator across all entries of `pi_blocks` (`pi_blocks[k].den == pi_blocks[0].den`),
///    and projector idempotence `pi_blocks[k]^2 == pi_blocks[k]` at every mode `k`;
/// 3. Explicit subspace-invariance verification on `V = range(Pi)`:
///    `A(V) subseteq V` (`pi_k a_b(k) pi_{k-b} == a_b(k) pi_{k-b}`) and `M = Pi M Pi`
///    (`pi_k m_s(k) == m_s(k)` and `m_s(k) pi_{k-s} == m_s(k)`), preventing out-of-subspace
///    cancellation when composing the defect into [`crate::certs::hall::h2_shadow::verify_preconditioned_x2_radii_gate`];
/// 4. Exact grouped integer residual `(Pi - A M)_nu(k)` across all `(k, nu)` and upward-rounded
///    Frobenius block majorants `r_mat[k, (k - nu) mod dim] >= ||(Pi - A M)_nu(k)||_F`;
/// 5. Caller-supplied positive Schur weights `u_weights`, `v_weights` verified in exact `U256`
///    over reachable shift blocks against `delta_num / delta_den < 1`.
#[allow(clippy::too_many_arguments)]
pub fn verify_fourier_shift_contract(
    a: &FourierShiftOperator,
    m: &FourierShiftOperator,
    pi_blocks: &[ScaledMat3],
    p_blocks: &[ScaledMat3],
    u_weights: &[u64],
    v_weights: &[u64],
    delta_num: u64,
    delta_den: u64,
) -> Result<FourierShiftContractSummary, ShadowBuilderError> {
    let dim = a.dim;
    if dim == 0
        || dim > MAX_COMPARISON_DIM
        || m.dim != dim
        || a.den == 0
        || m.den == 0
        || pi_blocks.len() != dim
        || p_blocks.len() != dim
        || u_weights.len() != dim
        || v_weights.len() != dim
        || delta_den == 0
        || delta_num >= delta_den
    {
        return Err(ShadowBuilderError::Domain);
    }

    for k in 0..dim {
        if u_weights[k] == 0 || v_weights[k] == 0 {
            return Err(ShadowBuilderError::Domain);
        }
    }

    let comm_work = dim.checked_mul(3).ok_or(ShadowBuilderError::CapExceeded)?;
    let inv_work = a
        .terms
        .len()
        .checked_add(m.terms.len())
        .and_then(|s| s.checked_mul(2))
        .and_then(|s| s.checked_mul(dim))
        .ok_or(ShadowBuilderError::CapExceeded)?;
    let prod_work = dim
        .checked_mul(a.terms.len())
        .and_then(|v| v.checked_mul(m.terms.len()))
        .ok_or(ShadowBuilderError::CapExceeded)?;
    let work = comm_work
        .checked_add(inv_work)
        .and_then(|s| s.checked_add(prod_work))
        .ok_or(ShadowBuilderError::CapExceeded)?;
    if work > MAX_FOURIER_SHIFT_BLOCK_PRODUCTS {
        return Err(ShadowBuilderError::CapExceeded);
    }

    let mut seen_a = try_vec_filled(dim, false)?;
    for &(shift, ref blocks) in &a.terms {
        if shift >= dim || blocks.len() != dim || seen_a[shift] {
            return Err(ShadowBuilderError::Domain);
        }
        seen_a[shift] = true;
    }
    let mut seen_m = try_vec_filled(dim, false)?;
    for &(shift, ref blocks) in &m.terms {
        if shift >= dim || blocks.len() != dim || seen_m[shift] {
            return Err(ShadowBuilderError::Domain);
        }
        seen_m[shift] = true;
    }

    let mut raw_pi_den = 0_u64;
    let mut g_pi = 0_u128;
    for k in 0..dim {
        if pi_blocks[k].den == 0 || p_blocks[k].den == 0 {
            return Err(ShadowBuilderError::Domain);
        }
        if k == 0 {
            raw_pi_den = pi_blocks[k].den;
            g_pi = raw_pi_den as u128;
        } else if pi_blocks[k].den != raw_pi_den {
            return Err(ShadowBuilderError::Domain);
        }
        g_pi = gcd_mat3(g_pi, pi_blocks[k].entries);
    }
    let pi_den_u128 = raw_pi_den as u128 / g_pi;
    let mut pi_red: Vec<[[i64; 3]; 3]> = try_vec_with_capacity(dim)?;
    for b in pi_blocks {
        pi_red.push(div_mat3_exact(b.entries, g_pi));
    }

    let mut g_a = a.den as u128;
    for (_, blocks) in &a.terms {
        for &blk in blocks {
            g_a = gcd_mat3(g_a, blk);
            if g_a == 1 {
                break;
            }
        }
        if g_a == 1 {
            break;
        }
    }
    let a_den_red = a.den as u128 / g_a;

    let mut g_m = m.den as u128;
    for (_, blocks) in &m.terms {
        for &blk in blocks {
            g_m = gcd_mat3(g_m, blk);
            if g_m == 1 {
                break;
            }
        }
        if g_m == 1 {
            break;
        }
    }
    let m_den_red = m.den as u128 / g_m;

    for k in 0..dim {
        let g_pk = gcd_mat3(p_blocks[k].den as u128, p_blocks[k].entries);
        let p_k = div_mat3_exact(p_blocks[k].entries, g_pk);
        let p_pi = mat3_mul_i256(p_k, pi_red[k])?;
        let pi_p = mat3_mul_i256(pi_red[k], p_k)?;
        if p_pi != pi_p {
            return Err(ShadowBuilderError::Domain);
        }
        let pi_sq = mat3_mul_i256(pi_red[k], pi_red[k])?;
        for i in 0..3 {
            for j in 0..3 {
                let scaled_pi = I256::from_i128(pi_red[k][i][j] as i128)
                    .checked_mul_u128(pi_den_u128)
                    .ok_or(ShadowBuilderError::Overflow)?;
                if pi_sq[i][j] != scaled_pi {
                    return Err(ShadowBuilderError::Domain);
                }
            }
        }
    }

    for &(b_shift, ref a_k_blocks) in &a.terms {
        for (k, &a_blk_raw) in a_k_blocks.iter().enumerate() {
            let a_blk = div_mat3_exact(a_blk_raw, g_a);
            let k_minus_b = (k + dim - b_shift) % dim;
            let a_pi = mat3_mul_i256(a_blk, pi_red[k_minus_b])?;
            for i in 0..3 {
                // j selects the column of the product entry (i, j).
                #[allow(clippy::needless_range_loop)]
                for j in 0..3 {
                    let mut lhs = I256::ZERO;
                    for r in 0..3 {
                        let term = a_pi[r][j]
                            .checked_mul_i64(pi_red[k][i][r])
                            .ok_or(ShadowBuilderError::Overflow)?;
                        lhs = lhs.checked_add(term).ok_or(ShadowBuilderError::Overflow)?;
                    }
                    let rhs = a_pi[i][j]
                        .checked_mul_u128(pi_den_u128)
                        .ok_or(ShadowBuilderError::Overflow)?;
                    if lhs != rhs {
                        return Err(ShadowBuilderError::Domain);
                    }
                }
            }
        }
    }
    for &(s_shift, ref m_k_blocks) in &m.terms {
        for (k, &m_blk_raw) in m_k_blocks.iter().enumerate() {
            let m_blk = div_mat3_exact(m_blk_raw, g_m);
            let k_minus_s = (k + dim - s_shift) % dim;
            let pi_m = mat3_mul_i256(pi_red[k], m_blk)?;
            let m_pi = mat3_mul_i256(m_blk, pi_red[k_minus_s])?;
            for i in 0..3 {
                for j in 0..3 {
                    let scaled_m = I256::from_i128(m_blk[i][j] as i128)
                        .checked_mul_u128(pi_den_u128)
                        .ok_or(ShadowBuilderError::Overflow)?;
                    if pi_m[i][j] != scaled_m || m_pi[i][j] != scaled_m {
                        return Err(ShadowBuilderError::Domain);
                    }
                }
            }
        }
    }

    let am_den = a_den_red * m_den_red;
    let g_am_pi = gcd_u128(am_den, pi_den_u128);
    let am_scale = (pi_den_u128 / g_am_pi) as u64;
    let pi_scale = am_den / g_am_pi;
    let common_den =
        u256_mul_u64(u256_from_u128(am_den), am_scale).ok_or(ShadowBuilderError::Overflow)?;

    let mut nu_slot = try_vec_filled(dim, usize::MAX)?;
    let mut reachable_nus: Vec<usize> = try_vec_with_capacity(dim)?;
    nu_slot[0] = 0;
    reachable_nus.push(0_usize);
    let mut term_pairs: Vec<(usize, usize, usize, usize)> =
        try_vec_with_capacity(a.terms.len() * m.terms.len())?;
    for (ai, &(b_shift, _)) in a.terms.iter().enumerate() {
        for (mi, &(s_shift, _)) in m.terms.iter().enumerate() {
            let nu = (b_shift + s_shift) % dim;
            let slot = if nu_slot[nu] == usize::MAX {
                let id = reachable_nus.len();
                nu_slot[nu] = id;
                reachable_nus.push(nu);
                id
            } else {
                nu_slot[nu]
            };
            term_pairs.push((ai, mi, b_shift, slot));
        }
    }

    let mut row_prod = try_vec_filled(reachable_nus.len(), [[I256::ZERO; 3]; 3])?;
    let mut entry_gcd = common_den;
    let mut nonzero_blocks: Vec<(usize, usize, U512)> = Vec::new();

    for (k, pi_k) in pi_red.iter().enumerate() {
        row_prod.fill([[I256::ZERO; 3]; 3]);
        for &(ai, mi, b_shift, slot) in &term_pairs {
            let a_blk = div_mat3_exact(a.terms[ai].1[k], g_a);
            let k_minus_b = (k + dim - b_shift) % dim;
            let m_blk = div_mat3_exact(m.terms[mi].1[k_minus_b], g_m);
            mat3_mul_add_i256(&mut row_prod[slot], a_blk, m_blk)?;
        }

        for (slot, &nu) in reachable_nus.iter().enumerate() {
            let col = (k + dim - nu) % dim;
            let am = row_prod[slot];
            let mut frob_sq = [0_u64; 8];
            for i in 0..3 {
                for j in 0..3 {
                    let am_scaled = am[i][j]
                        .checked_mul_u128(am_scale as u128)
                        .ok_or(ShadowBuilderError::Overflow)?;
                    let target = if nu == 0 {
                        I256::from_i128(pi_k[i][j] as i128)
                            .checked_mul_u128(pi_scale)
                            .ok_or(ShadowBuilderError::Overflow)?
                    } else {
                        I256::ZERO
                    };
                    let diff = target
                        .checked_sub(am_scaled)
                        .ok_or(ShadowBuilderError::Overflow)?;
                    let abs_d = diff.mag();
                    if !u256_is_zero(abs_d) {
                        entry_gcd = gcd_u256(entry_gcd, abs_d);
                        let sq = u256_mul_wide(abs_d, abs_d);
                        frob_sq = u512_add(frob_sq, sq).ok_or(ShadowBuilderError::Overflow)?;
                    }
                }
            }
            if frob_sq != [0_u64; 8] {
                try_push(&mut nonzero_blocks, (k, col, frob_sq))?;
            }
        }
    }

    let (reduced_den, _) = div_rem_u256(common_den, entry_gcd);
    let scale = u256_shl_checked(reduced_den, FOURIER_EXTRA_FRAC_BITS)
        .ok_or(ShadowBuilderError::Overflow)?;
    let (row_num, row_weight_den, col_num, col_weight_den) =
        accumulate_schur_bounds(dim, &nonzero_blocks, u_weights, v_weights, entry_gcd)?;

    let rc = u512_mul_u512_to_u832(row_num, col_num).ok_or(ShadowBuilderError::Overflow)?;
    let dd_sq = (delta_den as u128) * (delta_den as u128);
    let lhs = u832_mul_u128(rc, dd_sq).ok_or(ShadowBuilderError::Overflow)?;
    let scale_sq = u256_mul_wide(scale, scale);
    let dn_sq = (delta_num as u128) * (delta_num as u128);
    let rhs_a =
        u832_mul_u128(u832_from_u512(scale_sq), dn_sq).ok_or(ShadowBuilderError::Overflow)?;
    let rw_cw = (row_weight_den as u128) * (col_weight_den as u128);
    let rhs = u832_mul_u128(rhs_a, rw_cw).ok_or(ShadowBuilderError::Overflow)?;
    if !u832_le(lhs, rhs) {
        return Err(ShadowBuilderError::MarginFailed);
    }

    Ok(FourierShiftContractSummary {
        dim,
        row_num,
        row_weight_den,
        col_num,
        col_weight_den,
        scale,
    })
}
