//! Exact checked-`i128` `n = 8` ideal Hall-CT negative-energy witness verifier.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit
//! `while` loops, zero closures, zero `?`, zero floats, and zero integer division or modulo.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::ShadowCertReject;

/// Fixed grid side length for the exact `n = 8` ideal Hall-CT negative-energy witness.
pub const IDEAL_WITNESS_N: usize = 8;

/// Scalar cell count `8^3 = 512` for [`verify_ideal_hall_negative_energy_n8`].
pub const IDEAL_WITNESS_CELLS: usize = IDEAL_WITNESS_N * IDEAL_WITNESS_N * IDEAL_WITNESS_N;

/// Face vector length `3 * 8^3 = 1536` for [`verify_ideal_hall_negative_energy_n8`].
pub const IDEAL_WITNESS_LEN: usize = 3 * IDEAL_WITNESS_CELLS;

// ---------------------------------------------------------------------------
// 8. Exact Checked-i128 n = 8 Ideal Hall-CT Negative-Energy Witness
// ---------------------------------------------------------------------------

/// Verified summary from [`verify_ideal_hall_negative_energy_n8`].
///
/// Certifies that the quantized `n = 8` ideal Hall-CT operator `A_V` defined by
/// `(a_int, k_int)` has a strictly negative Hermitian direction `w = 8 * curl_+(potential_int)`
/// (`div(m) = 0`, `div(w) = 0`, `||w||^2 > 0`, and `2^65 * ||w||^2 + 960 * drift < 0`).
/// Makes no invertibility or singularity claim.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IdealNegativeEnergySummary {
    /// Exact integer squared norm `||w||^2 > 0`.
    pub w_norm_sq: i128,
    /// Exact integer drift inner product `sum_q <U_int w, (k_int * U_int m) x W_int w>`.
    pub drift_sum: i128,
    /// Exact numerator `2^65 * ||w||^2 + 960 * drift_sum < 0`.
    pub energy_numerator: i128,
    /// Exact Rayleigh denominator `2^65 * ||w||^2 > 0`.
    pub rayleigh_denominator: i128,
    /// Maximum intermediate bit-width observed across all checked `i128` operations.
    pub max_intermediate_bits: u32,
}

/// Caller-supplied zero-allocation workspace for [`verify_ideal_hall_negative_energy_n8`].
#[derive(Clone, Debug)]
pub struct IdealNegativeEnergyScratch {
    m: [i128; IDEAL_WITNESS_LEN],
    w: [i128; IDEAL_WITNESS_LEN],
    v: [i128; IDEAL_WITNESS_LEN],
    uw: [i128; IDEAL_WITNESS_LEN],
    ww: [i128; IDEAL_WITNESS_LEN],
    tmp1: [i128; IDEAL_WITNESS_LEN],
    tmp2: [i128; IDEAL_WITNESS_LEN],
}

impl IdealNegativeEnergyScratch {
    /// Construct a zeroed workspace.
    pub const fn new() -> Self {
        Self {
            m: [0; IDEAL_WITNESS_LEN],
            w: [0; IDEAL_WITNESS_LEN],
            v: [0; IDEAL_WITNESS_LEN],
            uw: [0; IDEAL_WITNESS_LEN],
            ww: [0; IDEAL_WITNESS_LEN],
            tmp1: [0; IDEAL_WITNESS_LEN],
            tmp2: [0; IDEAL_WITNESS_LEN],
        }
    }
}

impl Default for IdealNegativeEnergyScratch {
    fn default() -> Self {
        Self::new()
    }
}

const C1: [usize; 3] = [1, 2, 0];
const C2: [usize; 3] = [2, 0, 1];

#[inline]
const fn bit_len_i128(x: i128) -> u32 {
    let mut z = x.unsigned_abs();
    let mut bits = 0_u32;
    while z != 0 {
        bits += 1;
        z >>= 1;
    }
    bits
}

#[inline]
const fn record_bits(max_bits: &mut u32, x: i128) {
    let b = bit_len_i128(x);
    if b > *max_bits {
        *max_bits = b;
    }
}

#[inline]
const fn checked_add_track(x: i128, y: i128, max_bits: &mut u32) -> Result<i128, ShadowCertReject> {
    let Some(z) = x.checked_add(y) else {
        return Err(ShadowCertReject::Overflow);
    };
    record_bits(max_bits, z);
    Ok(z)
}

#[inline]
const fn checked_sub_track(x: i128, y: i128, max_bits: &mut u32) -> Result<i128, ShadowCertReject> {
    let Some(z) = x.checked_sub(y) else {
        return Err(ShadowCertReject::Overflow);
    };
    record_bits(max_bits, z);
    Ok(z)
}

#[inline]
const fn checked_mul_track(x: i128, y: i128, max_bits: &mut u32) -> Result<i128, ShadowCertReject> {
    let Some(z) = x.checked_mul(y) else {
        return Err(ShadowCertReject::Overflow);
    };
    record_bits(max_bits, z);
    Ok(z)
}

#[inline]
const fn pos8(x: usize, y: usize, z: usize) -> usize {
    64 * x + 8 * y + z
}

#[inline]
const fn neighbor8(x: usize, y: usize, z: usize, axis: usize, forward: bool) -> usize {
    let mut p = [x, y, z];
    if forward {
        p[axis] = if p[axis] == 7 { 0 } else { p[axis] + 1 };
    } else {
        p[axis] = if p[axis] == 0 { 7 } else { p[axis] - 1 };
    }
    pos8(p[0], p[1], p[2])
}

const fn curl_int_8(
    u: &[i128; IDEAL_WITNESS_LEN],
    forward: bool,
    out: &mut [i128; IDEAL_WITNESS_LEN],
    max_bits: &mut u32,
) -> Result<(), ShadowCertReject> {
    let mut i = 0_usize;
    while i < 3 {
        let a = C1[i];
        let b = C2[i];
        let mut x = 0_usize;
        while x < IDEAL_WITNESS_N {
            let mut y = 0_usize;
            while y < IDEAL_WITNESS_N {
                let mut z = 0_usize;
                while z < IDEAL_WITNESS_N {
                    let q = pos8(x, y, z);
                    let qa = neighbor8(x, y, z, a, forward);
                    let qb = neighbor8(x, y, z, b, forward);
                    let da = if forward {
                        match checked_sub_track(
                            u[b * IDEAL_WITNESS_CELLS + qa],
                            u[b * IDEAL_WITNESS_CELLS + q],
                            max_bits,
                        ) {
                            Ok(v) => v,
                            Err(e) => return Err(e),
                        }
                    } else {
                        match checked_sub_track(
                            u[b * IDEAL_WITNESS_CELLS + q],
                            u[b * IDEAL_WITNESS_CELLS + qa],
                            max_bits,
                        ) {
                            Ok(v) => v,
                            Err(e) => return Err(e),
                        }
                    };
                    let db = if forward {
                        match checked_sub_track(
                            u[a * IDEAL_WITNESS_CELLS + qb],
                            u[a * IDEAL_WITNESS_CELLS + q],
                            max_bits,
                        ) {
                            Ok(v) => v,
                            Err(e) => return Err(e),
                        }
                    } else {
                        match checked_sub_track(
                            u[a * IDEAL_WITNESS_CELLS + q],
                            u[a * IDEAL_WITNESS_CELLS + qb],
                            max_bits,
                        ) {
                            Ok(v) => v,
                            Err(e) => return Err(e),
                        }
                    };
                    out[i * IDEAL_WITNESS_CELLS + q] = match checked_sub_track(da, db, max_bits) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    z += 1;
                }
                y += 1;
            }
            x += 1;
        }
        i += 1;
    }
    Ok(())
}

const fn transverse_8(
    u: &[i128; IDEAL_WITNESS_LEN],
    forward: bool,
    tmp: &mut [i128; IDEAL_WITNESS_LEN],
    out: &mut [i128; IDEAL_WITNESS_LEN],
    max_bits: &mut u32,
) -> Result<(), ShadowCertReject> {
    let mut i = 0_usize;
    while i < 3 {
        let mut x = 0_usize;
        while x < IDEAL_WITNESS_N {
            let mut y = 0_usize;
            while y < IDEAL_WITNESS_N {
                let mut z = 0_usize;
                while z < IDEAL_WITNESS_N {
                    let q = pos8(x, y, z);
                    let qp = neighbor8(x, y, z, C1[i], forward);
                    let base = i * IDEAL_WITNESS_CELLS;
                    tmp[base + q] = match checked_add_track(u[base + q], u[base + qp], max_bits) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    z += 1;
                }
                y += 1;
            }
            x += 1;
        }
        i += 1;
    }
    let mut i2 = 0_usize;
    while i2 < 3 {
        let mut x = 0_usize;
        while x < IDEAL_WITNESS_N {
            let mut y = 0_usize;
            while y < IDEAL_WITNESS_N {
                let mut z = 0_usize;
                while z < IDEAL_WITNESS_N {
                    let q = pos8(x, y, z);
                    let qp = neighbor8(x, y, z, C2[i2], forward);
                    let base = i2 * IDEAL_WITNESS_CELLS;
                    out[base + q] = match checked_add_track(tmp[base + q], tmp[base + qp], max_bits)
                    {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    z += 1;
                }
                y += 1;
            }
            x += 1;
        }
        i2 += 1;
    }
    Ok(())
}

const fn check_zero_div_8(
    w: &[i128; IDEAL_WITNESS_LEN],
    max_bits: &mut u32,
) -> Result<(), ShadowCertReject> {
    let mut x = 0_usize;
    while x < IDEAL_WITNESS_N {
        let mut y = 0_usize;
        while y < IDEAL_WITNESS_N {
            let mut z = 0_usize;
            while z < IDEAL_WITNESS_N {
                let q = pos8(x, y, z);
                let mut d = 0_i128;
                let mut i = 0_usize;
                while i < 3 {
                    let qp = neighbor8(x, y, z, i, true);
                    let base = i * IDEAL_WITNESS_CELLS;
                    let diff = match checked_sub_track(w[base + qp], w[base + q], max_bits) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    d = match checked_add_track(d, diff, max_bits) {
                        Ok(v) => v,
                        Err(e) => return Err(e),
                    };
                    i += 1;
                }
                if d != 0 {
                    return Err(ShadowCertReject::Domain);
                }
                z += 1;
            }
            y += 1;
        }
        x += 1;
    }
    Ok(())
}

/// Pure `core`-only, division-free, checked-`i128` port of the `n = 8` ideal Hall-CT
/// negative-energy certificate verifier (`code/negative_energy_checker.cpp`).
///
/// **Fixed physical scaling & layout**:
/// - Periodic grid side `n = 8` (`512` cells, `1536` face entries indexed as `comp * 512 + 64 * x + 8 * y + z`),
/// - Implicit-midpoint half-step Hall factor `t = tau / 2 = 15` (corresponding to full timestep
///   `tau = 30` in `F(m) = m - B^- + (tau / 2) Q(m, m)`), giving `t * n^2 = 15 * 64 = 960`,
/// - Quantized integer background potential `a_int` (`2^-32` units) and Hall profile `k_int`
///   (`2^-24` units), yielding common operator denominator `2^65` (`2^32 * 2^24 * 2^9` from
///   staggered `U_int = 4 U / n` and `W_int = 32 W`).
///
/// Reconstructs the integer curl arrays `m_int = 8 * curl_+(a_int)` and
/// `w_int = 8 * curl_+(potential_int)` on the unit-torus (`h = 1/8`) grid in component-major,
/// `z`-fastest storage `c * 512 + 64 * x + 8 * y + z` (with `k_int` at `64 * x + 8 * y + z`).
/// The corresponding physical face field is `m_phys = 2^-32 * m_int` (with `k_phys = 2^-24 * k_int`),
/// and converting to `crate::hall_ct`'s face-integrated flux (`h^2 = 2^-6`) multiplies `m_int` by
/// `2^-38` and repacks from `c * 512 + 64 * x + 8 * y + z` into `hall_ct`'s `x`-fastest site index
/// `x + 8 * y + 64 * z`. The negative-energy sign transfers to a `f64`-backed `HallCtSpec`/`HallCtModel`
/// only when the scaled fluxes and coefficients are represented exactly in IEEE-754 `f64` or an
/// independent certified rounding-error bound preserves the strict negative margin. Verifies exact integer `div(m_int) == 0` and `div(w_int) == 0`, computes
/// `v = k_int * U_int(m_int)`, `uw = U_int(w_int)`, `ww = W_int(w_int)`, and checks `||w_int||^2 > 0`
/// and `2^65 * ||w_int||^2 + 960 * sum_q <uw, v x ww> < 0`.
pub const fn verify_ideal_hall_negative_energy_n8(
    a_int: &[i64; IDEAL_WITNESS_LEN],
    k_int: &[i64; IDEAL_WITNESS_CELLS],
    potential_int: &[i64; IDEAL_WITNESS_LEN],
    scratch: &mut IdealNegativeEnergyScratch,
) -> Result<IdealNegativeEnergySummary, ShadowCertReject> {
    verify_ideal_hall_negative_energy_n8_buffers(
        a_int,
        k_int,
        potential_int,
        &mut scratch.m,
        &mut scratch.w,
        &mut scratch.v,
        &mut scratch.uw,
        &mut scratch.ww,
        &mut scratch.tmp1,
        &mut scratch.tmp2,
    )
}

/// Core buffer-based verifier backing [`verify_ideal_hall_negative_energy_n8`] so `std` callers can
/// allocate each `[i128; IDEAL_WITNESS_LEN]` buffer directly on the heap via `alloc_zeroed` with
/// zero stack temporary.
pub(crate) const fn verify_ideal_hall_negative_energy_n8_buffers(
    a_int: &[i64; IDEAL_WITNESS_LEN],
    k_int: &[i64; IDEAL_WITNESS_CELLS],
    potential_int: &[i64; IDEAL_WITNESS_LEN],
    m: &mut [i128; IDEAL_WITNESS_LEN],
    w: &mut [i128; IDEAL_WITNESS_LEN],
    v: &mut [i128; IDEAL_WITNESS_LEN],
    uw: &mut [i128; IDEAL_WITNESS_LEN],
    ww: &mut [i128; IDEAL_WITNESS_LEN],
    tmp1: &mut [i128; IDEAL_WITNESS_LEN],
    tmp2: &mut [i128; IDEAL_WITNESS_LEN],
) -> Result<IdealNegativeEnergySummary, ShadowCertReject> {
    let mut max_bits = 0_u32;

    // Load a_int into tmp1, compute m = 8 * curl_+(a_int).
    let mut idx = 0_usize;
    while idx < IDEAL_WITNESS_LEN {
        let av = a_int[idx] as i128;
        record_bits(&mut max_bits, av);
        tmp1[idx] = av;
        idx += 1;
    }
    let mut kidx = 0_usize;
    while kidx < IDEAL_WITNESS_CELLS {
        record_bits(&mut max_bits, k_int[kidx] as i128);
        kidx += 1;
    }
    if let Err(e) = curl_int_8(tmp1, true, m, &mut max_bits) {
        return Err(e);
    }
    let mut j = 0_usize;
    while j < IDEAL_WITNESS_LEN {
        m[j] = match checked_mul_track(8, m[j], &mut max_bits) {
            Ok(val) => val,
            Err(e) => return Err(e),
        };
        j += 1;
    }
    if let Err(e) = check_zero_div_8(m, &mut max_bits) {
        return Err(e);
    }

    // Load potential_int into tmp1, compute w = 8 * curl_+(potential_int).
    let mut p_idx = 0_usize;
    while p_idx < IDEAL_WITNESS_LEN {
        let pv = potential_int[p_idx] as i128;
        record_bits(&mut max_bits, pv);
        tmp1[p_idx] = pv;
        p_idx += 1;
    }
    if let Err(e) = curl_int_8(tmp1, true, w, &mut max_bits) {
        return Err(e);
    }
    let mut j2 = 0_usize;
    while j2 < IDEAL_WITNESS_LEN {
        w[j2] = match checked_mul_track(8, w[j2], &mut max_bits) {
            Ok(val) => val,
            Err(e) => return Err(e),
        };
        j2 += 1;
    }
    if let Err(e) = check_zero_div_8(w, &mut max_bits) {
        return Err(e);
    }

    // v = k_int * U_int(m) where U_int(u) = T_+(curl_-(u)).
    if let Err(e) = curl_int_8(m, false, tmp1, &mut max_bits) {
        return Err(e);
    }
    if let Err(e) = transverse_8(tmp1, true, tmp2, v, &mut max_bits) {
        return Err(e);
    }
    let mut comp = 0_usize;
    while comp < 3 {
        let mut q = 0_usize;
        while q < IDEAL_WITNESS_CELLS {
            let pos = comp * IDEAL_WITNESS_CELLS + q;
            v[pos] = match checked_mul_track(k_int[q] as i128, v[pos], &mut max_bits) {
                Ok(val) => val,
                Err(e) => return Err(e),
            };
            q += 1;
        }
        comp += 1;
    }

    // uw = U_int(w).
    if let Err(e) = curl_int_8(w, false, tmp1, &mut max_bits) {
        return Err(e);
    }
    if let Err(e) = transverse_8(tmp1, true, tmp2, uw, &mut max_bits) {
        return Err(e);
    }

    // ww = W_int(w) = T_+(T_-(F_+(w))).
    let mut c = 0_usize;
    while c < 3 {
        let mut x = 0_usize;
        while x < IDEAL_WITNESS_N {
            let mut y = 0_usize;
            while y < IDEAL_WITNESS_N {
                let mut z = 0_usize;
                while z < IDEAL_WITNESS_N {
                    let q = pos8(x, y, z);
                    let qp = neighbor8(x, y, z, c, true);
                    let base = c * IDEAL_WITNESS_CELLS;
                    tmp1[base + q] =
                        match checked_add_track(w[base + q], w[base + qp], &mut max_bits) {
                            Ok(val) => val,
                            Err(e) => return Err(e),
                        };
                    z += 1;
                }
                y += 1;
            }
            x += 1;
        }
        c += 1;
    }
    if let Err(e) = transverse_8(tmp1, false, tmp2, ww, &mut max_bits) {
        return Err(e);
    }
    // Copy ww -> tmp1, then T_+(tmp1) -> ww.
    let mut cp = 0_usize;
    while cp < IDEAL_WITNESS_LEN {
        tmp1[cp] = ww[cp];
        cp += 1;
    }
    if let Err(e) = transverse_8(tmp1, true, tmp2, ww, &mut max_bits) {
        return Err(e);
    }

    // Norm squared and drift sum.
    let mut norm2 = 0_i128;
    let mut n_idx = 0_usize;
    while n_idx < IDEAL_WITNESS_LEN {
        let sq = match checked_mul_track(w[n_idx], w[n_idx], &mut max_bits) {
            Ok(val) => val,
            Err(e) => return Err(e),
        };
        norm2 = match checked_add_track(norm2, sq, &mut max_bits) {
            Ok(val) => val,
            Err(e) => return Err(e),
        };
        n_idx += 1;
    }
    if norm2 <= 0 {
        return Err(ShadowCertReject::MarginFailed);
    }

    let mut drift = 0_i128;
    let mut ci = 0_usize;
    while ci < 3 {
        let a_base = C1[ci] * IDEAL_WITNESS_CELLS;
        let b_base = C2[ci] * IDEAL_WITNESS_CELLS;
        let i_base = ci * IDEAL_WITNESS_CELLS;
        let mut q = 0_usize;
        while q < IDEAL_WITNESS_CELLS {
            let p1 = match checked_mul_track(v[a_base + q], ww[b_base + q], &mut max_bits) {
                Ok(val) => val,
                Err(e) => return Err(e),
            };
            let p2 = match checked_mul_track(v[b_base + q], ww[a_base + q], &mut max_bits) {
                Ok(val) => val,
                Err(e) => return Err(e),
            };
            let cross = match checked_sub_track(p1, p2, &mut max_bits) {
                Ok(val) => val,
                Err(e) => return Err(e),
            };
            let term = match checked_mul_track(uw[i_base + q], cross, &mut max_bits) {
                Ok(val) => val,
                Err(e) => return Err(e),
            };
            drift = match checked_add_track(drift, term, &mut max_bits) {
                Ok(val) => val,
                Err(e) => return Err(e),
            };
            q += 1;
        }
        ci += 1;
    }

    let denom_scale: i128 = 1_i128 << 65;
    let rayleigh_denominator = match checked_mul_track(denom_scale, norm2, &mut max_bits) {
        Ok(val) => val,
        Err(e) => return Err(e),
    };
    let factor: i128 = 15 * (IDEAL_WITNESS_N as i128) * (IDEAL_WITNESS_N as i128); // 960
    let scaled_drift = match checked_mul_track(factor, drift, &mut max_bits) {
        Ok(val) => val,
        Err(e) => return Err(e),
    };
    let energy_numerator =
        match checked_add_track(rayleigh_denominator, scaled_drift, &mut max_bits) {
            Ok(val) => val,
            Err(e) => return Err(e),
        };
    if energy_numerator >= 0 {
        return Err(ShadowCertReject::MarginFailed);
    }

    Ok(IdealNegativeEnergySummary {
        w_norm_sq: norm2,
        drift_sum: drift,
        energy_numerator,
        rayleigh_denominator,
        max_intermediate_bits: max_bits,
    })
}
