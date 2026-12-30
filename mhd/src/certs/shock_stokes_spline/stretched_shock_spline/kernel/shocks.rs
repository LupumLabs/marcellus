//! Capped curved-ceiling 2T shock graph obstruction witnesses (above the mathematical limiting
//! threshold `s_0`) and all-sonic second-Green-identity long-range exclusion kernels.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::StretchedShockSplineReject;
use crate::exact_limbs::{
    U256, U512, u256_lt, u256_mul_u128_exact, u512_from_u256, u512_lt, u512_mul_u64, u512_mul_u128,
};

/// Inclusive parameter cap (`1_000_000`) for rational shock parameters `s`, `z`, `a_mat`, and caps.
pub const MAX_SHOCK_PARAM: u64 = 1_000_000;

/// Inclusive dyadic exponent cap (`60`) for small blend `a = 2^(-a_exp)` and large filter length
/// `lambda = 2^(lam_exp)` in [`verify_curved_roof_obstruction`](super::super::verify_curved_roof_obstruction).
pub const MAX_DYADIC_EXP: u32 = 60;

/// Inclusive rational numerator/denominator cap (`10_000`) for [`classify_all_sonic_second_green_cutoff`](super::super::classify_all_sonic_second_green_cutoff).
pub const MAX_SONIC_PARAM: u64 = 10_000;

/// Material normalization for all-sonic second-Green-identity long-range cutoffs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShockMaterialNorm {
    /// Canonical normalization: `kappa = T^(5/2)`, `nu = 1 / (u^2 T^(3/2))` (`c = 1`, `A = 1`).
    Canonical,
    /// Weak Spitzer normalization: `kappa = (10 T / 3)^(5/2)`,
    /// `nu = 3 / (4 u^2 (10 T / 3)^(3/2))` (`c = (10/3)^(5/2)`, `A = 5/2`).
    WeakSpitzer,
}

/// Parameters for [`verify_curved_roof_obstruction`](super::super::verify_curved_roof_obstruction):
/// verifies an individual capped finite cubed-rational contradiction strictly above the
/// mathematical limiting threshold `s_0`, ruling out any `C^1` curved roof
/// `e(u) <= W(u) <= e(m)` on `[z, m]` (`u_+ < z < m < 1`, `5/4 < s < 19/15`) at
/// `a = 1 / 2^a_neg_exp` and `lambda = 2^lam_pos_exp` in both canonical (`c = 1, A = 1`) and
/// weak Spitzer (`c = (10/3)^(5/2), A = 5/2`, using `Phi(1) < (2/7)*(10/3)^3 < 16`)
/// normalizations. Fixed parameter caps (`MAX_SHOCK_PARAM`, `MAX_DYADIC_EXP`) leave a small gap
/// strictly above the mathematical limiting threshold `s_0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CurvedRoofObstructionParams {
    /// Subcritical shock strength `s = s_num / s_den` (`5/4 < s < 19/15`).
    pub s_num: u64,
    /// Positive denominator of `s`.
    pub s_den: u64,
    /// Left endpoint `z = z_num / z_den` (`4/5 < u_+ < z < m < 1`, `m - z < 1/10`).
    pub z_num: u64,
    /// Positive denominator of `z`.
    pub z_den: u64,
    /// Strict rational ceiling `w_hi = w_hi_num / w_hi_den > W_son(z)` (verified via cubes).
    pub w_hi_num: u64,
    /// Positive denominator of `w_hi`.
    pub w_hi_den: u64,
    /// Strict rational floor `e_lo = e_lo_num / e_lo_den < e(m)` (verified via cubes, `e_lo > w_hi`).
    pub e_lo_num: u64,
    /// Positive denominator of `e_lo`.
    pub e_lo_den: u64,
    /// Positive inverse flux margin `q_inv >= 1` asserting `q(z) < -1 / q_inv`.
    pub q_inv: u64,
    /// Dyadic exponent `1 <= a_neg_exp <= MAX_DYADIC_EXP` defining `a = 2^(-a_neg_exp)`.
    pub a_neg_exp: u32,
    /// Dyadic exponent `1 <= lam_pos_exp <= MAX_DYADIC_EXP` defining `lambda = 2^(lam_pos_exp)`.
    pub lam_pos_exp: u32,
}

/// Exact audit returned by [`verify_curved_roof_obstruction`](super::super::verify_curved_roof_obstruction).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CurvedRoofObstructionSummary {
    /// Certified strict gap numerator/denominator lower bound `e_lo - w_hi = gap_num / gap_den`.
    pub gap_num: u64,
    /// Positive denominator of the certified gap lower bound.
    pub gap_den: u64,
    /// `true` iff `s <= 633/500` (at or strictly sharper toward `s_0` ththe benchmark `633/500`).
    pub at_or_sharper_than_reference_s: bool,
}

/// Parameters for [`classify_all_sonic_second_green_cutoff`](super::super::classify_all_sonic_second_green_cutoff):
/// evaluates the exact `s = 9/5` dichotomy and the all-collapse long-range exclusion cutoff
/// `lambda > (1 - a) * c * (J / 2)^7 / (7 * C(J / 2))` for `s > 19/15` in the collapse zone
/// `a * (27 + 16 * A) <= 3`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SonicSecondGreenParams {
    /// Supercritical shock strength `s = s_num / s_den > 19/15`.
    pub s_num: u64,
    /// Positive denominator of `s`.
    pub s_den: u64,
    /// Blend parameter `a = a_num / a_den` (`0 < a < 1`, satisfying `a * (27 + 16 * A) <= 3`).
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Candidate filter length `lambda = lam_num / lam_den > 0`.
    pub lam_num: u64,
    /// Positive denominator of `lambda`.
    pub lam_den: u64,
    /// Material normalization (`Canonical` or `WeakSpitzer`).
    pub material: ShockMaterialNorm,
}

/// Exact classification returned by [`classify_all_sonic_second_green_cutoff`](super::super::classify_all_sonic_second_green_cutoff).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SonicSecondGreenVerdict {
    /// `19/15 < s < 9/5` and `C(J / 2) <= 0`: the `a = 0` sonic compatibility lower bound is
    /// negative (`u_+ in (J/2, 5J/8)`), so the all-sonic second-Green exclusion fails at this `(s, a)`.
    SubNineFifthsSonicFailure,
    /// `C(J / 2) > 0` and `lambda` strictly exceeds the exact all-collapse second-Green cutoff:
    /// no positive smooth whole-line connection exists at `(s, a, lambda)`.
    ExcludedBySecondGreen {
        /// `true` iff `s > 9/5` (uniformly positive `C(J / 2)` down to `a -> 0+`).
        uniform_to_zero_blend: bool,
    },
    /// `C(J / 2) > 0`, but `lambda` lies at or below the exact second-Green cutoff (intermediate
    /// window remains unresolved by this criterion).
    BelowSecondGreenCutoff {
        /// `true` iff `s > 9/5` (uniformly positive `C(J / 2)` down to `a -> 0+`).
        uniform_to_zero_blend: bool,
    },
}

const fn valid_pos_shock(num: u64, den: u64) -> bool {
    num >= 1 && den >= 1 && num <= MAX_SHOCK_PARAM && den <= MAX_SHOCK_PARAM
}

const fn valid_pos_sonic(num: u64, den: u64) -> bool {
    num >= 1 && den >= 1 && num <= MAX_SONIC_PARAM && den <= MAX_SONIC_PARAM
}

/// Compute exact `x^3` in `U256` from `x: u128` (`x <= 10^25` guarantees zero overflow).
const fn u128_cube_u256(x: u128) -> Option<U256> {
    let sq = u256_mul_u128_exact(x, x);
    crate::exact_limbs::u256_mul_u128(sq, x)
}

/// Compute exact `x^5` in `U512` from `x: u128`.
const fn u128_pow5_u512(x: u128) -> Option<U512> {
    let Some(c) = u128_cube_u256(x) else {
        return None;
    };
    let Some(p4) = u512_mul_u128(u512_from_u256(c), x) else {
        return None;
    };
    u512_mul_u128(p4, x)
}

/// Compute exact `x^7` in `U512` from `x: u128`.
const fn u128_pow7_u512(x: u128) -> Option<U512> {
    let Some(p5) = u128_pow5_u512(x) else {
        return None;
    };
    let Some(p6) = u512_mul_u128(p5, x) else {
        return None;
    };
    u512_mul_u128(p6, x)
}

/// Verify and the finite cubed-rational curved-roof obstruction at `(s, z, a, lambda)`
/// across both canonical and weak Spitzer material normalizations.
///
/// See [`crate::certs::shock_stokes_spline::stretched_shock_spline::verify_curved_roof_obstruction`] for full caller
/// premises.
pub fn verify_curved_roof_obstruction(
    params: CurvedRoofObstructionParams,
) -> Result<CurvedRoofObstructionSummary, StretchedShockSplineReject> {
    if !valid_pos_shock(params.s_num, params.s_den)
        || !valid_pos_shock(params.z_num, params.z_den)
        || !valid_pos_shock(params.w_hi_num, params.w_hi_den)
        || !valid_pos_shock(params.e_lo_num, params.e_lo_den)
        || params.q_inv == 0
        || params.q_inv > MAX_SHOCK_PARAM
        || params.a_neg_exp == 0
        || params.a_neg_exp > MAX_DYADIC_EXP
        || params.lam_pos_exp == 0
        || params.lam_pos_exp > MAX_DYADIC_EXP
    {
        return Err(StretchedShockSplineReject::Domain);
    }

    let sn = params.s_num as u128;
    let sd = params.s_den as u128;
    let zn = params.z_num as u128;
    let zd = params.z_den as u128;

    // Require 5/4 < s < 19/15.
    if 4 * sn <= 5 * sd || 15 * sn >= 19 * sd {
        return Err(StretchedShockSplineReject::Domain);
    }

    // Exact J = (5*sn + 3*sd) / (5*sn), m = (5*sn + 3*sd) / (8*sn), u_+ = (sn + 3*sd) / (4*sn).
    let j_n = 5 * sn + 3 * sd;
    let j_d = 5 * sn;
    let m_n = j_n;
    let m_d = 8 * sn;
    let up_n = sn + 3 * sd;
    let up_d = 4 * sn;

    // Require 4/5 < u_+ < z < m < 1 and m - z < 1/10 (ensuring all slab bounds hold).
    if 5 * up_n <= 4 * up_d
        || up_n * zd >= zn * up_d
        || zn * m_d >= m_n * zd
        || m_n >= m_d
        || 10 * (m_n * zd - zn * m_d) >= m_d * zd
    {
        return Err(StretchedShockSplineReject::Domain);
    }

    // Require e_lo > w_hi and compute gap_lb = e_lo - w_hi.
    let wh_n = params.w_hi_num as u128;
    let wh_d = params.w_hi_den as u128;
    let el_n = params.e_lo_num as u128;
    let el_d = params.e_lo_den as u128;
    if el_n * wh_d <= wh_n * el_d {
        return Err(StretchedShockSplineReject::Domain);
    }
    let gap_n = el_n * wh_d - wh_n * el_d;
    let gap_d = el_d * wh_d;

    // 1. Check W_son(z)^3 < w_hi^3:
    //    W_son(z)^3 = z^2 * (3 z^2 - (3/2) J z)^3 = (27/8) * z^5 * (2 z - J)^3.
    //    First require 2 z > J (positive sonic ion temperature).
    if 2 * zn * j_d <= j_n * zd {
        return Err(StretchedShockSplineReject::MarginFailed);
    }
    let two_z_minus_j = 2 * zn * j_d - j_n * zd;
    let Some(z5) = u128_pow5_u512(zn) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    // Compare 27 * zn^5 * (2*zn*j_d - j_n*zd)^3 * wh_d^3 < 8 * wh_n^3 * zd^8 * j_d^3.
    // zn <= 10^6 => zn^5 <= 10^30, two_z_minus_j <= 10^13 => cube <= 10^39, wh_d^3 <= 10^18 =>
    // total <= 27 * 10^87 << U512::MAX (~1.34e154).
    let Some(w_lhs_1) = u512_mul_u64(z5, 27) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(w_lhs_2) = u512_mul_u128(w_lhs_1, wh_d * wh_d) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(w_lhs_3) = u512_mul_u128(w_lhs_2, wh_d) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(w_lhs_4) = u512_mul_u128(w_lhs_3, two_z_minus_j) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(w_lhs_5) = u512_mul_u128(w_lhs_4, two_z_minus_j) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(w_lhs) = u512_mul_u128(w_lhs_5, two_z_minus_j) else {
        return Err(StretchedShockSplineReject::Overflow);
    };

    let Some(zd5) = u128_pow5_u512(zd) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(w_rhs_1) = u512_mul_u64(zd5, 8) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(w_rhs_2) = u512_mul_u128(w_rhs_1, zd * zd) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(w_rhs_3) = u512_mul_u128(w_rhs_2, zd) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(w_rhs_4) = u512_mul_u128(w_rhs_3, j_d * j_d) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(w_rhs_5) = u512_mul_u128(w_rhs_4, j_d) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(w_rhs_6) = u512_mul_u128(w_rhs_5, wh_n * wh_n) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(w_rhs) = u512_mul_u128(w_rhs_6, wh_n) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    if !u512_lt(w_lhs, w_rhs) {
        return Err(StretchedShockSplineReject::MarginFailed);
    }

    // 2. Check e(m)^3 > e_lo^3:
    //    e(m)^3 = m^5 * (J - m)^3 / 8 = (3 / 8)^3 * m^5 * J^3 / 8? No: J - m = (3 / 8) J,
    //    m = (5 / 8) J => m^5 * (J - m)^3 / 8 = (5^5 * 3^3 / 8^9) * J^8 = (84375 / 134217728) * J^8!
    //    Check exact: (5/8)^5 * (3/8)^3 / 8 = 3125 * 27 / 8^9 = 84375 / 2^27!
    //    Compare 84375 * j_n^8 * el_d^3 > 2^27 * j_d^8 * el_n^3.
    let Some(jn5) = u128_pow5_u512(j_n) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(e_rhs_1) = u512_mul_u128(jn5, j_n * j_n) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(e_rhs_2) = u512_mul_u128(e_rhs_1, j_n) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(e_rhs_3) = u512_mul_u64(e_rhs_2, 84_375) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(e_rhs_4) = u512_mul_u128(e_rhs_3, el_d * el_d) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(e_rhs) = u512_mul_u128(e_rhs_4, el_d) else {
        return Err(StretchedShockSplineReject::Overflow);
    };

    let Some(jd5) = u128_pow5_u512(j_d) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(e_lhs_1) = u512_mul_u128(jd5, j_d * j_d) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(e_lhs_2) = u512_mul_u128(e_lhs_1, j_d) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(e_lhs_3) = u512_mul_u64(e_lhs_2, 1_u64 << 27) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(e_lhs_4) = u512_mul_u128(e_lhs_3, el_n * el_n) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(e_lhs) = u512_mul_u128(e_lhs_4, el_n) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    if !u512_lt(e_lhs, e_rhs) {
        return Err(StretchedShockSplineReject::MarginFailed);
    }

    // 3. Check q(z) = 2 * (z - 1) * (z - u_+) < -1 / q_inv:
    //    2 * (zd - zn) * (zn * up_d - up_n * zd) * q_inv > zd^2 * up_d.
    let one_minus_z = zd - zn;
    let z_minus_up = zn * up_d - up_n * zd;
    let q_lhs = u256_mul_u128_exact(2 * one_minus_z * z_minus_up, params.q_inv as u128);
    let q_rhs = u256_mul_u128_exact(zd * zd, up_d);
    if !u256_lt(q_rhs, q_lhs) {
        return Err(StretchedShockSplineReject::MarginFailed);
    }

    // 4. Check |Q| <= Phi_weak(1) / (2 * lam) < 8 / lam < 1 / (4 * q_inv)
    //    and 3 * a < 1 / (4 * q_inv), ensuring N < -1 / (2 * q_inv).
    //    Note: Phi_weak(1) < (2/7) * (10/3)^3 = 2000 / 189 < 16, so 8 / 2^lam_exp < 1 / (4 * q_inv)
    //    iff 32 * q_inv < 2^lam_exp; and 3 / 2^a_exp < 1 / (4 * q_inv) iff 12 * q_inv < 2^a_exp.
    let two_lam = 1_u128 << params.lam_pos_exp;
    let two_a = 1_u128 << params.a_neg_exp;
    let qi = params.q_inv as u128;
    if 32 * qi >= two_lam || 12 * qi >= two_a {
        return Err(StretchedShockSplineReject::MarginFailed);
    }

    // 5. Integrated roof rise contradiction:
    //    On [z, m], W' <= ((4/3) * (5/2) * 2 / (4/5)^3) * (2 * q_inv) * a = (625 / 24) * q_inv * a.
    //    Since m - z < 1/10, W(m) - W(z) < (625 / 240) * q_inv * a = (125 / 48) * q_inv * a.
    //    Require (125 / 48) * q_inv / 2^a_exp < gap_n / gap_d, i.e. 125 * q_inv * gap_d < 48 * gap_n * 2^a_exp.
    let rise_lhs = u256_mul_u128_exact(125 * qi, gap_d);
    let rise_rhs = u256_mul_u128_exact(48 * gap_n, two_a);
    if !u256_lt(rise_lhs, rise_rhs) {
        return Err(StretchedShockSplineReject::MarginFailed);
    }

    // Report reduced/capped gap (gap_n, gap_d <= 10^12 fits u64; guard cleanly).
    if gap_n > u64::MAX as u128 || gap_d > u64::MAX as u128 {
        return Err(StretchedShockSplineReject::Overflow);
    }

    Ok(CurvedRoofObstructionSummary {
        gap_num: gap_n as u64,
        gap_den: gap_d as u64,
        at_or_sharper_than_reference_s: 500 * sn <= 633 * sd,
    })
}

/// Classify a supercritical shock `(s, a, lambda)` (`s > 19/15`, collapse zone
/// `a * (27 + 16 * A) <= 3`) under and the sharp `s = 9/5` all-sonic
/// second-Green-identity dichotomy.
///
/// See [`crate::certs::shock_stokes_spline::stretched_shock_spline::classify_all_sonic_second_green_cutoff`] for full
/// caller premises.
pub fn classify_all_sonic_second_green_cutoff(
    params: SonicSecondGreenParams,
) -> Result<SonicSecondGreenVerdict, StretchedShockSplineReject> {
    if !valid_pos_sonic(params.s_num, params.s_den)
        || !valid_pos_sonic(params.a_num, params.a_den)
        || !valid_pos_sonic(params.lam_num, params.lam_den)
        || params.a_num >= params.a_den
    {
        return Err(StretchedShockSplineReject::Domain);
    }

    let sn = params.s_num as u128;
    let sd = params.s_den as u128;
    let an = params.a_num as u128;
    let ad = params.a_den as u128;
    let ln = params.lam_num as u128;
    let ld = params.lam_den as u128;

    // Require supercritical s > 19/15.
    if 15 * sn <= 19 * sd {
        return Err(StretchedShockSplineReject::Domain);
    }

    // Material constants: A = a_mat_n / a_mat_d, collapse condition a * (27 + 16 * A) <= 3.
    // Canonical: A = 1 => 43 * a <= 3; WeakSpitzer: A = 5/2 => 67 * a <= 3.
    let (a_mat_n, a_mat_d, collapse_mult) = match params.material {
        ShockMaterialNorm::Canonical => (1_u128, 1_u128, 43_u128),
        ShockMaterialNorm::WeakSpitzer => (5_u128, 2_u128, 67_u128),
    };
    if collapse_mult * an > 3 * ad {
        return Err(StretchedShockSplineReject::Domain);
    }

    // Exact J = (5*sn + 3*sd) / (5*sn), d = 3*(sn - sd) / (4*sn).
    // C(J/2) = d^2/2 + (16*a*A - 3)*J^2 / 96
    //        = (5*s - 9)*(5*s - 3)/(100*s^2) + (a*A/6) * J^2.
    // Over common denominator D_C = 150 * sn^2 * ad * a_mat_d:
    //   C_num = 3 * ad * a_mat_d * (5*sn - 9*sd)*(5*sn - 3*sd) / 2  -> use D_C = 300 * sn^2 * ad * a_mat_d:
    //   term_base = 3 * ad * a_mat_d * (5*sn - 9*sd)*(5*sn - 3*sd)
    //   term_exch = 2 * an * a_mat_n * (5*sn + 3*sd)^2
    // Check:
    //   term_base / D_C = (5*s - 9)*(5*s - 3) / (100*s^2)
    //   term_exch / D_C = 2 * (an*a_mat_n)/(ad*a_mat_d) * (5*s + 3)^2 / (300*s^2)
    //                   = (a*A/6) * ((5*s + 3)/(5*s))^2 = (a*A/6) * J^2! EXACT!
    let uniform_to_zero_blend = 5 * sn > 9 * sd;
    let j_n = 5 * sn + 3 * sd;
    let exch_term = 2 * an * a_mat_n * j_n * j_n;

    let c_num_pos: u128 = if uniform_to_zero_blend {
        let base_pos = 3 * ad * a_mat_d * (5 * sn - 9 * sd) * (5 * sn - 3 * sd);
        base_pos + exch_term
    } else {
        // 5*sn <= 9*sd and 15*sn > 19*sd => 5*sn > 3*sd strictly.
        let base_neg = 3 * ad * a_mat_d * (9 * sd - 5 * sn) * (5 * sn - 3 * sd);
        if exch_term <= base_neg {
            return Ok(SonicSecondGreenVerdict::SubNineFifthsSonicFailure);
        }
        exch_term - base_neg
    };

    // Exact cutoff inequality:
    //   lambda > (1 - a) * c * (J / 2)^7 / (7 * C(J / 2))
    // where C(J / 2) = c_num_pos / (300 * sn^2 * ad * a_mat_d), J/2 = j_n / (10 * sn), (1 - a) = (ad - an) / ad.
    // Simplify:
    //   RHS = ((ad - an) / ad) * c * (j_n^7 / (10^7 * sn^7)) * (300 * sn^2 * ad * a_mat_d) / (7 * c_num_pos)
    //       = c * (ad - an) * 3 * a_mat_d * j_n^7 / (700_000 * sn^5 * c_num_pos).
    // Check: 300 / (7 * 10^7) = 3 / 700_000, ad cancels, sn^2 / sn^7 = 1 / sn^5!
    //
    // Canonical (c = 1, a_mat_d = 1):
    //   ln / ld > 3 * (ad - an) * j_n^7 / (700_000 * sn^5 * c_num_pos)
    //   <==> 700_000 * ln * sn^5 * c_num_pos > 3 * ld * (ad - an) * j_n^7.
    //
    // WeakSpitzer (c = (10/3)^(5/2), c^2 = 10^5 / 243, a_mat_d = 2):
    //   Square both positive sides:
    //   (ln / ld)^2 > (10^5 / 243) * 36 * (ad - an)^2 * j_n^14 / (49 * 10^10 * sn^10 * c_num_pos^2)
    //               = 4 * (ad - an)^2 * j_n^14 / (27 * 49 * 10^5 * sn^10 * c_num_pos^2)
    //               = 4 * (ad - an)^2 * j_n^14 / (132_300_000 * sn^10 * c_num_pos^2).
    //   Wait: 36 / 243 = 4 / 27, 10^5 / (49 * 10^10) = 1 / (49 * 10^5), 27 * 49 * 10^5 = 132_300_000!
    //   And compare cleanly via sqrt-free U512 (wait: j_n <= 8*10^4 => j_n^7 <= 2.1e34, j_n^14 <= 4.4e68)!
    //   In U512 (max ~1.34e154), even the squared WeakSpitzer comparison fits with >70 digits to spare!
    let b_num = ad - an;
    let Some(jn7) = u128_pow7_u512(j_n) else {
        return Err(StretchedShockSplineReject::Overflow);
    };
    let Some(sn5) = u128_pow5_u512(sn) else {
        return Err(StretchedShockSplineReject::Overflow);
    };

    let excluded = match params.material {
        ShockMaterialNorm::Canonical => {
            let Some(l1) = u512_mul_u64(sn5, 700_000) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            let Some(l2) = u512_mul_u128(l1, ln) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            let Some(lhs) = u512_mul_u128(l2, c_num_pos) else {
                return Err(StretchedShockSplineReject::Overflow);
            };

            let Some(r1) = u512_mul_u64(jn7, 3) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            let Some(r2) = u512_mul_u128(r1, ld * b_num) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            u512_lt(r2, lhs)
        }
        ShockMaterialNorm::WeakSpitzer => {
            // Compare 132_300_000 * ln^2 * sn^10 * c_num_pos^2 > 4 * ld^2 * b_num^2 * j_n^14.
            // Simplify common factor 4:
            //   33_075_000 * ln^2 * sn^10 * c_num_pos^2 > ld^2 * b_num^2 * j_n^14.
            // Build sn^10 = sn^5 * sn^5 (via successive u128 mul since sn <= 10^4 => sn^2 <= 10^8).
            let sn2 = sn * sn;
            let Some(l1) = u512_mul_u128(sn5, sn2 * sn2) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            let Some(l2) = u512_mul_u128(l1, sn) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            let Some(l3) = u512_mul_u64(l2, 33_075_000) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            let Some(l4) = u512_mul_u128(l3, ln * ln) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            let Some(l5) = u512_mul_u128(l4, c_num_pos) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            let Some(lhs) = u512_mul_u128(l5, c_num_pos) else {
                return Err(StretchedShockSplineReject::Overflow);
            };

            let jn2 = j_n * j_n;
            let Some(r1) = u512_mul_u128(jn7, jn2 * jn2) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            let Some(r2) = u512_mul_u128(r1, jn2 * j_n) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            let Some(r3) = u512_mul_u128(r2, ld * ld) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            let Some(rhs) = u512_mul_u128(r3, b_num * b_num) else {
                return Err(StretchedShockSplineReject::Overflow);
            };
            u512_lt(rhs, lhs)
        }
    };

    if excluded {
        Ok(SonicSecondGreenVerdict::ExcludedBySecondGreen {
            uniform_to_zero_blend,
        })
    } else {
        Ok(SonicSecondGreenVerdict::BelowSecondGreenCutoff {
            uniform_to_zero_blend,
        })
    }
}
