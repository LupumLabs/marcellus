//! Pure safe `core`-only Tier-1 kernels for fractional-`theta` comparison, skew-independent
//! midpoint space-time energy gains, and HSS/Chebyshev normal-equation residual bounds.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit
//! `while` loops, zero closures, zero `?`, zero floats, and zero integer division or modulo.

use crate::exact_limbs::{
    u256_le, u256_mul_u128_exact, u512_from_u128, u512_le, u512_mul_u64, u512_mul_u128,
    u640_from_u128, u640_lt, u640_mul_u64,
};

use super::ShadowCertReject;

/// Maximum fixed-power iteration count in [`verify_hss_right_residual_bound`](super::super::verify_hss_right_residual_bound) and
/// [`verify_chebyshev_normal_residual_bound`](super::super::verify_chebyshev_normal_residual_bound) (bounds `while` loop iterations and bit growth).
pub const MAX_RESIDUAL_POWER_STEPS: u32 = 32;

// ---------------------------------------------------------------------------
// 1. Fractional Theta = 7/4 vs Theta = 2 Gate
// ---------------------------------------------------------------------------

/// Input contract for [`verify_fractional_theta_7_over_4_gate`](super::super::verify_fractional_theta_7_over_4_gate) (`(E6)` at `theta = 7/4`).
///
/// Compares the chosen radii upper-bound envelopes under `T_theta^2 <= S_2^theta * (S_2^*)^(2 - theta)`:
/// the `theta = 7/4` upper bound strictly beats the `theta = 2` upper bound iff
/// `q_{7/4} * (S_2^* / S_2)^(1/4) < q_2`, equivalently `q_{7/4}^4 * S_2^* < q_2^4 * S_2`.
/// (The interpolation inequality alone compares these upper-bound envelopes, not sharp operator norms.)
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FractionalThetaGateParams {
    /// Positive `theta = 7/4` nonlinear constant numerator `q_{7/4} = q_74_num / q_74_den`.
    pub q_74_num: u64,
    /// Positive `theta = 7/4` nonlinear constant denominator.
    pub q_74_den: u64,
    /// Positive `theta = 2` nonlinear constant numerator `q_2 = q_2_num / q_2_den`.
    pub q_2_num: u64,
    /// Positive `theta = 2` nonlinear constant denominator.
    pub q_2_den: u64,
    /// Positive adjoint mixed-inverse norm numerator `S_2^* = s2_adj_num / s2_adj_den`.
    pub s2_adj_num: u64,
    /// Positive adjoint mixed-inverse norm denominator.
    pub s2_adj_den: u64,
    /// Positive primal mixed-inverse norm numerator `S_2 = s2_num / s2_den`.
    pub s2_num: u64,
    /// Positive primal mixed-inverse norm denominator.
    pub s2_den: u64,
}

/// Verify `(E6)` at `theta = 7/4` division-free in exact `U640` (covers all 10 `u64` factors):
/// `q_{7/4}^4 * S_2^* < q_2^4 * S_2`.
pub const fn verify_fractional_theta_7_over_4_gate(
    p: FractionalThetaGateParams,
) -> Result<(), ShadowCertReject> {
    if p.q_74_num == 0
        || p.q_74_den == 0
        || p.q_2_num == 0
        || p.q_2_den == 0
        || p.s2_adj_num == 0
        || p.s2_adj_den == 0
        || p.s2_num == 0
        || p.s2_den == 0
    {
        return Err(ShadowCertReject::Domain);
    }
    let Some(l1) = u640_mul_u64(u640_from_u128(p.q_74_num as u128), p.q_74_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l2) = u640_mul_u64(l1, p.q_74_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l3) = u640_mul_u64(l2, p.q_74_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l4) = u640_mul_u64(l3, p.q_2_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l5) = u640_mul_u64(l4, p.q_2_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l6) = u640_mul_u64(l5, p.q_2_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l7) = u640_mul_u64(l6, p.q_2_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l8) = u640_mul_u64(l7, p.s2_adj_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs) = u640_mul_u64(l8, p.s2_den) else {
        return Err(ShadowCertReject::Overflow);
    };

    let Some(r1) = u640_mul_u64(u640_from_u128(p.q_2_num as u128), p.q_2_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(r2) = u640_mul_u64(r1, p.q_2_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(r3) = u640_mul_u64(r2, p.q_2_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(r4) = u640_mul_u64(r3, p.q_74_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(r5) = u640_mul_u64(r4, p.q_74_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(r6) = u640_mul_u64(r5, p.q_74_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(r7) = u640_mul_u64(r6, p.q_74_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(r8) = u640_mul_u64(r7, p.s2_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs) = u640_mul_u64(r8, p.s2_adj_den) else {
        return Err(ShadowCertReject::Overflow);
    };

    if u640_lt(lhs, rhs) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}

// ---------------------------------------------------------------------------
// 2. Skew-Independent Midpoint Energy Space-Time Gains (ST5-ST6)
// ---------------------------------------------------------------------------

/// Input contract for [`verify_midpoint_energy_gain`](super::super::verify_midpoint_energy_gain) (`(ST5)-(ST6)`).
///
/// For the forced implicit-midpoint recurrence `(e_j - e_{j-1}) + Z_j (e_j + e_{j-1}) / 2 = d_j`
/// with zero initial error `e_0 = 0`, midpoint average `a_j = (e_j + e_{j-1}) / 2`, uniform
/// coercivity `Sym(G Z_j) >= p_0 G`, and metric equivalence `g_min I <= G <= g_max I`, the
/// energy identity `(||e_M||_G^2)/2 + p_0 ||a||_{G, l^2}^2 <= ||a||_{G, l^2} ||d||_{G, l^2}`
/// yields the skew-independent bounds (valid for arbitrary skew Hall parts):
/// - `||a||_{l^2} <= K_a ||d||_{l^2}` certified by `p_0^2 * g_min * K_a^2 >= g_max` (`K_a >= sqrt(g_max / g_min) / p_0`);
/// - `max_j ||e_j|| <= K_e ||d||_{l^2}` certified by `2 * p_0 * g_min * K_e^2 >= g_max` (`K_e >= sqrt(g_max / g_min) / sqrt(2 p_0)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MidpointEnergyGainParams {
    /// Positive coercivity margin `p_0 = p0_num / p0_den > 0`.
    pub p0_num: u64,
    /// Positive coercivity margin denominator.
    pub p0_den: u64,
    /// Positive lower metric equivalence bound `0 < g_min <= g_max` (common denominator).
    pub g_min_num: u64,
    /// Positive upper metric equivalence bound `g_max >= g_min` (common denominator).
    pub g_max_num: u64,
    /// Claimed positive midpoint `l^2` gain `K_a = k_a_num / k_a_den`.
    pub k_a_num: u64,
    /// Positive midpoint gain denominator.
    pub k_a_den: u64,
    /// Claimed positive endpoint `l^inf` gain `K_e = k_e_num / k_e_den`.
    pub k_e_num: u64,
    /// Positive endpoint gain denominator.
    pub k_e_den: u64,
}

/// Verify `(ST5)-(ST6)` skew-independent midpoint/endpoint energy gains in exact `U512`:
/// `p_0^2 * g_min * K_a^2 >= g_max` and `2 * p_0 * g_min * K_e^2 >= g_max`.
pub const fn verify_midpoint_energy_gain(
    p: MidpointEnergyGainParams,
) -> Result<(), ShadowCertReject> {
    if p.p0_num == 0
        || p.p0_den == 0
        || p.g_min_num == 0
        || p.g_max_num < p.g_min_num
        || p.k_a_num == 0
        || p.k_a_den == 0
        || p.k_e_num == 0
        || p.k_e_den == 0
    {
        return Err(ShadowCertReject::Domain);
    }

    let p0_n2 = (p.p0_num as u128) * (p.p0_num as u128);
    let ka_n2 = (p.k_a_num as u128) * (p.k_a_num as u128);
    let Some(a_l1) = u512_mul_u128(u512_from_u128(p0_n2), ka_n2) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(a_lhs) = u512_mul_u64(a_l1, p.g_min_num) else {
        return Err(ShadowCertReject::Overflow);
    };

    let p0_d2 = (p.p0_den as u128) * (p.p0_den as u128);
    let ka_d2 = (p.k_a_den as u128) * (p.k_a_den as u128);
    let Some(a_r1) = u512_mul_u128(u512_from_u128(p0_d2), ka_d2) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(a_rhs) = u512_mul_u64(a_r1, p.g_max_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    if !u512_le(a_rhs, a_lhs) {
        return Err(ShadowCertReject::MarginFailed);
    }

    let ke_n2 = (p.k_e_num as u128) * (p.k_e_num as u128);
    let Some(e_l1) = u512_mul_u64(u512_from_u128(ke_n2), p.p0_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(e_l2) = u512_mul_u64(e_l1, p.g_min_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(e_lhs) = u512_mul_u64(e_l2, 2) else {
        return Err(ShadowCertReject::Overflow);
    };

    let ke_d2 = (p.k_e_den as u128) * (p.k_e_den as u128);
    let Some(e_r1) = u512_mul_u64(u512_from_u128(ke_d2), p.p0_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(e_rhs) = u512_mul_u64(e_r1, p.g_max_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    if !u512_le(e_rhs, e_lhs) {
        return Err(ShadowCertReject::MarginFailed);
    }
    Ok(())
}

// ---------------------------------------------------------------------------
// 3. HSS Right-Residual & Chebyshev Normal-Equation Residual Bounds
// ---------------------------------------------------------------------------

/// Input contract for [`verify_hss_right_residual_bound`](super::super::verify_hss_right_residual_bound).
///
/// Conditional on `0 < mu I <= H <= L I` (`H = Sym(A_V)`), verifies after `steps` exact HSS
/// iterations with shift `alpha > 0` started from the zero approximate inverse (`M_0 = 0`, where
/// `||I - A M_0||_2 = 1`) that the right-residual contraction bound
/// `((alpha + L) / (alpha + mu)) * q_alpha^steps <= delta` holds, where
/// `q_alpha = max(|L - alpha| / (L + alpha), |alpha - mu| / (alpha + mu))`.
/// For a warm start `M_0 != 0`, the right-residual bound carries the additional initial factor
/// `||I - A M_0||_2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HssRightResidualParams {
    /// Positive lower Hermitian eigenvalue bound `mu > 0` (common scale with `l_bound, alpha`).
    pub mu: u64,
    /// Upper Hermitian eigenvalue bound `L >= mu`.
    pub l_bound: u64,
    /// Positive HSS shift `alpha > 0` (same scale as `mu, l_bound`).
    pub alpha: u64,
    /// Iteration count `1 <= steps <= MAX_RESIDUAL_POWER_STEPS`.
    pub steps: u32,
    /// Target residual contraction numerator `0 < delta = delta_num / delta_den < 1`.
    pub delta_num: u64,
    /// Target residual contraction denominator `delta_den > delta_num`.
    pub delta_den: u64,
}

/// Verify the exact HSS right-residual contraction bound division-free in `U2304`
/// (covers all `u64` inputs up to `MAX_RESIDUAL_POWER_STEPS = 32` without overflow).
pub const fn verify_hss_right_residual_bound(
    p: HssRightResidualParams,
) -> Result<(), ShadowCertReject> {
    if p.mu == 0
        || p.l_bound < p.mu
        || p.alpha == 0
        || p.steps == 0
        || p.steps > MAX_RESIDUAL_POWER_STEPS
        || p.delta_num == 0
        || p.delta_den == 0
        || p.delta_num >= p.delta_den
    {
        return Err(ShadowCertReject::Domain);
    }
    let a = p.alpha as u128;
    let m = p.mu as u128;
    let l = p.l_bound as u128;

    let q1_num = l.abs_diff(a);
    let q1_den = l + a;
    let q2_num = a.abs_diff(m);
    let q2_den = a + m;

    let lhs_cmp = u256_mul_u128_exact(q1_num, q2_den);
    let rhs_cmp = u256_mul_u128_exact(q2_num, q1_den);
    let (q_num, q_den) = if u256_le(rhs_cmp, lhs_cmp) {
        (q1_num, q1_den)
    } else {
        (q2_num, q2_den)
    };

    let mut lhs = u2304_from_u128(a + l);
    let mut rhs = u2304_from_u128(a + m);
    let mut step = 0_u32;
    while step < p.steps {
        let Some(next_l) = u2304_mul_u128(lhs, q_num) else {
            return Err(ShadowCertReject::Overflow);
        };
        let Some(next_r) = u2304_mul_u128(rhs, q_den) else {
            return Err(ShadowCertReject::Overflow);
        };
        lhs = next_l;
        rhs = next_r;
        step += 1;
    }
    let Some(lhs_final) = u2304_mul_u128(lhs, p.delta_den as u128) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs_final) = u2304_mul_u128(rhs, p.delta_num as u128) else {
        return Err(ShadowCertReject::Overflow);
    };

    if u2304_le(lhs_final, rhs_final) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}

/// Input contract for [`verify_chebyshev_normal_residual_bound`](super::super::verify_chebyshev_normal_residual_bound).
///
/// Conditional on `0 < gamma <= sigma_min(A_V) <= sigma_max(A_V) <= L_A` (same scale as `A_V`),
/// verifies after `steps` exact Chebyshev normal-equation iterations configured with the matching
/// squared spectral interval `[gamma^2, L_A^2]` and started from the zero approximate inverse
/// (`M_0 = 0`, where `||I - A M_0||_2 = 1`) that
/// `2 * ((L_A - gamma) / (L_A + gamma))^steps <= delta`.
/// When `L_A == gamma`, the guarantee applies to the corresponding exact scalar inverse step
/// `M_1 = gamma^{-2} A_V^*`. For a warm start `M_0 != 0`, the right-residual bound carries the
/// additional initial factor `||I - A M_0||_2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChebyshevNormalResidualParams {
    /// Positive lower singular-value bound `gamma > 0` (same scale as `l_a`).
    pub gamma: u64,
    /// Upper singular-value bound `L_A >= gamma`.
    pub l_a: u64,
    /// Iteration count `1 <= steps <= MAX_RESIDUAL_POWER_STEPS`.
    pub steps: u32,
    /// Target residual contraction numerator `0 < delta = delta_num / delta_den < 1`.
    pub delta_num: u64,
    /// Target residual contraction denominator `delta_den > delta_num`.
    pub delta_den: u64,
}

/// Verify the exact Chebyshev normal-equation contraction bound division-free in `U2304`
/// (covers all `u64` inputs up to `MAX_RESIDUAL_POWER_STEPS = 32` without overflow).
pub const fn verify_chebyshev_normal_residual_bound(
    p: ChebyshevNormalResidualParams,
) -> Result<(), ShadowCertReject> {
    if p.gamma == 0
        || p.l_a < p.gamma
        || p.steps == 0
        || p.steps > MAX_RESIDUAL_POWER_STEPS
        || p.delta_num == 0
        || p.delta_den == 0
        || p.delta_num >= p.delta_den
    {
        return Err(ShadowCertReject::Domain);
    }
    let diff = (p.l_a as u128) - (p.gamma as u128);
    let sum = (p.l_a as u128) + (p.gamma as u128);

    let mut lhs = u2304_from_u128(2);
    let mut rhs = u2304_from_u128(1);
    let mut step = 0_u32;
    while step < p.steps {
        let Some(next_l) = u2304_mul_u128(lhs, diff) else {
            return Err(ShadowCertReject::Overflow);
        };
        let Some(next_r) = u2304_mul_u128(rhs, sum) else {
            return Err(ShadowCertReject::Overflow);
        };
        lhs = next_l;
        rhs = next_r;
        step += 1;
    }
    let Some(lhs_final) = u2304_mul_u128(lhs, p.delta_den as u128) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs_final) = u2304_mul_u128(rhs, p.delta_num as u128) else {
        return Err(ShadowCertReject::Overflow);
    };

    if u2304_le(lhs_final, rhs_final) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}

/// Little-endian 2304-bit unsigned integer (`36 * u64`) covering 32-step `u64` residual powers.
type U2304 = [u64; 36];

const fn u2304_from_u128(v: u128) -> U2304 {
    let mut out = [0_u64; 36];
    out[0] = v as u64;
    out[1] = (v >> 64) as u64;
    out
}

const fn u2304_mul_u64(a: U2304, b: u64) -> Option<U2304> {
    let mut out = [0_u64; 36];
    let mut carry = 0_u128;
    let mut i = 0_usize;
    while i < 36 {
        let prod = (a[i] as u128) * (b as u128) + carry;
        out[i] = prod as u64;
        carry = prod >> 64;
        i += 1;
    }
    if carry != 0 { None } else { Some(out) }
}

const fn u2304_mul_u128(a: U2304, b: u128) -> Option<U2304> {
    let b_lo = b as u64;
    let b_hi = (b >> 64) as u64;
    let Some(mut out) = u2304_mul_u64(a, b_lo) else {
        return None;
    };
    if b_hi == 0 {
        return Some(out);
    }
    if a[35] != 0 {
        return None;
    }
    let Some(hi) = u2304_mul_u64(a, b_hi) else {
        return None;
    };
    if hi[35] != 0 {
        return None;
    }
    let mut carry = 0_u128;
    let mut i = 1_usize;
    while i < 36 {
        let sum = (out[i] as u128) + (hi[i - 1] as u128) + carry;
        out[i] = sum as u64;
        carry = sum >> 64;
        i += 1;
    }
    if carry != 0 { None } else { Some(out) }
}

const fn u2304_le(a: U2304, b: U2304) -> bool {
    let mut i = 36_usize;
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
