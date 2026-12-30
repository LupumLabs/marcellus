//! Pure safe `core`-only Tier-1 kernels for preconditioned `X_2` radii-polynomial gates,
//! weighted-commutator mixed-inverse bounds, and weighted-Gram radii gates.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit
//! `while` loops, zero closures, zero `?`, zero floats, and zero integer division or modulo.

use crate::exact_limbs::{
    u256_add, u256_from_u128, u256_mul_wide, u512_from_u64, u512_from_u128, u512_le, u512_lt,
    u512_mul_u64, u512_mul_u128, u640_from_u128, u640_lt, u640_mul_u64,
};

use super::ShadowCertReject;

// ---------------------------------------------------------------------------
// 1. Fused Preconditioned X_2 Radii Gate: 4 * t * q * beta^2 * Y < (1 - delta)^2
// ---------------------------------------------------------------------------

/// Input contract for [`verify_preconditioned_x2_radii_gate`](super::super::verify_preconditioned_x2_radii_gate) (`(C6)`).
///
/// Certifies the strict rational discriminant `4 * t * q * beta^2 * Y < (1 - delta)^2`
/// with `0 <= delta < 1` directly, avoiding any intermediate upward rounding of
/// `S_2 = beta / (1 - delta)` (e.g. rejecting `3140.4` against the exact `3140.371465...`
/// threshold at `t = 15, q_2 = 1690, Y = 10^-12`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PreconditionedX2RadiiParams {
    /// Positive Hall/time factor numerator `t = t_num / t_den > 0`.
    pub t_num: u64,
    /// Positive Hall/time factor denominator `t_den > 0`.
    pub t_den: u64,
    /// Positive nonlinear `X_2` constant numerator `q = q_num / q_den > 0`.
    pub q_num: u64,
    /// Positive nonlinear `X_2` constant denominator `q_den > 0`.
    pub q_den: u64,
    /// Positive right-preconditioner norm numerator `beta = beta_num / beta_den > 0`.
    pub beta_num: u64,
    /// Positive right-preconditioner norm denominator `beta_den > 0`.
    pub beta_den: u64,
    /// Nonnegative contraction defect numerator `0 <= delta = delta_num / delta_den < 1`.
    pub delta_num: u64,
    /// Positive contraction defect denominator `delta_den > delta_num`.
    pub delta_den: u64,
    /// Nonnegative residual bound numerator `Y = y_num / y_den >= 0`.
    pub y_num: u64,
    /// Positive residual bound denominator `y_den > 0` (supports `10^12..10^36`).
    pub y_den: u128,
}

/// Verify `(C6)` scalar inequality division-free in exact `U640`:
/// `0 <= delta < 1` and `4 * t * q * beta^2 * Y < (1 - delta)^2`.
///
/// **Caller premises**: Verifies only the scalar inequality. Concluding a unique root in a
/// contraction ball in `V` requires independently verifying `m in V`, `F(V) subseteq V`,
/// `A = DF(m)|_V` at that same midpoint `m`, `A(V) subseteq V`, `M(V) subseteq V`,
/// a self-adjoint positive-definite endomorphism `P = P^* > 0` on `V`,
/// `beta >= ||P M|_V||_2`, `delta >= ||I_V - A M|_V||_2`, centered remainder bounds
/// `||R_m(w)|| <= t q ||P w||^2` and `||R_m(u) - R_m(v)|| <= t q (||P u|| + ||P v||) ||P(u - v)||`,
/// and `Y >= ||F(m)||`, all measured in the **same base norm** on `V`: either the discrete Hodge
/// norm `||u_flux||_W = sqrt(n) * ||u_flux||_2` on face-integrated flux entries, or equivalently
/// the volume-weighted `L^2` norm `||u_field||_{2,h} = n^(-3/2) * ||u_field||_2` after dividing
/// face-integrated entries by face area `h^2 = n^(-2)` (`u_field = n^2 u_flux`), with `||P w||`
/// induced by that same base norm.
pub const fn verify_preconditioned_x2_radii_gate(
    p: PreconditionedX2RadiiParams,
) -> Result<(), ShadowCertReject> {
    if p.t_num == 0
        || p.t_den == 0
        || p.q_num == 0
        || p.q_den == 0
        || p.beta_num == 0
        || p.beta_den == 0
        || p.delta_den == 0
        || p.delta_num >= p.delta_den
        || p.y_den == 0
    {
        return Err(ShadowCertReject::Domain);
    }
    if p.y_num == 0 {
        return Ok(());
    }
    let gap = p.delta_den - p.delta_num; // > 0

    // LHS = 4 * t_num * q_num * beta_num^2 * y_num * delta_den^2
    let Some(l1) = u640_mul_u64(u640_from_u128(4), p.t_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l2) = u640_mul_u64(l1, p.q_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l3) = u640_mul_u64(l2, p.beta_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l4) = u640_mul_u64(l3, p.beta_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l5) = u640_mul_u64(l4, p.y_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l6) = u640_mul_u64(l5, p.delta_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs) = u640_mul_u64(l6, p.delta_den) else {
        return Err(ShadowCertReject::Overflow);
    };

    // RHS = gap^2 * t_den * q_den * beta_den^2 * y_den
    let Some(r1) = u640_mul_u64(u640_from_u128(p.y_den), gap) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(r2) = u640_mul_u64(r1, gap) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(r3) = u640_mul_u64(r2, p.t_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(r4) = u640_mul_u64(r3, p.q_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(r5) = u640_mul_u64(r4, p.beta_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs) = u640_mul_u64(r5, p.beta_den) else {
        return Err(ShadowCertReject::Overflow);
    };

    if u640_lt(lhs, rhs) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}

// ---------------------------------------------------------------------------
// 2. Weighted-Commutator (A4) and Weighted-Gram (A5) Mixed-Inverse Gates
// ---------------------------------------------------------------------------

/// Input contract for [`verify_weighted_commutator_mixed_inverse`](super::super::verify_weighted_commutator_mixed_inverse) (`(A4)`).
///
/// **Caller premises**: On an invariant subspace `V` (`A(V) subseteq V`) with decomposition
/// `A = P + t (J + L)` where `P = P^* > 0` is self-adjoint positive-definite on `V`,
/// `J = -J^*` is skew-adjoint on `V`, `|t <w, [P, J] w>| <= eps * ||P w||^2` (`0 <= eps < 1`),
/// and `||t L w|| <= ell * ||P w||` for all `w in V`, this kernel verifies only the scalar
/// inequality `(1 + ell * S_2)^2 <= S_2^2 * (1 - eps)`, which is equivalent to
/// `sqrt(1 - eps) - ell >= 1 / S_2 > 0` and (together with the operator premises) implies
/// `||P A^-1|_V||_2 <= S_2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightedCommutatorParams {
    /// Nonnegative commutator fraction numerator `0 <= eps = eps_num / eps_den < 1`.
    pub eps_num: u64,
    /// Positive commutator fraction denominator `eps_den > eps_num`.
    pub eps_den: u64,
    /// Nonnegative lower-order drift ratio numerator `ell = ell_num / ell_den >= 0`.
    pub ell_num: u64,
    /// Positive lower-order drift ratio denominator `ell_den > 0`.
    pub ell_den: u64,
    /// Claimed positive mixed-inverse bound numerator `S_2 = s2_num / s2_den > 0`.
    pub s2_num: u64,
    /// Claimed positive mixed-inverse bound denominator `s2_den > 0`.
    pub s2_den: u64,
}

/// Verify `(A4)` scalar inequality division-free and `sqrt`-free in exact `U512`:
/// `(1 + ell * S_2)^2 <= S_2^2 * (1 - eps)` with `0 <= eps < 1`, `ell >= 0`, `S_2 > 0`.
///
/// **Caller premises**: Verifies only the scalar inequality; concluding `||P A^-1|_V||_2 <= S_2`
/// requires independently verifying `A = P + t (J + L)` on invariant `V`, SPD `P = P^* > 0`,
/// skew-adjoint `J = -J^*` on `V`, `|t <w, [P, J] w>| <= eps ||P w||^2`, and `||t L w|| <= ell ||P w||`.
pub const fn verify_weighted_commutator_mixed_inverse(
    p: WeightedCommutatorParams,
) -> Result<(), ShadowCertReject> {
    if p.eps_den == 0 || p.eps_num >= p.eps_den || p.ell_den == 0 || p.s2_num == 0 || p.s2_den == 0
    {
        return Err(ShadowCertReject::Domain);
    }
    let one_minus_eps = p.eps_den - p.eps_num; // > 0

    let term1 = (p.ell_den as u128) * (p.s2_den as u128);
    let term2 = (p.ell_num as u128) * (p.s2_num as u128);
    let Some(n_u256) = u256_add(u256_from_u128(term1), u256_from_u128(term2)) else {
        return Err(ShadowCertReject::Overflow);
    };
    let n_sq = u256_mul_wide(n_u256, n_u256); // <= 258 bits
    let Some(lhs) = u512_mul_u64(n_sq, p.eps_den) else {
        return Err(ShadowCertReject::Overflow);
    };

    let s2_sq = (p.s2_num as u128) * (p.s2_num as u128);
    let ell_d_sq = (p.ell_den as u128) * (p.ell_den as u128);
    let Some(r1) = u512_mul_u128(u512_from_u128(s2_sq), ell_d_sq) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs) = u512_mul_u64(r1, one_minus_eps) else {
        return Err(ShadowCertReject::Overflow);
    };

    if u512_le(lhs, rhs) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}

/// Input contract for [`verify_weighted_gram_radii_gate`](super::super::verify_weighted_gram_radii_gate) (`(A5)`).
///
/// Given a positive-definite self-adjoint weight `P` (`P = P^*`, `P > 0`) on `V` and a certified
/// lower bound `sigma_B^2 = sb2_num / sb2_den > 0` on
/// `(A P^-1)^* (A P^-1)|_V >= sigma_B^2 I_V` (equivalently `P^-1 A^* A P^-1|_V >= sigma_B^2 I_V`
/// under `P = P^*`, so `S_2^2 = ||P A^-1||_2^2 <= 1 / sigma_B^2`), verifies
/// `4 * t * q * Y < sigma_B^2` directly without taking square roots.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightedGramRadiiParams {
    /// Positive Hall/time factor numerator `t = t_num / t_den > 0`.
    pub t_num: u64,
    /// Positive Hall/time factor denominator `t_den > 0`.
    pub t_den: u64,
    /// Positive nonlinear `X_2` constant numerator `q = q_num / q_den > 0`.
    pub q_num: u64,
    /// Positive nonlinear `X_2` constant denominator `q_den > 0`.
    pub q_den: u64,
    /// Nonnegative residual numerator `Y = y_num / y_den >= 0`.
    pub y_num: u64,
    /// Positive residual denominator `y_den > 0`.
    pub y_den: u128,
    /// Positive weighted-Gram lower bound numerator `sigma_B^2 = sb2_num / sb2_den > 0`.
    pub sb2_num: u128,
    /// Positive weighted-Gram lower bound denominator `sb2_den > 0`.
    pub sb2_den: u128,
}

/// Verify `(A5)` scalar inequality division-free and `sqrt`-free in exact `U512`:
/// `4 * t * q * Y < sigma_B^2`.
///
/// **Caller premises**: Verifies only the scalar inequality. Concluding a unique root in a
/// contraction ball in `V` requires independently verifying `m in V`, `F(V) subseteq V`,
/// `A = DF(m)|_V` at that same midpoint `m`, `A(V) subseteq V`, an invertible (e.g. SPD
/// `P = P^* > 0`) endomorphism `P` on `V` satisfying the actual Gram bound
/// `(A P^-1)^* (A P^-1)|_V >= sigma_B^2 I_V` (equivalently `P^-1 A^* A P^-1|_V >= sigma_B^2 I_V`
/// when `P = P^* > 0`), centered remainder bounds
/// `||R_m(w)|| <= t q ||P w||^2` and `||R_m(u) - R_m(v)|| <= t q (||P u|| + ||P v||) ||P(u - v)||`,
/// and `Y >= ||F(m)||`, all measured in the **same base norm** on `V`: either the discrete Hodge
/// norm `||u_flux||_W = sqrt(n) * ||u_flux||_2` on face-integrated flux entries, or equivalently
/// the volume-weighted `L^2` norm `||u_field||_{2,h} = n^(-3/2) * ||u_field||_2` after dividing
/// face-integrated entries by face area `h^2 = n^(-2)` (`u_field = n^2 u_flux`), with `||P w||`
/// induced by that same base norm.
pub const fn verify_weighted_gram_radii_gate(
    p: WeightedGramRadiiParams,
) -> Result<(), ShadowCertReject> {
    if p.t_num == 0
        || p.t_den == 0
        || p.q_num == 0
        || p.q_den == 0
        || p.y_den == 0
        || p.sb2_num == 0
        || p.sb2_den == 0
    {
        return Err(ShadowCertReject::Domain);
    }
    if p.y_num == 0 {
        return Ok(());
    }
    let Some(l1) = u512_mul_u64(u512_from_u64(4), p.t_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l2) = u512_mul_u64(l1, p.q_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(l3) = u512_mul_u64(l2, p.y_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs) = u512_mul_u128(l3, p.sb2_den) else {
        return Err(ShadowCertReject::Overflow);
    };

    let Some(r1) = u512_mul_u64(u512_from_u128(p.sb2_num), p.t_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(r2) = u512_mul_u64(r1, p.q_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs) = u512_mul_u128(r2, p.y_den) else {
        return Err(ShadowCertReject::Overflow);
    };

    if u512_lt(lhs, rhs) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}
