//! Pure safe `core`-only Tier-1 kernels for mesh-uniform `H^2` Hall-CT mixed-inverse
//! bounds, tightened `336/625` `L^2` nonlinear discriminants, Neumann right-preconditioner
//! bounds, short-rational `X_2` radii polynomials, staged Q64 two-block space-time Schur
//! certificates, and neutral-mode drift budgets.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit
//! `while` loops, zero closures, zero `?`, zero floats, and zero integer division or modulo.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use crate::exact_limbs::{
    U512, u256_add, u256_bit_len, u256_le, u256_lt, u256_mul, u256_mul_wide, u512_add,
    u512_from_u128, u512_le, u512_lt, u512_mul_u64, u512_mul_u128, u512_mul_u256, u640_from_u128,
    u640_lt, u640_mul_u64,
};
pub use crate::outward_log::kernel::U256;

mod energy_and_residuals;
mod factored_inertia_kyp;
mod ideal_witness;
mod mixed_radii;
mod schur_comparison;

pub use energy_and_residuals::{
    ChebyshevNormalResidualParams, FractionalThetaGateParams, HssRightResidualParams,
    MAX_RESIDUAL_POWER_STEPS, MidpointEnergyGainParams, verify_chebyshev_normal_residual_bound,
    verify_fractional_theta_7_over_4_gate, verify_hss_right_residual_bound,
    verify_midpoint_energy_gain,
};
pub use factored_inertia_kyp::{
    AmplificationEnvelope, AugmentedInertiaSummary, AugmentedInertiaTransferParams,
    DecoupledHighKypParams, DecoupledHighKypSummary, DriftHighModeParams, MAX_QUANT_BUDGET_GRID_N,
    MAX_QUANT_FRACTION_BITS, QuantizationBudgetParams, QuantizationBudgetRegime,
    verify_decoupled_high_kyp_margin, verify_factored_augmented_inertia_transfer,
    verify_quantization_envelope_budget, verify_staggered_drift_high_mode_absorption,
};
pub(crate) use ideal_witness::verify_ideal_hall_negative_energy_n8_buffers;
pub use ideal_witness::{
    IDEAL_WITNESS_CELLS, IDEAL_WITNESS_LEN, IDEAL_WITNESS_N, IdealNegativeEnergySummary,
};
pub use mixed_radii::{
    PreconditionedX2RadiiParams, WeightedCommutatorParams, WeightedGramRadiiParams,
    verify_preconditioned_x2_radii_gate, verify_weighted_commutator_mixed_inverse,
    verify_weighted_gram_radii_gate,
};
pub use schur_comparison::{
    BlockSchurMajorantParams, MAX_COMPARISON_DIM, verify_block_schur_mixed_inverse_majorant,
    verify_triangular_m_matrix_comparison, verify_two_weight_block_schur,
};

/// Inclusive upper bound (`1024`) on periodic grid size `n` in [`verify_hall_discriminant_336_625`](super::verify_hall_discriminant_336_625).
pub const MAX_SHARP_HALL_GRID_N: u64 = 1_024;

/// Fail-closed rejection reason shared across `hall_h2_shadow_cert` Tier-1 kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShadowCertReject {
    /// Positivity, grid-size (`n >= 3`), strict ordering (`delta < 1`, `q_hi < 2^64`), or domain failed.
    Domain,
    /// Fixed-width Q64 encoded-integer bit cap exceeded (see [`RadiiQ64Inputs`] and
    /// [`StagedSchurQ64Inputs`] for per-field limits).
    CapExceeded,
    /// Margin, radii-polynomial self-map, contraction, Schur small-gain, or drift budget failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

// ---------------------------------------------------------------------------
// Family 1: Tightened 336/625 Hall-CT L^2 Energy Discriminant
// ---------------------------------------------------------------------------

/// Input contract for [`verify_hall_discriminant_336_625`](super::verify_hall_discriminant_336_625).
///
/// For the unpreconditioned periodic unit-torus (`[0, 1]^3`, `h = 1 / n`, `n >= 3`) face-flux
/// implicit-midpoint equation `F(m) = m - B^- + (tau / 2) * (eta * Delta_h m + Q(m, m)) = 0` on
/// `V = ker(D_2)` equipped with the discrete Hodge / energy norm `||u||_W = sqrt(n) * ||u||_2`:
/// - `n` matches the actual periodic unit-torus mesh side length (`3 <= n <= MAX_SHARP_HALL_GRID_N`);
/// - `gamma = gamma_num / gamma_den > 0` lower-bounds `sigma_{min, W}(DF(m)|_V)`;
/// - `tau_k_num / tau_k_den > 0` is an exact or upward-rounded upper bound on `tau * ||k||_inf`
///   for that same model and timestep;
/// - `Y = y_num / y_den >= 0` upper-bounds the unpreconditioned residual `||F(m)||_W` in `||.||_W`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HallSharpDiscriminantParams {
    /// Periodic unit-torus mesh side length `n` (`3 <= n <= MAX_SHARP_HALL_GRID_N`).
    pub n: u64,
    /// Certified `||.||_W` linear singular-margin numerator `gamma_num > 0`.
    pub gamma_num: u64,
    /// Certified `||.||_W` linear singular-margin denominator `gamma_den > 0`.
    pub gamma_den: u64,
    /// Positive numerator of an exact or upward-rounded upper bound on `tau * ||k||_inf`.
    pub tau_k_num: u64,
    /// Positive denominator of an exact or upward-rounded upper bound on `tau * ||k||_inf`.
    pub tau_k_den: u64,
    /// Nonnegative unpreconditioned `||F(m)||_W` residual numerator `Y = y_num / y_den`.
    pub y_num: u64,
    /// Positive unpreconditioned `||F(m)||_W` residual denominator `y_den > 0`.
    pub y_den: u64,
}

/// Verify the tightened division-free Hall-CT `L^2` discriminant
/// `336 * n^7 * (tau * ||k||_inf * Y)^2 < 625 * gamma^4` in exact `U640` (`<= 591` bits for all
/// `3 <= n <= MAX_SHARP_HALL_GRID_N` and all `u64` inputs), matching Lean
/// `h2_weighted_am_gm_and_336_over_625_discriminant`.
///
/// **Normalization and caller premises**: Certifies `2 * tau * C_Q * Y = tau * M_new * Y < gamma^2`
/// with symmetric Hessian constant `M_new = 2 * C_Q = (4 * sqrt(21) / 25) * ||k||_inf * n^(7/2)`
/// (`M_new^2 = (336 / 625) * ||k||_inf^2 * n^7`) for the periodic unit-torus staggered Hall-CT
/// stencil `K = C^-`, `U = T_+ K / 4`, `W_n = T_+ T_- F_+ / 32` on `V = ker(D_2)` in
/// `||u||_W = sqrt(n) * ||u||_2` (`||Q(w, w)||_W <= C_Q ||w||_W^2` and
/// `||Q(u, u) - Q(v, v)||_W <= C_Q (||u||_W + ||v||_W) ||u - v||_W`, giving midpoint radii
/// polynomial `Y + (tau * M_new / 4) r^2 <= gamma r`). Concluding a contraction ball in `V`
/// requires independently verifying `m in V`, `F(V) subseteq V`, that `p.n` matches the actual
/// periodic unit-torus mesh side length, that `p.tau_k_num / p.tau_k_den` is an exact or
/// upward-rounded upper bound on `tau * ||k||_inf` for that same model and timestep,
/// `gamma <= sigma_{min, W}(DF(m)|_V)`, `||F(m)||_W <= Y`, and (for any other discretization)
/// that `Q: V x V -> V` is bilinear (or that the centered Newton remainder
/// `R_m(w) = F(m + w) - F(m) - DF(m) w` at that same `m` satisfies
/// `||R_m(w)||_W <= (tau * M_new / 4) ||w||_W^2` and
/// `||R_m(u) - R_m(v)||_W <= (tau * M_new / 4) (||u||_W + ||v||_W) ||u - v||_W` on `V`) with
/// `C_Q <= M_new / 2` in `||.||_W`.
pub const fn verify_hall_discriminant_336_625(
    p: HallSharpDiscriminantParams,
) -> Result<(), ShadowCertReject> {
    if p.n < 3
        || p.n > MAX_SHARP_HALL_GRID_N
        || p.gamma_num == 0
        || p.gamma_den == 0
        || p.tau_k_num == 0
        || p.tau_k_den == 0
        || p.y_den == 0
    {
        return Err(ShadowCertReject::Domain);
    }
    if p.y_num == 0 {
        return Ok(());
    }
    let n = p.n as u128;
    let n2 = n * n;
    let n4 = n2 * n2;
    let coeff_lhs = 336_u128 * n4 * n2 * n; // <= 336 * 2^70 < 2^79

    // LHS = 336 * n^7 * tau_k_num^2 * y_num^2 * gamma_den^4 (<= 79 + 128 + 128 + 256 = 591 bits).
    let Some(lhs_1) = u640_mul_u64(u640_from_u128(coeff_lhs), p.tau_k_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs_2) = u640_mul_u64(lhs_1, p.tau_k_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs_3) = u640_mul_u64(lhs_2, p.y_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs_4) = u640_mul_u64(lhs_3, p.y_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs_5) = u640_mul_u64(lhs_4, p.gamma_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs_6) = u640_mul_u64(lhs_5, p.gamma_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs_7) = u640_mul_u64(lhs_6, p.gamma_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs) = u640_mul_u64(lhs_7, p.gamma_den) else {
        return Err(ShadowCertReject::Overflow);
    };

    // RHS = 625 * gamma_num^4 * tau_k_den^2 * y_den^2 (<= 10 + 256 + 128 + 128 = 522 bits).
    let Some(rhs_1) = u640_mul_u64(u640_from_u128(625), p.gamma_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs_2) = u640_mul_u64(rhs_1, p.gamma_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs_3) = u640_mul_u64(rhs_2, p.gamma_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs_4) = u640_mul_u64(rhs_3, p.gamma_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs_5) = u640_mul_u64(rhs_4, p.tau_k_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs_6) = u640_mul_u64(rhs_5, p.tau_k_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs_7) = u640_mul_u64(rhs_6, p.y_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs) = u640_mul_u64(rhs_7, p.y_den) else {
        return Err(ShadowCertReject::Overflow);
    };

    if u640_lt(lhs, rhs) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}

// ---------------------------------------------------------------------------
// Family 2: Mesh-Uniform Mixed Inverse, Neumann Preconditioner & X_2
// ---------------------------------------------------------------------------

/// Input contract for [`verify_h2_mixed_inverse_envelope`](super::verify_h2_mixed_inverse_envelope).
///
/// Represents positive resistive scale `s = tau * eta / 2 = s_num / s_den > 0`, positive linear
/// `L^2` singular margin `gamma = gamma_num / gamma_den > 0`, half-step `t = t_num / t_den >= 0`,
/// nonnegative commutator constants `C = c_num / cd_den` and `D = d_num / cd_den` (sharing a
/// positive denominator `cd_den > 0`), and claimed mixed-norm inverse upper bound
/// `S_2 = s2_num / s2_den > 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct H2MixedInverseParams {
    /// Positive resistive parameter numerator `s_num > 0` (`s = tau * eta / 2`).
    pub s_num: u64,
    /// Positive resistive parameter denominator `s_den > 0`.
    pub s_den: u64,
    /// Positive `L^2` singular-margin numerator `gamma_num > 0`.
    pub gamma_num: u64,
    /// Positive `L^2` singular-margin denominator `gamma_den > 0`.
    pub gamma_den: u64,
    /// Nonnegative half-step numerator `t = tau / 2 = t_num / t_den`.
    pub t_num: u64,
    /// Positive half-step denominator `t_den > 0`.
    pub t_den: u64,
    /// Nonnegative principal-commutator numerator `C = c_num / cd_den`.
    pub c_num: u64,
    /// Nonnegative drift-commutator numerator `D = d_num / cd_den`.
    pub d_num: u64,
    /// Common positive denominator `cd_den > 0` for `C` and `D`.
    pub cd_den: u64,
    /// Claimed mixed-norm inverse bound numerator `S_2 = s2_num / s2_den > 0`.
    pub s2_num: u64,
    /// Positive claimed mixed-norm inverse bound denominator `s2_den > 0`.
    pub s2_den: u64,
}

/// Verify the mesh-uniform mixed-norm inverse bound
/// `2 + (1 + 2 * t * D + t^2 * C^2 / s) / gamma <= S_2` in exact `U512` (`<= 452` bits for valid
/// `u64` inputs), matching Lean `h1_mesh_uniform_mixed_inverse_bootstrap`.
///
/// **Caller premises**: Conditionally certifies `||(I + s Delta_h) (A|_V)^{-1}||_{2 -> 2} <= S_2`
/// for `A = I + s Delta_h + t (J_b + L_v)` mapping `V = ker(D_2)` into itself (`A(V) subseteq V`)
/// with `Delta_h >= 0` symmetric positive semidefinite satisfying `||nabla_h w||_2^2 <= <w, Delta_h w>`
/// for every `w in V`, `s = tau * eta / 2 > 0`, `t = tau / 2 >= 0`, externally verified Euclidean
/// singular margin `gamma <= sigma_{min, 2}(A|_V)` (which coincides with the Hodge singular margin
/// `sigma_{min, W}(A|_V)` whenever `||.||_W` is a scalar multiple of `||.||_2`, such as isotropic
/// periodic grids), and commutator bounds `C, D` in the same `||.||_2` norm for
/// `|<Delta_h w, (J_b + L_v) w>| <= C ||nabla_h w||_2 ||Delta_h w||_2 + D ||w||_2 ||Delta_h w||_2`.
pub const fn verify_h2_mixed_inverse_envelope(
    p: H2MixedInverseParams,
) -> Result<(), ShadowCertReject> {
    if p.s_num == 0
        || p.s_den == 0
        || p.gamma_num == 0
        || p.gamma_den == 0
        || p.t_den == 0
        || p.cd_den == 0
        || p.s2_num == 0
        || p.s2_den == 0
    {
        return Err(ShadowCertReject::Domain);
    }
    // Clear K = s_num * gamma_num * t_den^2 * cd_den^2 * s2_den (7 u64 factors <= 448 bits):
    //   inner_num = s_num * t_den^2 * cd_den^2
    //             + 2 * s_num * t_num * t_den * d_num * cd_den
    //             + s_den * t_num^2 * c_num^2
    //   LHS = 2 * s2_den * gamma_num * s_num * t_den^2 * cd_den^2
    //       + s2_den * gamma_den * inner_num
    //   RHS = s2_num * gamma_num * s_num * t_den^2 * cd_den^2
    // Rewrite as: gamma_den * s2_den * inner_num <= (s2_num - 2 * s2_den) * gamma_num * s_num * t_den^2 * cd_den^2!
    // If s2_num <= 2 * s2_den, S_2 <= 2 < 2 + 1/gamma, so fail immediately!
    let two_s2_den = 2_u128 * (p.s2_den as u128);
    if (p.s2_num as u128) <= two_s2_den {
        return Err(ShadowCertReject::MarginFailed);
    }
    let s2_excess = (p.s2_num as u128) - two_s2_den;

    let td2 = (p.t_den as u128) * (p.t_den as u128);
    let cd2 = (p.cd_den as u128) * (p.cd_den as u128);

    // Term 1 of inner_num: s_num * td2 * cd2 (<= 320 bits).
    let Some(i1_a) = u512_mul_u128(u512_from_u128(td2), cd2) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(i1) = u512_mul_u64(i1_a, p.s_num) else {
        return Err(ShadowCertReject::Overflow);
    };

    // Term 2 of inner_num: 2 * s_num * t_num * t_den * d_num * cd_den (<= 321 bits).
    let tn_td = (p.t_num as u128) * (p.t_den as u128);
    let dn_cd = (p.d_num as u128) * (p.cd_den as u128);
    let Some(i2_a) = u512_mul_u128(u512_from_u128(tn_td), dn_cd) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(i2) = u512_mul_u128(i2_a, 2_u128 * (p.s_num as u128)) else {
        return Err(ShadowCertReject::Overflow);
    };

    // Term 3 of inner_num: s_den * t_num^2 * c_num^2 (<= 320 bits).
    let tn2 = (p.t_num as u128) * (p.t_num as u128);
    let cn2 = (p.c_num as u128) * (p.c_num as u128);
    let Some(i3_a) = u512_mul_u128(u512_from_u128(tn2), cn2) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(i3) = u512_mul_u64(i3_a, p.s_den) else {
        return Err(ShadowCertReject::Overflow);
    };

    let Some(inner_12) = u512_add(i1, i2) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(inner) = u512_add(inner_12, i3) else {
        return Err(ShadowCertReject::Overflow);
    };

    let gd_s2d = (p.gamma_den as u128) * (p.s2_den as u128);
    let Some(lhs) = u512_mul_u128(inner, gd_s2d) else {
        return Err(ShadowCertReject::Overflow);
    };

    let gn_exc = (p.gamma_num as u128) * s2_excess;
    let Some(rhs) = u512_mul_u128(i1, gn_exc) else {
        return Err(ShadowCertReject::Overflow);
    };

    if u512_le(lhs, rhs) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}

/// Verify the Neumann right-preconditioner mixed-inverse bound
/// `delta < 1` and `beta <= S_2 * (1 - delta)` in exact `U512`, matching Lean
/// `h1_neumann_right_preconditioner_bound`.
///
/// **Caller premises**: Conditionally certifies two-sided invertibility of `A` and
/// `||P A^{-1}|| <= S_2` given that `A` and `M` are linear endomorphisms on the same
/// finite-dimensional space (or bounded linear operators on a Banach space with `A` independently
/// certified injective), together with externally verified `||P M|| <= beta = beta_num / beta_den`
/// and `||I - A M|| <= delta = delta_num / delta_den < 1` in a consistent submultiplicative norm.
pub const fn verify_neumann_right_preconditioner(
    beta_num: u64,
    beta_den: u64,
    delta_num: u64,
    delta_den: u64,
    s2_num: u64,
    s2_den: u64,
) -> Result<(), ShadowCertReject> {
    if beta_den == 0 || delta_den == 0 || s2_num == 0 || s2_den == 0 || delta_num >= delta_den {
        return Err(ShadowCertReject::Domain);
    }
    let one_minus_d = (delta_den - delta_num) as u128;
    // beta_num * delta_den * s2_den <= s2_num * one_minus_d * beta_den (<= 192 bits).
    let lhs_a = (beta_num as u128) * (delta_den as u128);
    let Some(lhs) = u512_mul_u64(u512_from_u128(lhs_a), s2_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let rhs_a = (s2_num as u128) * one_minus_d;
    let Some(rhs) = u512_mul_u64(u512_from_u128(rhs_a), beta_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    if u512_le(lhs, rhs) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}

/// Input contract for [`verify_x2_radii_short_rational`](super::verify_x2_radii_short_rational).
///
/// Represents positive half-step `t = t_num / t_den > 0`, positive quadratic `X_2` constant
/// `q_2 = q2_num / q2_den`, positive mixed-norm inverse bound `S_2 = s2_num / s2_den`, and
/// nonnegative `L^2` residual `Y = y_num / y_den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct X2RadiiShortParams {
    /// Positive half-step numerator `t = tau / 2 = t_num / t_den > 0`.
    pub t_num: u64,
    /// Positive half-step denominator `t_den > 0`.
    pub t_den: u64,
    /// Positive `X_2` quadratic remainder Lipschitz constant numerator `q2_num > 0`.
    pub q2_num: u64,
    /// Positive `X_2` quadratic remainder Lipschitz constant denominator `q2_den > 0`.
    pub q2_den: u64,
    /// Positive mixed-norm inverse bound numerator `s2_num > 0`.
    pub s2_num: u64,
    /// Positive mixed-norm inverse bound denominator `s2_den > 0`.
    pub s2_den: u64,
    /// Nonnegative `L^2` residual numerator `Y = y_num / y_den`.
    pub y_num: u64,
    /// Positive `L^2` residual denominator `y_den > 0` (`u128`, resolving `Y` down to `~3e-39`).
    pub y_den: u128,
}

/// Verify the short-rational `X_2` radii discriminant
/// `4 * t * q_2 * S_2^2 * Y < 1` in exact `U512` (`<= 384` bits, resolving `Y ~ 10^-24` without
/// Q64 underflow or overflow for all valid inputs).
///
/// **Caller premises**: Conditionally certifies a unique root in an `X_2` contraction ball for
/// `F(m) = m - B^- + t * (eta Delta_h m + Q(m, m)) = 0` on `V = ker(D_2)` (`t = tau / 2 > 0`,
/// `||w||_{X_2} = ||(I + s Delta_h) w||_2`) where `Q: V x V -> V` is **bilinear** (so the centered
/// Newton remainder `F(m + w) - F(m) - DF(m) w` equals `t * Q(w, w)` identically) and the caller
/// independently verifies:
/// - `||(I + s Delta_h) (A|_V)^{-1}||_{2 -> 2} <= S_2` for **`A = DF(m)|_V` at the same midpoint
///   `m`** used to evaluate `||F(m)||_2 <= Y`,
/// - `||Q(w, w)||_2 <= q_2 ||w||_{X_2}^2` and
///   `||Q(u, u) - Q(v, v)||_2 <= q_2 (||u||_{X_2} + ||v||_{X_2}) ||u - v||_{X_2}` for increments
///   `u, v, w in V` in the same norm scaling, and
/// - `V`-invariance of `F` and `m in V`.
pub const fn verify_x2_radii_short_rational(p: X2RadiiShortParams) -> Result<(), ShadowCertReject> {
    if p.t_num == 0
        || p.t_den == 0
        || p.q2_num == 0
        || p.q2_den == 0
        || p.s2_num == 0
        || p.s2_den == 0
        || p.y_den == 0
    {
        return Err(ShadowCertReject::Domain);
    }
    if p.y_num == 0 {
        return Ok(());
    }
    // 4 * t_num * q2_num * s2_num^2 * y_num < t_den * q2_den * s2_den^2 * y_den (<= 384 bits).
    let tq_n = (p.t_num as u128) * (p.q2_num as u128);
    let s2_n2 = (p.s2_num as u128) * (p.s2_num as u128);
    let Some(lhs_a) = u512_mul_u128(u512_from_u128(tq_n), s2_n2) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs) = u512_mul_u128(lhs_a, 4_u128 * (p.y_num as u128)) else {
        return Err(ShadowCertReject::Overflow);
    };

    let tq_d = (p.t_den as u128) * (p.q2_den as u128);
    let s2_d2 = (p.s2_den as u128) * (p.s2_den as u128);
    let Some(rhs_a) = u512_mul_u128(u512_from_u128(tq_d), s2_d2) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs) = u512_mul_u128(rhs_a, p.y_den) else {
        return Err(ShadowCertReject::Overflow);
    };

    if u512_lt(lhs, rhs) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}

// ---------------------------------------------------------------------------
// Family 3: Q64 Radii (241-bit), Staged Schur (U512) & Neutral
// ---------------------------------------------------------------------------

/// Fixed-point Q64 (`D = 2^64`) scalar radii inputs for [`verify_radii_q64`](super::verify_radii_q64).
///
/// Each little-endian `U256` integer field encodes a decoded real value divided by `2^64`:
/// `B = b / 2^64`, `E = e / 2^64`, `C = c / 2^64`, `R = r / 2^64`.
/// Caps enforced before multiplication: `0 < b < 2^80`, `e < 2^32`, `c < 2^88`, `0 < r < 2^32`,
/// guaranteeing all cleared `U256` intermediates stay strictly below `2^241` (15 bits headroom).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RadiiQ64Inputs {
    /// Little-endian Q64 integer `b` encoding `B = b / 2^64` (`0 < b < 2^80`).
    pub b: U256,
    /// Little-endian Q64 integer `e` encoding `E = e / 2^64` (`e < 2^32`).
    pub e: U256,
    /// Little-endian Q64 integer `c` encoding `C = c / 2^64` (`c < 2^88`).
    pub c: U256,
    /// Little-endian Q64 integer `r` encoding `R = r / 2^64` (`0 < r < 2^32`).
    pub r: U256,
}

/// Verify the division-free Q64 radii self-map and contraction inequalities in `U256`:
/// `b * e * 2^128 + b * c * r^2 <= r * 2^192` and `2 * b * c * r < 2^192` (equivalent on decoded
/// reals `B = b / 2^64`, `E = e / 2^64`, `C = c / 2^64`, `R = r / 2^64` to
/// `B * E + B * C * R^2 <= R` and `2 * B * C * R < 1`), matching Lean
/// `h5_q64_radii_no_overflow_and_real_bridge`.
///
/// **Caller premises**: Checks only the scalar inequalities. Concluding a unique root `u_0 + w`
/// with `||w|| <= R` in a complete space requires independently verifying, in one consistent
/// norm, `B >= ||DF(u_0)^{-1}||`, `E >= ||F(u_0)||`, and for the centered increment remainder
/// `Q(w) = F(u_0 + w) - F(u_0) - DF(u_0) w`, both `||Q(w)|| <= C ||w||^2` and
/// `||Q(u) - Q(v)|| <= C (||u|| + ||v||) ||u - v||` for all increments `||u||, ||v|| <= R` (a
/// diagonal-only bound is insufficient in general block max norms).
pub const fn verify_radii_q64(x: &RadiiQ64Inputs) -> Result<(), ShadowCertReject> {
    let b_bits = u256_bit_len(x.b);
    let e_bits = u256_bit_len(x.e);
    let c_bits = u256_bit_len(x.c);
    let r_bits = u256_bit_len(x.r);
    if b_bits > 80 || e_bits > 32 || c_bits > 88 || r_bits > 32 {
        return Err(ShadowCertReject::CapExceeded);
    }
    if b_bits == 0 || r_bits == 0 {
        return Err(ShadowCertReject::Domain);
    }
    let d2: U256 = [0, 0, 1, 0]; // 2^128
    let d3: U256 = [0, 0, 0, 1]; // 2^192
    let two: U256 = [2, 0, 0, 0];

    let Some(be) = u256_mul(x.b, x.e) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(linear) = u256_mul(be, d2) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(bc) = u256_mul(x.b, x.c) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(bcr) = u256_mul(bc, x.r) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(quad) = u256_mul(bcr, x.r) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs) = u256_add(linear, quad) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs) = u256_mul(x.r, d3) else {
        return Err(ShadowCertReject::Overflow);
    };
    if !u256_le(lhs, rhs) {
        return Err(ShadowCertReject::MarginFailed);
    }
    let Some(two_bcr) = u256_mul(bcr, two) else {
        return Err(ShadowCertReject::Overflow);
    };
    if !u256_lt(two_bcr, d3) {
        return Err(ShadowCertReject::MarginFailed);
    }
    Ok(())
}

/// Fixed-point Q64 (`D = 2^64`) staged two-block space-time Schur inputs for
/// [`verify_staged_schur_q64`](super::verify_staged_schur_q64).
///
/// Each little-endian `U256` integer field encodes a decoded real value divided by `2^64`:
/// `B_r = b_r / 2^64`, `B_h = b_h / 2^64`, `C_12 = c_12 / 2^64`, `C_21 = c_21 / 2^64`,
/// `q = q_hi / 2^64`, and `B_total = b_total / 2^64`. Enforces strict positivity
/// `b_r > 0, b_h > 0, b_total > 0` (closing `h5_u256_demo.cpp:69`'s all-zero acceptance bug
/// proved in Lean `h5_staged_schur_sound_and_zero_counterexample`) and 80-bit integer caps.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StagedSchurQ64Inputs {
    /// Little-endian Q64 integer `b_r` encoding `B_r = b_r / 2^64` (`0 < b_r < 2^80`).
    pub b_r: U256,
    /// Little-endian Q64 integer `b_h` encoding `B_h = b_h / 2^64` (`0 < b_h < 2^80`).
    pub b_h: U256,
    /// Little-endian Q64 integer `c_12` encoding `C_12 = c_12 / 2^64` (`c_12 < 2^80`).
    pub c_12: U256,
    /// Little-endian Q64 integer `c_21` encoding `C_21 = c_21 / 2^64` (`c_21 < 2^80`).
    pub c_21: U256,
    /// Little-endian Q64 integer `q_hi` encoding `q = q_hi / 2^64 < 1` (`q_hi < 2^64`).
    pub q_hi: U256,
    /// Little-endian Q64 integer `b_total` encoding `B_total = b_total / 2^64` (`0 < b_total < 2^80`).
    pub b_total: U256,
}

/// Verify the staged Q64 two-block space-time Schur certificate in exact
/// `U512` (fixing `h5_u256_demo.cpp:69`'s missing `b_r, b_h, b_total > 0` positivity guards),
/// matching Lean `h5_staged_schur_sound_and_zero_counterexample`:
/// 1. `0 < b_r, b_h, b_total < 2^80`, `c_12, c_21 < 2^80`, and `q_hi < 2^64`;
/// 2. `b_r * b_h * c_12 * c_21 <= q_hi * 2^192`;
/// 3. `b_r * 2^128 + b_r * c_12 * b_h <= b_total * (2^64 - q_hi) * 2^64` and
///    `b_h * 2^128 + b_h * c_21 * b_r <= b_total * (2^64 - q_hi) * 2^64`.
///
/// **Q64 decoding and caller premises**: With decoded reals `B_r = b_r / 2^64`, `B_h = b_h / 2^64`,
/// `C_12 = c_12 / 2^64`, `C_21 = c_21 / 2^64`, `q = q_hi / 2^64`, and `B_total = b_total / 2^64`,
/// the cleared integer checks above are equivalent to `q < 1`, `B_r * B_h * C_12 * C_21 <= q`,
/// and `max((B_r + B_r C_12 B_h) / (1 - q), (B_h + B_h C_21 B_r) / (1 - q)) <= B_total`.
/// Concluding invertibility of a `2 x 2` bounded block operator
/// `L = [[L_11, L_12], [L_21, L_22]]` on Banach block spaces `X_1 x X_2` (for example,
/// finite-dimensional blocks) and `||L^{-1}||_{max -> max} <= B_total` in the product max norm
/// `max(||x_1||_1, ||x_2||_2)` requires independently verifying boundedly invertible diagonal
/// blocks `B_r >= ||L_11^{-1}||_{1 -> 1}`, `B_h >= ||L_22^{-1}||_{2 -> 2}`, and **original
/// (unpreconditioned)** off-diagonal operator bounds `C_12 >= ||L_12||_{2 -> 1}` and
/// `C_21 >= ||L_21||_{1 -> 2}` in those same block norms.
pub const fn verify_staged_schur_q64(x: &StagedSchurQ64Inputs) -> Result<(), ShadowCertReject> {
    let br_bits = u256_bit_len(x.b_r);
    let bh_bits = u256_bit_len(x.b_h);
    let c12_bits = u256_bit_len(x.c_12);
    let c21_bits = u256_bit_len(x.c_21);
    let q_bits = u256_bit_len(x.q_hi);
    let bt_bits = u256_bit_len(x.b_total);
    if br_bits > 80 || bh_bits > 80 || c12_bits > 80 || c21_bits > 80 || bt_bits > 80 {
        return Err(ShadowCertReject::CapExceeded);
    }
    if br_bits == 0 || bh_bits == 0 || bt_bits == 0 || q_bits > 64 {
        return Err(ShadowCertReject::Domain);
    }
    // Strict q_hi < 2^64 (word[1..4] == 0).
    if x.q_hi[1] != 0 || x.q_hi[2] != 0 || x.q_hi[3] != 0 {
        return Err(ShadowCertReject::Domain);
    }
    let gap_q64: u128 = (1_u128 << 64) - (x.q_hi[0] as u128);

    // 1. Small-gain witness check: (B_r * B_h) * (c_12 * c_21) <= q_hi * 2^192 (<= 320 bits).
    let br_bh = u256_mul_wide(x.b_r, x.b_h);
    let Some(p1) = u512_mul_u256(br_bh, x.c_12) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(q_prod) = u512_mul_u256(p1, x.c_21) else {
        return Err(ShadowCertReject::Overflow);
    };
    let q_cap: U512 = [0, 0, 0, x.q_hi[0], 0, 0, 0, 0]; // q_hi * 2^192
    if !u512_le(q_prod, q_cap) {
        return Err(ShadowCertReject::MarginFailed);
    }

    // 2. Both Schur rows:
    //    RHS = B_total * (2^64 - q_hi) * 2^64 (<= 80 + 64 + 64 = 208 bits).
    let b_tot_512: U512 = [
        x.b_total[0],
        x.b_total[1],
        x.b_total[2],
        x.b_total[3],
        0,
        0,
        0,
        0,
    ];
    let Some(rhs_a) = u512_mul_u128(b_tot_512, gap_q64) else {
        return Err(ShadowCertReject::Overflow);
    };
    // Shift left by 64 bits (one word).
    if rhs_a[7] != 0 {
        return Err(ShadowCertReject::Overflow);
    }
    let rhs: U512 = [
        0, rhs_a[0], rhs_a[1], rhs_a[2], rhs_a[3], rhs_a[4], rhs_a[5], rhs_a[6],
    ];

    // Row 1: B_r * 2^128 + B_r * B_h * c_12 <= RHS (<= 241 bits).
    let br_d2: U512 = [0, 0, x.b_r[0], x.b_r[1], x.b_r[2], x.b_r[3], 0, 0];
    let Some(row1) = u512_add(br_d2, p1) else {
        return Err(ShadowCertReject::Overflow);
    };
    if !u512_le(row1, rhs) {
        return Err(ShadowCertReject::MarginFailed);
    }

    // Row 2: B_h * 2^128 + B_r * B_h * c_21 <= RHS (<= 241 bits).
    let Some(p2) = u512_mul_u256(br_bh, x.c_21) else {
        return Err(ShadowCertReject::Overflow);
    };
    let bh_d2: U512 = [0, 0, x.b_h[0], x.b_h[1], x.b_h[2], x.b_h[3], 0, 0];
    let Some(row2) = u512_add(bh_d2, p2) else {
        return Err(ShadowCertReject::Overflow);
    };
    if !u512_le(row2, rhs) {
        return Err(ShadowCertReject::MarginFailed);
    }
    Ok(())
}

/// Boundary condition mode for a neutral space-time difference block `z_{j+1} - z_j = f_j`
/// (matching Lean `h3_centered_neutral_first_difference_sharp_m_over_2`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NeutralBoundaryMode {
    /// Centered phase constraint `z_0 + z_M = 0` (sharp inverse norm `M / 2`: requires `M * eps <= 2 * R_0`).
    CenteredPhase,
    /// Fixed initial value `z_0 = 0` (sharp inverse norm `M`: requires `M * eps <= R_0`).
    FixedInitial,
}

/// Verify the neutral-mode space-time drift budget in exact `U512` (`<= 193` bits):
/// - `CenteredPhase`: `steps * (defect_num / defect_den) <= 2 * (budget_num / budget_den)`;
/// - `FixedInitial`: `steps * (defect_num / defect_den) <= (budget_num / budget_den)`.
pub const fn verify_neutral_drift_budget(
    steps: u64,
    defect_num: u64,
    defect_den: u64,
    budget_num: u64,
    budget_den: u64,
    mode: NeutralBoundaryMode,
) -> Result<(), ShadowCertReject> {
    if defect_den == 0 || budget_den == 0 {
        return Err(ShadowCertReject::Domain);
    }
    // steps * defect_num * budget_den <= factor * budget_num * defect_den
    let factor: u64 = match mode {
        NeutralBoundaryMode::CenteredPhase => 2,
        NeutralBoundaryMode::FixedInitial => 1,
    };
    let sd = (steps as u128) * (defect_num as u128);
    let Some(lhs) = u512_mul_u64(u512_from_u128(sd), budget_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let bd = (budget_num as u128) * (defect_den as u128);
    let Some(rhs) = u512_mul_u64(u512_from_u128(bd), factor) else {
        return Err(ShadowCertReject::Overflow);
    };
    if u512_le(lhs, rhs) {
        Ok(())
    } else {
        Err(ShadowCertReject::MarginFailed)
    }
}
