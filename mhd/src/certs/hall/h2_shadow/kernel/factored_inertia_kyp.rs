//! Factored augmented-inertia, staggered-drift, decoupled KYP, and quantization Tier-1 `core`-only kernels:
//! - Factored augmented-inertia amplified Weyl transfer (`(1 + beta)^2` and the sharp
//!   `beta^2 + 2` universal rational congruence bound);
//! - Staggered drift first-gradient high-mode absorption (`93/8`);
//! - Decoupled high-block KYP strict completed-square margin (`4 alpha c - c^2 / kappa^2 - 1 >= mu_min`);
//! - Joint resistive/ideal coefficient-quantization bit-budget gate.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit
//! `while` loops, zero closures, zero `?`, zero floats, and zero integer division or modulo.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use crate::exact_limbs::{
    u256_mul_u128_exact, u256_shl_to_u512, u512_add, u512_from_u128, u512_from_u256, u512_le,
    u512_lt, u512_mul_u64, u512_mul_u128, u512_mul_u256, u512_sub,
};

use super::ShadowCertReject;

/// Inclusive cap (`1024`) on periodic grid size `n` in [`verify_quantization_envelope_budget`](super::super::verify_quantization_envelope_budget).
pub const MAX_QUANT_BUDGET_GRID_N: u64 = 1_024;

/// Inclusive cap (`60`) on fractional quantization bits `b` in [`verify_quantization_envelope_budget`](super::super::verify_quantization_envelope_budget).
pub const MAX_QUANT_FRACTION_BITS: u32 = 60;

/// Congruence amplification envelope used in [`verify_factored_augmented_inertia_transfer`](super::super::verify_factored_augmented_inertia_transfer).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AmplificationEnvelope {
    /// Triangle-inequality upper bound `(1 + beta)^2`.
    TriangleOnePlusBetaSq,
    /// Sharp universal rational upper bound `beta^2 + 2` (strictly dominates exact
    /// `||M||_2^2 = (2 + beta^2 + beta sqrt(beta^2 + 4))/2` for all `beta > 0`, and strictly
    /// tighter than `(1 + beta)^2` for all `beta > 1/2`).
    SharpBetaSqPlusTwo,
}

/// Parameters for factored augmented-inertia amplified residual transfer.
///
/// Certifies `epsilon = amp(beta) * rho < min(sigma, 1)` and `1 / (sigma - epsilon) < s2_cap`
/// in exact division-free `U512`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AugmentedInertiaTransferParams {
    /// Target singular-value shift `sigma = sigma_num / sigma_den > 0`.
    pub sigma_num: u64,
    /// Positive denominator of `sigma`.
    pub sigma_den: u64,
    /// Ordinary lifted residual norm bound `rho = rho_num / rho_den >= 0`.
    pub rho_num: u64,
    /// Positive denominator of `rho`.
    pub rho_den: u64,
    /// Off-diagonal congruence norm `beta = max(a r, c u) = beta_num / beta_den > 0`.
    pub beta_num: u64,
    /// Positive denominator of `beta`.
    pub beta_den: u64,
    /// Target strict upper bound `s2_cap = s2_cap_num / s2_cap_den > 0` on `S_2 = ||P A_V^-1||_2`.
    pub s2_cap_num: u64,
    /// Positive denominator of `s2_cap`.
    pub s2_cap_den: u64,
    /// Amplification envelope (`TriangleOnePlusBetaSq` or `SharpBetaSqPlusTwo`).
    pub envelope: AmplificationEnvelope,
}

/// Verified rational amplification factor `amp_num / amp_den` from
/// [`verify_factored_augmented_inertia_transfer`](super::super::verify_factored_augmented_inertia_transfer).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AugmentedInertiaSummary {
    /// Numerator of the applied amplification factor `(beta_num + beta_den)^2` or
    /// `beta_num^2 + 2 * beta_den^2`.
    pub amp_num: u128,
    /// Denominator `beta_den^2` of the applied amplification factor.
    pub amp_den: u128,
}

/// Parameters for the staggered-drift first-gradient high-mode absorption check
/// `s * lam > (93 / 8) * t * G` and full-operator coercivity
/// `s - t * B / sqrt_lam_lo - (93 / 8) * t * G / lam >= a_min > 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DriftHighModeParams {
    /// Positive viscosity coefficient `s = s_num / s_den > 0`.
    pub s_num: u64,
    /// Positive denominator of `s`.
    pub s_den: u64,
    /// Positive Hall/step factor `t = t_num / t_den > 0`.
    pub t_num: u64,
    /// Positive denominator of `t`.
    pub t_den: u64,
    /// Nonnegative first-gradient drift bound `G = g_num / g_den`.
    pub g_num: u64,
    /// Positive denominator of `G`.
    pub g_den: u64,
    /// Nonnegative background magnetic gradient/field bound `B = b_num / b_den`.
    pub b_num: u64,
    /// Positive denominator of `B`.
    pub b_den: u64,
    /// Positive high-subspace Laplacian lower bound `lam = lam_num / lam_den > 0`.
    pub lam_num: u64,
    /// Positive denominator of `lam`.
    pub lam_den: u64,
    /// Positive certified lower bound `sqrt_lam_lo = sqrt_lam_num / sqrt_lam_den <= sqrt(lam)`.
    pub sqrt_lam_num: u64,
    /// Positive denominator of `sqrt_lam_lo`.
    pub sqrt_lam_den: u64,
    /// Positive target coercivity margin `a_min = a_min_num / a_min_den > 0`.
    pub a_min_num: u64,
    /// Positive denominator of `a_min`.
    pub a_min_den: u64,
}

/// Parameters for the decoupled high-block KYP strict completed-square margin:
/// `4 * alpha * c - c^2 / kappa^2 - 1 >= mu_min`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecoupledHighKypParams {
    /// Positive high-block coercivity `alpha = alpha_num / alpha_den > 0` (e.g. `15/34`).
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Positive storage coefficient `c = c_num / c_den > 0` (e.g. coupled `17/14`, optimal `255/196`).
    pub c_num: u64,
    /// Positive denominator of `c`.
    pub c_den: u64,
    /// Positive midpoint gain `kappa = kappa_num / kappa_den > 0` (e.g. `17/14`).
    pub kappa_num: u64,
    /// Positive denominator of `kappa`.
    pub kappa_den: u64,
    /// Nonnegative target completed-square margin `mu_min = mu_min_num / mu_min_den`.
    pub mu_min_num: u64,
    /// Positive denominator of `mu_min`.
    pub mu_min_den: u64,
}

/// Verified diagnostics returned by [`verify_decoupled_high_kyp_margin`](super::super::verify_decoupled_high_kyp_margin).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DecoupledHighKypSummary {
    /// True iff `c == 2 * alpha * kappa^2` (exact optimal decoupled storage coefficient).
    pub is_optimal_storage: bool,
}

/// Regime selector for the coefficient-quantization bit-budget gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QuantizationBudgetRegime {
    /// Resistive fine-grid bound at `s = 1/64`: `48 * n * 2^(-b) <= eps_q`.
    ResistiveS1Over64,
    /// Ideal universal bound (`s = 0`): `3 * 2^(-b - 1) * n^(7/2) <= eps_q`.
    Ideal,
}

/// Parameters for the safe coefficient-quantization bit-budget gate.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuantizationBudgetParams {
    /// Periodic mesh side length `n` (`4 | n`, `16 <= n <= MAX_QUANT_BUDGET_GRID_N`).
    pub n: u64,
    /// Nearest-rounding fractional bit count `b` (`1 <= b <= MAX_QUANT_FRACTION_BITS`).
    pub fraction_bits: u32,
    /// Target quantization error tolerance `eps_q = eps_num / eps_den > 0`.
    pub eps_num: u64,
    /// Positive denominator of `eps_q`.
    pub eps_den: u64,
    /// Resistive (`s = 1/64`) or ideal (`s = 0`) budget regime.
    pub regime: QuantizationBudgetRegime,
}

/// Exact division-free `U512` verifier for factored augmented-inertia
/// amplified residual transfer:
/// 1. Computes exact amplification factor `amp_num / amp_den` (`(1 + beta)^2` or the sharp
///    `beta^2 + 2`);
/// 2. Checks `epsilon = (amp_num / amp_den) * (rho_num / rho_den) < min(sigma, 1)`;
/// 3. Checks `1 / (sigma - epsilon) < s2_cap` (`1 < s2_cap * (sigma - epsilon)`).
pub const fn verify_factored_augmented_inertia_transfer(
    params: AugmentedInertiaTransferParams,
) -> Result<AugmentedInertiaSummary, ShadowCertReject> {
    if params.sigma_num == 0
        || params.sigma_den == 0
        || params.rho_den == 0
        || params.beta_num == 0
        || params.beta_den == 0
        || params.s2_cap_num == 0
        || params.s2_cap_den == 0
    {
        return Err(ShadowCertReject::Domain);
    }

    let bn = params.beta_num as u128;
    let bd = params.beta_den as u128;
    let amp_den = bd * bd;
    let amp_num = match params.envelope {
        AmplificationEnvelope::TriangleOnePlusBetaSq => {
            let sum = bn + bd;
            let Some(sq) = sum.checked_mul(sum) else {
                return Err(ShadowCertReject::Overflow);
            };
            sq
        }
        AmplificationEnvelope::SharpBetaSqPlusTwo => {
            let bsq = bn * bn;
            let Some(two_d2) = amp_den.checked_mul(2) else {
                return Err(ShadowCertReject::Overflow);
            };
            let Some(tot) = bsq.checked_add(two_d2) else {
                return Err(ShadowCertReject::Overflow);
            };
            tot
        }
    };

    // epsilon = eps_num / eps_den where eps_num = amp_num * rho_num, eps_den = amp_den * rho_den.
    let eps_num = u256_mul_u128_exact(amp_num, params.rho_num as u128);
    let eps_den = u256_mul_u128_exact(amp_den, params.rho_den as u128);

    // 1. Strict guard: epsilon < 1 <=> eps_num < eps_den.
    if !u512_lt(u512_from_u256(eps_num), u512_from_u256(eps_den)) {
        return Err(ShadowCertReject::MarginFailed);
    }

    // 2. Strict guard: epsilon < sigma <=> eps_num * sigma_den < sigma_num * eps_den.
    let Some(eps_x_sden) = u512_mul_u64(u512_from_u256(eps_num), params.sigma_den) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(snum_x_eden) = u512_mul_u64(u512_from_u256(eps_den), params.sigma_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    if !u512_lt(eps_x_sden, snum_x_eden) {
        return Err(ShadowCertReject::MarginFailed);
    }

    // 3. Strict S2 bound: 1 / (sigma - epsilon) < s2_cap_num / s2_cap_den
    //    <=> s2_cap_den * sigma_den * eps_den < s2_cap_num * (sigma_num * eps_den - eps_num * sigma_den).
    let Some(margin_num) = u512_sub(snum_x_eden, eps_x_sden) else {
        return Err(ShadowCertReject::MarginFailed);
    };
    let Some(rhs) = u512_mul_u64(margin_num, params.s2_cap_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let sden_x_cden = (params.sigma_den as u128) * (params.s2_cap_den as u128);
    let Some(lhs) = u512_mul_u128(u512_from_u256(eps_den), sden_x_cden) else {
        return Err(ShadowCertReject::Overflow);
    };
    if !u512_lt(lhs, rhs) {
        return Err(ShadowCertReject::MarginFailed);
    }

    Ok(AugmentedInertiaSummary { amp_num, amp_den })
}

/// Exact division-free `U512` verifier for staggered-drift high-mode absorption:
/// 1. Verifies `sqrt_lam_lo <= sqrt(lam)` (`sqrt_lam_num^2 * lam_den <= lam_num * sqrt_lam_den^2`);
/// 2. Verifies strict drift absorption `8 * s * lam > 93 * t * G`;
/// 3. Verifies full-operator coercivity `s - t * B / sqrt_lam_lo - (93 / 8) * t * G / lam >= a_min`.
pub const fn verify_staggered_drift_high_mode_absorption(
    params: DriftHighModeParams,
) -> Result<(), ShadowCertReject> {
    if params.s_num == 0
        || params.s_den == 0
        || params.t_num == 0
        || params.t_den == 0
        || params.g_den == 0
        || params.b_den == 0
        || params.lam_num == 0
        || params.lam_den == 0
        || params.sqrt_lam_num == 0
        || params.sqrt_lam_den == 0
        || params.a_min_num == 0
        || params.a_min_den == 0
    {
        return Err(ShadowCertReject::Domain);
    }

    // 1. Certify sqrt_lam_lo^2 <= lam.
    let sl_n2 = (params.sqrt_lam_num as u128) * (params.sqrt_lam_num as u128);
    let sl_d2 = (params.sqrt_lam_den as u128) * (params.sqrt_lam_den as u128);
    let sq_lhs = u512_from_u256(u256_mul_u128_exact(sl_n2, params.lam_den as u128));
    let sq_rhs = u512_from_u256(u256_mul_u128_exact(sl_d2, params.lam_num as u128));
    if !u512_le(sq_lhs, sq_rhs) {
        return Err(ShadowCertReject::Domain);
    }

    // 2. Strict pure-drift absorption: 8 * s * lam > 93 * t * G.
    let s_lam = (params.s_num as u128) * (params.lam_num as u128);
    let tg_den = (params.t_den as u128) * (params.g_den as u128);
    let Some(abs_lhs) = u512_mul_u64(u512_from_u256(u256_mul_u128_exact(s_lam, tg_den)), 8) else {
        return Err(ShadowCertReject::Overflow);
    };
    let t_g = (params.t_num as u128) * (params.g_num as u128);
    let slam_den = (params.s_den as u128) * (params.lam_den as u128);
    let Some(abs_rhs) = u512_mul_u64(u512_from_u256(u256_mul_u128_exact(t_g, slam_den)), 93) else {
        return Err(ShadowCertReject::Overflow);
    };
    if !u512_lt(abs_rhs, abs_lhs) {
        return Err(ShadowCertReject::MarginFailed);
    }

    // 3. Full-operator coercivity:
    //    s >= a_min + t * B / sqrt_lam_lo + (93 / 8) * t * G / lam
    //    Clear common denominator D = 8 * s_den * a_min_den * t_den * b_den * g_den * sqrt_lam_num * lam_num.
    let p_base = u256_mul_u128_exact(
        (params.t_den as u128) * (params.b_den as u128),
        (params.g_den as u128) * (params.a_min_den as u128),
    );
    let p_lams = (params.sqrt_lam_num as u128) * (params.lam_num as u128);

    // LHS = 8 * s_num * p_base * p_lams
    let Some(lhs0) = u512_mul_u128(u512_from_u256(p_base), p_lams) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs1) = u512_mul_u64(lhs0, params.s_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs) = u512_mul_u64(lhs1, 8) else {
        return Err(ShadowCertReject::Overflow);
    };

    // Term 1 (a_min): 8 * a_min_num * s_den * t_den * b_den * g_den * sqrt_lam_num * lam_num
    let t1_base = u256_mul_u128_exact(
        (params.s_den as u128) * (params.t_den as u128),
        (params.b_den as u128) * (params.g_den as u128),
    );
    let Some(t1_a) = u512_mul_u128(u512_from_u256(t1_base), p_lams) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(t1_b) = u512_mul_u64(t1_a, params.a_min_num) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(term1) = u512_mul_u64(t1_b, 8) else {
        return Err(ShadowCertReject::Overflow);
    };

    // Term 2 (t * B / sqrt_lam_lo): 8 * t_num * b_num * sqrt_lam_den * s_den * a_min_den * g_den * lam_num
    let t2_a = u256_mul_u128_exact(
        (params.t_num as u128) * (params.b_num as u128),
        (params.sqrt_lam_den as u128) * (params.s_den as u128),
    );
    let t2_b = u256_mul_u128_exact(
        (params.a_min_den as u128) * (params.g_den as u128),
        params.lam_num as u128,
    );
    let Some(t2_prod) = u512_mul_u256(u512_from_u256(t2_a), t2_b) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(term2) = u512_mul_u64(t2_prod, 8) else {
        return Err(ShadowCertReject::Overflow);
    };

    // Term 3 ((93/8) * t * G / lam): 93 * t_num * g_num * lam_den * s_den * a_min_den * b_den * sqrt_lam_num
    let t3_a = u256_mul_u128_exact(
        (params.t_num as u128) * (params.g_num as u128),
        (params.lam_den as u128) * (params.s_den as u128),
    );
    let t3_b = u256_mul_u128_exact(
        (params.a_min_den as u128) * (params.b_den as u128),
        params.sqrt_lam_num as u128,
    );
    let Some(t3_prod) = u512_mul_u256(u512_from_u256(t3_a), t3_b) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(term3) = u512_mul_u64(t3_prod, 93) else {
        return Err(ShadowCertReject::Overflow);
    };

    let Some(rhs12) = u512_add(term1, term2) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs) = u512_add(rhs12, term3) else {
        return Err(ShadowCertReject::Overflow);
    };
    if !u512_le(rhs, lhs) {
        return Err(ShadowCertReject::MarginFailed);
    }

    Ok(())
}

/// Exact division-free `U512` verifier for the decoupled high-block KYP
/// strict completed-square margin:
/// `4 * alpha * c - c^2 / kappa^2 - 1 >= mu_min`
/// `<=> 4 * alpha * c >= (1 + mu_min) + c^2 / kappa^2`.
///
/// Also certifies whether `c == 2 * alpha * kappa^2` (exact optimal storage).
pub const fn verify_decoupled_high_kyp_margin(
    params: DecoupledHighKypParams,
) -> Result<DecoupledHighKypSummary, ShadowCertReject> {
    if params.alpha_num == 0
        || params.alpha_den == 0
        || params.c_num == 0
        || params.c_den == 0
        || params.kappa_num == 0
        || params.kappa_den == 0
        || params.mu_min_den == 0
    {
        return Err(ShadowCertReject::Domain);
    }

    let kn2 = (params.kappa_num as u128) * (params.kappa_num as u128);
    let kd2 = (params.kappa_den as u128) * (params.kappa_den as u128);
    let cn2 = (params.c_num as u128) * (params.c_num as u128);
    let cd2 = (params.c_den as u128) * (params.c_den as u128);

    // Clear denominator alpha_den * c_den^2 * kappa_num^2 * mu_min_den:
    // LHS = 4 * alpha_num * c_num * c_den * kappa_num^2 * mu_min_den
    let lhs_a = u256_mul_u128_exact(
        (params.alpha_num as u128) * (params.c_num as u128),
        (params.c_den as u128) * (params.mu_min_den as u128),
    );
    let Some(lhs_b) = u512_mul_u128(u512_from_u256(lhs_a), kn2) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(lhs) = u512_mul_u64(lhs_b, 4) else {
        return Err(ShadowCertReject::Overflow);
    };

    // RHS1 = (mu_min_den + mu_min_num) * alpha_den * c_den^2 * kappa_num^2
    // The sum can need 65 bits, so its product with alpha_den does not fit a u128.
    let mu_plus1 = (params.mu_min_den as u128) + (params.mu_min_num as u128);
    let r1_a = u256_mul_u128_exact(mu_plus1, params.alpha_den as u128);
    let Some(r1_b) = u512_mul_u128(u512_from_u256(r1_a), cd2) else {
        return Err(ShadowCertReject::Overflow);
    };
    let Some(rhs1) = u512_mul_u128(r1_b, kn2) else {
        return Err(ShadowCertReject::Overflow);
    };

    // RHS2 = c_num^2 * kappa_den^2 * alpha_den * mu_min_den
    let r2_a = u256_mul_u128_exact(cn2, kd2);
    let Some(rhs2) = u512_mul_u128(
        u512_from_u256(r2_a),
        (params.alpha_den as u128) * (params.mu_min_den as u128),
    ) else {
        return Err(ShadowCertReject::Overflow);
    };

    let Some(rhs) = u512_add(rhs1, rhs2) else {
        return Err(ShadowCertReject::Overflow);
    };
    if !u512_le(rhs, lhs) {
        return Err(ShadowCertReject::MarginFailed);
    }

    // Check exact optimality: c_num * alpha_den * kappa_den^2 == 2 * alpha_num * kappa_num^2 * c_den.
    let opt_lhs = u512_from_u256(u256_mul_u128_exact(
        (params.c_num as u128) * (params.alpha_den as u128),
        kd2,
    ));
    let opt_rhs0 = u512_from_u256(u256_mul_u128_exact(
        (params.alpha_num as u128) * (params.c_den as u128),
        kn2,
    ));
    let is_optimal_storage = match u512_mul_u64(opt_rhs0, 2) {
        Some(opt_rhs) => u512_le(opt_lhs, opt_rhs) && u512_le(opt_rhs, opt_lhs),
        None => false,
    };

    Ok(DecoupledHighKypSummary { is_optimal_storage })
}

/// Exact division-free `U512` verifier for safe coefficient-quantization bit budgets:
/// - `ResistiveS1Over64`: `48 * n * 2^(-b) <= eps_num / eps_den`
///   (`<=> 48 * n * eps_den <= eps_num * 2^b`, reproducing `b = 20..24` for `n = 16..256` at `10^-3`);
/// - `Ideal`: `3 * 2^(-b - 1) * n^(7/2) <= eps_num / eps_den`
///   (`<=> 9 * n^7 * eps_den^2 <= 4 * eps_num^2 * 2^(2b)`, reproducing `b = 25, 29, 32, 36, 39`).
pub const fn verify_quantization_envelope_budget(
    params: QuantizationBudgetParams,
) -> Result<(), ShadowCertReject> {
    if params.n < 16
        || params.n > MAX_QUANT_BUDGET_GRID_N
        || (params.n & 3) != 0
        || params.fraction_bits == 0
        || params.fraction_bits > MAX_QUANT_FRACTION_BITS
        || params.eps_num == 0
        || params.eps_den == 0
    {
        return Err(ShadowCertReject::Domain);
    }

    match params.regime {
        QuantizationBudgetRegime::ResistiveS1Over64 => {
            // LHS = 48 * n * eps_den; RHS = eps_num << b.
            let lhs0 = u512_from_u128((params.n as u128) * (params.eps_den as u128));
            let Some(lhs) = u512_mul_u64(lhs0, 48) else {
                return Err(ShadowCertReject::Overflow);
            };
            let Some(rhs) = u256_shl_to_u512([params.eps_num, 0, 0, 0], params.fraction_bits)
            else {
                return Err(ShadowCertReject::Overflow);
            };
            if !u512_le(lhs, rhs) {
                return Err(ShadowCertReject::MarginFailed);
            }
            Ok(())
        }
        QuantizationBudgetRegime::Ideal => {
            // Compute n^7 exactly in u128 (since n <= 1024 => n^7 <= 2^70).
            let n = params.n as u128;
            let n2 = n * n;
            let n4 = n2 * n2;
            let n7 = n4 * n2 * n;
            let ed2 = (params.eps_den as u128) * (params.eps_den as u128);
            let en2 = (params.eps_num as u128) * (params.eps_num as u128);
            // LHS = 9 * n^7 * eps_den^2
            let Some(lhs) = u512_mul_u64(u512_from_u256(u256_mul_u128_exact(n7, ed2)), 9) else {
                return Err(ShadowCertReject::Overflow);
            };
            // RHS = 4 * eps_num^2 << (2 * b) = eps_num^2 << (2 * b + 2)
            let shift = 2 * params.fraction_bits + 2;
            let Some(rhs) = u256_shl_to_u512([en2 as u64, (en2 >> 64) as u64, 0, 0], shift) else {
                return Err(ShadowCertReject::Overflow);
            };
            if !u512_le(lhs, rhs) {
                return Err(ShadowCertReject::MarginFailed);
            }
            Ok(())
        }
    }
}
