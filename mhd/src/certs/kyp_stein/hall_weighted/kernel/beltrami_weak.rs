//! Multi-mode Beltrami weak `H^{-2}` continuity, right-half-plane viscosity non-vanishing,
//! finite uniform contour resolvent transfer, and stagnation-ray covector blowup verifiers
//!.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::HallWeightedReject;
use crate::exact_limbs::{
    U256, u256_add, u256_le, u256_mul_u64, u256_mul_u128_exact, u512_from_u256, u512_le,
    u512_mul_u128,
};

/// Inclusive numerator/denominator cap (`1_000_000`) for weak-norm and contour Beltrami checks.
pub const MAX_WEAK_PARAM: u64 = 1_000_000;

/// Inclusive Fourier-mode count cap (`32`) for [`verify_beltrami_h_minus2_continuity_bound`](super::super::verify_beltrami_h_minus2_continuity_bound).
pub const MAX_FOURIER_MODES: usize = 32;

/// Inclusive squared curl-eigenvalue cap (`64`) for [`verify_beltrami_viscosity_nonvanishing`](super::super::verify_beltrami_viscosity_nonvanishing).
pub const MAX_BELTRAMI_WEAK_KAPPA_SQ: u64 = 64;

/// Parameters for [`verify_beltrami_h_minus2_continuity_bound`](super::super::verify_beltrami_h_minus2_continuity_bound):
/// verifies `C_B = sum_{j < mode_count} amp_j * (1 + (k_norm_j + |kappa|) / 2) <= c_upper`,
/// where `amp_j = amp_nums[j] / scale` bounds `||B_k||_2` and `k_norm_j = k_norm_nums[j] / scale`
/// bounds `||k||_2` under a shared positive integer denominator `scale`.
///
/// Entries `0..mode_count` must include every nonzero Fourier coefficient `B_k != 0`, explicitly
/// including the zero-wavenumber (`k = 0`, `k_norm_nums[j] = 0`) mean coefficient whenever `B`
/// has a nonzero spatial mean. See
/// [`crate::certs::kyp_stein::hall_weighted::verify_beltrami_h_minus2_continuity_bound`] for full caller
/// premises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BeltramiHMinus2Params {
    /// Active number of nonzero background Fourier coefficients (`1 <= mode_count <= MAX_FOURIER_MODES`),
    /// including `k = 0` when `B` has a nonzero spatial mean.
    pub mode_count: usize,
    /// Shared positive integer scale (`1 <= scale <= MAX_WEAK_PARAM`) for mode amplitudes and norms.
    pub scale: u64,
    /// Scaled upper bounds on `||B_k||_2 * scale` for indices `0..mode_count`.
    pub amp_nums: [u64; MAX_FOURIER_MODES],
    /// Scaled upper bounds on `||k||_2 * scale` for indices `0..mode_count`.
    pub k_norm_nums: [u64; MAX_FOURIER_MODES],
    /// Nonnegative upper bound `|kappa| <= kappa_abs_num / kappa_abs_den`.
    pub kappa_abs_num: u64,
    /// Positive denominator of `|kappa|`.
    pub kappa_abs_den: u64,
    /// Target upper bound `C_upper = c_upper_num / c_upper_den >= C_B`.
    pub c_upper_num: u64,
    /// Positive denominator of `C_upper`.
    pub c_upper_den: u64,
}

/// Parameters for [`verify_beltrami_viscosity_nonvanishing`](super::super::verify_beltrami_viscosity_nonvanishing):
/// verifies that for mean-zero solenoidal fields on `E_kappa^perp subset L^2_{sigma,0}(T_{2 pi}^3)`
/// (the `2 pi`-periodic cubic torus with `Q = I - kappa curl^{-1}`, `L = curl^2`, and integer-squared
/// `kappa^2` from the Beltrami background `curl B = kappa B` generating `H_0 = P H_B P`) and
/// right-half-plane resistive eigenpairs (`Re lam_nu >= a > 0`, `nu > 0`), the compact-metric
/// pairing obeys `<(Q - I) u_nu, u_nu> <= -1 + nu * Gamma_QL / a <= -eta_margin` and the
/// weak-limit squared norm lower bound satisfies `v_sq_floor <= eta_margin / k_norm`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BeltramiViscosityParams {
    /// Positive integer `kappa^2` (`1 <= kappa_sq <= MAX_BELTRAMI_WEAK_KAPPA_SQ`).
    pub kappa_sq: u64,
    /// Positive resistivity `nu = nu_num / nu_den`.
    pub nu_num: u64,
    /// Positive denominator of `nu`.
    pub nu_den: u64,
    /// Positive right-half-plane margin `a = a_num / a_den <= Re lam_nu`.
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Desired strict non-vanishing margin `0 < eta_margin = eta_margin_num / eta_margin_den <= 1`.
    pub eta_margin_num: u64,
    /// Positive denominator of `eta_margin`.
    pub eta_margin_den: u64,
    /// Positive upper bound `k_norm = k_norm_num / k_norm_den >= ||Q - I||_2 = |kappa|`.
    pub k_norm_num: u64,
    /// Positive denominator of `k_norm`.
    pub k_norm_den: u64,
    /// Proposed weak-limit squared-norm lower bound `v_sq_floor = v_sq_floor_num / v_sq_floor_den`.
    pub v_sq_floor_num: u64,
    /// Positive denominator of `v_sq_floor`.
    pub v_sq_floor_den: u64,
}

/// Exact viscosity non-vanishing audit returned by [`verify_beltrami_viscosity_nonvanishing`](super::super::verify_beltrami_viscosity_nonvanishing).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BeltramiViscositySummary {
    /// `true` iff `kappa^2 >= 2` (so `Q L = C^2 - kappa C` has nonzero negative eigenvalues on `L^2_{sigma,0}`).
    /// When `kappa^2 == 1`, `Q L >= 0` identically on `L^2_{sigma,0}` (`Gamma_QL = 0`).
    pub has_negative_ql_modes: bool,
    /// `true` iff `kappa^2 == 1`, where the verifier uses the exact zero lattice bound
    /// `Gamma_QL(1) = 0`. For `kappa^2 >= 2`, this is `false` and the verifier uses the
    /// conservative upper bound `Gamma_QL(kappa^2) <= kappa^2 / 4` (even when exact integer-lattice
    /// values, such as `Gamma_QL(2) = sqrt(2) - 1 < 1/2`, are strictly smaller than `kappa^2 / 4`).
    pub used_zero_ql_lattice_bound: bool,
}

/// Parameters for [`verify_beltrami_uniform_contour_gate`](super::super::verify_beltrami_uniform_contour_gate):
/// verifies the finite uniform contour perturbation condition
/// `g_0 * (eta_lh * r_q / a + e_round) <= eps < 1` and transfers the uniform Schur resolvent
/// upper bound `g_0 / (1 - eps) <= g_schur_upper` on a fixed surrogate `S_hat(z)` whose high
/// block `D_m(z)` (or certified holomorphic high-block resolvent `D(z)^{-1}`) is invertible on
/// and inside `Gamma subset {Re z >= a}` with `||D^{-1}||_{Q_H -> Q_H} <= 1 / a`.
///
/// See [`crate::certs::kyp_stein::hall_weighted::verify_beltrami_uniform_contour_gate`] for the complete
/// caller premises required to conclude eigenvalue existence inside `Gamma`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BeltramiContourGateParams {
    /// Positive lower bound on `Q_H >= q_high I` on the retained high shells (`q_high > 0`).
    pub q_high_num: u64,
    /// Positive denominator of `q_high`.
    pub q_high_den: u64,
    /// Positive contour real-part floor `a = a_num / a_den <= Re z` for all `z in Gamma`.
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Positive surrogate inverse norm bound `g_0 = g0_num / g0_den >= sup_{z in Gamma} ||S_hat(z)^{-1}||_2`.
    pub g0_num: u64,
    /// Positive denominator of `g_0`.
    pub g0_den: u64,
    /// Nonnegative outward coupling bound `eta_lh = eta_lh_num / eta_lh_den >= ||B_LH Q_H^{-1/2}||_2`
    /// on the full resistive off-diagonal block `B_LH = H_LH - nu L_LH` (reduces to
    /// `||H_LH Q_H^{-1/2}||_2` whenever `nu == 0` or the low/high splitting reduces `L = curl^2`
    /// so that `L_LH = 0` and `L_HL = 0`).
    pub eta_lh_num: u64,
    /// Positive denominator of `eta_lh`.
    pub eta_lh_den: u64,
    /// Nonnegative high-residual norm `r_q = r_q_num / r_q_den >= sup_{z in Gamma} ||Q_H^{1/2} R(z)||_2`,
    /// where `R(z) = B_HL - (z I - H_HH + nu L_HH) Y(z)` and `B_HL = H_HL - nu L_HL` (reduces to
    /// `H_HL` whenever `nu == 0` or `L_HL = 0`).
    pub r_q_num: u64,
    /// Positive denominator of `r_q`.
    pub r_q_den: u64,
    /// Nonnegative outward assembly/rounding error
    /// `e_round = e_round_num / e_round_den >= sup_{z in Gamma} ||(z I - H_LL + nu L_LL - B_LH Y(z)) - S_hat(z)||_2`.
    pub e_round_num: u64,
    /// Positive denominator of `e_round`.
    pub e_round_den: u64,
    /// Target strict contour perturbation bound `0 < eps = eps_num / eps_den < 1`.
    pub eps_num: u64,
    /// Positive denominator of `eps`.
    pub eps_den: u64,
    /// Certified uniform Schur resolvent upper bound `g_schur_upper = g_schur_num / g_schur_den`.
    pub g_schur_num: u64,
    /// Positive denominator of `g_schur_upper`.
    pub g_schur_den: u64,
}

/// Summary returned by [`verify_beltrami_uniform_contour_gate`](super::super::verify_beltrami_uniform_contour_gate).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BeltramiContourSummary {
    /// `true` iff `g_0 * (eta_lh * r_q / a + e_round) <= eps < 1`.
    pub homotopy_contraction_certified: bool,
    /// `true` iff `g_0 / (1 - eps) <= g_schur_upper`.
    pub uniform_resolvent_transfer_certified: bool,
}

const fn valid_pos_weak(num: u64, den: u64) -> bool {
    num >= 1 && den >= 1 && num <= MAX_WEAK_PARAM && den <= MAX_WEAK_PARAM
}

const fn valid_nonneg_weak(num: u64, den: u64) -> bool {
    den >= 1 && num <= MAX_WEAK_PARAM && den <= MAX_WEAK_PARAM
}

/// Verify the explicit weak `H^{-2}` continuity constant
/// `C_B = sum_k ||B_k|| * (1 + (||k|| + |kappa|) / 2) <= C_upper`.
pub fn verify_beltrami_h_minus2_continuity_bound(
    params: BeltramiHMinus2Params,
) -> Result<(), HallWeightedReject> {
    if params.mode_count == 0
        || params.mode_count > MAX_FOURIER_MODES
        || params.scale == 0
        || params.scale > MAX_WEAK_PARAM
        || !valid_nonneg_weak(params.kappa_abs_num, params.kappa_abs_den)
        || !valid_pos_weak(params.c_upper_num, params.c_upper_den)
    {
        return Err(HallWeightedReject::Domain);
    }

    let scale = params.scale as u128;
    let k_num = params.kappa_abs_num as u128;
    let k_den = params.kappa_abs_den as u128;
    let base_term = 2_u128 * scale * k_den + k_num * scale;

    let mut total_cleared = 0_u128;
    let mut i = 0_usize;
    while i < params.mode_count {
        let a = params.amp_nums[i];
        let kn = params.k_norm_nums[i];
        if a > MAX_WEAK_PARAM || kn > MAX_WEAK_PARAM {
            return Err(HallWeightedReject::Domain);
        }
        let factor = base_term + (kn as u128) * k_den;
        let term = (a as u128) * factor;
        let Some(next) = total_cleared.checked_add(term) else {
            return Err(HallWeightedReject::Overflow);
        };
        total_cleared = next;
        i += 1;
    }

    // Compare total_cleared / (2 * scale^2 * k_den) <= c_upper_num / c_upper_den.
    let lhs = u256_mul_u128_exact(total_cleared, params.c_upper_den as u128);
    let rhs_factor = 2_u128 * scale * scale * k_den;
    let rhs = u256_mul_u128_exact(params.c_upper_num as u128, rhs_factor);
    if !u256_le(lhs, rhs) {
        return Err(HallWeightedReject::MarginFailed);
    }
    Ok(())
}

/// Verify the right-half-plane viscosity non-vanishing inequality and weak-limit norm floor
/// on `E_kappa^perp subset L^2_{sigma,0}(T_{2 pi}^3)` (`Q = I - kappa curl^{-1}`, `L = curl^2`).
pub fn verify_beltrami_viscosity_nonvanishing(
    params: BeltramiViscosityParams,
) -> Result<BeltramiViscositySummary, HallWeightedReject> {
    if params.kappa_sq == 0
        || params.kappa_sq > MAX_BELTRAMI_WEAK_KAPPA_SQ
        || !valid_pos_weak(params.nu_num, params.nu_den)
        || !valid_pos_weak(params.a_num, params.a_den)
        || !valid_pos_weak(params.eta_margin_num, params.eta_margin_den)
        || params.eta_margin_num > params.eta_margin_den
        || !valid_pos_weak(params.k_norm_num, params.k_norm_den)
        || !valid_pos_weak(params.v_sq_floor_num, params.v_sq_floor_den)
    {
        return Err(HallWeightedReject::Domain);
    }

    // Ensure k_norm >= |kappa| (i.e. k_norm_num^2 >= kappa_sq * k_norm_den^2).
    let k_lhs = (params.k_norm_num as u128) * (params.k_norm_num as u128);
    let k_rhs =
        (params.kappa_sq as u128) * (params.k_norm_den as u128) * (params.k_norm_den as u128);
    if k_lhs < k_rhs {
        return Err(HallWeightedReject::Domain);
    }

    // For kappa^2 == 1, no nonzero integer lattice mode has 0 < |m| < 1, so Q L >= 0 identically
    // on L^2_{sigma,0} (Gamma_QL = 0). For kappa^2 >= 2, use the universal upper bound Gamma_QL <= kappa^2 / 4.
    let has_negative_ql_modes = params.kappa_sq >= 2;
    let gamma_ql_num_x4: u128 = if has_negative_ql_modes {
        params.kappa_sq as u128
    } else {
        0
    };

    // Check nu * (gamma_ql_num_x4 / 4) / a + eta_margin <= 1:
    // nu_num * gamma_ql_num_x4 * a_den * eta_den + 4 * a_num * nu_den * eta_num <= 4 * a_num * nu_den * eta_den.
    let nu_num = params.nu_num as u128;
    let nu_den = params.nu_den as u128;
    let a_num = params.a_num as u128;
    let a_den = params.a_den as u128;
    let eta_num = params.eta_margin_num as u128;
    let eta_den = params.eta_margin_den as u128;

    let visc_term = nu_num * gamma_ql_num_x4 * a_den * eta_den;
    let margin_term = 4_u128 * a_num * nu_den * eta_num;
    let unit_term = 4_u128 * a_num * nu_den * eta_den;
    let Some(lhs_visc) = visc_term.checked_add(margin_term) else {
        return Err(HallWeightedReject::Overflow);
    };
    if lhs_visc > unit_term {
        return Err(HallWeightedReject::MarginFailed);
    }

    // Check weak-limit squared-norm lower bound: v_sq_floor <= eta_margin / k_norm.
    let v_lhs = (params.v_sq_floor_num as u128) * eta_den * (params.k_norm_num as u128);
    let v_rhs = (params.v_sq_floor_den as u128) * eta_num * (params.k_norm_den as u128);
    if v_lhs > v_rhs {
        return Err(HallWeightedReject::MarginFailed);
    }

    Ok(BeltramiViscositySummary {
        has_negative_ql_modes,
        used_zero_ql_lattice_bound: !has_negative_ql_modes,
    })
}

/// Verify the finite uniform contour perturbation bound and Schur resolvent transfer.
///
/// See [`crate::certs::kyp_stein::hall_weighted::verify_beltrami_uniform_contour_gate`] for the full
/// caller premises (including the resistive off-diagonal block contract `B_LH = H_LH - nu L_LH`,
/// `B_HL = H_HL - nu L_HL`, reducing to `H_LH` / `H_HL` when `nu == 0` or `L_LH = L_HL = 0`).
pub fn verify_beltrami_uniform_contour_gate(
    params: BeltramiContourGateParams,
) -> Result<BeltramiContourSummary, HallWeightedReject> {
    if !valid_pos_weak(params.q_high_num, params.q_high_den)
        || !valid_pos_weak(params.a_num, params.a_den)
        || !valid_pos_weak(params.g0_num, params.g0_den)
        || !valid_nonneg_weak(params.eta_lh_num, params.eta_lh_den)
        || !valid_nonneg_weak(params.r_q_num, params.r_q_den)
        || !valid_nonneg_weak(params.e_round_num, params.e_round_den)
        || !valid_pos_weak(params.eps_num, params.eps_den)
        || params.eps_num >= params.eps_den
        || !valid_pos_weak(params.g_schur_num, params.g_schur_den)
    {
        return Err(HallWeightedReject::Domain);
    }

    // Check g0 * (eta_lh * r_q / a + e_round) <= eps:
    // g0_num * eps_den * (eta_lh_num * r_q_num * a_den * e_round_den
    //                     + e_round_num * a_num * eta_lh_den * r_q_den)
    //   <= eps_num * g0_den * a_num * eta_lh_den * r_q_den * e_round_den.
    let t1_a = (params.eta_lh_num as u128) * (params.r_q_num as u128);
    let t1_b = (params.a_den as u128) * (params.e_round_den as u128);
    let term1: U256 = u256_mul_u128_exact(t1_a, t1_b);

    let t2_a = (params.e_round_num as u128) * (params.a_num as u128);
    let t2_b = (params.eta_lh_den as u128) * (params.r_q_den as u128);
    let term2: U256 = u256_mul_u128_exact(t2_a, t2_b);

    let Some(bracket) = u256_add(term1, term2) else {
        return Err(HallWeightedReject::Overflow);
    };
    let lhs_scale = (params.g0_num as u128) * (params.eps_den as u128);
    let Some(lhs) = u512_mul_u128(u512_from_u256(bracket), lhs_scale) else {
        return Err(HallWeightedReject::Overflow);
    };

    let r_a = (params.eps_num as u128) * (params.g0_den as u128) * (params.a_num as u128);
    let r_b = (params.eta_lh_den as u128) * (params.r_q_den as u128);
    let Some(rhs_u256) = u256_mul_u64(u256_mul_u128_exact(r_a, r_b), params.e_round_den) else {
        return Err(HallWeightedReject::Overflow);
    };
    let rhs = u512_from_u256(rhs_u256);

    if !u512_le(lhs, rhs) {
        return Err(HallWeightedReject::MarginFailed);
    }

    // Check uniform Schur resolvent transfer: g0 / (1 - eps) <= g_schur_upper.
    let eps_gap = (params.eps_den - params.eps_num) as u128;
    let res_lhs = (params.g0_num as u128) * (params.eps_den as u128) * (params.g_schur_den as u128);
    let res_rhs = (params.g_schur_num as u128) * (params.g0_den as u128) * eps_gap;
    if res_lhs > res_rhs {
        return Err(HallWeightedReject::MarginFailed);
    }

    Ok(BeltramiContourSummary {
        homotopy_contraction_certified: true,
        uniform_resolvent_transfer_certified: true,
    })
}

/// Verify the exact hyperbolic stagnation-ray covector blowup bound `1 / (gamma * r0) <= t_upper`
/// for the radial blowup ODE `r'(t) = gamma * r(t)^2` (`r(0) = r0 > 0`, `gamma > 0`).
pub fn verify_stagnation_ray_blowup_time(
    gamma_num: u64,
    gamma_den: u64,
    r0_num: u64,
    r0_den: u64,
    t_upper_num: u64,
    t_upper_den: u64,
) -> Result<(), HallWeightedReject> {
    if !valid_pos_weak(gamma_num, gamma_den)
        || !valid_pos_weak(r0_num, r0_den)
        || !valid_pos_weak(t_upper_num, t_upper_den)
    {
        return Err(HallWeightedReject::Domain);
    }
    let lhs = (gamma_den as u128) * (r0_den as u128) * (t_upper_den as u128);
    let rhs = (t_upper_num as u128) * (gamma_num as u128) * (r0_num as u128);
    if lhs > rhs {
        return Err(HallWeightedReject::MarginFailed);
    }
    Ok(())
}
