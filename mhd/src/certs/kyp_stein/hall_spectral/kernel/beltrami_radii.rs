//! Exact-rational all-tail shear radii-polynomial closure and discrete collapse envelope
//!, fundamental Beltrami `sin(pi/8)` unconditional invertibility floor, and exact
//! 3D lattice Pontryagin negative-index enumeration.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::HallSpectralReject;
use crate::exact_limbs::{
    u256_le, u256_mul_u128_exact, u256_sub, u512_add, u512_from_u256, u512_le, u512_lt,
    u512_mul_u64, u512_mul_u128,
};

/// Inclusive denominator cap (`10^24`) for `y0_den`, `r_den`, and `lam_den` in
/// [`verify_radii_polynomial_closure`](super::super::verify_radii_polynomial_closure), accommodating the `10^21` and `10^18` compact bounds.
pub const MAX_RADII_PARAM: u128 = 1_000_000_000_000_000_000_000_000;

/// Inclusive truncation order cap (`64`) for [`verify_shear_all_tail_bound`](super::super::verify_shear_all_tail_bound).
pub const MAX_SHEAR_CUTOFF_M: u64 = 64;

/// Inclusive numerator/denominator cap (`1_000`) for background/weight parameters in
/// [`verify_shear_all_tail_bound`](super::super::verify_shear_all_tail_bound).
pub const MAX_SHEAR_TAIL_PARAM: u64 = 1_000;

/// Inclusive numerator/denominator cap (`1_000_000`) for [`verify_discrete_collapse_envelope`](super::super::verify_discrete_collapse_envelope)
/// and [`verify_fundamental_beltrami_floor`](super::super::verify_fundamental_beltrami_floor).
pub const MAX_COLLAPSE_PARAM: u64 = 1_000_000;

/// Inclusive squared curl-eigenvalue cap (`64`) for [`audit_beltrami_pontryagin_shell`](super::super::audit_beltrami_pontryagin_shell).
pub const MAX_BELTRAMI_KAPPA_SQ: u64 = 64;

/// Rational bounds passed to [`verify_radii_polynomial_closure`](super::super::verify_radii_polynomial_closure).
///
/// Checks the three exact infinite-dimensional self-map, Banach contraction, and nonzero-eigenvalue
/// inequalities for a quadratic/bilinear remainder bound `C_R`:
/// `Y_0 + (Z - 1) * r + C_R * r^2 < 0`, `Z + 2 * C_R * r < 1`, and `|lambda| > r`.
/// All numerators and denominators must be `<= MAX_RADII_PARAM` (`10^24`), with
/// `z_den, cr_den <= 1_000_000_000_000` (`10^12`), `y0_num, r_num, cr_num <= 1_000_000_000_000`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RadiiClosureParams {
    /// Nonnegative preconditioned residual bound `Y_0 = y0_num / y0_den` (`y0_num <= 10^12`).
    pub y0_num: u64,
    /// Positive denominator of `Y_0` (`<= MAX_RADII_PARAM`).
    pub y0_den: u128,
    /// Nonnegative derivative contraction bound `Z = z_num / z_den` in `[0, 1)`.
    pub z_num: u64,
    /// Positive denominator of `Z` (`<= 10^12`).
    pub z_den: u64,
    /// Nonnegative bilinear operator-norm bound `C_R = cr_num / cr_den` (`cr_num <= 10^12`).
    pub cr_num: u64,
    /// Positive denominator of `C_R` (`<= 10^12`).
    pub cr_den: u64,
    /// Positive validated ball radius `r = r_num / r_den` (`r_num <= 10^12`); isolating `lam != 0`
    /// from `|lam_center| > r` requires the validation norm to dominate `|delta_lam|` (`|delta_lam| <= ||delta_x||_X`).
    pub r_num: u64,
    /// Positive denominator of `r` (`<= MAX_RADII_PARAM`).
    pub r_den: u128,
    /// Positive magnitude lower bound on the center eigenvalue `|lam| = lam_abs_num / lam_den`.
    pub lam_abs_num: u128,
    /// Positive denominator of `|lam|` (`<= MAX_RADII_PARAM`).
    pub lam_den: u128,
}

/// Parameters for [`verify_shear_all_tail_bound`](super::super::verify_shear_all_tail_bound) (Section 7.4).
///
/// Certifies `Z_far(B_0, k, M, nu; L = 1) <= z_bound` across all infinitely many omitted
/// Fourier modes `|l| >= k * (M + 2)` in exact `U512`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShearAllTailParams {
    /// Positive constant field component `B_0 = b0_num / b0_den` (`<= MAX_SHEAR_TAIL_PARAM`).
    pub b0_num: u64,
    /// Positive denominator of `B_0` (`<= MAX_SHEAR_TAIL_PARAM`).
    pub b0_den: u64,
    /// Positive integer shear wavenumber `k` (`1 <= k <= 16`).
    pub shear_k: u64,
    /// Finite truncation cutoff `M` (`2 <= M <= MAX_SHEAR_CUTOFF_M`).
    pub cutoff_m: u64,
    /// Exponential sequence weight `nu = nu_num / nu_den > 1` (`<= MAX_SHEAR_TAIL_PARAM`).
    pub nu_num: u64,
    /// Positive denominator of `nu`.
    pub nu_den: u64,
    /// Proposed upper bound `z_bound = z_bound_num / z_bound_den` in `(0, 1)`.
    pub z_bound_num: u64,
    /// Positive denominator of `z_bound` (`<= MAX_COLLAPSE_PARAM`).
    pub z_bound_den: u64,
}

/// Parameters for [`verify_discrete_collapse_envelope`](super::super::verify_discrete_collapse_envelope) (Section 8).
///
/// Checks the conditional trial-vector singular-value upper bound for a continuum eigenvalue
/// enclosure `lam_0 in [lam_center - lam_radius, lam_center + lam_radius]`:
/// `|1 - tau_hat * lam_center| + tau_hat * lam_radius + tau_hat * C_cons * h^2 / c_w + tau_hat * delta_h <= sigma_upper`.
/// Handoff fields `tau_num`, `tau_den`, `lam_num`, `lam_den`, `lam_radius_den` share
/// `RadiiClosureParams`'s `<= MAX_RADII_PARAM` (`10^24`) range and `lam_radius_num <= 10^12`;
/// grid/perturbation/bound fields satisfy `<= MAX_COLLAPSE_PARAM` (`1_000_000`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DiscreteCollapseParams {
    /// Positive implemented physical step `tau_hat = tau_num / tau_den` (`<= MAX_RADII_PARAM`).
    pub tau_num: u128,
    /// Positive denominator of `tau_hat` (`<= MAX_RADII_PARAM`).
    pub tau_den: u128,
    /// Positive continuum eigenvalue enclosure center `lam_center = lam_num / lam_den` (`<= MAX_RADII_PARAM`).
    pub lam_num: u128,
    /// Positive denominator of `lam_center` (`<= MAX_RADII_PARAM`).
    pub lam_den: u128,
    /// Nonnegative continuum eigenvalue enclosure radius `lam_radius = lam_radius_num / lam_radius_den`
    /// (`lam_radius_num <= 10^12`; `0` for an exact rational eigenvalue, or `>= r` from
    /// [`verify_radii_polynomial_closure`](super::super::verify_radii_polynomial_closure) when its validation norm satisfies `|delta_lam| <= ||delta_x||_X`).
    pub lam_radius_num: u64,
    /// Positive denominator of `lam_radius` (`<= MAX_RADII_PARAM`, matching `RadiiClosureParams::r_den`).
    pub lam_radius_den: u128,
    /// Nonnegative discrete stencil consistency constant `C_cons = c_cons_num / c_cons_den`.
    pub c_cons_num: u64,
    /// Positive denominator of `C_cons`.
    pub c_cons_den: u64,
    /// Positive grid spacing `h = h_num / h_den`.
    pub h_num: u64,
    /// Positive denominator of `h`.
    pub h_den: u64,
    /// Positive sample-norm lower bound `c_w = c_w_num / c_w_den`.
    pub c_w_num: u64,
    /// Positive denominator of `c_w`.
    pub c_w_den: u64,
    /// Nonnegative induced-norm operator perturbation bound `delta_h = delta_h_num / delta_h_den`
    /// certified to obey `||Delta H_h||_{h->h} <= delta_h` in the same physical scaling
    /// (`t_n = tau_hat / h^2`) and discrete grid norm `||.||_h` used for `H_n^{phys}` and `sigma_min`.
    pub delta_h_num: u64,
    /// Positive denominator of `delta_h`.
    pub delta_h_den: u64,
    /// Proposed certified upper bound `sigma_upper = sigma_upper_num / sigma_upper_den > 0`.
    pub sigma_upper_num: u64,
    /// Positive denominator of `sigma_upper`.
    pub sigma_upper_den: u64,
}

/// Exact 3D integer lattice Pontryagin audit returned by [`audit_beltrami_pontryagin_shell`](super::super::audit_beltrami_pontryagin_shell).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BeltramiShellAudit {
    /// Squared curl eigenvalue `kappa^2` audited (`1 <= kappa_sq <= MAX_BELTRAMI_KAPPA_SQ`).
    pub kappa_sq: u64,
    /// Exact Pontryagin negative index `N_-(kappa) = card { m in Z^3 : 0 < |m|^2 < kappa^2 }`.
    pub negative_index: u32,
    /// Exact resonant curl-shell nullity `dim E_kappa = card { m in Z^3 : |m|^2 == kappa^2 }`.
    pub resonant_shell_nullity: u32,
    /// `true` iff `negative_index == 0` (holds iff `kappa^2 == 1`, where `Q = I - C^{-1}` is
    /// strictly positive definite on `E_1^perp`).
    pub unconditional_positive_metric: bool,
}

/// Verify the infinite-dimensional radii-polynomial self-map, Banach contraction, and
/// nonzero-eigenvalue inequalities (`Y_0 + (Z - 1) r + C_R r^2 < 0`, `Z + 2 C_R r < 1`,
/// `|lam| > r`) in exact `U512`.
pub const fn verify_radii_polynomial_closure(
    p: RadiiClosureParams,
) -> Result<(), HallSpectralReject> {
    const SMALL_CAP: u64 = 1_000_000_000_000;
    if p.y0_den == 0
        || p.z_den == 0
        || p.cr_den == 0
        || p.r_num == 0
        || p.r_den == 0
        || p.lam_abs_num == 0
        || p.lam_den == 0
        || p.y0_num > SMALL_CAP
        || p.y0_den > MAX_RADII_PARAM
        || p.z_num >= p.z_den
        || p.z_den > SMALL_CAP
        || p.cr_num > SMALL_CAP
        || p.cr_den > SMALL_CAP
        || p.r_num > SMALL_CAP
        || p.r_den > MAX_RADII_PARAM
        || p.lam_abs_num > MAX_RADII_PARAM
        || p.lam_den > MAX_RADII_PARAM
    {
        return Err(HallSpectralReject::Domain);
    }

    // 1. Strict nonzero eigenvalue isolation: |lam| > r <=> lam_abs_num * r_den > r_num * lam_den.
    let lam_lhs = u512_from_u256(u256_mul_u128_exact(p.lam_abs_num, p.r_den));
    let lam_rhs = u512_from_u256(u256_mul_u128_exact(p.r_num as u128, p.lam_den));
    if !u512_lt(lam_rhs, lam_lhs) {
        return Err(HallSpectralReject::MarginFailed);
    }

    // 2. Strict Banach contraction Z + 2 * C_R * r < 1
    //    <=> 2 * cr_num * r_num * z_den < (z_den - z_num) * cr_den * r_den.
    let one_minus_z = (p.z_den - p.z_num) as u128;
    let c_lhs_0 = u512_from_u256(u256_mul_u128_exact(
        2 * (p.cr_num as u128) * (p.r_num as u128),
        p.z_den as u128,
    ));
    let c_rhs_0 = u512_from_u256(u256_mul_u128_exact(
        one_minus_z * (p.cr_den as u128),
        p.r_den,
    ));
    if !u512_lt(c_lhs_0, c_rhs_0) {
        return Err(HallSpectralReject::MarginFailed);
    }

    // 3. Strict radii polynomial Y_0 + C_R * r^2 < (1 - Z) * r
    //    Multiply by y0_den * z_den * cr_den * r_den^2:
    //    term_y = y0_num * z_den * cr_den * r_den^2
    //    term_c = cr_num * r_num^2 * y0_den * z_den
    //    rhs    = (z_den - z_num) * r_num * r_den * y0_den * cr_den
    let r_den_sq = u512_from_u256(u256_mul_u128_exact(p.r_den, p.r_den));
    let Some(ty0) = u512_mul_u128(r_den_sq, (p.y0_num as u128) * (p.z_den as u128)) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(term_y) = u512_mul_u64(ty0, p.cr_den) else {
        return Err(HallSpectralReject::Overflow);
    };

    let rn_sq = (p.r_num as u128) * (p.r_num as u128);
    let tc0 = u512_from_u256(u256_mul_u128_exact(rn_sq, p.y0_den));
    let Some(term_c) = u512_mul_u128(tc0, (p.cr_num as u128) * (p.z_den as u128)) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(poly_lhs) = u512_add(term_y, term_c) else {
        return Err(HallSpectralReject::Overflow);
    };

    let pr0 = u512_from_u256(u256_mul_u128_exact(p.r_den, p.y0_den));
    let Some(pr1) = u512_mul_u128(pr0, one_minus_z * (p.r_num as u128)) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(poly_rhs) = u512_mul_u64(pr1, p.cr_den) else {
        return Err(HallSpectralReject::Overflow);
    };
    if !u512_lt(poly_lhs, poly_rhs) {
        return Err(HallSpectralReject::MarginFailed);
    }
    Ok(())
}

/// Verify the exact rational all-tail derivative bound `Z_far(B_0, k, M, nu; L = 1) <= z_bound`
/// covering all infinitely many omitted Fourier columns `|l| >= k * (M + 2)`.
pub const fn verify_shear_all_tail_bound(p: ShearAllTailParams) -> Result<(), HallSpectralReject> {
    if p.b0_num == 0
        || p.b0_den == 0
        || p.b0_num > MAX_SHEAR_TAIL_PARAM
        || p.b0_den > MAX_SHEAR_TAIL_PARAM
        || p.shear_k == 0
        || p.shear_k > 16
        || p.cutoff_m < 2
        || p.cutoff_m > MAX_SHEAR_CUTOFF_M
        || p.nu_den == 0
        || p.nu_num <= p.nu_den
        || p.nu_num > MAX_SHEAR_TAIL_PARAM
        || p.z_bound_num == 0
        || p.z_bound_den == 0
        || p.z_bound_num >= p.z_bound_den
        || p.z_bound_den > MAX_COLLAPSE_PARAM
    {
        return Err(HallSpectralReject::Domain);
    }

    let k = p.shear_k as u128;
    let mp1 = (p.cutoff_m + 1) as u128;
    let mp2 = (p.cutoff_m + 2) as u128;
    let b0n = p.b0_num as u128;
    let b0d = p.b0_den as u128;

    // C = max(C1, C2) over common denominator D_C = 2 * k^2 * (M + 1) * (M + 2):
    //   C1_num = k^2 * (M + 2)^2 + k^2 * (M + 1) + (2 + k^2)
    //   C2_num = (k * (M + 2) + 1) * k * (M + 1)
    let k2 = k * k;
    let c1_num = k2 * mp2 * mp2 + k2 * mp1 + (2 + k2);
    let c2_num = (k * mp2 + 1) * k * mp1;
    let c_num = if c1_num >= c2_num { c1_num } else { c2_num };
    let d_c = 2 * k2 * mp1 * mp2;

    // Bracket B over common denominator D_B = b0_num^2 * k^2 * (M + 1)^4:
    //   B_num = b0d^2 * (M + 2)^2 + b0d * b0n * k * (M + 1) * (k * (M + 1) + 1) * (M + 2)^2.
    let mp2_sq = mp2 * mp2;
    let b_num = b0d * b0d * mp2_sq + b0d * b0n * k * mp1 * (k * mp1 + 1) * mp2_sq;
    let mp1_4 = mp1 * mp1 * mp1 * mp1;
    let d_b = b0n * b0n * k2 * mp1_4;

    // Z_far = (2 * nu_num * c_num * b_num) / (nu_den * d_c * (k * mp2) * d_b) <= z_bound_num / z_bound_den.
    let lhs_0 = u512_from_u256(u256_mul_u128_exact(2 * (p.nu_num as u128) * c_num, b_num));
    let Some(lhs) = u512_mul_u64(lhs_0, p.z_bound_den) else {
        return Err(HallSpectralReject::Overflow);
    };
    let rhs_0 = u512_from_u256(u256_mul_u128_exact((p.nu_den as u128) * d_c, k * mp2 * d_b));
    let Some(rhs) = u512_mul_u64(rhs_0, p.z_bound_num) else {
        return Err(HallSpectralReject::Overflow);
    };
    if !u512_le(lhs, rhs) {
        return Err(HallSpectralReject::MarginFailed);
    }
    Ok(())
}

/// Verify the conditional discrete trial-vector collapse envelope for an enclosed continuum
/// eigenvalue `lam_0 in [lam_center - lam_radius, lam_center + lam_radius]`:
/// `|1 - tau_hat * lam_center| + tau_hat * lam_radius + tau_hat * C_cons * h^2 / c_w + tau_hat * delta_h <= sigma_upper`.
pub const fn verify_discrete_collapse_envelope(
    p: DiscreteCollapseParams,
) -> Result<(), HallSpectralReject> {
    const RAD_NUM_CAP: u64 = 1_000_000_000_000;
    if p.tau_num == 0
        || p.tau_den == 0
        || p.lam_num == 0
        || p.lam_den == 0
        || p.lam_radius_den == 0
        || p.c_cons_den == 0
        || p.h_num == 0
        || p.h_den == 0
        || p.c_w_num == 0
        || p.c_w_den == 0
        || p.delta_h_den == 0
        || p.sigma_upper_num == 0
        || p.sigma_upper_den == 0
        || p.tau_num > MAX_RADII_PARAM
        || p.tau_den > MAX_RADII_PARAM
        || p.lam_num > MAX_RADII_PARAM
        || p.lam_den > MAX_RADII_PARAM
        || p.lam_radius_num > RAD_NUM_CAP
        || p.lam_radius_den > MAX_RADII_PARAM
        || p.c_cons_num > MAX_COLLAPSE_PARAM
        || p.c_cons_den > MAX_COLLAPSE_PARAM
        || p.h_num > MAX_COLLAPSE_PARAM
        || p.h_den > MAX_COLLAPSE_PARAM
        || p.c_w_num > MAX_COLLAPSE_PARAM
        || p.c_w_den > MAX_COLLAPSE_PARAM
        || p.delta_h_num > MAX_COLLAPSE_PARAM
        || p.delta_h_den > MAX_COLLAPSE_PARAM
        || p.sigma_upper_num > MAX_COLLAPSE_PARAM
        || p.sigma_upper_den > MAX_COLLAPSE_PARAM
    {
        return Err(HallSpectralReject::Domain);
    }

    // Clear D = tau_den * lam_den * lam_radius_den * c_cons_den * h_den^2 * c_w_num * delta_h_den * sigma_upper_den.
    // All four LHS terms and RHS stay <= 10^108 < 2^512 (zero overflow across the full documented domain).
    let td_ld = u256_mul_u128_exact(p.tau_den, p.lam_den);
    let tn_ln = u256_mul_u128_exact(p.tau_num, p.lam_num);
    let Some(mis_u256) = (if u256_le(td_ld, tn_ln) {
        u256_sub(tn_ln, td_ld)
    } else {
        u256_sub(td_ld, tn_ln)
    }) else {
        return Err(HallSpectralReject::Overflow);
    };
    let tn_ld = u512_from_u256(u256_mul_u128_exact(p.tau_num, p.lam_den));
    let hd2_ccd_cw =
        (p.h_den as u128) * (p.h_den as u128) * (p.c_cons_den as u128) * (p.c_w_num as u128); // <= 10^24
    let dhd_sd = (p.delta_h_den as u128) * (p.sigma_upper_den as u128); // <= 10^12
    let common_small = hd2_ccd_cw * dhd_sd; // <= 10^36 < u128::MAX

    let Some(t1_0) = u512_mul_u128(u512_from_u256(mis_u256), p.lam_radius_den) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(t1) = u512_mul_u128(t1_0, common_small) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(tn_ld_rden) = u512_mul_u128(tn_ld, p.lam_radius_den) else {
        return Err(HallSpectralReject::Overflow);
    };
    let cons_small = (p.c_cons_num as u128)
        * (p.h_num as u128)
        * (p.h_num as u128)
        * (p.c_w_den as u128)
        * dhd_sd; // <= 10^36
    let Some(t2) = u512_mul_u128(tn_ld_rden, cons_small) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(t3_0) = u512_mul_u64(tn_ld, p.lam_radius_num) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(t3) = u512_mul_u128(t3_0, common_small) else {
        return Err(HallSpectralReject::Overflow);
    };
    let del_small = (p.delta_h_num as u128) * hd2_ccd_cw * (p.sigma_upper_den as u128); // <= 10^36
    let Some(t4) = u512_mul_u128(tn_ld_rden, del_small) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(s12) = u512_add(t1, t2) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(s34) = u512_add(t3, t4) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(lhs) = u512_add(s12, s34) else {
        return Err(HallSpectralReject::Overflow);
    };
    let Some(rhs_0) = u512_mul_u128(u512_from_u256(td_ld), p.lam_radius_den) else {
        return Err(HallSpectralReject::Overflow);
    };
    let rhs_small = (p.sigma_upper_num as u128) * hd2_ccd_cw * (p.delta_h_den as u128); // <= 10^36
    let Some(rhs) = u512_mul_u128(rhs_0, rhs_small) else {
        return Err(HallSpectralReject::Overflow);
    };
    if !u512_le(lhs, rhs) {
        return Err(HallSpectralReject::MarginFailed);
    }
    Ok(())
}

/// Verify the fundamental Beltrami (`|kappa| = 1`) unconditional all-`t` Euclidean
/// invertibility floor `0 < beta < sqrt((1 - 1/sqrt(2)) / 2) = sin(pi / 8)`:
/// checks `2 * beta_den^2 > 4 * beta_num^2` and `(2 * beta_den^2 - 4 * beta_num^2)^2 > 2 * beta_den^4`.
pub const fn verify_fundamental_beltrami_floor(
    beta_num: u64,
    beta_den: u64,
) -> Result<(), HallSpectralReject> {
    if beta_num == 0
        || beta_den == 0
        || beta_num > MAX_COLLAPSE_PARAM
        || beta_den > MAX_COLLAPSE_PARAM
    {
        return Err(HallSpectralReject::Domain);
    }
    let bn2 = (beta_num as u128) * (beta_num as u128);
    let bd2 = (beta_den as u128) * (beta_den as u128);
    if 2 * bd2 <= 4 * bn2 {
        return Err(HallSpectralReject::MarginFailed);
    }
    let diff = 2 * bd2 - 4 * bn2;
    let lhs = u512_from_u256(u256_mul_u128_exact(diff, diff));
    let Some(rhs) = u512_mul_u64(u512_from_u256(u256_mul_u128_exact(bd2, bd2)), 2) else {
        return Err(HallSpectralReject::Overflow);
    };
    if !u512_lt(rhs, lhs) {
        return Err(HallSpectralReject::MarginFailed);
    }
    Ok(())
}

/// Compute the exact 3D integer lattice Pontryagin negative index `N_-(kappa)` and
/// resonant curl-shell nullity `dim E_kappa` for `1 <= kappa_sq <= MAX_BELTRAMI_KAPPA_SQ` (`64`).
pub const fn audit_beltrami_pontryagin_shell(
    kappa_sq: u64,
) -> Result<BeltramiShellAudit, HallSpectralReject> {
    if kappa_sq == 0 || kappa_sq > MAX_BELTRAMI_KAPPA_SQ {
        return Err(HallSpectralReject::Domain);
    }
    // Integer radius r with r^2 >= kappa_sq (for kappa_sq <= 64, r = 8 suffices).
    let mut r = 1_i64;
    while (r as u64) * (r as u64) < kappa_sq {
        r += 1;
    }
    let mut negative_index = 0_u32;
    let mut resonant_shell_nullity = 0_u32;
    let mut i = -r;
    while i <= r {
        let i2 = (i * i) as u64;
        let mut j = -r;
        while j <= r {
            let ij2 = i2 + ((j * j) as u64);
            let mut k = -r;
            while k <= r {
                let s = ij2 + ((k * k) as u64);
                if s > 0 && s < kappa_sq {
                    negative_index += 1;
                } else if s == kappa_sq {
                    resonant_shell_nullity += 1;
                }
                k += 1;
            }
            j += 1;
        }
        i += 1;
    }
    Ok(BeltramiShellAudit {
        kappa_sq,
        negative_index,
        resonant_shell_nullity,
        unconditional_positive_metric: negative_index == 0,
    })
}
