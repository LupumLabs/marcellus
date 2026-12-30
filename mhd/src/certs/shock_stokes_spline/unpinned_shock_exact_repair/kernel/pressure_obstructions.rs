//! MAC tangential wall-weight threshold, Robin slip length, exact 3D collocated no-slip cokernel
//! dimensions, and universal 3-point slope-jump cubic-cliff obstructions.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::UnpinnedShockRepairReject;
use crate::exact_limbs::{u256_add, u256_le, u256_lt, u256_mul_u128_exact};

/// Inclusive rational numerator/denominator cap (`1_000`) for pressure-obstruction certificates.
pub const MAX_PRESSURE_PARAM: u64 = 1_000;

/// Inclusive per-axis cell count cap (`1_000`) for exact 3D collocated no-slip cokernel counting.
pub const MAX_COKERNEL_CELLS: u64 = 1_000;

/// Parameters for [`audit_mac_wall_weight_and_slip`](super::super::audit_mac_wall_weight_and_slip):
/// corner cell width `eps`, adjacent wide cell width `H` (`eps + H <= 1`), tangential wall
/// coefficient `tau > 0`, and target inf-sup squared floor `beta_sq_floor > 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacWallWeightParams {
    /// Positive numerator of thin corner width `eps = eps_num / eps_den` (`0 < eps < 1`).
    pub eps_num: u64,
    /// Positive denominator of `eps`.
    pub eps_den: u64,
    /// Positive numerator of adjacent coarse width `H = h_num / h_den` (`eps + H <= 1`).
    pub h_num: u64,
    /// Positive denominator of `H`.
    pub h_den: u64,
    /// Positive numerator of tangential wall weight `tau = tau_num / tau_den`.
    pub tau_num: u64,
    /// Positive denominator of `tau`.
    pub tau_den: u64,
    /// Positive numerator of target squared inf-sup floor `beta_sq_floor = floor_num / floor_den`.
    pub floor_num: u64,
    /// Positive denominator of `beta_sq_floor`.
    pub floor_den: u64,
}

/// Audit summary returned by [`audit_mac_wall_weight_and_slip`](super::super::audit_mac_wall_weight_and_slip).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacWallWeightAudit {
    /// True iff the exact unit-cube corner ceiling `3 / (tau * (eps + H) * (1 - eps^3))` lies
    /// strictly below `beta_sq_floor` (determined solely by that inequality, independently of
    /// `matches_half_h_robin_slip`).
    pub corner_collapses_below_floor: bool,
    /// True iff `tau == 2 / eps` (exact strong-wall linear-shear consistency, zero slip length).
    pub strong_wall_shear_consistent: bool,
    /// True iff `tau == 2 / (eps + H)` (weak-wall candidate with Robin slip length `ell = H / 2`).
    pub matches_half_h_robin_slip: bool,
}

/// Parameters for [`audit_collocated_noslip_cokernel_and_cubic_cliff`](super::super::audit_collocated_noslip_cokernel_and_cubic_cliff):
/// 3D grid counts `(nx, ny, nz)` (`>= 3`) for the centered tensor-product no-slip gradient and the
/// first four 1D cell widths `(h_0, h_1, h_2, h_3)` validated to equal `(h, eps, eps, eps)` with
/// `0 < eps < h < 1`, boundary coercivity floor `kappa > 0`, quadratic residual bound `C > 0`,
/// and cubic-cliff threshold `target >= 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThreePointCubicCliffParams {
    /// Cell count along x (`3 <= nx <= MAX_COKERNEL_CELLS`).
    pub nx: u64,
    /// Cell count along y (`3 <= ny <= MAX_COKERNEL_CELLS`).
    pub ny: u64,
    /// Cell count along z (`3 <= nz <= MAX_COKERNEL_CELLS`).
    pub nz: u64,
    /// Numerators `[h0_n, h1_n, h2_n, h3_n]` of the first four 1D cell widths (validated to satisfy
    /// `0 < h_1 == h_2 == h_3 < h_0 < 1`, i.e., prefix `(h, eps, eps, eps)`).
    pub first_four_widths_num: [u64; 4],
    /// Positive denominators `[h0_d, h1_d, h2_d, h3_d]` of the first four 1D cell widths.
    pub first_four_widths_den: [u64; 4],
    /// Positive numerator of boundary coercivity floor `kappa = kappa_num / kappa_den`
    /// (assumes `K_{00} / W_{00} >= kappa`).
    pub kappa_num: u64,
    /// Positive denominator of `kappa`.
    pub kappa_den: u64,
    /// Positive numerator of quadratic residual scaling `C = c_num / c_den`
    /// (assumes `|q_0|, |q_1|, |q_2| <= C h^2` for boundary-local `q = W^{-1} K (x - x_0)^2`,
    /// including the `h^2` factor).
    pub c_num: u64,
    /// Positive denominator of `C`.
    pub c_den: u64,
    /// Nonnegative numerator of cubic-cliff target `target = target_num / target_den`.
    pub target_num: u64,
    /// Positive denominator of `target`.
    pub target_den: u64,
}

/// Audit summary returned by [`audit_collocated_noslip_cokernel_and_cubic_cliff`](super::super::audit_collocated_noslip_cokernel_and_cubic_cliff).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ThreePointCubicCliffAudit {
    /// Total nodal pressure DOFs `(nx + 1)(ny + 1)(nz + 1)`.
    pub pressure_dofs: u64,
    /// Exact width-independent pressure nullity `dim ker(G) = dim coker(G^T) = 4 * (nx + ny + nz) + 4`
    /// of the 3-point centered interior tensor-product SBP gradient `G` restricted to
    /// `3(nx - 1)(ny - 1)(nz - 1)` strong no-slip interior velocity components.
    pub gradient_nullity: u64,
    /// Exact matrix rank `pressure_dofs - gradient_nullity` of that centered tensor-product no-slip
    /// gradient operator `G`.
    pub gradient_rank: u64,
    /// True iff `eps <= h^(5/2)` (`eps^2 <= h^5`, non-consistency exponent regime `p >= 5/2`).
    pub in_non_consistent_exponent_regime: bool,
    /// True iff the guaranteed universal 3-point lower bound on `-r_2` (for boundary-local
    /// `r = W^{-1} K (x - x_0)^3` over `(h, eps, eps, eps)`) is strictly positive.
    pub forces_positive_cubic_defect: bool,
    /// True iff the guaranteed universal 3-point lower bound on `-r_2` (for boundary-local
    /// `r = W^{-1} K (x - x_0)^3` over `(h, eps, eps, eps)`) strictly exceeds `target`.
    pub exceeds_cliff_target: bool,
}

fn check_pos_cap(v: u64, cap: u64) -> Result<u64, UnpinnedShockRepairReject> {
    if v == 0 || v > cap {
        Err(UnpinnedShockRepairReject::Domain)
    } else {
        Ok(v)
    }
}

/// Audit the exact unit-cube `[0, 1]^3` MAC tangential wall-weight corner ceiling
/// `beta_tau^2 <= 3 / (tau * (eps + H) * (1 - eps^3))` (identical axis widths `(eps, H, ...)` on
/// all three axes, zero normal wall velocity, unit viscosity `mu = 1`, wall energy
/// `sum_wall tau * face_area * u_tan^2`), strong-wall shear consistency `tau == 2 / eps`, and
/// weak-wall Robin slip candidate `tau == 2 / (eps + H)`.
pub fn audit_mac_wall_weight_and_slip(
    params: MacWallWeightParams,
) -> Result<MacWallWeightAudit, UnpinnedShockRepairReject> {
    let en = match check_pos_cap(params.eps_num, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let ed = match check_pos_cap(params.eps_den, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let hn = match check_pos_cap(params.h_num, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let hd = match check_pos_cap(params.h_den, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let tn = match check_pos_cap(params.tau_num, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let td = match check_pos_cap(params.tau_den, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let fn_ = match check_pos_cap(params.floor_num, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let fd = match check_pos_cap(params.floor_den, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };

    // Require 0 < eps < 1 and eps + H <= 1.
    let sum_eh = en * hd + hn * ed;
    if en >= ed || sum_eh > ed * hd {
        return Err(UnpinnedShockRepairReject::Domain);
    }

    // Compare 3 / (tau * (eps + H) * (1 - eps^3)) < floor_num / floor_den:
    // 3 * fd * td * ed^4 * hd < fn_ * tn * (en*hd + hn*ed) * (ed^3 - en^3).
    let ed3 = ed * ed * ed;
    let en3 = en * en * en;
    let one_minus_e3 = ed3 - en3;
    let lhs = u256_mul_u128_exact(3_u128 * fd * td * hd, ed3 * ed);
    let rhs = u256_mul_u128_exact(fn_ * tn, sum_eh * one_minus_e3);

    let strong_wall_shear_consistent = tn * en == 2 * td * ed;
    // tau == 2 / (eps + H) <=> tn * (en * hd + hn * ed) == 2 * td * ed * hd.
    let matches_half_h_robin_slip = tn * sum_eh == 2 * td * ed * hd;

    Ok(MacWallWeightAudit {
        corner_collapses_below_floor: u256_lt(lhs, rhs),
        strong_wall_shear_consistent,
        matches_half_h_robin_slip,
    })
}

/// Audit the exact 3D collocated centered tensor-product no-slip gradient nullity
/// `dim ker(G) = dim coker(G^T) = 4 * (nx + ny + nz) + 4` and the universal 3-point slope-jump
/// cubic-cliff lower bound `-r_2 >= (kappa / 2) * h^3 * (h^2 - eps^2) / eps^2 - 9 * C * (h^3 + h^2 * eps)`
/// on a 1D mesh whose first four cell widths are structurally validated to equal `(h, eps, eps, eps)`
/// (`0 < eps < h < 1`) under trapezoidal nodal masses `W_{00} = h / 2`, `W_{11} = (h + eps) / 2`,
/// `W_{22} = eps`.
///
/// **Caller premises**: This scalar audit assumes the caller's 3-point slope-jump operator on a
/// mesh starting at boundary origin `x_0` satisfies both boundary coercivity
/// `K_{00} / W_{00} >= kappa` and scaled pointwise quadratic residuals
/// `|q_0|, |q_1|, |q_2| <= C h^2` (with the `h^2` factor), where `q_i = (W^{-1} K (x - x_0)^2)_i`
/// and `r_i = (W^{-1} K (x - x_0)^3)_i` are evaluated on the boundary-local monomials `(x - x_0)^2`
/// and `(x - x_0)^3` (global `x^3` shifts `r_2` by `3 x_0 q_2`). Failing to exceed `target`
/// returns `Ok` with `exceeds_cliff_target: false`. See also
/// [`crate::certs::shock_stokes_spline::unpinned_shock_exact_repair::audit_collocated_noslip_cokernel_and_cubic_cliff`].
pub fn audit_collocated_noslip_cokernel_and_cubic_cliff(
    params: ThreePointCubicCliffParams,
) -> Result<ThreePointCubicCliffAudit, UnpinnedShockRepairReject> {
    if params.nx < 3
        || params.nx > MAX_COKERNEL_CELLS
        || params.ny < 3
        || params.ny > MAX_COKERNEL_CELLS
        || params.nz < 3
        || params.nz > MAX_COKERNEL_CELLS
    {
        return Err(UnpinnedShockRepairReject::Domain);
    }
    let mut wn = [0_u128; 4];
    let mut wd = [0_u128; 4];
    let mut i = 0_usize;
    while i < 4 {
        wn[i] = match check_pos_cap(params.first_four_widths_num[i], MAX_PRESSURE_PARAM) {
            Ok(v) => v as u128,
            Err(e) => return Err(e),
        };
        wd[i] = match check_pos_cap(params.first_four_widths_den[i], MAX_PRESSURE_PARAM) {
            Ok(v) => v as u128,
            Err(e) => return Err(e),
        };
        i += 1;
    }
    // Enforce exact prefix shape (h, eps, eps, eps): h_1 == h_2 == h_3.
    if wn[1] * wd[2] != wn[2] * wd[1] || wn[1] * wd[3] != wn[3] * wd[1] {
        return Err(UnpinnedShockRepairReject::Domain);
    }
    let hn = wn[0];
    let hd = wd[0];
    let en = wn[1];
    let ed = wd[1];
    let kn = match check_pos_cap(params.kappa_num, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let kd = match check_pos_cap(params.kappa_den, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let cn = match check_pos_cap(params.c_num, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let cd = match check_pos_cap(params.c_den, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    if params.target_num > MAX_PRESSURE_PARAM {
        return Err(UnpinnedShockRepairReject::Domain);
    }
    let tn = params.target_num as u128;
    let td = match check_pos_cap(params.target_den, MAX_PRESSURE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };

    // Enforce 0 < eps < h < 1.
    if hn >= hd || en * hd >= hn * ed {
        return Err(UnpinnedShockRepairReject::Domain);
    }

    // Exact 3D centered tensor-product no-slip gradient nullity dim ker(G) = dim coker(G^T).
    let pressure_dofs = (params.nx + 1) * (params.ny + 1) * (params.nz + 1);
    let gradient_nullity = 4 * (params.nx + params.ny + params.nz) + 4;
    if gradient_nullity >= pressure_dofs {
        return Err(UnpinnedShockRepairReject::IdentityFailed);
    }
    let gradient_rank = pressure_dofs - gradient_nullity;

    // Check eps <= h^(5/2) <=> eps^2 <= h^5.
    let hd5 = hd * hd * hd * hd * hd;
    let hn5 = hn * hn * hn * hn * hn;
    let in_non_consistent_exponent_regime = u256_le(
        u256_mul_u128_exact(en * en, hd5),
        u256_mul_u128_exact(hn5, ed * ed),
    );

    // Universal lower bound comparison cleared by 2 * kd * cd * hd^5 * en^2 * ed * td:
    // LHS      = kn * hn^3 * (hn^2 * ed^2 - en^2 * hd^2) * cd * ed * td
    // RHS_quad = 18 * cn * hn^2 * (hn * ed + en * hd) * kd * hd^2 * en^2 * td
    // RHS_tgt  = 2 * tn * kd * cd * hd^5 * en^2 * ed.
    let h2_minus_e2 = hn * hn * ed * ed - en * en * hd * hd;
    let h_plus_e = hn * ed + en * hd;
    let lhs = u256_mul_u128_exact(kn * hn * hn * hn, h2_minus_e2 * cd * ed * td);
    let rhs_quad = u256_mul_u128_exact(
        18_u128 * cn * hn * hn * h_plus_e,
        kd * hd * hd * en * en * td,
    );
    let rhs_tgt = u256_mul_u128_exact(2_u128 * tn * kd * cd, hd5 * en * en * ed);
    let rhs_total = match u256_add(rhs_quad, rhs_tgt) {
        Some(v) => v,
        None => return Err(UnpinnedShockRepairReject::Overflow),
    };

    Ok(ThreePointCubicCliffAudit {
        pressure_dofs,
        gradient_nullity,
        gradient_rank,
        in_non_consistent_exponent_regime,
        forces_positive_cubic_defect: u256_lt(rhs_quad, lhs),
        exceeds_cliff_target: u256_lt(rhs_total, lhs),
    })
}
