//! Radii-polynomial, Hall-CT energy discriminant, two-endpoint, Cayley, and horizon kernels.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::{CertReject, MAX_HALL_GRID_N};
use crate::exact_limbs::{
    u256_add, u256_from_u128, u256_le, u256_lt, u256_mul_u64, u256_mul_u128, u256_mul_u128_exact,
    u512_add, u512_from_u128, u512_le, u512_mul_u64, u512_mul_u128, u640_from_u128, u640_lt,
    u640_mul_u64,
};
use crate::outward_log::kernel::U256;

/// Input contract for [`verify_general_radii_ball`](super::super::verify_general_radii_ball).
///
/// Represents bounds on the preconditioned fixed-point map `T(e) = e - P F(x + e)`:
/// `Z = z_num / d_den < 1` (`||I - P DF(x)|| <= Z`), `Y = y1_num / d_den` (`||T(0)|| <= Y`),
/// quadratic bound `A = a0_num / d_den` (`||T(e_1) - T(e_2) - (I - P DF(x))(e_1 - e_2)|| <= A (||e_1|| + ||e_2||) ||e_1 - e_2||`),
/// and candidate ball radius `r = r_num / h_den > 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RadiiBallParams {
    /// Linear contraction defect numerator `z_num < d_den`.
    pub z_num: u64,
    /// Common positive denominator `d_den > 0` for `Z`, `Y`, and `A`.
    pub d_den: u64,
    /// Residual numerator `y1_num` (`Y = y1_num / d_den`).
    pub y1_num: u64,
    /// Quadratic Lipschitz numerator `a0_num` (`A = a0_num / d_den`).
    pub a0_num: u64,
    /// Positive candidate radius numerator `r_num > 0`.
    pub r_num: u64,
    /// Positive candidate radius denominator `h_den > 0`.
    pub h_den: u64,
}

/// Verified diagnostics returned by [`verify_general_radii_ball`](super::super::verify_general_radii_ball).
///
/// Reports the exact certified Banach Lipschitz contraction ratio
/// `Z + 2 A r = lipschitz_num / lipschitz_den < 1` for the fixed-point map `T(e) = e - P F(x + e)`
/// on `bar B_r(0)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RadiiBallSummary {
    /// Exact Lipschitz numerator `z_num * h_den + 2 * a0_num * r_num` (`< lipschitz_den`).
    pub lipschitz_num: U256,
    /// Exact Lipschitz denominator `d_den * h_den`.
    pub lipschitz_den: U256,
}

/// Verify the exact division-free quadratic radii-polynomial ball conditions
/// `Y + A r^2 <= (1 - Z) r` and `Z + 2 A r < 1` in overflow-free `U256`, matching Lean
/// `quadratic_radii_polynomial_contraction` (without the reference C++ replay's `INT128_MIN` UB,
/// abort exits, or redundant discriminant multiplication).
///
/// Checks the scalar self-mapping and strict contraction inequalities for the preconditioned map
/// `T(e) = e - P F(x + e)` with contraction factor `Z + 2 A r = lipschitz_num / lipschitz_den < 1`,
/// given externally verified bounds `Y`, `Z`, and `A`. Existence and uniqueness of a fixed point
/// `e*` in `bar B_r(0)` follows via the Banach fixed-point theorem when `bar B_r(0)` is a
/// **complete** metric space (e.g., a closed ball in a Banach space). Concluding that `x + e*` is
/// a root of `F` (`F(x + e*) = 0`) additionally requires an independent proof that fixed points of
/// `T` are roots of `F` (for example, injectivity of `P`).
pub const fn verify_general_radii_ball(p: RadiiBallParams) -> Result<RadiiBallSummary, CertReject> {
    if p.d_den == 0 || p.h_den == 0 || p.r_num == 0 || p.z_num >= p.d_den {
        return Err(CertReject::Domain);
    }
    let slope = (p.d_den - p.z_num) as u128;
    let r = p.r_num as u128;
    let h = p.h_den as u128;
    let a0 = p.a0_num as u128;
    let y1 = p.y1_num as u128;

    // Self-map: a0 * r^2 + y1 * h^2 <= slope * r * h.
    let r2 = r * r;
    let h2 = h * h;
    let Some(t_quad) = u256_mul_u128(u256_from_u128(r2), a0) else {
        return Err(CertReject::Overflow);
    };
    let Some(t_res) = u256_mul_u128(u256_from_u128(h2), y1) else {
        return Err(CertReject::Overflow);
    };
    let Some(self_lhs) = u256_add(t_quad, t_res) else {
        return Err(CertReject::Overflow);
    };
    let rh = r * h;
    let Some(self_rhs) = u256_mul_u128(u256_from_u128(rh), slope) else {
        return Err(CertReject::Overflow);
    };
    if !u256_le(self_lhs, self_rhs) {
        return Err(CertReject::MarginFailed);
    }

    // Strict Banach contraction: Z + 2 A r < 1 <=> z_num * h + 2 * a0 * r < d_den * h.
    let zh = u256_from_u128((p.z_num as u128) * h);
    let two_ar = u256_mul_u128_exact(2_u128 * a0, r);
    let Some(lip_num) = u256_add(zh, two_ar) else {
        return Err(CertReject::Overflow);
    };
    let lip_den = u256_from_u128((p.d_den as u128) * h);
    if !u256_lt(lip_num, lip_den) {
        return Err(CertReject::MarginFailed);
    }

    Ok(RadiiBallSummary {
        lipschitz_num: lip_num,
        lipschitz_den: lip_den,
    })
}

/// Input contract for [`verify_hall_ct_energy_discriminant`](super::super::verify_hall_ct_energy_discriminant).
///
/// For the unpreconditioned periodic unit-torus (`[0, 1]^3`, `h = 1 / n`, `n >= 3`) face-flux
/// midpoint residual `F(m) = m - B^- + (tau / 2) * (eta * Delta_h m + Q(m, m))` on `V = ker(D_2)`
/// equipped with the discrete Hodge / energy norm
/// `||u||_W = ((1 / h) * sum_{q,a} u_a[q]^2)^(1/2) = sqrt(n) * ||u||_2`:
/// - `gamma = gamma_num / gamma_den > 0` lower-bounds `sigma_{min, W}(DF(m)|_V)`
///   (`||(DF(m)|_V)^{-1}||_{W -> W} <= 1 / gamma`);
/// - `tau * ||k||_inf = tau_k_num / tau_k_den > 0` upper-bounds the step-Hall scale;
/// - `Y = y_num / y_den >= 0` upper-bounds the **unpreconditioned** residual `||F(m)||_W` in the
///   same Hodge / energy norm (not a raw face-flux infinity norm; on `[0, 1]^3`,
///   `||r||_W <= sqrt(3) * n^2 * ||r||_inf`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HallDiscriminantParams {
    /// Periodic grid side length `n` (`3 <= n <= MAX_HALL_GRID_N`; `n = 2` is explicitly rejected
    /// because periodic shift aliasing raises the stencil norm from `9/128` to `16/128`).
    pub n: u64,
    /// Certified `||.||_W` linear singular-margin numerator `gamma_num > 0`.
    pub gamma_num: u64,
    /// Certified `||.||_W` linear singular-margin denominator `gamma_den > 0`.
    pub gamma_den: u64,
    /// Positive numerator of `tau * ||k||_inf`.
    pub tau_k_num: u64,
    /// Positive denominator of `tau * ||k||_inf`.
    pub tau_k_den: u64,
    /// Nonnegative unpreconditioned `||F(m)||_W` residual numerator `Y = y_num / y_den`.
    pub y_num: u64,
    /// Positive unpreconditioned `||F(m)||_W` residual denominator `y_den > 0`.
    pub y_den: u64,
}

/// Verify the exact division-free Hall-CT energy discriminant
/// `81 * n^7 * (tau * ||k||_inf * Y)^2 < 128 * gamma^4` with mandatory `n >= 3` guard in exact
/// `U640` (`<= 589` bits for all `3 <= n <= MAX_HALL_GRID_N` and all `u64` rational inputs, so
/// valid inputs never overflow regardless of encoding), matching Lean
/// `hall_ct_u256_discriminant_sound` and closing the reference Python script's `n = 2` gap.
///
/// **Residual equation, preconditioning, and metric**: For the unpreconditioned periodic unit-torus
/// (`[0, 1]^3`, `h = 1 / n`) face-flux implicit-midpoint equation
/// `F(m) = m - B^- + (tau / 2) * (eta * Delta_h m + Q(m, m)) = 0` on `V = ker(D_2)` equipped with
/// the discrete Hodge / energy norm `||u||_W = sqrt(n) * ||u||_2`, `gamma` must lower-bound
/// `sigma_{min, W}(DF(m)|_V)` (`||(DF(m)|_V)^{-1}||_{W -> W} <= 1 / gamma`) and `Y` must
/// upper-bound the unpreconditioned residual `||F(m)||_W` in that same `||.||_W` norm (NOT a raw
/// face-flux infinity norm `||F(m)||_inf`). Concluding existence of a contraction ball
/// `bar B_r(m) subset V` for `T(e) = e - (DF(m)|_V)^{-1} F(m + e)` requires the caller to
/// independently establish that `m` lies in `V`, the midpoint map preserves `V`, and `gamma`,
/// `tau * ||k||_inf`, and `Y` satisfy these bounds on `V`.
pub const fn verify_hall_ct_energy_discriminant(
    p: HallDiscriminantParams,
) -> Result<(), CertReject> {
    if p.n < 3
        || p.n > MAX_HALL_GRID_N
        || p.gamma_num == 0
        || p.gamma_den == 0
        || p.tau_k_num == 0
        || p.tau_k_den == 0
        || p.y_den == 0
    {
        return Err(CertReject::Domain);
    }
    // Exact zero residual satisfies 0 < 128 * gamma^4 for every validated positive gamma.
    if p.y_num == 0 {
        return Ok(());
    }

    // Compute 81 * n^7 in u128 (max 81 * 2^70 < 2^77).
    let n = p.n as u128;
    let n2 = n * n;
    let n4 = n2 * n2;
    let coeff_lhs = 81_u128 * n4 * n2 * n;

    // LHS = 81 * n^7 * tau_k_num^2 * y_num^2 * gamma_den^4 (<= 77 + 128 + 128 + 256 = 589 bits).
    let Some(lhs_1) = u640_mul_u64(u640_from_u128(coeff_lhs), p.tau_k_num) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs_2) = u640_mul_u64(lhs_1, p.tau_k_num) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs_3) = u640_mul_u64(lhs_2, p.y_num) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs_4) = u640_mul_u64(lhs_3, p.y_num) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs_5) = u640_mul_u64(lhs_4, p.gamma_den) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs_6) = u640_mul_u64(lhs_5, p.gamma_den) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs_7) = u640_mul_u64(lhs_6, p.gamma_den) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs) = u640_mul_u64(lhs_7, p.gamma_den) else {
        return Err(CertReject::Overflow);
    };

    // RHS = 128 * gamma_num^4 * tau_k_den^2 * y_den^2 (<= 8 + 256 + 128 + 128 = 520 bits).
    let Some(rhs_1) = u640_mul_u64(u640_from_u128(128), p.gamma_num) else {
        return Err(CertReject::Overflow);
    };
    let Some(rhs_2) = u640_mul_u64(rhs_1, p.gamma_num) else {
        return Err(CertReject::Overflow);
    };
    let Some(rhs_3) = u640_mul_u64(rhs_2, p.gamma_num) else {
        return Err(CertReject::Overflow);
    };
    let Some(rhs_4) = u640_mul_u64(rhs_3, p.gamma_num) else {
        return Err(CertReject::Overflow);
    };
    let Some(rhs_5) = u640_mul_u64(rhs_4, p.tau_k_den) else {
        return Err(CertReject::Overflow);
    };
    let Some(rhs_6) = u640_mul_u64(rhs_5, p.tau_k_den) else {
        return Err(CertReject::Overflow);
    };
    let Some(rhs_7) = u640_mul_u64(rhs_6, p.y_den) else {
        return Err(CertReject::Overflow);
    };
    let Some(rhs) = u640_mul_u64(rhs_7, p.y_den) else {
        return Err(CertReject::Overflow);
    };

    if u640_lt(lhs, rhs) {
        Ok(())
    } else {
        Err(CertReject::MarginFailed)
    }
}

/// Input contract for [`verify_two_endpoint_step_enclosure`](super::super::verify_two_endpoint_step_enclosure).
///
/// All quantities are independently verified in the same discrete Hodge / energy norm `||.||_W` on
/// `V = ker(D_2)` (assuming trial endpoints, exact endpoints, and the midpoint step preserve `V`,
/// so endpoint corrections lie in `V`):
/// - `gamma = gamma_num / gamma_den > 0` lower-bounds `sigma_{min, W}(A|_V)` for the midpoint
///   Jacobian `A = DF(m) = I + (tau / 2) * L`;
/// - `ell = ell_num / ell_den >= 0` upper-bounds the inverse-preconditioned Cayley endpoint gain
///   `||(I + (tau / 2) L)^{-1} (I - (tau / 2) L)||_{W -> W}` of the **same** linearization `A`;
/// - `tau * C_Q = tau_cq_num / tau_cq_den >= 0` uses a `C_Q` satisfying the quadratic difference
///   bound `||Q(m + w_1, m + w_1) - Q(m + w_2, m + w_2) - DQ(m)(w_1 - w_2)||_W <= C_Q (||w_1||_W + ||w_2||_W) ||w_1 - w_2||_W`
///   over the midpoint correction ball `||w||_W <= (u + v) / 2` (not a pointwise estimate at `m`);
/// - `Y = y_num / y_den >= 0` upper-bounds the **full endpoint defect**
///   `||G(B^+, B^-)||_W = ||2 F(m)||_W = 2 ||F(m)||_W` (double the unpreconditioned midpoint
///   residual `||F(m)||_W` used in [`HallDiscriminantParams`]);
/// - `u = u_num / uv_den >= 0` and `v = v_num / uv_den > 0` are the previous and next endpoint radii.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoEndpointParams {
    /// Positive linear margin numerator `gamma_num > 0`.
    pub gamma_num: u64,
    /// Positive linear margin denominator `gamma_den > 0`.
    pub gamma_den: u64,
    /// Nonnegative linear step-gain numerator `ell_num`.
    pub ell_num: u64,
    /// Positive linear step-gain denominator `ell_den > 0`.
    pub ell_den: u64,
    /// Nonnegative `tau * C_Q` numerator.
    pub tau_cq_num: u64,
    /// Positive `tau * C_Q` denominator `tau_cq_den > 0`.
    pub tau_cq_den: u64,
    /// Nonnegative full endpoint-defect `||2 F(m)||_W` numerator `y_num`.
    pub y_num: u64,
    /// Positive full endpoint-defect `||2 F(m)||_W` denominator `y_den > 0`.
    pub y_den: u64,
    /// Nonnegative previous-step radius numerator `u_num`.
    pub u_num: u64,
    /// Positive next-step radius numerator `v_num > 0`.
    pub v_num: u64,
    /// Common positive denominator `uv_den > 0` for `u` and `v`.
    pub uv_den: u64,
}

/// Verify the exact two-endpoint multi-step induction inequalities
/// `4 * gamma * ell * u + 4 * Y + tau * C_Q * (u + v)^2 <= 4 * gamma * v` and
/// `tau * C_Q * (u + v) < 2 * gamma` in exact `U512` (every term is `<= 388` bits, so valid
/// `u64` rational inputs never overflow), matching Lean `two_endpoint_step_enclosure`.
///
/// Here `Y = y_num / y_den` MUST upper-bound the full endpoint defect `||2 F(m)||_W` (twice the
/// unpreconditioned midpoint residual `||F(m)||_W`), so that under zero dynamics (`tau = 0, eta = 0`,
/// `gamma = ell = 1`, `u = 0`) a midpoint residual `||F(m)||_W = 1` gives endpoint distance `2`
/// and requires `Y >= 2`, `v >= 2`.
pub const fn verify_two_endpoint_step_enclosure(p: TwoEndpointParams) -> Result<(), CertReject> {
    if p.gamma_num == 0
        || p.gamma_den == 0
        || p.ell_den == 0
        || p.tau_cq_den == 0
        || p.y_den == 0
        || p.v_num == 0
        || p.uv_den == 0
    {
        return Err(CertReject::Domain);
    }
    let uv_sum = (p.u_num as u128) + (p.v_num as u128);

    // 1. Strict contraction: tau_cq_num * (u + v) * gamma_den < 2 * gamma_num * tau_cq_den * uv_den.
    let c_lhs_a = u256_mul_u128_exact(p.tau_cq_num as u128, uv_sum);
    let Some(c_lhs) = u256_mul_u64(c_lhs_a, p.gamma_den) else {
        return Err(CertReject::Overflow);
    };
    let c_rhs_a = u256_mul_u128_exact(2_u128 * (p.gamma_num as u128), p.tau_cq_den as u128);
    let Some(c_rhs) = u256_mul_u64(c_rhs_a, p.uv_den) else {
        return Err(CertReject::Overflow);
    };
    if !u256_lt(c_lhs, c_rhs) {
        return Err(CertReject::MarginFailed);
    }

    // 2. Step self-map clearing gamma_den * ell_den * tau_cq_den * y_den * uv_den^2 in exact U512:
    //   term_u  = 4 * gamma_num * ell_num * u_num * tau_cq_den * y_den * uv_den     (<= 386 bits)
    //   term_y  = 4 * y_num * gamma_den * ell_den * tau_cq_den * uv_den^2           (<= 386 bits)
    //   term_q  = tau_cq_num * (u_num + v_num)^2 * gamma_den * ell_den * y_den      (<= 386 bits)
    //   rhs_v   = 4 * gamma_num * v_num * ell_den * tau_cq_den * y_den * uv_den     (<= 386 bits)
    let td_yd = (p.tau_cq_den as u128) * (p.y_den as u128);
    let gd_ed = (p.gamma_den as u128) * (p.ell_den as u128);
    let uv_den_sq = (p.uv_den as u128) * (p.uv_den as u128);

    let term_u = if p.u_num == 0 || p.ell_num == 0 {
        [0_u64; 8]
    } else {
        let gn_en = (p.gamma_num as u128) * (p.ell_num as u128);
        let Some(tu_a) = u512_mul_u128(u512_from_u128(gn_en), td_yd) else {
            return Err(CertReject::Overflow);
        };
        let Some(tu_4) = u512_mul_u64(tu_a, 4) else {
            return Err(CertReject::Overflow);
        };
        let Some(tu_b) = u512_mul_u64(tu_4, p.u_num) else {
            return Err(CertReject::Overflow);
        };
        let Some(tu) = u512_mul_u64(tu_b, p.uv_den) else {
            return Err(CertReject::Overflow);
        };
        tu
    };

    let term_y = if p.y_num == 0 {
        [0_u64; 8]
    } else {
        let Some(ty_a) = u512_mul_u128(u512_from_u128(4_u128 * (p.y_num as u128)), gd_ed) else {
            return Err(CertReject::Overflow);
        };
        let Some(ty_b) = u512_mul_u64(ty_a, p.tau_cq_den) else {
            return Err(CertReject::Overflow);
        };
        let Some(ty) = u512_mul_u128(ty_b, uv_den_sq) else {
            return Err(CertReject::Overflow);
        };
        ty
    };

    let term_q = if p.tau_cq_num == 0 {
        [0_u64; 8]
    } else {
        let Some(uv_sq) = u512_mul_u128(u512_from_u128(uv_sum), uv_sum) else {
            return Err(CertReject::Overflow);
        };
        let Some(tq_a) = u512_mul_u64(uv_sq, p.tau_cq_num) else {
            return Err(CertReject::Overflow);
        };
        let Some(tq_b) = u512_mul_u128(tq_a, gd_ed) else {
            return Err(CertReject::Overflow);
        };
        let Some(tq) = u512_mul_u64(tq_b, p.y_den) else {
            return Err(CertReject::Overflow);
        };
        tq
    };

    let Some(lhs_uy) = u512_add(term_u, term_y) else {
        return Err(CertReject::Overflow);
    };
    let Some(lhs) = u512_add(lhs_uy, term_q) else {
        return Err(CertReject::Overflow);
    };

    let gn_vn = (p.gamma_num as u128) * (p.v_num as u128);
    let Some(rv_a) = u512_mul_u128(u512_from_u128(gn_vn), td_yd) else {
        return Err(CertReject::Overflow);
    };
    let Some(rv_4) = u512_mul_u64(rv_a, 4) else {
        return Err(CertReject::Overflow);
    };
    let Some(rv_b) = u512_mul_u64(rv_4, p.ell_den) else {
        return Err(CertReject::Overflow);
    };
    let Some(rhs) = u512_mul_u64(rv_b, p.uv_den) else {
        return Err(CertReject::Overflow);
    };

    if u512_le(lhs, rhs) {
        Ok(())
    } else {
        Err(CertReject::MarginFailed)
    }
}

/// Verify the sharp one-sided Cayley step-gain bound `ell >= (1 + a * s) / (1 - a * s)`
/// (`a = a_num / a_den > 0`, `s = s_num / s_den >= 0`, `a * s < 1`, `ell = ell_num / ell_den > 0`)
/// in exact `U256`, matching Lean `sharp_one_sided_cayley_step_gain`.
///
/// **Sign convention**: Here `a = tau / 2` and `s >= 0` is the caller-verified **lower**
/// symmetric-part form bound `L_sym = (L + L^*) / 2 >= -s * I` (`<w, L w>_W >= -s * ||w||_W^2`)
/// in the propagation norm `||.||_W`, certifying `||(I + a L)^{-1} (I - a L)||_{W -> W} <= ell`.
pub const fn verify_one_sided_cayley_gain(
    a_num: u64,
    a_den: u64,
    s_num: u64,
    s_den: u64,
    ell_num: u64,
    ell_den: u64,
) -> Result<(), CertReject> {
    if a_num == 0 || a_den == 0 || s_den == 0 || ell_num == 0 || ell_den == 0 {
        return Err(CertReject::Domain);
    }
    let ad_sd = (a_den as u128) * (s_den as u128);
    let an_sn = (a_num as u128) * (s_num as u128);
    if an_sn >= ad_sd {
        return Err(CertReject::Domain);
    }
    let diff = ad_sd - an_sn;
    let Some(sum) = u256_add(u256_from_u128(ad_sd), u256_from_u128(an_sn)) else {
        return Err(CertReject::Overflow);
    };
    let lhs = u256_mul_u128_exact(ell_num as u128, diff);
    let Some(rhs) = u256_mul_u64(sum, ell_den) else {
        return Err(CertReject::Overflow);
    };
    if u256_le(rhs, lhs) {
        Ok(())
    } else {
        Err(CertReject::MarginFailed)
    }
}

/// Input contract for [`verify_horizon_step`](super::super::verify_horizon_step) (the reference horizon-step enclosure, fixing
/// `q_den == 0`).
///
/// Radii and defect share the common denominator `step_den > 0`:
/// `u = u_num / step_den`, `v = v_num / step_den`, `eps = eps_num / step_den`, and
/// `budget = budget_num / step_den`. Linear gain is `L = p_num / q_den`, and the quadratic
/// coefficient in `q_den * v >= p_num * u + q_den * eps + c_num * (u + v)^2` is `c_num`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HorizonStepParams {
    /// Old radius numerator (`u = u_num / step_den`).
    pub u_num: u64,
    /// Candidate new radius numerator (`v = v_num / step_den`, requiring `v_num <= budget_num`).
    pub v_num: u64,
    /// Common positive radius denominator `step_den > 0`.
    pub step_den: u64,
    /// Nonnegative linear amplification numerator (`L = p_num / q_den`).
    pub p_num: u64,
    /// Positive linear amplification denominator `q_den > 0`.
    pub q_den: u64,
    /// Nonnegative per-step defect numerator (`eps = eps_num / step_den`).
    pub eps_num: u64,
    /// Nonnegative quadratic coefficient in `q_den * v >= p_num * u + q_den * eps + c_num * (u + v)^2`.
    pub c_num: u64,
    /// Maximum allowed budget numerator (`budget = budget_num / step_den`).
    pub budget_num: u64,
}

/// Verify one scalar horizon-propagation step `v <= budget` and
/// `q_den * v >= p_num * u + q_den * eps + c_num * (u + v)^2` (equivalently
/// `q_den * v_num * step_den >= (p_num * u_num + q_den * eps_num) * step_den + c_num * (u_num + v_num)^2`)
/// in exact `U256`, fixing the reference horizon script's missing `q_den > 0` check.
pub const fn verify_horizon_step(p: HorizonStepParams) -> Result<(), CertReject> {
    if p.step_den == 0 || p.q_den == 0 {
        return Err(CertReject::Domain);
    }
    if p.v_num > p.budget_num {
        return Err(CertReject::MarginFailed);
    }
    let lhs_a = u256_mul_u128_exact(p.q_den as u128, p.v_num as u128);
    let Some(lhs) = u256_mul_u64(lhs_a, p.step_den) else {
        return Err(CertReject::Overflow);
    };
    let lin_u = (p.p_num as u128) * (p.u_num as u128);
    let lin_e = (p.q_den as u128) * (p.eps_num as u128);
    let Some(lin_sum) = u256_add(u256_from_u128(lin_u), u256_from_u128(lin_e)) else {
        return Err(CertReject::Overflow);
    };
    let Some(lin_term) = u256_mul_u64(lin_sum, p.step_den) else {
        return Err(CertReject::Overflow);
    };
    let uv = (p.u_num as u128) + (p.v_num as u128);
    let uv_sq = u256_mul_u128_exact(uv, uv);
    let Some(quad_term) = u256_mul_u64(uv_sq, p.c_num) else {
        return Err(CertReject::Overflow);
    };
    let Some(rhs) = u256_add(lin_term, quad_term) else {
        return Err(CertReject::Overflow);
    };
    if u256_le(rhs, lhs) {
        Ok(())
    } else {
        Err(CertReject::MarginFailed)
    }
}
