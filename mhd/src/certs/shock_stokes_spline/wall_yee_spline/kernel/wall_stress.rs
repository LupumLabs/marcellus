//! Conducting-wall 3D Yee RT0 reaction, aspect-free MAC Cartan, and resistive SBP kernels.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::WallCertReject;
use crate::exact_limbs::{
    u512_add, u512_eq, u512_from_u128, u512_from_u256, u512_le, u512_mul_u64, u512_mul_u128,
    u512_sub,
};
use crate::outward_log::kernel::U256;

/// Input contract for [`verify_yee_wall_rt0_reaction`](super::super::verify_yee_wall_rt0_reaction).
///
/// Represents the two tangential magnetic-field component pairs `(by_m, by_p)` and `(bz_m, bz_p)`
/// on a boundary wall cell as exact scaled integer numerators (`by_m = by_m_num / den`, etc.) over
/// a common positive denominator `den > 0`, together with the claimed cleared rational numerators:
/// - `p_h = p_h_num_x4 / (4 * den^2)`,
/// - `p_rt = p_rt_num_x6 / (6 * den^2)`,
/// - `gap = p_h - p_rt = gap_num_x12 / (12 * den^2)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WallRt0ReactionParams {
    /// Lower tangential `y`-component numerator (`by_m = by_m_num / den`).
    pub by_m_num: i64,
    /// Upper tangential `y`-component numerator (`by_p = by_p_num / den`).
    pub by_p_num: i64,
    /// Lower tangential `z`-component numerator (`bz_m = bz_m_num / den`).
    pub bz_m_num: i64,
    /// Upper tangential `z`-component numerator (`bz_p = bz_p_num / den`).
    pub bz_p_num: i64,
    /// Common positive scale denominator `den > 0`.
    pub den: u64,
    /// Claimed mass-lumped wall pressure numerator `p_h_num_x4 = 4 * den^2 * p_h` (`U256`, up to `2^128`).
    pub p_h_num_x4: U256,
    /// Claimed RT0 wall pressure numerator `p_rt_num_x6 = 6 * den^2 * p_rt` (`U256`, up to `3 * 2^127`).
    pub p_rt_num_x6: U256,
    /// Claimed normal-reaction gap numerator `gap_num_x12 = 12 * den^2 * (p_h - p_rt)` (`U256`, up to `2 * (2^64 - 1)^2`).
    pub gap_num_x12: U256,
}

/// Verify the three scalar conducting-wall mass-lumped vs RT0 magnetic pressure and gap
/// identities in exact `U512`, matching Lean `yee_wall_pressure_rt0_gap`:
/// - `p_h_num_x4 == by_m_num^2 + by_p_num^2 + bz_m_num^2 + bz_p_num^2`,
/// - `p_rt_num_x6 == by_m_num^2 + by_m_num * by_p_num + by_p_num^2 + bz_m_num^2 + bz_m_num * bz_p_num + bz_p_num^2`,
/// - `gap_num_x12 == (by_p_num - by_m_num)^2 + (bz_p_num - bz_m_num)^2 == 3 * p_h_num_x4 - 2 * p_rt_num_x6`.
///
/// **Caller premises**: Success verifies only the three scalar identities on the supplied
/// tangential samples. Interpreting the nonnegative gap `p_h - p_rt` as a zero-work normal wall
/// reaction additionally requires independently certifying the conducting-wall magnetic boundary
/// condition (`B_n = 0`) and zero wall-relative normal velocity (`u_n = 0` at the wall).
pub const fn verify_yee_wall_rt0_reaction(p: WallRt0ReactionParams) -> Result<(), WallCertReject> {
    if p.den == 0 {
        return Err(WallCertReject::Domain);
    }
    let ym = p.by_m_num as i128;
    let yp = p.by_p_num as i128;
    let zm = p.bz_m_num as i128;
    let zp = p.bz_p_num as i128;

    // Each signed square fits in u128 (<= 2^126); sum of four <= 4 * 2^126 = 2^128, so widen to U512.
    let ym2 = u512_from_u128((ym * ym) as u128);
    let yp2 = u512_from_u128((yp * yp) as u128);
    let zm2 = u512_from_u128((zm * zm) as u128);
    let zp2 = u512_from_u128((zp * zp) as u128);

    let Some(sum_y2) = u512_add(ym2, yp2) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(sum_z2) = u512_add(zm2, zp2) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(exact_ph_x4) = u512_add(sum_y2, sum_z2) else {
        return Err(WallCertReject::Overflow);
    };
    if !u512_eq(exact_ph_x4, u512_from_u256(p.p_h_num_x4)) {
        return Err(WallCertReject::MarginFailed);
    }

    // For any real a, b: a^2 + a*b + b^2 = ((a + b)^2 + a^2 + b^2) / 2 >= 0!
    // Exact integer identity: 2 * (a^2 + a*b + b^2) = (a + b)^2 + a^2 + b^2.
    // Widen magnitudes to U512 before squaring so i64::MIN + i64::MIN (-2^64) never overflows u128.
    let dy_sum = (ym + yp).unsigned_abs();
    let dz_sum = (zm + zp).unsigned_abs();
    let Some(dy_sum2) = u512_mul_u128(u512_from_u128(dy_sum), dy_sum) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(dz_sum2) = u512_mul_u128(u512_from_u128(dz_sum), dz_sum) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(twice_rt_a) = u512_add(exact_ph_x4, dy_sum2) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(twice_rt) = u512_add(twice_rt_a, dz_sum2) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(claimed_twice_rt) = u512_mul_u64(u512_from_u256(p.p_rt_num_x6), 2) else {
        return Err(WallCertReject::Overflow);
    };
    if !u512_eq(twice_rt, claimed_twice_rt) {
        return Err(WallCertReject::MarginFailed);
    }

    let dy_diff = (yp - ym).unsigned_abs();
    let dz_diff = (zp - zm).unsigned_abs();
    let Some(dy_diff2) = u512_mul_u128(u512_from_u128(dy_diff), dy_diff) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(dz_diff2) = u512_mul_u128(u512_from_u128(dz_diff), dz_diff) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(exact_gap_x12) = u512_add(dy_diff2, dz_diff2) else {
        return Err(WallCertReject::Overflow);
    };
    if !u512_eq(exact_gap_x12, u512_from_u256(p.gap_num_x12)) {
        return Err(WallCertReject::MarginFailed);
    }

    // Cross-check 3 * p_h_x4 - 2 * p_rt_x6 == gap_x12.
    let Some(three_ph) = u512_mul_u64(exact_ph_x4, 3) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(two_rt) = u512_mul_u64(u512_from_u256(p.p_rt_num_x6), 2) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(diff) = u512_sub(three_ph, two_rt) else {
        return Err(WallCertReject::MarginFailed);
    };
    if u512_eq(diff, exact_gap_x12) {
        Ok(())
    } else {
        Err(WallCertReject::MarginFailed)
    }
}

/// Input contract for [`verify_mac_cartan_anisotropic_margin`](super::super::verify_mac_cartan_anisotropic_margin).
///
/// Represents positive time step `tau = tau_num / tau_den > 0`, nonnegative post-zeroed face-drift
/// Lipschitz bound `L = lip_num / lip_den >= 0`, and target singular margin
/// `gamma = gamma_num / gamma_den in (0, 1]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MacCartanMarginParams {
    /// Positive midpoint step numerator `tau_num > 0`.
    pub tau_num: u64,
    /// Positive midpoint step denominator `tau_den > 0`.
    pub tau_den: u64,
    /// Nonnegative post-zeroed drift Lipschitz numerator `L = lip_num / lip_den`.
    pub lip_num: u64,
    /// Positive drift Lipschitz denominator `lip_den > 0`.
    pub lip_den: u64,
    /// Positive target singular-margin numerator (`0 < gamma_num <= gamma_den`).
    pub gamma_num: u64,
    /// Positive target singular-margin denominator `gamma_den > 0`.
    pub gamma_den: u64,
}

/// Verify the **aspect-ratio-free** 3D conducting-wall MAC Cartan coercivity margin
/// `1 - (tau / 2) * (7 / 2) * L >= gamma` (equivalently `7 * tau * L <= 4 * (1 - gamma)`) in
/// exact `U512` (`<= 256` bits, never overflows), matching Lean
/// `mac_cartan_anisotropic_seven_halves_cell_bound`.
///
/// **Caller premises**: Valid on any anisotropic Cartesian conducting-wall slab or box `(h_0, h_1, h_2)`
/// for the compact zero-ghost MAC Hall operator `A = I + (tau / 2) * (eta * Delta_h + L_Hall)`
/// with any `eta >= 0`, given independently verified `d y = 0`, `y_n = 0` and `g_n = 0` on walls,
/// and `L` upper-bounding every face difference `|Delta_b g_a| / h_b` on the post-zeroed drift array.
pub const fn verify_mac_cartan_anisotropic_margin(
    p: MacCartanMarginParams,
) -> Result<(), WallCertReject> {
    if p.tau_num == 0
        || p.tau_den == 0
        || p.lip_den == 0
        || p.gamma_num == 0
        || p.gamma_den == 0
        || p.gamma_num > p.gamma_den
    {
        return Err(WallCertReject::Domain);
    }
    let gap = (p.gamma_den - p.gamma_num) as u128;
    // Clear 4 * tau_den * lip_den * gamma_den:
    //   LHS = 7 * tau_num * lip_num * gamma_den   (<= 195 bits)
    //   RHS = 4 * gap * tau_den * lip_den         (<= 194 bits)
    let tl = (p.tau_num as u128) * (p.lip_num as u128);
    let Some(lhs_a) = u512_mul_u64(u512_from_u128(tl), 7) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(lhs) = u512_mul_u64(lhs_a, p.gamma_den) else {
        return Err(WallCertReject::Overflow);
    };

    let td_ld = (p.tau_den as u128) * (p.lip_den as u128);
    let Some(rhs_a) = u512_mul_u128(u512_from_u128(4_u128 * gap), td_ld) else {
        return Err(WallCertReject::Overflow);
    };
    if u512_le(lhs, rhs_a) {
        Ok(())
    } else {
        Err(WallCertReject::MarginFailed)
    }
}

/// Input contract for [`verify_resistive_sbp_wall_rate`](super::super::verify_resistive_sbp_wall_rate).
///
/// Represents nonnegative drift Lipschitz bound `L = lip_num / lip_den`, nonnegative normal wall
/// drift magnitude `a = a_num / a_den` (`|g_n| <= a`), positive slab width `L_x = lx_num / lx_den`,
/// positive resistivity `eta = eta_num / eta_den`, and claimed energy growth rate upper bound
/// `R = rate_num / rate_den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResistiveSbpWallRateParams {
    /// Nonnegative interior drift Lipschitz numerator `L = lip_num / lip_den`.
    pub lip_num: u64,
    /// Positive interior drift Lipschitz denominator `lip_den > 0`.
    pub lip_den: u64,
    /// Nonnegative wall normal drift magnitude numerator `a = a_num / a_den`.
    pub a_num: u64,
    /// Positive wall normal drift magnitude denominator `a_den > 0`.
    pub a_den: u64,
    /// Positive wall-to-wall slab width numerator `lx_num > 0`.
    pub lx_num: u64,
    /// Positive wall-to-wall slab width denominator `lx_den > 0`.
    pub lx_den: u64,
    /// Positive resistivity numerator `eta_num > 0`.
    pub eta_num: u64,
    /// Positive resistivity denominator `eta_den > 0`.
    pub eta_den: u64,
    /// Nonnegative claimed energy growth-rate cap numerator `R = rate_num / rate_den`.
    pub rate_num: u64,
    /// Positive claimed energy growth-rate cap denominator `rate_den > 0`.
    pub rate_den: u64,
}

/// Verify the collocated resistive SBP conducting-wall growth-rate bound
/// `(9 / 2) * L + 2 * a / L_x + 8 * a^2 / eta <= R` in exact `U512` (every term `<= 390` bits,
/// never overflows for valid `u64` inputs), matching Lean `sbp_parity_subline_trace_inequality`.
///
/// **Caller premises**: Conditionally certifies
/// `(1/2) d/dt ||y||_W^2 <= R ||y||_W^2 - (eta / 2) ||C_D y||_W^2` given the collocated SBP Hodge
/// identity, parity-subline trace inequality, compatible resistive wall law `E_t = 0`, and
/// externally verified bounds `L`, `|g_n| <= a`, `L_x`, and `eta > 0`.
pub const fn verify_resistive_sbp_wall_rate(
    p: ResistiveSbpWallRateParams,
) -> Result<(), WallCertReject> {
    if p.lip_den == 0
        || p.a_den == 0
        || p.lx_num == 0
        || p.lx_den == 0
        || p.eta_num == 0
        || p.eta_den == 0
        || p.rate_den == 0
    {
        return Err(WallCertReject::Domain);
    }
    // Clear 2 * lip_den * a_den^2 * lx_num * eta_num * rate_den (6 u64 factors <= 385 bits):
    //   t1 = 9 * lip_num * a_den^2 * lx_num * eta_num * rate_den
    //   t2 = 4 * a_num * a_den * lx_den * lip_den * eta_num * rate_den
    //   t3 = 16 * a_num^2 * eta_den * lip_den * lx_num * rate_den
    //   rhs = 2 * rate_num * lip_den * a_den^2 * lx_num * eta_num
    let ad2 = (p.a_den as u128) * (p.a_den as u128);
    let lx_eta = (p.lx_num as u128) * (p.eta_num as u128);
    let ld_rd = (p.lip_den as u128) * (p.rate_den as u128);

    let Some(t1_a) = u512_mul_u128(u512_from_u128(9_u128 * (p.lip_num as u128)), ad2) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(t1_b) = u512_mul_u128(t1_a, lx_eta) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(t1) = u512_mul_u64(t1_b, p.rate_den) else {
        return Err(WallCertReject::Overflow);
    };

    let an_ad = (p.a_num as u128) * (p.a_den as u128);
    let Some(t2_a) = u512_mul_u128(u512_from_u128(4_u128 * (p.lx_den as u128)), an_ad) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(t2_b) = u512_mul_u128(t2_a, ld_rd) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(t2) = u512_mul_u64(t2_b, p.eta_num) else {
        return Err(WallCertReject::Overflow);
    };

    let an2 = (p.a_num as u128) * (p.a_num as u128);
    let Some(t3_a) = u512_mul_u128(u512_from_u128(16_u128 * (p.eta_den as u128)), an2) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(t3_b) = u512_mul_u128(t3_a, ld_rd) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(t3) = u512_mul_u64(t3_b, p.lx_num) else {
        return Err(WallCertReject::Overflow);
    };

    let Some(lhs_12) = u512_add(t1, t2) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(lhs) = u512_add(lhs_12, t3) else {
        return Err(WallCertReject::Overflow);
    };

    let Some(rhs_a) = u512_mul_u128(u512_from_u128(2_u128 * (p.rate_num as u128)), ad2) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(rhs_b) = u512_mul_u128(rhs_a, lx_eta) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(rhs) = u512_mul_u64(rhs_b, p.lip_den) else {
        return Err(WallCertReject::Overflow);
    };

    if u512_le(lhs, rhs) {
        Ok(())
    } else {
        Err(WallCertReject::MarginFailed)
    }
}

/// Input contract for [`verify_whitney_smooth_helicity_ledger_bound`](super::super::verify_whitney_smooth_helicity_ledger_bound).
///
/// Represents exact rational parameters certifying that a proposed upper cap `h_num / h_den`
/// dominates the smooth-data `O(S)` Whitney helicity-rate bound
/// `(|Omega| B S / 4) (8 B U_2 + 16 U B_2 + 3 E_2) <= h_num / h_den` (with `a_u = S U_2 / 6` and
/// `a_b = S B_2 / 6`):
/// - `h_num / h_den`: proposed upper cap on `|dot(H)|`,
/// - `omega_num / geom_den = |Omega|`, `s_num / geom_den = S = h_x^2 + h_y^2 + h_z^2`,
/// - `b_num / field_den = B`, `u_num / field_den = U`,
/// - `u2_num / deriv_den = U_2`, `b2_num / deriv_den = B_2`, `e2_num / deriv_den = E_2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WhitneySmoothHelicityParams {
    /// Nonnegative numerator of the proposed upper cap on `|dot(H)|` (`cap = h_num / h_den`).
    pub h_num: u64,
    /// Positive denominator of the proposed cap (`h_den > 0`).
    pub h_den: u64,
    /// Nonnegative domain volume numerator `|Omega| = omega_num / geom_den`.
    pub omega_num: u64,
    /// Nonnegative squared mesh-size sum numerator `S = sum h_j^2 = s_num / geom_den`.
    pub s_num: u64,
    /// Positive geometry denominator (`geom_den > 0`).
    pub geom_den: u64,
    /// Nonnegative magnetic sup-norm numerator `B = b_num / field_den`.
    pub b_num: u64,
    /// Nonnegative velocity sup-norm numerator `U = u_num / field_den`.
    pub u_num: u64,
    /// Positive field denominator (`field_den > 0`).
    pub field_den: u64,
    /// Nonnegative second-derivative velocity bound `U_2 = u2_num / deriv_den`.
    pub u2_num: u64,
    /// Nonnegative second-derivative magnetic bound `B_2 = b2_num / deriv_den`.
    pub b2_num: u64,
    /// Nonnegative second-derivative electric bound `E_2 = e2_num / deriv_den`.
    pub e2_num: u64,
    /// Positive second-derivative denominator (`deriv_den > 0`).
    pub deriv_den: u64,
}

/// Verify that a proposed upper cap `h_num / h_den` is certified by this criterion's smooth-data `O(S)`
/// Whitney helicity-ledger upper bound
/// `(|Omega| B S / 4) (8 B U_2 + 16 U B_2 + 3 E_2) <= h_num / h_den` in exact division-free `U512`
/// (`<= 390` bits, never overflows for valid `u64` inputs).
///
/// Accepts `theorem_bound <= h_num / h_den` (certifying `|dot(H)| <= h_num / h_den`) and fails
/// closed with [`WallCertReject::MarginFailed`] whenever `h_num / h_den < theorem_bound`.
///
/// **Caller premises**: The unconditional guarantee of this kernel is strictly the scalar cap
/// comparison `(|Omega| B S / 4) (8 B U_2 + 16 U B_2 + 3 E_2) <= h_num / h_den`. Concluding
/// `|dot(H)| <= h_num / h_den` for the discrete Whitney helicity rate `dot(H) = -2 e^T Q b`
/// additionally requires smooth ideal-MHD fields obeying the continuum ideal Ohm's law
/// `E = -u x B` (supplying the pointwise continuum helicity cancellation `E . B = 0`),
/// conducting-wall boundary conditions (`B_n = 0`, `E_t = 0`), conservative Yee face/edge
/// sampling paired via the relative Whitney operator `Q`, and the supplied `L^inf` and
/// second-derivative bounds `(B, U, U_2, B_2, E_2)` on the mesh with `S = h_x^2 + h_y^2 + h_z^2`.
pub const fn verify_whitney_smooth_helicity_ledger_bound(
    p: WhitneySmoothHelicityParams,
) -> Result<(), WallCertReject> {
    if p.h_den == 0 || p.geom_den == 0 || p.field_den == 0 || p.deriv_den == 0 {
        return Err(WallCertReject::Domain);
    }
    // Clear 4 * h_den * geom_den^2 * field_den^2 * deriv_den:
    //   cap_scaled     = 4 * h_num * geom_den^2 * field_den^2 * deriv_den
    //   theorem_scaled = h_den * omega_num * b_num * s_num * (8 * b_num * u2_num + 16 * u_num * b2_num + 3 * field_den * e2_num)
    // Valid upper cap iff theorem_scaled <= cap_scaled.
    let gd2 = (p.geom_den as u128) * (p.geom_den as u128);
    let fd2 = (p.field_den as u128) * (p.field_den as u128);
    let Some(cap_a) = u512_mul_u128(u512_from_u128(4_u128 * (p.h_num as u128)), gd2) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(cap_b) = u512_mul_u128(cap_a, fd2) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(cap_scaled) = u512_mul_u64(cap_b, p.deriv_den) else {
        return Err(WallCertReject::Overflow);
    };

    let b_u2 = (p.b_num as u128) * (p.u2_num as u128);
    let u_b2 = (p.u_num as u128) * (p.b2_num as u128);
    let f_e2 = (p.field_den as u128) * (p.e2_num as u128);
    let Some(t1) = u512_mul_u64(u512_from_u128(b_u2), 8) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(t2) = u512_mul_u64(u512_from_u128(u_b2), 16) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(t3) = u512_mul_u64(u512_from_u128(f_e2), 3) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(inner_12) = u512_add(t1, t2) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(inner) = u512_add(inner_12, t3) else {
        return Err(WallCertReject::Overflow);
    };

    let hd_om = (p.h_den as u128) * (p.omega_num as u128);
    let bn_sn = (p.b_num as u128) * (p.s_num as u128);
    let Some(thm_a) = u512_mul_u128(inner, hd_om) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(theorem_scaled) = u512_mul_u128(thm_a, bn_sn) else {
        return Err(WallCertReject::Overflow);
    };

    if u512_le(theorem_scaled, cap_scaled) {
        Ok(())
    } else {
        Err(WallCertReject::MarginFailed)
    }
}

/// Conducting-wall Yee consistency-obstruction regime (& H2b).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum YeeFloorRegime {
    /// general slab/box alternating floor: `||T||_2 / (2 N)` (even `N`) or `||T||_2 / N` (odd `N`).
    GeneralAlternating {
        /// Number of slab cells `N >= 1`.
        cells_n: u64,
    },
    /// homogeneous-bulk floor with `m` exceptional wall layers (`m < N`):
    /// `||T||_2 / (2 (m + 2))` (even `N`) or `||T||_2 / (m + 1)` (odd `N`).
    ExceptionalWallLayers {
        /// Number of slab cells `N >= 2`.
        cells_n: u64,
        /// Number of exceptional wall layers `m < N`.
        wall_layers_m: u64,
    },
    /// emergent-homogeneity slab lower bound for arbitrary position-dependent stencils
    /// of half-bandwidth `w >= 1` (`M = N - w >= 1`): `|tau| / (2 (w + M / (2 M - 1)))`.
    EmergentHomogeneityBandwidth {
        /// Number of slab cells `N > w`.
        cells_n: u64,
        /// Stencil half-bandwidth `w >= 1` (`w < N`).
        half_bandwidth_w: u64,
    },
}

/// Input contract for [`verify_yee_slab_consistency_floor`](super::super::verify_yee_slab_consistency_floor) (& H2b).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct YeeConsistencyFloorParams {
    /// Obstruction regime specifying the denominator factor.
    pub regime: YeeFloorRegime,
    /// Positive tangential-stress magnitude numerator `||T||_2` or `|tau| = tau_num / tau_den`.
    pub tau_num: u64,
    /// Positive tangential-stress denominator (`tau_den > 0`).
    pub tau_den: u64,
    /// Claimed consistency-error lower bound `eps = eps_num / eps_den`.
    pub eps_num: u64,
    /// Positive consistency-error denominator (`eps_den > 0`).
    pub eps_den: u64,
}

/// Verify that a claimed consistency-error lower bound `eps = eps_num / eps_den` is certified by
/// the exact conducting-wall Yee obstruction floor (`eps <= floor(regime, tau)`) from the reference H1a or
/// in exact division-free `U512` (never overflows for valid `u64` inputs), matching Lean
/// `emergent_homogeneity_slab_lower_bound`.
///
/// Any claim `eps <= floor` is certified (`Ok(())`), since the theorem guarantees the true
/// consistency error is at least `floor >= eps`; any overstated claim `eps > floor` fails closed
/// with [`WallCertReject::MarginFailed`].
///
/// **Caller premises**: Certifies only the algebraic lower-bound inequality `eps <= floor` for the
/// stated regime. Concluding that a concrete Yee EMF suffers at least `eps` error additionally
/// requires the hypotheses of / (relative Whitney pairing `W`, exact curls,
/// uniform free-face mass, local bilinear induction, exact helicity neutrality, work balance, and
/// zero net tangential wall force).
pub const fn verify_yee_slab_consistency_floor(
    p: YeeConsistencyFloorParams,
) -> Result<(), WallCertReject> {
    if p.tau_num == 0 || p.tau_den == 0 || p.eps_den == 0 {
        return Err(WallCertReject::Domain);
    }
    // Floor has the exact rational form (tau_num / tau_den) * (num_fac / den_fac).
    // Valid lower-bound claim eps <= floor iff eps_num * tau_den * den_fac <= tau_num * eps_den * num_fac.
    let (num_fac, den_fac): (u128, u128) = match p.regime {
        YeeFloorRegime::GeneralAlternating { cells_n } => {
            if cells_n == 0 {
                return Err(WallCertReject::Domain);
            }
            let n = cells_n as u128;
            if (cells_n & 1) == 1 {
                (1, n)
            } else {
                (1, 2 * n)
            }
        }
        YeeFloorRegime::ExceptionalWallLayers {
            cells_n,
            wall_layers_m,
        } => {
            if cells_n < 2 || wall_layers_m >= cells_n {
                return Err(WallCertReject::Domain);
            }
            let m = wall_layers_m as u128;
            if (cells_n & 1) == 1 {
                (1, m + 1)
            } else {
                (1, 2 * (m + 2))
            }
        }
        YeeFloorRegime::EmergentHomogeneityBandwidth {
            cells_n,
            half_bandwidth_w,
        } => {
            if half_bandwidth_w == 0 || cells_n <= half_bandwidth_w {
                return Err(WallCertReject::Domain);
            }
            let w = half_bandwidth_w as u128;
            let m = (cells_n - half_bandwidth_w) as u128;
            let two_m_minus_1 = 2 * m - 1;
            let denom_inner = w * two_m_minus_1 + m;
            (two_m_minus_1, 2 * denom_inner)
        }
    };

    let eps_td = (p.eps_num as u128) * (p.tau_den as u128);
    let tau_ed = (p.tau_num as u128) * (p.eps_den as u128);
    let Some(lhs) = u512_mul_u128(u512_from_u128(eps_td), den_fac) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(rhs) = u512_mul_u128(u512_from_u128(tau_ed), num_fac) else {
        return Err(WallCertReject::Overflow);
    };
    if u512_le(lhs, rhs) {
        Ok(())
    } else {
        Err(WallCertReject::MarginFailed)
    }
}

/// Verify the exact nonnegative-weight cone `t in [-t_max(N), 0]` for the all-`N` (`N >= 4`)
/// closed-form radius-1 gauge-invariant pairing family `Q_1(t)`, where
/// `t_max(N) = (N - 2) / (2 * (floor(N^2 / 4) - 1))`, in exact division-free `U512` (zero
/// divisions, never overflows for valid `u64`/`i64` inputs).
///
/// Note: membership in `[-t_max(N), 0]` certifies entrywise nonnegativity of `Q_1(t)`, but
/// `Q_1(t)` still contains approximately `N / 4` interior rank-drop roots inside `(-t_max(N), 0)`
/// and collapses to trivial 3D toroidal commutant `span{I}` (`S = 0`) across tangential modes.
pub const fn verify_q1_nonneg_cone(
    cells_n: u64,
    t_num: i64,
    t_den: u64,
) -> Result<(), WallCertReject> {
    if cells_n < 4 || t_den == 0 {
        return Err(WallCertReject::Domain);
    }
    if t_num > 0 {
        return Err(WallCertReject::MarginFailed);
    }
    let n = cells_n as u128;
    let floor_n2_over_4 = (n * n) >> 2;
    let den_fac = 2 * (floor_n2_over_4 - 1);
    let Some(lhs) = u512_mul_u128(u512_from_u128(t_num.unsigned_abs() as u128), den_fac) else {
        return Err(WallCertReject::Overflow);
    };
    let rhs = u512_from_u128((n - 2) * (t_den as u128));
    if u512_le(lhs, rhs) {
        Ok(())
    } else {
        Err(WallCertReject::MarginFailed)
    }
}

/// Maximum cell count (`256`, covering `6^3 = 216` conducting-box witnesses) supported by the
/// zero-allocation `#![no_std]` circulation verifier [`verify_circulation_weak_duality`](super::super::verify_circulation_weak_duality).
pub const MAX_CIRCULATION_CELLS: usize = 256;

/// Maximum active face count (`2_048`) supported by [`verify_circulation_weak_duality`](super::super::verify_circulation_weak_duality).
pub const MAX_CIRCULATION_FACES: usize = 2_048;

/// Single oriented face in a discrete solenoidal circulation witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CirculationFace {
    /// Integral face flux in `{-1, 0, +1}`.
    pub flow: i8,
    /// Exact integer objective weight `c_e` for this face.
    pub weight: i64,
    /// Source cell index (`None` if leaving an open exterior sink with zero dual potential).
    pub from_cell: Option<usize>,
    /// Target cell index (`None` if entering an open exterior sink with zero dual potential).
    pub to_cell: Option<usize>,
}

/// Verified exact primal-dual circulation summary returned by [`verify_circulation_weak_duality`](super::super::verify_circulation_weak_duality).
///
/// By weak duality (Lean `circulation_weak_duality`), `primal_obj <= dual_upper` holds
/// for every valid divergence-free flow `|v_e| <= 1`; equality (`primal_obj == dual_upper`)
/// certifies exact global optimality over all solenoidal `[-1, 1]` face arrays.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CirculationDualitySummary {
    /// Exact primal objective `sum_e flow_e * weight_e`.
    pub primal_obj: i128,
    /// Exact dual upper bound `sum_e |weight_e + p[from_e] - p[to_e]|`.
    pub dual_upper: i128,
}

/// Verify the exact integral-circulation primal-dual Jacobian witness in `core`-only checked
/// `i128` arithmetic (zero heap allocations, zero LP solver in Tier 1), matching Lean
/// `circulation_weak_duality`:
/// 1. `1 <= dual_potential.len() <= MAX_CIRCULATION_CELLS` and `faces.len() <= MAX_CIRCULATION_FACES`;
/// 2. Every face has `flow in {-1, 0, 1}`, distinct valid endpoints (`< num_cells`), and exact
///    cellwise divergence balance `sum_{to == c} flow - sum_{from == c} flow == 0` for all cells `c`;
/// 3. Computes exact `primal_obj = sum_e flow_e * weight_e` and exact
///    `dual_upper = sum_e |weight_e + p[from_e] - p[to_e]|` (using `p = 0` for `None` endpoints),
///    failing closed if `primal_obj > dual_upper` or any checked `i128` operation overflows.
///
/// **Caller premises**: Returning `Ok(summary)` certifies ONLY that `flow` is a feasible
/// divergence-free `{-1, 0, 1}` circulation with exact objective `summary.primal_obj`, and that
/// `summary.dual_upper` is a valid weak-duality upper bound (`primal_obj <= dual_upper`) on every
/// divergence-free `[-1, 1]` flow over the supplied incidence graph. Establishing exact sharpness
/// (global optimality) additionally requires the caller to verify `summary.primal_obj == summary.dual_upper`,
/// and concluding a spline Jacobian-row bound requires that `faces` contains the complete active
/// interior face graph of the box with exact scaled spline Jacobian weights `weight`.
pub const fn verify_circulation_weak_duality(
    dual_potential: &[i128],
    faces: &[CirculationFace],
) -> Result<CirculationDualitySummary, WallCertReject> {
    let num_cells = dual_potential.len();
    if num_cells == 0 || num_cells > MAX_CIRCULATION_CELLS || faces.len() > MAX_CIRCULATION_FACES {
        return Err(WallCertReject::Domain);
    }
    let mut div = [0_i128; MAX_CIRCULATION_CELLS];
    let mut primal_obj = 0_i128;
    let mut dual_upper = 0_i128;

    let mut i = 0_usize;
    while i < faces.len() {
        let f = faces[i];
        if f.flow < -1 || f.flow > 1 || (f.from_cell.is_none() && f.to_cell.is_none()) {
            return Err(WallCertReject::Domain);
        }
        let p_from = match f.from_cell {
            Some(c) => {
                if c >= num_cells {
                    return Err(WallCertReject::Domain);
                }
                let Some(next) = div[c].checked_sub(f.flow as i128) else {
                    return Err(WallCertReject::Overflow);
                };
                div[c] = next;
                dual_potential[c]
            }
            None => 0_i128,
        };
        let p_to = match f.to_cell {
            Some(c) => {
                if c >= num_cells {
                    return Err(WallCertReject::Domain);
                }
                if let Some(fc) = f.from_cell
                    && fc == c
                {
                    return Err(WallCertReject::Domain);
                }
                let Some(next) = div[c].checked_add(f.flow as i128) else {
                    return Err(WallCertReject::Overflow);
                };
                div[c] = next;
                dual_potential[c]
            }
            None => 0_i128,
        };

        let term_p = (f.flow as i128) * (f.weight as i128);
        let Some(next_primal) = primal_obj.checked_add(term_p) else {
            return Err(WallCertReject::Overflow);
        };
        primal_obj = next_primal;

        let Some(w_plus_from) = (f.weight as i128).checked_add(p_from) else {
            return Err(WallCertReject::Overflow);
        };
        let Some(reduced) = w_plus_from.checked_sub(p_to) else {
            return Err(WallCertReject::Overflow);
        };
        let Some(abs_red) = reduced.checked_abs() else {
            return Err(WallCertReject::Overflow);
        };
        let Some(next_dual) = dual_upper.checked_add(abs_red) else {
            return Err(WallCertReject::Overflow);
        };
        dual_upper = next_dual;

        i += 1;
    }

    let mut c = 0_usize;
    while c < num_cells {
        if div[c] != 0 {
            return Err(WallCertReject::DivergenceFailed);
        }
        c += 1;
    }
    if primal_obj > dual_upper {
        return Err(WallCertReject::MarginFailed);
    }

    Ok(CirculationDualitySummary {
        primal_obj,
        dual_upper,
    })
}
