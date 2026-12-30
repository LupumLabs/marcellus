//! Width-4 solenoidal spline degree-free two-pattern primal ceiling `< 10`, certified
//! `W^{4, infinity}` compact `C^3` endpoint-repair moment and regularity-bracket verifiers
//!, and single-piece `C^2`-flux third-jet and wall-compatibility verifiers.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::StretchedShockSplineReject;
use crate::exact_limbs::{U256, u256_add, u256_le, u256_mul_u128, u256_mul_u128_exact};

/// Inclusive panel-count cap (`16`) for [`verify_two_pattern_primal_ceiling_below_target`](super::super::verify_two_pattern_primal_ceiling_below_target).
pub const MAX_PRIMAL_PANELS: u64 = 16;

/// Inclusive rational numerator/denominator cap (`100_000`) for primal spline ceiling targets.
pub const MAX_PRIMAL_TARGET_PARAM: u64 = 100_000;

/// Inclusive shared knot denominator cap (`100`) for [`verify_endpoint_c3_repair_regularity_bracket`](super::super::verify_endpoint_c3_repair_regularity_bracket).
pub const MAX_REPAIR_KNOT_DEN: u64 = 100;

/// Inclusive slope numerator magnitude cap (`100_000`) for [`verify_endpoint_c3_repair_regularity_bracket`](super::super::verify_endpoint_c3_repair_regularity_bracket).
pub const MAX_REPAIR_SLOPE_NUM_ABS: u64 = 100_000;

/// Inclusive slope denominator cap (`10_000`) for [`verify_endpoint_c3_repair_regularity_bracket`](super::super::verify_endpoint_c3_repair_regularity_bracket).
pub const MAX_REPAIR_SLOPE_DEN: u64 = 10_000;

/// Maximum number of odd-power `Q(z)` coefficients (`8`, covering up to nodal degree 21) in
/// [`verify_c2_flux_single_piece_jet_and_wall`](super::super::verify_c2_flux_single_piece_jet_and_wall).
pub const MAX_BULK_ETA_COEFFS: usize = 8;

/// Inclusive numerator/denominator cap (`10_000`) for bulk/wall jet coefficients.
pub const MAX_JET_PARAM: u64 = 10_000;

/// audit returned by [`verify_two_pattern_primal_ceiling_below_target`](super::super::verify_two_pattern_primal_ceiling_below_target).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoPatternPrimalCeilingSummary {
    /// Number of equal subintervals `N` on `[0, 1]` used in the concave-tangent 4-corner cover.
    pub panels_n: u64,
    /// Number of symmetric box pairs `N * (N + 1) / 2` verified across all 4 corners.
    pub symmetric_box_pairs_checked: u64,
    /// `true` iff `r_target < 10` strictly (proving the two-pattern relaxation cannot
    /// cross the threshold `Lambda_* = 10`).
    pub strictly_below_ten: bool,
}

/// Parameters for [`verify_endpoint_c3_repair_regularity_bracket`](super::super::verify_endpoint_c3_repair_regularity_bracket):
/// verifies a 4-piece `C^3` quartic endpoint repair on `[0, 1]` with interior knots
/// `0 < k1/knot_den < k2/knot_den < k3/knot_den < 1` and piecewise-constant fourth derivative
/// `h'(u) = m_num[j] / m_den[j]` on piece `j in 0..4`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EndpointRepairQuarticParams {
    /// Shared positive denominator (`4 <= knot_den <= MAX_REPAIR_KNOT_DEN`) for the 3 knots.
    pub knot_den: u64,
    /// Strictly increasing interior knot numerators `0 < knot_nums[0] < knot_nums[1] < knot_nums[2] < knot_den`.
    pub knot_nums: [u64; 3],
    /// Signed numerators of the 4 piecewise-constant fourth-derivative slopes `m_0..m_3`.
    pub slope_nums: [i64; 4],
    /// Strictly positive denominators of `m_0..m_3` (`1 <= slope_dens[j] <= MAX_REPAIR_SLOPE_DEN`).
    pub slope_dens: [u64; 4],
}

/// Exact audit returned by [`verify_endpoint_c3_repair_regularity_bracket`](super::super::verify_endpoint_c3_repair_regularity_bracket).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EndpointRepairRegularityAudit {
    /// Exact maximum fourth-derivative multiplier numerator `max_j |m_j| = max_slope_num / max_slope_den`.
    pub max_slope_num: u64,
    /// Positive denominator of `max_j |m_j|`.
    pub max_slope_den: u64,
    /// `true` iff `max_j |m_j| >= 864000 / 124789` (consistent with the certified universal
    /// `W^{4, infinity}` cubic dual lower bound).
    pub respects_universal_dual_floor: bool,
    /// `true` iff `max_j |m_j| < 16` strictly (strictly beating the `beta(u) = u^3 (1 - u)^4` constant `16`).
    pub strictly_beats_quartic_beta_16: bool,
    /// `true` iff `max_j |m_j| <= 317 / 45` (matching or beating the `7.0444` 4-piece reference
    /// witness cap; tighter 4-piece witnesses exist).
    pub at_or_below_reference_4piece_cap: bool,
}

/// Parameters for [`verify_c2_flux_single_piece_jet_and_wall`](super::super::verify_c2_flux_single_piece_jet_and_wall):
/// verifies that an odd-power bulk bubble `Q(z) = sum_{r < coeff_count} (eta_nums[r] / eta_den) z^(2r+1)`
/// satisfies the exact `C^2`-flux third-jet condition `sum eta_r == -3/2` and that a degree-`<= 3`
/// wall correction `P(t) = sum_{j=0}^3 (wall_nums[j] / wall_den) t^j` satisfies `P(0) = 0`,
/// `P'(0) = 1/4`, and `P(1) = 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SinglePieceC2JetParams {
    /// Active number of odd-power `Q(z)` coefficients (`1 <= coeff_count <= MAX_BULK_ETA_COEFFS`).
    pub coeff_count: usize,
    /// Shared positive denominator (`1 <= eta_den <= MAX_JET_PARAM`) for `eta_nums[0..coeff_count]`.
    pub eta_den: u64,
    /// Signed numerators of `eta_{2r+1} * eta_den` for `0..coeff_count` (entries at `>= coeff_count` ignored).
    pub eta_nums: [i64; MAX_BULK_ETA_COEFFS],
    /// Shared positive denominator (`1 <= wall_den <= MAX_JET_PARAM`) for `wall_nums`.
    pub wall_den: u64,
    /// Signed ascending-power coefficients `[w_0, w_1, w_2, w_3]` of `P(t) * wall_den`.
    pub wall_nums: [i64; 4],
}

/// Evaluate exact scaled concave tangent majorants `U_m(a) * D` and `DU_m(a) * D` at panel `i`
/// (`m = (2i + 1)/(2N)`) and endpoint `e in {i, i + 1}` (`a = (2e)/(2N)`), where `D = 16 * (2N)^4`.
const fn eval_quartic_tangents_scaled(n: u64, i: u64, e: u64) -> (i128, i128) {
    let two_n = (2 * n) as i128;
    let s2 = two_n * two_n;
    let m = (2 * i + 1) as i128;
    let a = (2 * e) as i128;
    let m2 = m * m;
    let u_scaled = 5 * (s2 - m2) * (5 * s2 - m2) + 20 * (m2 * m - 3 * s2 * m) * (a - m);
    let du_scaled = 40 * two_n * m * (3 * s2 - m2) + 120 * two_n * (s2 - m2) * (a - m);
    (u_scaled, du_scaled)
}

/// Verify `max_{t in [0, 1/2]} [(1 + t - t^2) (P/scale) + (1 - 2t) (Q/scale)] <= r_num / r_den`
/// in exact `U256` arithmetic (assuming `P >= 0, Q >= 0, scale >= 1, r_num >= 1, r_den >= 1`).
const fn corner_pq_passes_u256(
    p: u128,
    q: u128,
    r_num: u128,
    r_den: u128,
    scale: u128,
) -> Result<bool, StretchedShockSplineReject> {
    if p <= 2 * q {
        let lhs = u256_mul_u128_exact(r_den, p + q);
        let rhs = u256_mul_u128_exact(r_num, scale);
        Ok(u256_le(lhs, rhs))
    } else {
        // Check r_den * (5 * p^2 + 4 * q^2) <= 4 * r_num * scale * p.
        let p2: U256 = u256_mul_u128_exact(p, p);
        let q2: U256 = u256_mul_u128_exact(q, q);
        let Some(five_p2) = u256_mul_u128(p2, 5) else {
            return Err(StretchedShockSplineReject::Overflow);
        };
        let Some(four_q2) = u256_mul_u128(q2, 4) else {
            return Err(StretchedShockSplineReject::Overflow);
        };
        let Some(sum_sq) = u256_add(five_p2, four_q2) else {
            return Err(StretchedShockSplineReject::Overflow);
        };
        let Some(lhs) = u256_mul_u128(sum_sq, r_den) else {
            return Err(StretchedShockSplineReject::Overflow);
        };
        let rhs_base: U256 = u256_mul_u128_exact(4 * r_num, scale);
        let Some(rhs) = u256_mul_u128(rhs_base, p) else {
            return Err(StretchedShockSplineReject::Overflow);
        };
        Ok(u256_le(lhs, rhs))
    }
}

/// Verify the unconditional primal ceiling `max(R_bulk(w), R_wall(w)) <= r_target_num / r_target_den`
/// for the normalized quartic profile `w(y) = 5 y (1 - y) (1 + y (1 - y))` (`w(0) = w(1) = 0,
/// w >= 0, int_0^1 w = 1, W = 25/16`) across ALL `a, b in [0, 1]` and `t in [0, 1/2]` via an exact
/// `panels_n`-panel concave-tangent 4-corner cover (`1 <= panels_n <= MAX_PRIMAL_PANELS`).
///
/// See [`crate::certs::shock_stokes_spline::stretched_shock_spline::verify_two_pattern_primal_ceiling_below_target`] for
/// full caller premises.
pub fn verify_two_pattern_primal_ceiling_below_target(
    panels_n: u64,
    r_target_num: u64,
    r_target_den: u64,
) -> Result<TwoPatternPrimalCeilingSummary, StretchedShockSplineReject> {
    if panels_n == 0
        || panels_n > MAX_PRIMAL_PANELS
        || r_target_num == 0
        || r_target_den == 0
        || r_target_num > MAX_PRIMAL_TARGET_PARAM
        || r_target_den > MAX_PRIMAL_TARGET_PARAM
    {
        return Err(StretchedShockSplineReject::Domain);
    }

    let two_n = (2 * panels_n) as u128;
    let d_scale = 16 * two_n * two_n * two_n * two_n; // <= 16 * 32^4 = 16_777_216
    let wall_scale = 2 * d_scale;
    let bulk_scale = d_scale * d_scale;
    let rn = r_target_num as u128;
    let rd = r_target_den as u128;

    // 1. Verify nonnegativity and affine-wall bound at both endpoints of every panel i in 0..panels_n.
    let mut i = 0_u64;
    while i < panels_n {
        let mut k = 0_u64;
        while k < 2 {
            let (u_s, du_s) = eval_quartic_tangents_scaled(panels_n, i, i + k);
            if u_s < 0 || du_s < 0 {
                return Err(StretchedShockSplineReject::MarginFailed);
            }
            let uu = u_s as u128;
            let du = du_s as u128;
            match corner_pq_passes_u256(3 * du + 2 * uu, 3 * uu, rn, rd, wall_scale) {
                Ok(true) => {}
                Ok(false) => return Err(StretchedShockSplineReject::MarginFailed),
                Err(e) => return Err(e),
            }
            k += 1;
        }
        i += 1;
    }

    // 2. Verify paired-bulk bound at all 4 corners of every symmetric box pair 0 <= i <= j < panels_n.
    let mut box_pairs = 0_u64;
    let mut bi = 0_u64;
    while bi < panels_n {
        let mut bj = bi;
        while bj < panels_n {
            let mut ka = 0_u64;
            while ka < 2 {
                let (ui_s, dui_s) = eval_quartic_tangents_scaled(panels_n, bi, bi + ka);
                let ui = ui_s as u128;
                let dui = dui_s as u128;
                let mut kb = 0_u64;
                while kb < 2 {
                    let (uj_s, duj_s) = eval_quartic_tangents_scaled(panels_n, bj, bj + kb);
                    let uj = uj_s as u128;
                    let duj = duj_s as u128;
                    let p_bulk = dui * uj + ui * duj;
                    let q_bulk = ui * uj;
                    match corner_pq_passes_u256(p_bulk, q_bulk, rn, rd, bulk_scale) {
                        Ok(true) => {}
                        Ok(false) => return Err(StretchedShockSplineReject::MarginFailed),
                        Err(e) => return Err(e),
                    }
                    kb += 1;
                }
                ka += 1;
            }
            box_pairs += 1;
            bj += 1;
        }
        bi += 1;
    }

    Ok(TwoPatternPrimalCeilingSummary {
        panels_n,
        symmetric_box_pairs_checked: box_pairs,
        strictly_below_ten: rn < 10 * rd,
    })
}

/// Verify the exact 4-piece `C^3` quartic endpoint-repair moment identities
/// `int_0^1 u^k h'(u) du = (-1, 0, 0, 0)` (`k = 0..3`) and audit `||h'||_inf` against the
/// certified universal `W^{4, infinity}` cubic dual lower bound `864000 / 124789`, the reference
/// `beta(u) = u^3 (1-u)^4` constant `16`, and the 4-piece reference witness cap `317 / 45`.
///
/// See [`crate::certs::shock_stokes_spline::stretched_shock_spline::verify_endpoint_c3_repair_regularity_bracket`] for
/// full caller premises.
pub fn verify_endpoint_c3_repair_regularity_bracket(
    params: EndpointRepairQuarticParams,
) -> Result<EndpointRepairRegularityAudit, StretchedShockSplineReject> {
    if params.knot_den < 4
        || params.knot_den > MAX_REPAIR_KNOT_DEN
        || params.knot_nums[0] == 0
        || params.knot_nums[0] >= params.knot_nums[1]
        || params.knot_nums[1] >= params.knot_nums[2]
        || params.knot_nums[2] >= params.knot_den
    {
        return Err(StretchedShockSplineReject::Domain);
    }

    let mut prod_den = 1_i128;
    let mut j = 0_usize;
    while j < 4 {
        let sd = params.slope_dens[j];
        let sn_abs = params.slope_nums[j].unsigned_abs();
        if sd == 0 || sd > MAX_REPAIR_SLOPE_DEN || sn_abs > MAX_REPAIR_SLOPE_NUM_ABS {
            return Err(StretchedShockSplineReject::Domain);
        }
        prod_den *= sd as i128;
        j += 1;
    }

    // Breakpoints in scaled integer units: pts = [0, k1, k2, k3, knot_den].
    let pts: [i128; 5] = [
        0,
        params.knot_nums[0] as i128,
        params.knot_nums[1] as i128,
        params.knot_nums[2] as i128,
        params.knot_den as i128,
    ];

    // Check moment equations k = 0, 1, 2, 3:
    //   sum_{j=0}^3 (m_num[j] / m_den[j]) * ((pts[j+1]^(k+1) - pts[j]^(k+1)) / ((k+1) * knot_den^(k+1)))
    //     = target_k  (target_0 = -1, target_1 = target_2 = target_3 = 0).
    // Multiply by (k + 1) * knot_den^(k+1) * prod_den:
    //   sum_{j=0}^3 m_num[j] * (prod_{l != j} m_den[l]) * (pts[j+1]^(k+1) - pts[j]^(k+1))
    //     == target_k * (k + 1) * knot_den^(k+1) * prod_den.
    // Max magnitude per term: 10^5 * 10^12 * 10^8 = 10^25 << i128::MAX (1.7e38).
    let mut d_pow = 1_i128;
    let mut p_pow: [i128; 5] = [1, 1, 1, 1, 1];
    let mut k = 0_usize;
    while k < 4 {
        d_pow *= params.knot_den as i128;
        let mut idx = 0_usize;
        while idx < 5 {
            p_pow[idx] *= pts[idx];
            idx += 1;
        }
        let mut lhs_sum = 0_i128;
        let mut piece = 0_usize;
        while piece < 4 {
            let mut prod_except = 1_i128;
            let mut other = 0_usize;
            while other < 4 {
                if other != piece {
                    prod_except *= params.slope_dens[other] as i128;
                }
                other += 1;
            }
            lhs_sum += (params.slope_nums[piece] as i128)
                * prod_except
                * (p_pow[piece + 1] - p_pow[piece]);
            piece += 1;
        }
        let rhs_target = if k == 0 {
            -((k as i128) + 1) * d_pow * prod_den
        } else {
            0_i128
        };
        if lhs_sum != rhs_target {
            return Err(StretchedShockSplineReject::IdentityFailed);
        }
        k += 1;
    }

    // Find exact max_j |m_j|.
    let mut max_num = params.slope_nums[0].unsigned_abs();
    let mut max_den = params.slope_dens[0];
    let mut m_idx = 1_usize;
    while m_idx < 4 {
        let cn = params.slope_nums[m_idx].unsigned_abs();
        let cd = params.slope_dens[m_idx];
        if (cn as u128) * (max_den as u128) > (max_num as u128) * (cd as u128) {
            max_num = cn;
            max_den = cd;
        }
        m_idx += 1;
    }

    let respects_universal_dual_floor =
        (max_num as u128) * 124_789_u128 >= 864_000_u128 * (max_den as u128);
    let strictly_beats_quartic_beta_16 = (max_num as u128) < 16_u128 * (max_den as u128);
    let at_or_below_reference_4piece_cap =
        (max_num as u128) * 45_u128 <= 317_u128 * (max_den as u128);

    // By the proved universal W^{4, infinity} dual theorem, every valid moment solution MUST obey
    // respects_universal_dual_floor; reject defensively if violated.
    if !respects_universal_dual_floor {
        return Err(StretchedShockSplineReject::MarginFailed);
    }

    Ok(EndpointRepairRegularityAudit {
        max_slope_num: max_num,
        max_slope_den: max_den,
        respects_universal_dual_floor,
        strictly_beats_quartic_beta_16,
        at_or_below_reference_4piece_cap,
    })
}

/// Verify the exact single-piece `C^2`-flux third-jet cancellation condition
/// `sum_{r < coeff_count} eta_{2r+1} == -3 / 2` and wall-correction endpoint jets
/// `P(0) = 0`, `P'(0) = 1 / 4`, `P(1) = 1`.
///
/// See [`crate::certs::shock_stokes_spline::stretched_shock_spline::verify_c2_flux_single_piece_jet_and_wall`] for full
/// caller premises.
pub fn verify_c2_flux_single_piece_jet_and_wall(
    params: SinglePieceC2JetParams,
) -> Result<(), StretchedShockSplineReject> {
    if params.coeff_count == 0
        || params.coeff_count > MAX_BULK_ETA_COEFFS
        || params.eta_den == 0
        || params.eta_den > MAX_JET_PARAM
        || params.wall_den == 0
        || params.wall_den > MAX_JET_PARAM
    {
        return Err(StretchedShockSplineReject::Domain);
    }

    let mut eta_sum = 0_i128;
    let mut i = 0_usize;
    while i < params.coeff_count {
        let v = params.eta_nums[i];
        if v.unsigned_abs() > MAX_JET_PARAM {
            return Err(StretchedShockSplineReject::Domain);
        }
        eta_sum += v as i128;
        i += 1;
    }

    let mut w_sum = 0_i128;
    let mut j = 0_usize;
    while j < 4 {
        let w = params.wall_nums[j];
        if w.unsigned_abs() > MAX_JET_PARAM {
            return Err(StretchedShockSplineReject::Domain);
        }
        w_sum += w as i128;
        j += 1;
    }

    // Bulk third-jet vanishing: sum eta_r == -3/2 <=> 2 * eta_sum == -3 * eta_den.
    if 2 * eta_sum != -3 * (params.eta_den as i128) {
        return Err(StretchedShockSplineReject::IdentityFailed);
    }

    // Wall jets: P(0) = w_0/d == 0, P'(0) = w_1/d == 1/4, P(1) = (w_0+w_1+w_2+w_3)/d == 1.
    let wd = params.wall_den as i128;
    if params.wall_nums[0] != 0 || 4 * (params.wall_nums[1] as i128) != wd || w_sum != wd {
        return Err(StretchedShockSplineReject::IdentityFailed);
    }

    Ok(())
}
