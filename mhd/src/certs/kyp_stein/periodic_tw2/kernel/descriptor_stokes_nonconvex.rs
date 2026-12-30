//! physical `4 x 4` shock descriptor / sonic cubic verifier, thin-layer Stokes
//! `gamma = 0` vs `gamma = 1` dichotomy & `(T2-G2)` two-stage Fortin verifier,
//! and conducting-box `flow2` `5/64` non-convexity & upper-bracket verifier.
//!
//! `core`-only, zero heap allocations, zero floats, zero division, and Aeneas-ready.

use super::{PeriodicSteinKypTw2Reject, in_sym_cap_i64};
use crate::exact_limbs::{u256_lt, u256_mul_u128_exact};

/// Maximum positive parameter cap for shock descriptor verification (`10_000`).
pub const MAX_DESCRIPTOR_PARAM: i64 = 10_000;

/// Maximum positive parameter cap for Stokes thin-layer / two-stage verification (`10_000`).
pub const MAX_STOKES_THIN_PARAM: u64 = 10_000;

/// Parameters for [`verify_shock_descriptor_and_sonic`](super::super::verify_shock_descriptor_and_sonic).
///
/// Audits:
/// 1. The physical `4 x 4` descriptor quartic `d(r)` imaginary-axis nonvanishing for caller-scaled
///    equilibrium signs `(d_sign, utj_sign, j_sign, e_sign)` across upstream, transonic downstream,
///    and subcritical downstream regimes (with positive `k, u, a, l`),
/// 2. The exact subcritical `(1, 3)` four-bracket witness `P(r) = 7 r^4 + 94 r^3 + 26 r^2 - 104 r - 40`,
/// 3. The exact `s = 19/15` sonic cubic `361 d(r)` coefficient signs `(+, +, -, -)` for caller's
///    positive rational `(k, a, l, A)` parameters (certifying finite `(1, 2)` descriptor inertia and
///    excluding zero or purely imaginary roots).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShockDescriptorParams {
    /// Positive scaled equilibrium conductivity `k` (`1..=10_000`).
    pub k_pos: i64,
    /// Positive scaled equilibrium velocity `u` (`1..=10_000`).
    pub u_pos: i64,
    /// Positive scaled nonlocality weight `a` (`1..=10_000`).
    pub a_pos: i64,
    /// Positive scaled nonlocality length `lambda` (`1..=10_000`).
    pub l_pos: i64,
    /// Positive scaled equilibration parameter `A` (`1..=10_000`).
    pub big_a_pos: i64,
    /// Signed sonic factor `D_e` (`|D_e| <= 10_000`, `0` at exact sonic fold `s = 19/15`).
    pub d_val: i64,
    /// Signed coupling `j_e = q'(u_e)` (`|j_e| <= 10_000`, nonzero).
    pub j_val: i64,
    /// Signed equilibration derivative `e_e` (`|e_e| <= 10_000`).
    pub e_val: i64,
    /// Signed thermal derivative `t_e` (`-10_000 <= t_e <= -1`).
    pub t_val: i64,
}

/// Audit record for [`verify_shock_descriptor_and_sonic`](super::super::verify_shock_descriptor_and_sonic).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShockDescriptorAudit {
    /// True iff the sufficient fixed-sign condition on `Re d(i omega) = k^2 D omega^2 (1 + a l^2 omega^2) - u t j (1 + l^2 omega^2)`
    /// holds for ALL real `omega`: either `(D >= 0 && u t j < 0)` (strictly positive, e.g. upstream)
    /// or `(D <= 0 && u t j > 0)` (strictly negative, e.g. transonic downstream `D < 0` or exact
    /// sonic fold `D = 0`).
    pub real_part_fixed_sign: bool,
    /// True iff the sufficient imaginary-part no-Hopf condition holds for ALL real `omega`:
    /// `j < 0 && e < 0 && u t j > 0`, which guarantees `Im d(i omega) != 0` for all `omega != 0`
    /// and `d(0) = -u t j != 0` (applicable regardless of `D`, including subcritical downstream
    /// `D > 0` and the sonic fold `D = 0`).
    pub imag_part_excludes_hopf: bool,
    /// True iff the fixed `s = 19/15` sonic cubic polynomial `361 d(r)` evaluated at the supplied
    /// positive material parameters `(k_pos, a_pos, l_pos, big_a_pos)` has coefficient signs
    /// `(+, +, -, -)` (certifying finite `(1, 2)` descriptor inertia on the sonic fold). This flag
    /// audits the fixed `s = 19/15` material cubic and does NOT classify the submitted equilibrium
    /// `(d_val, j_val, e_val, t_val)` as sonic.
    pub sonic_cubic_signs_verified: bool,
    /// True iff the canonical subcritical `(1, 3)` witness `P(r) = 7 r^4 + 94 r^3 + 26 r^2 - 104 r - 40`
    /// changes sign across all four disjoint rational intervals.
    pub subcritical_four_brackets_verified: bool,
}

const fn eval_subcrit_poly_scaled(num: i64, den: i64) -> i128 {
    // Evaluate den^4 * (7 (num/den)^4 + 94 (num/den)^3 + 26 (num/den)^2 - 104 (num/den) - 40).
    let n = num as i128;
    let d = den as i128;
    let n2 = n * n;
    let d2 = d * d;
    7 * n2 * n2 + 94 * n2 * n * d + 26 * n2 * d2 - 104 * n * d2 * d - 40 * d2 * d2
}

fn in_range_i64(x: i64, lo: i64, hi: i64) -> bool {
    if x < lo {
        return false;
    }
    x <= hi
}

fn in_range_u64(x: u64, lo: u64, hi: u64) -> bool {
    if x < lo {
        return false;
    }
    x <= hi
}

fn shock_domain_ok(p: &ShockDescriptorParams) -> bool {
    if !in_range_i64(p.k_pos, 1, MAX_DESCRIPTOR_PARAM) {
        return false;
    }
    if !in_range_i64(p.u_pos, 1, MAX_DESCRIPTOR_PARAM) {
        return false;
    }
    if !in_range_i64(p.a_pos, 1, MAX_DESCRIPTOR_PARAM) {
        return false;
    }
    if !in_range_i64(p.l_pos, 1, MAX_DESCRIPTOR_PARAM) {
        return false;
    }
    if !in_range_i64(p.big_a_pos, 1, MAX_DESCRIPTOR_PARAM) {
        return false;
    }
    if !in_sym_cap_i64(p.d_val, MAX_DESCRIPTOR_PARAM) {
        return false;
    }
    if !in_sym_cap_i64(p.j_val, MAX_DESCRIPTOR_PARAM) {
        return false;
    }
    if p.j_val == 0 {
        return false;
    }
    if !in_sym_cap_i64(p.e_val, MAX_DESCRIPTOR_PARAM) {
        return false;
    }
    if p.t_val >= 0 {
        return false;
    }
    p.t_val >= -MAX_DESCRIPTOR_PARAM
}

fn is_real_part_fixed_sign(d_val: i64, utj: i128) -> bool {
    if d_val >= 0 && utj < 0 {
        return true;
    }
    d_val <= 0 && utj > 0
}

fn is_imag_part_excludes_hopf(j_val: i64, e_val: i64, utj: i128) -> bool {
    if j_val >= 0 {
        return false;
    }
    if e_val >= 0 {
        return false;
    }
    utj > 0
}

fn sonic_cubic_signs_ok(k_pos: i64, a_pos: i64, l_pos: i64, big_a_pos: i64) -> bool {
    let k = k_pos as i128;
    let a = a_pos as i128;
    let l2 = (l_pos as i128) * (l_pos as i128);
    let big_a = big_a_pos as i128;
    let c3 = 16 * k * l2 * (6 + a * big_a);
    let c2 = 48 * big_a * l2;
    let c1 = -16 * k * (6 + big_a);
    let c0 = -48 * big_a;
    if c3 <= 0 {
        return false;
    }
    if c2 <= 0 {
        return false;
    }
    if c1 >= 0 {
        return false;
    }
    c0 < 0
}

fn subcritical_four_brackets_ok() -> bool {
    if eval_subcrit_poly_scaled(-14, 1) <= 0 {
        return false;
    }
    if eval_subcrit_poly_scaled(-13, 1) >= 0 {
        return false;
    }
    if eval_subcrit_poly_scaled(-11, 10) >= 0 {
        return false;
    }
    if eval_subcrit_poly_scaled(-1, 1) <= 0 {
        return false;
    }
    if eval_subcrit_poly_scaled(-1, 2) <= 0 {
        return false;
    }
    if eval_subcrit_poly_scaled(-2, 5) >= 0 {
        return false;
    }
    if eval_subcrit_poly_scaled(1, 1) >= 0 {
        return false;
    }
    eval_subcrit_poly_scaled(11, 10) > 0
}

/// Verify the physical `4 x 4` descriptor no-Hopf classification, subcritical `(1, 3)`
/// four-bracket sign changes, and exact `s = 19/15` sonic cubic signs.
pub fn verify_shock_descriptor_and_sonic(
    params: ShockDescriptorParams,
) -> Result<ShockDescriptorAudit, PeriodicSteinKypTw2Reject> {
    if !shock_domain_ok(&params) {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }

    let utj = (params.u_pos as i128) * (params.t_val as i128) * (params.j_val as i128);
    let real_part_fixed_sign = is_real_part_fixed_sign(params.d_val, utj);
    let imag_part_excludes_hopf = is_imag_part_excludes_hopf(params.j_val, params.e_val, utj);
    if !real_part_fixed_sign && !imag_part_excludes_hopf {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }

    let sonic_cubic_signs_verified =
        sonic_cubic_signs_ok(params.k_pos, params.a_pos, params.l_pos, params.big_a_pos);
    if !sonic_cubic_signs_verified {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }

    let subcritical_four_brackets_verified = subcritical_four_brackets_ok();
    if !subcritical_four_brackets_verified {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }

    Ok(ShockDescriptorAudit {
        real_part_fixed_sign,
        imag_part_excludes_hopf,
        sonic_cubic_signs_verified,
        subcritical_four_brackets_verified,
    })
}

/// Parameters for [`verify_stokes_thin_layer_dichotomy`](super::super::verify_stokes_thin_layer_dichotomy) (`(T2-G2)` +).
///
/// Verifies:
/// 1. `(T2-G2)` two-stage global Fortin implication: given caller-certified bounds
///    `C_0 = c0_num / c0_den` (cell-mean lift) and `C_b = cb_num / cb_den` (local cell-bubble lift),
///    checks `((1 + C_b) * C_0)^2 + C_b^2 < target_glob^2` (`C_glob < target_glob`, which implies
///    `b_0 > 10^{-6}` whenever `target_glob <= 1000`),
/// 2. exact `103 M_1 - K_1 > 0` Sylvester minors (`31/10`, `1891/2100`, `549/343000`) and
///    exact uniform `Q_4 / Q_2^{disc}` 2-cell thin-layer ceiling `C_tot^2 = 8522/27 < 18^2`
///    (`beta_h >= 1/18` for all `eps in (0, 1/2]`, sharp `gamma = 0` vs `gamma = 1` for `Q_4/P_3`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StokesThinLayerParams {
    /// Numerator of cell-mean lifting constant `C_0 = c0_num / c0_den` (`1..=10_000`).
    pub c0_num: u64,
    /// Denominator of `C_0` (`1..=10_000`).
    pub c0_den: u64,
    /// Numerator of local cell-bubble lifting constant `C_b = cb_num / cb_den` (`1..=10_000`).
    pub cb_num: u64,
    /// Denominator of `C_b` (`1..=10_000`).
    pub cb_den: u64,
    /// Target global lifting norm ceiling `target_glob` (`1..=10_000`, e.g., `951` for `b_0 > 10^{-6}`).
    pub target_glob: u64,
    /// Claimed 1D stiffness-to-mass integer ceiling `lmax_mk` (`1..=1_000`; `103` is sharp integer).
    pub lmax_mk: u64,
}

/// Audit record for [`verify_stokes_thin_layer_dichotomy`](super::super::verify_stokes_thin_layer_dichotomy).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StokesThinLayerAudit {
    /// True iff `((1 + C_b) * C_0)^2 + C_b^2 < target_glob^2` strictly.
    pub twostage_target_met: bool,
    /// True iff `lmax_mk * M_1 - K_1 > 0` via exact 3 leading Sylvester minors (cleared by `210`).
    pub lmax_mk_sylvester_positive: bool,
    /// True iff BOTH `lmax_mk_sylvester_positive` holds AND the exact combined 2-cell
    /// thin-layer bound satisfies `4 * (25/9) * (1 + lmax_mk / 6) + 4 * (16/3)^2 < 18^2`
    /// (proving `beta_h >= 1/18` uniformly for all `eps in (0, 1/2]`).
    pub conforming_q4_q2_uniform_one_eighteenth_verified: bool,
}

fn stokes_domain_ok(p: &StokesThinLayerParams) -> bool {
    if !in_range_u64(p.c0_num, 1, MAX_STOKES_THIN_PARAM) {
        return false;
    }
    if !in_range_u64(p.c0_den, 1, MAX_STOKES_THIN_PARAM) {
        return false;
    }
    if !in_range_u64(p.cb_num, 1, MAX_STOKES_THIN_PARAM) {
        return false;
    }
    if !in_range_u64(p.cb_den, 1, MAX_STOKES_THIN_PARAM) {
        return false;
    }
    if !in_range_u64(p.target_glob, 1, MAX_STOKES_THIN_PARAM) {
        return false;
    }
    in_range_u64(p.lmax_mk, 1, 1_000)
}

fn check_lmax_mk_sylvester(lmax_mk: u64) -> bool {
    // 210 * M_1 = [[7, 0, -2], [0, 1, 0], [-2, 0, 1]]
    // 210 * K_1 = [[70, 0, -14], [0, 42, 0], [-14, 0, 46]]
    let l = lmax_mk as i128;
    let a00 = 7 * l - 70;
    let a11 = l - 42;
    let a02 = -2 * l + 14;
    let a22 = l - 46;
    if a00 <= 0 {
        return false;
    }
    if a00 * a11 <= 0 {
        return false;
    }
    a11 * (a00 * a22 - a02 * a02) > 0
}

fn check_conforming_q4_q2_uniform_bound(lmax_sylvester: bool, lmax_mk: u64) -> bool {
    if !lmax_sylvester {
        return false;
    }
    100 * (lmax_mk as i128) + 6_744 < 17_496
}

/// Verify the `(T2-G2)` two-stage global Fortin implication and the exact `gamma = 0`
/// `Q_4 / Q_2^{disc}` 2-cell thin-layer Sylvester and uniform `beta_h >= 1/18` inequalities.
pub fn verify_stokes_thin_layer_dichotomy(
    params: StokesThinLayerParams,
) -> Result<StokesThinLayerAudit, PeriodicSteinKypTw2Reject> {
    if !stokes_domain_ok(&params) {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }

    // 1. Two-stage bound: ((cb_den + cb_num) * c0_num)^2 + (cb_num * c0_den)^2 < (target_glob * cb_den * c0_den)^2
    let term1 = (params.cb_den as u128 + params.cb_num as u128) * (params.c0_num as u128);
    let term2 = (params.cb_num as u128) * (params.c0_den as u128);
    let rhs_base = (params.target_glob as u128) * (params.cb_den as u128) * (params.c0_den as u128);
    let lhs_sq = u256_mul_u128_exact(term1, term1);
    let lhs_sq2 = u256_mul_u128_exact(term2, term2);
    let lhs_tot = match crate::exact_limbs::u256_add(lhs_sq, lhs_sq2) {
        Some(v) => v,
        None => return Err(PeriodicSteinKypTw2Reject::Overflow),
    };
    let rhs_sq = u256_mul_u128_exact(rhs_base, rhs_base);
    let twostage_target_met = u256_lt(lhs_tot, rhs_sq);

    // 2. Exact Sylvester check of 210 * (lmax * M_1 - K_1) > 0.
    let lmax_mk_sylvester_positive = check_lmax_mk_sylvester(params.lmax_mk);

    // 3. combined uniform bound:
    //    4 * (25/9) * (1 + l/6) + 4 * 256/9 < 324 <=> 100 * l + 6744 < 17496.
    let conforming_q4_q2_uniform_one_eighteenth_verified =
        check_conforming_q4_q2_uniform_bound(lmax_mk_sylvester_positive, params.lmax_mk);

    Ok(StokesThinLayerAudit {
        twostage_target_met,
        lmax_mk_sylvester_positive,
        conforming_q4_q2_uniform_one_eighteenth_verified,
    })
}

/// Parameters for [`verify_spline_nonconvexity_and_repair`](super::super::verify_spline_nonconvexity_and_repair).
///
/// Audits:
/// 1. Exact rational non-convexity bounds tied by cross-multiplication to the canonical
///    conducting-box witnesses (`M_2(w_+) <= 625/64`, `M_2(w_-) <= 805/64`, `M_2(w_0) = 720/64`):
///    requires `cap_p / d_nc >= 625/64`, `cap_m / d_nc >= 805/64`, `mid_val / d_nc <= 720/64`, and
///    strict midpoint excess `2 * mid_val > cap_p + cap_m`,
/// 2. Exact rational upper-vs-lower conducting-box bracket tied by cross-multiplication to the
///    canonical lower witness `10583/1000` and certified all-box upper bound `1323/125`:
///    `10 < lo_witness <= 10583/1000 < 1323/125 <= hi_cert`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SplineNonconvexityParams {
    /// Positive common denominator `d_nc` for `cap_p, cap_m, mid_val` (`1..=10_000`).
    pub d_nc: u64,
    /// Upper bound numerator `cap_p` on `M_2(w_+)` (`1..=1_000_000`; must satisfy `cap_p / d_nc >= 625/64`).
    pub cap_p: u64,
    /// Upper bound numerator `cap_m` on `M_2(w_-)` (`1..=1_000_000`; must satisfy `cap_m / d_nc >= 805/64`).
    pub cap_m: u64,
    /// Lower bound numerator `mid_val` on `M_2((w_+ + w_-)/2)` (`1..=1_000_000`; must satisfy `mid_val / d_nc <= 720/64`).
    pub mid_val: u64,
    /// Numerator of candidate-specific lower bound `L_0` (`1..=1_000_000`; bracket requires `10 < L_0 <= 10583/1000`).
    pub lo_num: u64,
    /// Denominator of `L_0` (`1..=100_000`).
    pub lo_den: u64,
    /// Numerator of all-box certified upper bound `U` (`1..=1_000_000`; bracket requires `U >= 1323/125`).
    pub hi_num: u64,
    /// Denominator of `U` (`1..=100_000`).
    pub hi_den: u64,
}

/// Audit record for [`verify_spline_nonconvexity_and_repair`](super::super::verify_spline_nonconvexity_and_repair).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SplineNonconvexityAudit {
    /// Certified positive lower-bound numerator `2 * mid_val - (cap_p + cap_m)` on the midpoint
    /// non-convexity gap `M_2((w_+ + w_-)/2) - (M_2(w_+) + M_2(w_-))/2` over denominator `2 * d_nc`.
    pub double_gap_num: u64,
    /// Conditional arithmetic check: true iff `10 < lo_num / lo_den <= 10583/1000` and
    /// `1323/125 <= hi_num / hi_den`. Does NOT verify spline or Bernstein bound evidence itself;
    /// callers must independently certify those bounds for the same canonical spline candidate.
    pub bracket_above_ten_strict: bool,
}

fn spline_nonconvex_domain_ok(p: &SplineNonconvexityParams) -> bool {
    if !in_range_u64(p.d_nc, 1, 10_000) {
        return false;
    }
    if !in_range_u64(p.cap_p, 1, 1_000_000) {
        return false;
    }
    if !in_range_u64(p.cap_m, 1, 1_000_000) {
        return false;
    }
    if !in_range_u64(p.mid_val, 1, 1_000_000) {
        return false;
    }
    if !in_range_u64(p.lo_num, 1, 1_000_000) {
        return false;
    }
    if !in_range_u64(p.lo_den, 1, 100_000) {
        return false;
    }
    if !in_range_u64(p.hi_num, 1, 1_000_000) {
        return false;
    }
    in_range_u64(p.hi_den, 1, 100_000)
}

fn conducting_box_canonical_witness_bounds_ok(
    d_nc: u64,
    cap_p: u64,
    cap_m: u64,
    mid_val: u64,
) -> bool {
    let d = d_nc as u128;
    if 64 * (cap_p as u128) < 625 * d {
        return false;
    }
    if 64 * (cap_m as u128) < 805 * d {
        return false;
    }
    64 * (mid_val as u128) <= 720 * d
}

fn check_bracket_above_ten(lo_num: u64, lo_den: u64, hi_num: u64, hi_den: u64) -> bool {
    if (lo_num as u128) <= 10 * (lo_den as u128) {
        return false;
    }
    if 1_000 * (lo_num as u128) > 10_583 * (lo_den as u128) {
        return false;
    }
    125 * (hi_num as u128) >= 1_323 * (hi_den as u128)
}

/// Verify a certified positive lower bound on the `flow2` non-convexity gap against the
/// canonical `(625/64, 805/64, 720/64)` witnesses and perform a conditional arithmetic check on
/// caller-supplied `10 < L_0 <= 10583/1000` and `1323/125 <= U` rational bounds.
pub fn verify_spline_nonconvexity_and_repair(
    params: SplineNonconvexityParams,
) -> Result<SplineNonconvexityAudit, PeriodicSteinKypTw2Reject> {
    if !spline_nonconvex_domain_ok(&params) {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }
    if !conducting_box_canonical_witness_bounds_ok(
        params.d_nc,
        params.cap_p,
        params.cap_m,
        params.mid_val,
    ) {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }

    let two_mid = 2 * (params.mid_val as u128);
    let sum_caps = (params.cap_p as u128) + (params.cap_m as u128);
    if two_mid <= sum_caps {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }
    let double_gap_num = (two_mid - sum_caps) as u64;
    let bracket_above_ten_strict =
        check_bracket_above_ten(params.lo_num, params.lo_den, params.hi_num, params.hi_den);

    Ok(SplineNonconvexityAudit {
        double_gap_num,
        bracket_above_ten_strict,
    })
}
