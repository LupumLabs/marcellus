//! Exact rational verifier for two-temperature shock onset (`s = 6/5` bracket, quadratic upper barrier
//! `H_U`, overshooting pentagon left-edge positivity, Dulac divergence ceiling) and all-`lambda`
//! Hopf exclusion on both transonic (`Re p(i omega) != 0`) and subcritical `1 < s < 9/5`
//! (`Im p(i omega) != 0`) branches.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::{StokesFortinSplineReject, abs_u64};
use crate::exact_limbs::{u256_lt, u256_mul_u128_exact};

/// Maximum rational numerator/denominator accepted by [`verify_shock_dulac_and_hopf_exclusion`](super::super::verify_shock_dulac_and_hopf_exclusion).
pub const MAX_SHOCK_PARAM: u64 = 100_000;

/// Parameters for [`verify_shock_dulac_and_hopf_exclusion`](super::super::verify_shock_dulac_and_hopf_exclusion).
///
/// Encodes:
/// - `s = 6/5` onset parameter `a_onset = a_onset_num / a_onset_den` tested against the
///   exact bracket `[1/20, 9/100]`, plus evaluation point `x = x_num / x_den in [0, 1]` for the
///   quadratic upper barrier `H_U(x) = 1/4 + x/3 - (7/6) x^2` (positive on `[0, 1/4]`);
/// - linearized endpoint signs `(d_num, j_num, e_num, t_num)` over common positive denominator
///   `scale` (validated `1 <= scale <= MAX_SHOCK_PARAM`; the sign-only Hopf checks are invariant
///   under positive rescaling, with `kappa > 0, u_e > 0, a_ratio > 0` implicitly positive and
///   `t_num < 0` representing `t_e < 0`), plus subcritical polytropic/Mach ratio
///   `s = s_num / s_den` (`1 < s`).
///
/// Independent integer input caps (rejecting with `Domain` if violated):
/// `1 <= a_onset_num, a_onset_den, x_den, s_num, s_den, scale <= MAX_SHOCK_PARAM`;
/// `0 <= x_num <= x_den`; `s_num > s_den`; `|d_num|, |j_num|, |e_num|, |t_num| <= MAX_SHOCK_PARAM`;
/// `t_num < 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShockHopfParams {
    /// Numerator of candidate `s = 6/5` onset value `A_first = a_onset_num / a_onset_den`.
    pub a_onset_num: u64,
    /// Denominator of `A_first` (`1..=MAX_SHOCK_PARAM`).
    pub a_onset_den: u64,
    /// Numerator of barrier sample point `x = x_num / x_den in [0, 1]` (`0 <= x_num <= x_den`).
    pub x_num: u64,
    /// Denominator of `x` (`1..=MAX_SHOCK_PARAM`).
    pub x_den: u64,
    /// Positive common denominator for linearized coefficients `(D, j, e, t)`.
    pub scale: u64,
    /// Scaled sonic denominator `scale * D` (`|d_num| <= MAX_SHOCK_PARAM`).
    pub d_num: i64,
    /// Scaled heat-exchange coefficient `scale * j` (`|j_num| <= MAX_SHOCK_PARAM`).
    pub j_num: i64,
    /// Scaled internal-energy coupling `scale * e` (`|e_num| <= MAX_SHOCK_PARAM`).
    pub e_num: i64,
    /// Scaled thermal coefficient `scale * t` (`-MAX_SHOCK_PARAM <= t_num < 0`).
    pub t_num: i64,
    /// Numerator of shock strength parameter `s = s_num / s_den > 1`.
    pub s_num: u64,
    /// Denominator of `s` (`1..=MAX_SHOCK_PARAM`, `s_num > s_den`).
    pub s_den: u64,
}

/// Audit record for [`verify_shock_dulac_and_hopf_exclusion`](super::super::verify_shock_dulac_and_hopf_exclusion).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShockHopfAudit {
    /// True iff `1/20 <= a_onset <= 9/100` (exact `s = 6/5` onset bracket).
    pub in_s6_5_onset_bracket: bool,
    /// Exact value `12 * x_den^2 * H_U(x)` where `H_U(x) = 1/4 + x/3 - (7/6) x^2`.
    pub upper_barrier_hu_scaled: i128,
    /// Certified `s = 6/5` overshooting pentagon left-edge positivity
    /// (`4560529 / 2020207500 > 0`) and Dulac divergence ceiling (`-56891887 / 31066302 < 0`).
    pub dulac_pentagon_verified: bool,
    /// True iff `Re p(i omega) != 0` uniformly for all `omega in R, lambda > 0`
    /// (`(D > 0 && j > 0 && t < 0)` or `(D < 0 && j < 0 && t < 0)`).
    pub transonic_re_hopf_excluded: bool,
    /// True iff `Im p(i omega) != 0` uniformly for all `omega != 0, lambda > 0` and
    /// `Re p(0) = u * t * j > 0` (`j < 0 && e < 0 && t < 0`, subcritical branch).
    pub subcritical_im_hopf_excluded: bool,
    /// True iff `1 < s < 9/5`, where `5 s - 9 < 0` forces `e_+ < 0` unconditionally.
    pub subcritical_s_below_nine_fifths: bool,
}

/// Verify `s = 6/5` shock onset/overshoot/Dulac algebraic identities and all-`lambda` Hopf
/// exclusion on either the transonic (`Re p(i omega) != 0`) or subcritical (`Im p(i omega) != 0`)
/// branch using exact division-free integer / `U256` arithmetic.
///
/// `Ok(audit)` certifies the exact `s = 6/5` pentagon/Dulac margins and that AT LEAST ONE of
/// `transonic_re_hopf_excluded` or `subcritical_im_hopf_excluded` holds across all `lambda > 0`.
/// Returns `Err(MarginFailed)` if neither Hopf exclusion branch holds at the supplied linearized signs.
pub fn verify_shock_dulac_and_hopf_exclusion(
    params: ShockHopfParams,
) -> Result<ShockHopfAudit, StokesFortinSplineReject> {
    if params.a_onset_num == 0
        || params.a_onset_den == 0
        || params.a_onset_num > MAX_SHOCK_PARAM
        || params.a_onset_den > MAX_SHOCK_PARAM
        || params.x_den == 0
        || params.x_den > MAX_SHOCK_PARAM
        || params.x_num > params.x_den
        || params.scale == 0
        || params.scale > MAX_SHOCK_PARAM
        || abs_u64(params.d_num) > MAX_SHOCK_PARAM
        || abs_u64(params.j_num) > MAX_SHOCK_PARAM
        || abs_u64(params.e_num) > MAX_SHOCK_PARAM
        || abs_u64(params.t_num) > MAX_SHOCK_PARAM
        || params.t_num >= 0
        || params.s_den == 0
        || params.s_num > MAX_SHOCK_PARAM
        || params.s_den > MAX_SHOCK_PARAM
        || params.s_num <= params.s_den
    {
        return Err(StokesFortinSplineReject::Domain);
    }

    // 1. Exact s = 6/5 overshooting pentagon & Dulac rational margins at u_L = 173/200,
    //    A = 1/20, z_L = 7/24:
    //    - D_min = (8 * (173/200)^2 - (15/2)*(173/200) + 2*(9/8 - 173/200)) / 3 == 61 / 10000 > 0
    //      Cleared by 3 * 8 * 200^2 = 960_000:
    //      8 * 8 * 173^2 - 60 * 173 * 200 + 2 * (9 * 200 - 8 * 173) * 200 == 61 * 96.
    let d_min_scaled = 64_i128 * 173_i128 * 173_i128 - 60_i128 * 173_i128 * 200_i128
        + 2_i128 * (9_i128 * 200_i128 - 8_i128 * 173_i128) * 200_i128;
    if d_min_scaled != 61_i128 * 96_i128 {
        return Err(StokesFortinSplineReject::MarginFailed);
    }

    //    - Left-edge flux: q_left + E_left == 4560529 / 2020207500 > 0, where
    //      q_left = 27 / 10000 and E_left = 7 * (3 * 21971 - 70000) / (2160 * 29929).
    //      Clearing by 4 * 2020207500 = 8_080_830_000 (with 2020207500 = 67500 * 29929):
    //      27 * 808083 + 875 * (3 * 21971 - 70000) == 4 * 4560529.
    let left_edge_times_4 =
        27_i128 * 808_083_i128 + 875_i128 * (3_i128 * 21_971_i128 - 70_000_i128);
    if left_edge_times_4 != 4_i128 * 4_560_529_i128 || left_edge_times_4 <= 0 {
        return Err(StokesFortinSplineReject::MarginFailed);
    }

    //    - Dulac divergence ceiling: -(11/6) + (2/3)*(1/20)*(7/24)*(27/200)/(173/200)^3
    //      == -(56891887 / 31066302) < 0.
    //      Note 31066302 = 6 * 173^3 = 6 * 5177717!
    //      And (2/3)*(1/20)*(7/24)*(27/200)*(200/173)^3 = (7 * 27 * 40000) / (720 * 173^3)
    //      = (7 * 3 * 500) / (1 * 173^3) = 10500 / 173^3 = 63000 / (6 * 173^3).
    //      So -(11 * 173^3) + 63000 = -56954887 + 63000 = -56891887! EXACT!
    let dulac_num = -11_i128 * 173_i128 * 173_i128 * 173_i128 + 63_000_i128;
    if dulac_num != -56_891_887_i128 || dulac_num >= 0 {
        return Err(StokesFortinSplineReject::MarginFailed);
    }

    // 2. Onset bracket 1/20 <= a_onset <= 9/100 and H_U(x) = 1/4 + x/3 - (7/6) x^2:
    let an = params.a_onset_num as u128;
    let ad = params.a_onset_den as u128;
    let in_s6_5_onset_bracket = 20_u128 * an >= ad && 100_u128 * an <= 9_u128 * ad;

    let xn = params.x_num as i128;
    let xd = params.x_den as i128;
    let upper_barrier_hu_scaled = 3_i128 * xd * xd + 4_i128 * xn * xd - 14_i128 * xn * xn;

    // 3. All-lambda Hopf exclusion branches (t < 0 already enforced in domain check):
    let transonic_re_hopf_excluded =
        (params.d_num > 0 && params.j_num > 0) || (params.d_num < 0 && params.j_num < 0);
    let subcritical_im_hopf_excluded = params.j_num < 0 && params.e_num < 0;

    // Check 1 < s < 9/5 via division-free U256 (s_num > s_den already enforced):
    let five_s = u256_mul_u128_exact(5_u128, params.s_num as u128);
    let nine_d = u256_mul_u128_exact(9_u128, params.s_den as u128);
    let subcritical_s_below_nine_fifths = u256_lt(five_s, nine_d);

    if !transonic_re_hopf_excluded && !subcritical_im_hopf_excluded {
        return Err(StokesFortinSplineReject::MarginFailed);
    }

    Ok(ShockHopfAudit {
        in_s6_5_onset_bracket,
        upper_barrier_hu_scaled,
        dulac_pentagon_verified: true,
        transonic_re_hopf_excluded,
        subcritical_im_hopf_excluded,
        subcritical_s_below_nine_fifths,
    })
}
