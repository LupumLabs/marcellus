//! Core-only, division-free, overflow-free arithmetic verifiers for:
//! 1. Two-temperature plasma downstream sonic threshold `D_+(s) = (s + 3)(19 - 15 s)/(80 s^2)`,
//!    exact `A = 0` non-connection numerator `(s + 3)^5 (5 s - 1)^3 - 65536 s^5`, and exact
//!    `4:1` downstream eigenvalue resonance discriminant `C(s, A)`.
//! 2. Compressible electron-isothermal subshock sonic straddling (`D(u_R, T_j) < 0 < D(u_L, T_j)`),
//!    positive ion temperatures, and elementary rational log-bracket jump consistency.
//! 3. Exact two-sided 3D corner Stokes inf-sup envelope
//!    `(1/139) min(1, b/sqrt(a), c/sqrt(b)) <= beta_3(a, b, c) <= (20/3) min(...)` and exact
//!    power-law uniform stability cone (`p_2 >= 2 p_1`, `p_3 >= 2 p_2`) with collapse exponent
//!    `Gamma = max(0, p_1 - p_2/2, p_2 - p_3/2)`.
//! 4. Conducting-box analytical coercivity floor `R >= 135/16` and tightened sublevel `(M, L)`
//!    pruning certificates from `5 M^3 <= 4 r (M - 1)` and `(5/4) L M <= r`.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, safe Rust, zero heap allocations,
//! explicit `while` loops, zero closures, zero `?`, zero floats, and zero integer division or
//! modulo.

#![allow(clippy::question_mark)]

use crate::exact_limbs::{
    U256, u256_add, u256_is_zero, u256_le, u256_lt, u256_mul_u64, u256_mul_u128_exact,
};

/// Maximum positive rational numerator or denominator for 2T sonic & `4:1` resonance checks.
pub const MAX_TWO_TEMP_PARAM: u64 = 1_000_000;
/// Maximum rational numerator or denominator for isothermal subshock interval checks.
pub const MAX_SUBSHOCK_PARAM: u64 = 100_000;
/// Maximum rational numerator or denominator for 3D corner envelope and power-law cone checks.
pub const MAX_CORNER_3D_PARAM: u64 = 1_000_000;
/// Maximum rational numerator or denominator for conducting-box sublevel pruning checks.
pub const MAX_BOX_SUBLEVEL_PARAM: u64 = 1_000_000;

/// Lower-envelope squared denominator constant `139^2 = 19321` for `beta_3 >= (1/139) min(...)`.
pub const CORNER_3D_LOWER_DEN_SQ: u64 = 19_321;
/// Upper-envelope squared numerator constant `20^2 = 400` for `beta_3 <= (20/3) min(...)`.
pub const CORNER_3D_UPPER_NUM_SQ: u64 = 400;
/// Upper-envelope squared denominator constant `3^2 = 9` for `beta_3 <= (20/3) min(...)`.
pub const CORNER_3D_UPPER_DEN_SQ: u64 = 9;

/// Analytical conducting-box minimax coercivity floor numerator (`135 / 16`).
pub const CONDUCTING_BOX_FLOOR_NUM: u64 = 135;
/// Analytical conducting-box minimax coercivity floor denominator (`135 / 16`).
pub const CONDUCTING_BOX_FLOOR_DEN: u64 = 16;

/// Low-level rejection reason returned by `core`-only kernel verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CornerConeSubshockBoxReject {
    /// Positivity, ordering, or documented parameter cap failed.
    Domain,
    /// Checked fixed-width limb arithmetic overflowed.
    Overflow,
}

/// Exact classification of the downstream sonic denominator `D_+(s) = (s + 3)(19 - 15 s)/(80 s^2)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DownstreamSonicRegime {
    /// `1 < s < 19/15` (`D_+(s) > 0`, strictly subcritical).
    Subcritical,
    /// `s == 19/15` (`D_+(s) == 0`, exact downstream sonic root).
    ExactSonic,
    /// `s > 19/15` (`D_+(s) < 0`, supercritical).
    Supercritical,
}

/// Exact sign of the scalar polynomial `C(s, A)` (the `4:1` downstream eigenvalue resonance
/// discriminant under the reduced two-state Fourier-Spitzer ODE linearization).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResonanceSign {
    /// `C(s, A) > 0`.
    Positive,
    /// `C(s, A) == 0` (exact `4:1` resonance locus of the reduced two-state Fourier-Spitzer ODE).
    Zero,
    /// `C(s, A) < 0`.
    Negative,
}

/// Exact rational parameters for the 2T downstream sonic, `A = 0` non-connection, and `4:1`
/// downstream resonance audit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoTempSonicResonanceParams {
    /// Positive numerator of Mach-strength parameter `s = s_num / s_den > 1`.
    pub s_num: u64,
    /// Positive denominator of `s` (`s_den < s_num`).
    pub s_den: u64,
    /// Positive numerator of dimensionless Spitzer exchange constant `A = a_num / a_den > 0`.
    pub a_num: u64,
    /// Positive denominator of `A`.
    pub a_den: u64,
}

/// Exact audit outcome for [`verify_two_temp_sonic_and_resonance`](super::verify_two_temp_sonic_and_resonance).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoTempSonicResonanceAudit {
    /// Exact downstream sonic regime (`s < 19/15`, `s == 19/15`, or `s > 19/15`).
    pub sonic_regime: DownstreamSonicRegime,
    /// Whether `(s + 3)^5 (5 s - 1)^3 > 65536 s^5` (proving `T_+ u_+^(2/3) > T_-` at `A = 0`).
    pub zero_equilibration_nonconnection_positive: bool,
    /// Exact sign of the `4:1` downstream eigenvalue resonance discriminant `C(s, A)`.
    pub resonance_4to1_sign: ResonanceSign,
    /// Exact cleared `A = 0` LHS `(s_num + 3 s_den)^5 (5 s_num - s_den)^3`.
    pub nonconnection_lhs: U256,
    /// Exact cleared `A = 0` RHS `65536 s_num^5 s_den^3`.
    pub nonconnection_rhs: U256,
    /// Exact cleared positive square term `4 [-75 a_den (s - 1)(s + 3) + a_num (5 s - 1)(5 s - 9)]^2`
    /// (scaled by `s_den^4`).
    pub resonance_term1: U256,
    /// Exact magnitude of the cross term `1875 a_num a_den (s + 3)(5 s - 1)(s - 1)|19 - 15 s|`
    /// (scaled by `s_den^4`).
    pub resonance_term2_mag: U256,
}

/// Verify the 2T downstream sonic regime, `A = 0` non-connection positivity, and exact `4:1`
/// downstream resonance discriminant sign in division-free `U256` arithmetic.
pub fn verify_two_temp_sonic_and_resonance(
    p: TwoTempSonicResonanceParams,
) -> Result<TwoTempSonicResonanceAudit, CornerConeSubshockBoxReject> {
    if p.s_den == 0
        || p.s_num <= p.s_den
        || p.s_num > MAX_TWO_TEMP_PARAM
        || p.s_den > MAX_TWO_TEMP_PARAM
        || p.a_num == 0
        || p.a_num > MAX_TWO_TEMP_PARAM
        || p.a_den == 0
        || p.a_den > MAX_TWO_TEMP_PARAM
    {
        return Err(CornerConeSubshockBoxReject::Domain);
    }

    let sn = u128::from(p.s_num);
    let sd = u128::from(p.s_den);
    let an = u128::from(p.a_num);
    let ad = u128::from(p.a_den);

    let fifteen_s = 15u128 * sn;
    let nineteen_sd = 19u128 * sd;
    let sonic_regime = if fifteen_s < nineteen_sd {
        DownstreamSonicRegime::Subcritical
    } else if fifteen_s == nineteen_sd {
        DownstreamSonicRegime::ExactSonic
    } else {
        DownstreamSonicRegime::Supercritical
    };

    // Exact A = 0 non-connection check: (sn + 3 sd)^5 * (5 sn - sd)^3 > 65536 * sn^5 * sd^3.
    let sp3 = sn + 3u128 * sd;
    let s5m1 = 5u128 * sn - sd;
    let sp3_2 = sp3 * sp3;
    let sp3_4 = sp3_2 * sp3_2;
    let s5m1_3 = s5m1 * s5m1 * s5m1;
    // sp3_4 <= 2.56e26, sp3 * s5m1_3 <= 5e26 -> exact U256 product.
    let nonconnection_lhs = u256_mul_u128_exact(sp3_4, sp3 * s5m1_3);

    let sn2 = sn * sn;
    let sn4 = sn2 * sn2;
    let sd3 = sd * sd * sd;
    let nonconnection_rhs = u256_mul_u128_exact(sn4, 65_536u128 * sn * sd3);
    let zero_equilibration_nonconnection_positive = u256_lt(nonconnection_rhs, nonconnection_lhs);

    // Exact 4:1 downstream resonance discriminant:
    //   40000 s^4 a_den^2 s_den^4 C(s, A)
    //     = 4 [-75 a_den (sn - sd)(sn + 3 sd) + a_num (5 sn - sd)(5 sn - 9 sd)]^2
    //       - 1875 a_num a_den (sn + 3 sd)(5 sn - sd)(sn - sd)(19 sd - 15 sn).
    let h = sn - sd;
    let s5m9 = 5i128 * (sn as i128) - 9i128 * (sd as i128);
    let p1 =
        -75i128 * (ad as i128) * (h as i128) * (sp3 as i128) + (an as i128) * (s5m1 as i128) * s5m9;
    let p1_abs = p1.unsigned_abs();
    let resonance_term1 = u256_mul_u128_exact(4u128 * p1_abs, p1_abs);

    let d19_abs = nineteen_sd.abs_diff(fifteen_s);
    let f1 = 1_875u128 * an * ad * sp3;
    let f2 = s5m1 * h * d19_abs;
    let resonance_term2_mag = u256_mul_u128_exact(f1, f2);

    let resonance_4to1_sign = match sonic_regime {
        DownstreamSonicRegime::Subcritical => {
            if u256_lt(resonance_term2_mag, resonance_term1) {
                ResonanceSign::Positive
            } else if u256_lt(resonance_term1, resonance_term2_mag) {
                ResonanceSign::Negative
            } else {
                ResonanceSign::Zero
            }
        }
        DownstreamSonicRegime::ExactSonic | DownstreamSonicRegime::Supercritical => {
            if u256_is_zero(resonance_term1) && u256_is_zero(resonance_term2_mag) {
                ResonanceSign::Zero
            } else {
                ResonanceSign::Positive
            }
        }
    };

    Ok(TwoTempSonicResonanceAudit {
        sonic_regime,
        zero_equilibration_nonconnection_positive,
        resonance_4to1_sign,
        nonconnection_lhs,
        nonconnection_rhs,
        resonance_term1,
        resonance_term2_mag,
    })
}

/// Exact rational parameters for auditing a compressive electron-isothermal subshock pair
/// `(u_R, u_L)` (`0 < u_R < u_L`) at electron temperature `T_j > 0` and shock parameter `s > 1`
/// (`J = (5 s + 3) / (5 s)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IsothermalSubshockParams {
    /// Positive numerator of Mach-strength parameter `s = s_num / s_den > 1`.
    pub s_num: u64,
    /// Positive denominator of `s` (`s_den < s_num`).
    pub s_den: u64,
    /// Positive numerator of isothermal electron temperature `T_j = tj_num / tj_den > 0`.
    pub tj_num: u64,
    /// Positive denominator of `T_j`.
    pub tj_den: u64,
    /// Positive numerator of post-subshock velocity `u_R = u_r_num / u_den`.
    pub u_r_num: u64,
    /// Positive numerator of pre-subshock velocity `u_L = u_l_num / u_den` (`u_l_num > u_r_num`).
    pub u_l_num: u64,
    /// Common positive velocity denominator `u_den`.
    pub u_den: u64,
}

/// Exact audit outcome for [`audit_isothermal_subshock_necessary_conditions`](super::audit_isothermal_subshock_necessary_conditions).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct IsothermalSubshockAudit {
    /// Whether `D(u_R, T_j) < 0` and `D(u_L, T_j) > 0`, which (by convexity of `8 u^2 - 5 J u + 2 T_j`)
    /// certifies `u_{s,-}(T_j) < u_R < u_{s,+}(T_j) < u_L`, `D < 0` on `[u_R, u_{s,+})`, and
    /// `D > 0` on `(u_{s,+}, u_L]`.
    pub straddles_upper_sonic_root: bool,
    /// Whether `I(u_R, T_j) = u_R (J - u_R) - T_j > 0` and `I(u_L, T_j) > 0`.
    pub ion_temperatures_positive: bool,
    /// Whether `q(u_R) > q(u_L)`, necessary for `q(u_R) - q(u_L) = T_j ln(u_L / u_R) > 0`.
    pub heat_flux_jump_strictly_positive: bool,
    /// Whether `(u_R, u_L)` satisfies the necessary rational logarithm bracket
    /// `T_j (u_L - u_R) / u_L < q(u_R) - q(u_L) < T_j (u_L - u_R) / u_R` implied by the
    /// corrected isothermal jump law `q(u_L) + T_j ln u_L = q(u_R) + T_j ln u_R`. All flags may
    /// still be `true` when the exact transcendental jump equality fails.
    pub jump_within_rational_log_bracket: bool,
}

/// Audit necessary rational conditions (sonic-root straddling, ion temperature positivity, and
/// elementary logarithm-bracket jump consistency) for a compressive electron-isothermal subshock
/// pair `(u_R, u_L)` in exact `u128` arithmetic.
pub fn audit_isothermal_subshock_necessary_conditions(
    p: IsothermalSubshockParams,
) -> Result<IsothermalSubshockAudit, CornerConeSubshockBoxReject> {
    if p.s_den == 0
        || p.s_num <= p.s_den
        || p.s_num > MAX_SUBSHOCK_PARAM
        || p.s_den > MAX_SUBSHOCK_PARAM
        || p.tj_num == 0
        || p.tj_num > MAX_SUBSHOCK_PARAM
        || p.tj_den == 0
        || p.tj_den > MAX_SUBSHOCK_PARAM
        || p.u_r_num == 0
        || p.u_l_num <= p.u_r_num
        || p.u_l_num > MAX_SUBSHOCK_PARAM
        || p.u_den == 0
        || p.u_den > MAX_SUBSHOCK_PARAM
    {
        return Err(CornerConeSubshockBoxReject::Domain);
    }

    let sn = u128::from(p.s_num);
    let sd = u128::from(p.s_den);
    let tjn = u128::from(p.tj_num);
    let tjd = u128::from(p.tj_den);
    let ur = u128::from(p.u_r_num);
    let ul = u128::from(p.u_l_num);
    let ud = u128::from(p.u_den);

    // J = j_num / j_den = (5 s_num + 3 s_den) / (5 s_num).
    let j_num = 5u128 * sn + 3u128 * sd;
    let j_den = 5u128 * sn;
    let ud2 = ud * ud;

    // 3 D(u, T_j) = 8 u^2 - 5 J u + 2 T_j, cleared by j_den * tj_den * u_den^2 (all <= 4e21).
    let d_ur_pos = 8u128 * ur * ur * j_den * tjd + 2u128 * tjn * j_den * ud2;
    let d_ur_neg = 5u128 * j_num * ur * tjd * ud;
    let d_ul_pos = 8u128 * ul * ul * j_den * tjd + 2u128 * tjn * j_den * ud2;
    let d_ul_neg = 5u128 * j_num * ul * tjd * ud;
    let straddles_upper_sonic_root = d_ur_pos < d_ur_neg && d_ul_pos > d_ul_neg;

    // I(u, T_j) = u (J - u) - T_j > 0, cleared by j_den * tj_den * u_den^2.
    let i_ur_pos = ur * j_num * tjd * ud;
    let i_ur_neg = ur * ur * j_den * tjd + tjn * j_den * ud2;
    let i_ul_pos = ul * j_num * tjd * ud;
    let i_ul_neg = ul * ul * j_den * tjd + tjn * j_den * ud2;
    let ion_temperatures_positive = i_ur_pos > i_ur_neg && i_ul_pos > i_ul_neg;

    // (q(u_R) - q(u_L)) / (u_L - u_R) = (5/2) J - 2 (u_L + u_R)
    //   = (5 j_num ud - 4 j_den (ul + ur)) / (2 j_den ud).
    let q_pos = 5u128 * j_num * ud;
    let q_neg = 4u128 * j_den * (ul + ur);
    let heat_flux_jump_strictly_positive = q_pos > q_neg;

    let jump_within_rational_log_bracket = if heat_flux_jump_strictly_positive {
        let q_slope = q_pos - q_neg;
        let tj_term = 2u128 * tjn * j_den * ud2;
        // T_j / u_L < slope < T_j / u_R
        //  <==> tj_term < q_slope * tjd * ul  AND  q_slope * tjd * ur < tj_term.
        let lower_ok = tj_term < q_slope * tjd * ul;
        let upper_ok = q_slope * tjd * ur < tj_term;
        lower_ok && upper_ok
    } else {
        false
    };

    Ok(IsothermalSubshockAudit {
        straddles_upper_sonic_root,
        ion_temperatures_positive,
        heat_flux_jump_strictly_positive,
        jump_within_rational_log_bracket,
    })
}

/// Active branch achieving `min(1, b / sqrt(a), c / sqrt(b))` on `0 < a <= b <= c <= 1/2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Corner3dEnvelopeBranch {
    /// `a <= b^2` and `b <= c^2`: uniform `O(1)` inf-sup regime (`min = 1`).
    Uniform,
    /// `b^2 / a < 1` and `b^2 / a <= c^2 / b`: `(a, b)` adjacent pair dominates (`min = b / sqrt(a)`).
    PairAB,
    /// `c^2 / b < 1` and `c^2 / b < b^2 / a`: `(b, c)` adjacent pair dominates (`min = c / sqrt(b)`).
    PairBC,
}

/// Exact rational parameters for the two-sided 3D corner Stokes inf-sup envelope
/// `(1/139) min(1, b/sqrt(a), c/sqrt(b)) <= beta_3(a, b, c) <= (20/3) min(1, b/sqrt(a), c/sqrt(b))`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Corner3dEnvelopeParams {
    /// Numerator of smallest corner step `a = a_num / a_den > 0`.
    pub a_num: u64,
    /// Denominator of `a`.
    pub a_den: u64,
    /// Numerator of middle corner step `b = b_num / b_den` (`a <= b`).
    pub b_num: u64,
    /// Denominator of `b`.
    pub b_den: u64,
    /// Numerator of largest corner step `c = c_num / c_den` (`b <= c <= 1/2`).
    pub c_num: u64,
    /// Denominator of `c`.
    pub c_den: u64,
    /// Positive numerator of target inf-sup threshold `beta_target = target_num / target_den`.
    pub target_num: u64,
    /// Positive denominator of `beta_target`.
    pub target_den: u64,
}

/// Exact audit outcome for [`verify_corner_3d_inf_sup_envelope`](super::verify_corner_3d_inf_sup_envelope).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Corner3dEnvelopeAudit {
    /// Active branch realizing `min(1, b/sqrt(a), c/sqrt(b))`.
    pub active_branch: Corner3dEnvelopeBranch,
    /// Exact numerator of `min(1, b^2 / a, c^2 / b)`.
    pub min_branch_sq_num: u128,
    /// Exact denominator of `min(1, b^2 / a, c^2 / b)`.
    pub min_branch_sq_den: u128,
    /// Whether the cross-term cancellation `4 a b / c^2 <= 4` (`a * b <= c^2`) holds.
    pub cross_term_cancelled: bool,
    /// Whether `(1/139) min(1, b/sqrt(a), c/sqrt(b)) >= beta_target`, certifying
    /// `beta_3(a, b, c) >= beta_target` under the 4-stage bubble-elimination lower-bound premise.
    pub guaranteed_above_target: bool,
    /// Whether `(20/3) min(1, b/sqrt(a), c/sqrt(b)) < beta_target`, refuting
    /// `beta_3(a, b, c) >= beta_target` under the normalization premise `beta_3(a, b, c) <= 1`
    /// together with both `(a, b)` and `(b, c)` strip upper-bound premises.
    pub refuted_below_target: bool,
}

/// Verify the two-sided `(1/139 .. 20/3)` 3D corner Stokes inf-sup envelope in exact `U256`
/// arithmetic.
pub fn verify_corner_3d_inf_sup_envelope(
    p: Corner3dEnvelopeParams,
) -> Result<Corner3dEnvelopeAudit, CornerConeSubshockBoxReject> {
    if p.a_num == 0
        || p.a_num > MAX_CORNER_3D_PARAM
        || p.a_den == 0
        || p.a_den > MAX_CORNER_3D_PARAM
        || p.b_num == 0
        || p.b_num > MAX_CORNER_3D_PARAM
        || p.b_den == 0
        || p.b_den > MAX_CORNER_3D_PARAM
        || p.c_num == 0
        || p.c_num > MAX_CORNER_3D_PARAM
        || p.c_den == 0
        || p.c_den > MAX_CORNER_3D_PARAM
        || p.target_num == 0
        || p.target_num > MAX_CORNER_3D_PARAM
        || p.target_den == 0
        || p.target_den > MAX_CORNER_3D_PARAM
    {
        return Err(CornerConeSubshockBoxReject::Domain);
    }

    let an = u128::from(p.a_num);
    let ad = u128::from(p.a_den);
    let bn = u128::from(p.b_num);
    let bd = u128::from(p.b_den);
    let cn = u128::from(p.c_num);
    let cd = u128::from(p.c_den);
    let tn = u128::from(p.target_num);
    let td = u128::from(p.target_den);

    // Enforce 0 < a <= b <= c <= 1/2.
    if an * bd > bn * ad || bn * cd > cn * bd || 2u128 * cn > cd {
        return Err(CornerConeSubshockBoxReject::Domain);
    }

    let ab_num = bn * bn * ad;
    let ab_den = an * bd * bd;
    let bc_num = cn * cn * bd;
    let bc_den = bn * cd * cd;

    let ab_ge_one = ab_num >= ab_den;
    let bc_ge_one = bc_num >= bc_den;

    let (active_branch, min_branch_sq_num, min_branch_sq_den) = if ab_ge_one && bc_ge_one {
        (Corner3dEnvelopeBranch::Uniform, 1u128, 1u128)
    } else {
        // Compare ab_num / ab_den <= bc_num / bc_den in U256.
        let ab_cross = u256_mul_u128_exact(ab_num, bc_den);
        let bc_cross = u256_mul_u128_exact(bc_num, ab_den);
        if u256_le(ab_cross, bc_cross) {
            (Corner3dEnvelopeBranch::PairAB, ab_num, ab_den)
        } else {
            (Corner3dEnvelopeBranch::PairBC, bc_num, bc_den)
        }
    };

    // Cross-term magic cancellation: a * b <= c^2.
    let cross_lhs = u256_mul_u128_exact(an * bn, cd * cd);
    let cross_rhs = u256_mul_u128_exact(cn * cn, ad * bd);
    let cross_term_cancelled = u256_le(cross_lhs, cross_rhs);

    // Guaranteed: 19321 * target_num^2 * min_den <= target_den^2 * min_num.
    let tn2 = tn * tn;
    let td2 = td * td;
    let lower_lhs =
        u256_mul_u128_exact(u128::from(CORNER_3D_LOWER_DEN_SQ) * tn2, min_branch_sq_den);
    let lower_rhs = u256_mul_u128_exact(td2, min_branch_sq_num);
    let guaranteed_above_target = u256_le(lower_lhs, lower_rhs);

    // Refuted: 400 * target_den^2 * min_num < 9 * target_num^2 * min_den.
    let upper_lhs =
        u256_mul_u128_exact(u128::from(CORNER_3D_UPPER_NUM_SQ) * td2, min_branch_sq_num);
    let upper_rhs =
        u256_mul_u128_exact(u128::from(CORNER_3D_UPPER_DEN_SQ) * tn2, min_branch_sq_den);
    let refuted_below_target = u256_lt(upper_lhs, upper_rhs);

    Ok(Corner3dEnvelopeAudit {
        active_branch,
        min_branch_sq_num,
        min_branch_sq_den,
        cross_term_cancelled,
        guaranteed_above_target,
        refuted_below_target,
    })
}

/// Active branch realizing the exact power-law collapse exponent
/// `Gamma = max(0, p_1 - p_2 / 2, p_2 - p_3 / 2)` on `0 < p_1 <= p_2 <= p_3`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CollapseExponentBranch {
    /// Inside the uniform 3D corner stability cone (`p_2 >= 2 p_1` and `p_3 >= 2 p_2`, `Gamma = 0`).
    UniformZero,
    /// `p_1 - p_2 / 2 > 0` and `p_1 - p_2 / 2 >= p_2 - p_3 / 2`.
    Pair12,
    /// `p_2 - p_3 / 2 > 0` and `p_2 - p_3 / 2 > p_1 - p_2 / 2`.
    Pair23,
}

/// Exact rational exponents `0 < p_1 <= p_2 <= p_3` for the 3D corner power-law family
/// `(a, b, c) = (t^{p_3}, t^{p_2}, t^{p_1})`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Corner3dPowerLawConeParams {
    /// Numerator of smallest exponent `p_1 = p1_num / p1_den > 0`.
    pub p1_num: u64,
    /// Denominator of `p_1`.
    pub p1_den: u64,
    /// Numerator of middle exponent `p_2 = p2_num / p2_den` (`p_1 <= p_2`).
    pub p2_num: u64,
    /// Denominator of `p_2`.
    pub p2_den: u64,
    /// Numerator of largest exponent `p_3 = p3_num / p3_den` (`p_2 <= p_3`).
    pub p3_num: u64,
    /// Denominator of `p_3`.
    pub p3_den: u64,
}

/// Exact audit outcome for [`verify_corner_3d_power_law_cone`](super::verify_corner_3d_power_law_cone).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Corner3dPowerLawConeAudit {
    /// Whether `(p_1, p_2, p_3)` lies in the exact uniform 3D stability cone
    /// (`p_2 >= 2 p_1` and `p_3 >= 2 p_2`).
    pub in_uniform_cone: bool,
    /// Branch realizing the exact two-sided collapse exponent `Gamma`.
    pub collapse_branch: CollapseExponentBranch,
    /// Exact nonnegative numerator of `Gamma = gamma_num / gamma_den`.
    pub gamma_num: u128,
    /// Exact positive denominator of `Gamma = gamma_num / gamma_den`.
    pub gamma_den: u128,
    /// Whether both adjacent ratios violate the parabolic cone (`2 p_1 > p_2` and `2 p_2 > p_3`),
    /// so multiplicative compounding `(p_1 - p_2/2)_+ + (p_2 - p_3/2)_+` strictly exceeds the
    /// true two-sided collapse exponent `Gamma`.
    pub multiplicative_compounding_strictly_larger: bool,
}

/// Classify 3D corner power-law stability cone membership and compute the exact rational collapse
/// exponent `Gamma = max(0, p_1 - p_2 / 2, p_2 - p_3 / 2)` without division.
pub fn verify_corner_3d_power_law_cone(
    p: Corner3dPowerLawConeParams,
) -> Result<Corner3dPowerLawConeAudit, CornerConeSubshockBoxReject> {
    if p.p1_num == 0
        || p.p1_num > MAX_CORNER_3D_PARAM
        || p.p1_den == 0
        || p.p1_den > MAX_CORNER_3D_PARAM
        || p.p2_num == 0
        || p.p2_num > MAX_CORNER_3D_PARAM
        || p.p2_den == 0
        || p.p2_den > MAX_CORNER_3D_PARAM
        || p.p3_num == 0
        || p.p3_num > MAX_CORNER_3D_PARAM
        || p.p3_den == 0
        || p.p3_den > MAX_CORNER_3D_PARAM
    {
        return Err(CornerConeSubshockBoxReject::Domain);
    }

    let p1n = u128::from(p.p1_num);
    let p1d = u128::from(p.p1_den);
    let p2n = u128::from(p.p2_num);
    let p2d = u128::from(p.p2_den);
    let p3n = u128::from(p.p3_num);
    let p3d = u128::from(p.p3_den);

    // Enforce 0 < p_1 <= p_2 <= p_3.
    if p1n * p2d > p2n * p1d || p2n * p3d > p3n * p2d {
        return Err(CornerConeSubshockBoxReject::Domain);
    }

    let pair12_violated = 2u128 * p1n * p2d > p2n * p1d;
    let pair23_violated = 2u128 * p2n * p3d > p3n * p2d;
    let in_uniform_cone = !pair12_violated && !pair23_violated;
    let multiplicative_compounding_strictly_larger = pair12_violated && pair23_violated;

    let (collapse_branch, gamma_num, gamma_den) = if in_uniform_cone {
        (CollapseExponentBranch::UniformZero, 0u128, 1u128)
    } else if pair12_violated && !pair23_violated {
        (
            CollapseExponentBranch::Pair12,
            2u128 * p1n * p2d - p2n * p1d,
            2u128 * p1d * p2d,
        )
    } else if !pair12_violated && pair23_violated {
        (
            CollapseExponentBranch::Pair23,
            2u128 * p2n * p3d - p3n * p2d,
            2u128 * p2d * p3d,
        )
    } else {
        let g12_num = 2u128 * p1n * p2d - p2n * p1d;
        let g12_den = 2u128 * p1d * p2d;
        let g23_num = 2u128 * p2n * p3d - p3n * p2d;
        let g23_den = 2u128 * p2d * p3d;
        let lhs = u256_mul_u128_exact(g12_num, g23_den);
        let rhs = u256_mul_u128_exact(g23_num, g12_den);
        if u256_le(rhs, lhs) {
            (CollapseExponentBranch::Pair12, g12_num, g12_den)
        } else {
            (CollapseExponentBranch::Pair23, g23_num, g23_den)
        }
    };

    Ok(Corner3dPowerLawConeAudit {
        in_uniform_cone,
        collapse_branch,
        gamma_num,
        gamma_den,
        multiplicative_compounding_strictly_larger,
    })
}

/// Exact rational parameters for auditing the analytical conducting-box coercivity floor `135/16`
/// and a tightened sublevel pruning box `(m_lo, m_hi)` and `L < l_hi` at level `R(w) <= r`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConductingBoxSublevelParams {
    /// Positive numerator of sublevel ceiling `r = r_num / r_den` (e.g., `10521 / 1000`).
    pub r_num: u64,
    /// Positive denominator of `r`.
    pub r_den: u64,
    /// Numerator of candidate strict lower bound `m_lo = m_lo_num / m_lo_den in (1, 3/2)` on `M = ||w||_inf`.
    pub m_lo_num: u64,
    /// Denominator of `m_lo`.
    pub m_lo_den: u64,
    /// Numerator of candidate strict upper bound `m_hi = m_hi_num / m_hi_den > 3/2` on `M = ||w||_inf`.
    pub m_hi_num: u64,
    /// Denominator of `m_hi`.
    pub m_hi_den: u64,
    /// Positive numerator of candidate strict upper bound `l_hi = l_hi_num / l_hi_den` on `L = ||w'||_inf`.
    pub l_hi_num: u64,
    /// Positive denominator of `l_hi`.
    pub l_hi_den: u64,
}

/// Exact audit outcome for [`verify_conducting_box_sublevel_pruning`](super::verify_conducting_box_sublevel_pruning).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConductingBoxSublevelAudit {
    /// Whether `r < 135/16`, in which case the admissible sublevel `{w : R(w) <= r}` is empty.
    pub sublevel_empty_below_135_16: bool,
    /// Whether `5 m_lo^3 - 4 r (m_lo - 1) > 0`, certifying `M > m_lo` for every admissible mask
    /// with `R(w) <= r` (by strict convexity of `P_r(M)` on `(1, +inf)` and `P_r(3/2) <= 0` for `r >= 135/16`).
    pub m_lo_certified: bool,
    /// Whether `5 m_hi^3 - 4 r (m_hi - 1) > 0`, certifying `M < m_hi` for every admissible mask
    /// with `R(w) <= r`.
    pub m_hi_certified: bool,
    /// Whether `m_lo_certified` and `(5/4) l_hi m_lo >= r`, certifying `L < l_hi` strictly.
    pub l_hi_certified: bool,
    /// Whether `l_hi_certified` and `l_hi < r` (strictly tighter than naive coercivity `L <= r`).
    pub strictly_tighter_than_naive_l_bound: bool,
}

/// Check `5 m^3 - 4 r (m - 1) > 0` for `m = mn / md > 1` and `r = rn / rd > 0` in exact `U256`.
fn conducting_box_cubic_positive(rn: u128, rd: u128, mn: u128, md: u128) -> Option<bool> {
    let md2 = md * md;
    let md3 = md2 * md;
    let mn3 = mn * mn * mn;
    // 5 * rd <= 5e6, mn3 <= 1e18 -> <= 5e24; 4 * rn <= 4e6, md3 <= 1e18 -> <= 4e24.
    let term_m3 = u256_mul_u128_exact(5u128 * rd, mn3);
    let term_4r = u256_mul_u128_exact(4u128 * rn, md3);
    let Some(pos) = u256_add(term_m3, term_4r) else {
        return None;
    };
    let neg = u256_mul_u128_exact(4u128 * rn, mn * md2);
    Some(u256_lt(neg, pos))
}

/// Verify the analytical `135/16` conducting-box coercivity floor and tightened sublevel `(M, L)`
/// pruning bounds in exact division-free `U256` arithmetic.
pub fn verify_conducting_box_sublevel_pruning(
    p: ConductingBoxSublevelParams,
) -> Result<ConductingBoxSublevelAudit, CornerConeSubshockBoxReject> {
    if p.r_num == 0
        || p.r_num > MAX_BOX_SUBLEVEL_PARAM
        || p.r_den == 0
        || p.r_den > MAX_BOX_SUBLEVEL_PARAM
        || p.m_lo_den == 0
        || p.m_lo_num <= p.m_lo_den
        || p.m_lo_num > MAX_BOX_SUBLEVEL_PARAM
        || p.m_lo_den > MAX_BOX_SUBLEVEL_PARAM
        || p.m_hi_den == 0
        || p.m_hi_num <= p.m_hi_den
        || p.m_hi_num > MAX_BOX_SUBLEVEL_PARAM
        || p.m_hi_den > MAX_BOX_SUBLEVEL_PARAM
        || p.l_hi_num == 0
        || p.l_hi_num > MAX_BOX_SUBLEVEL_PARAM
        || p.l_hi_den == 0
        || p.l_hi_den > MAX_BOX_SUBLEVEL_PARAM
    {
        return Err(CornerConeSubshockBoxReject::Domain);
    }

    let rn = u128::from(p.r_num);
    let rd = u128::from(p.r_den);
    let mln = u128::from(p.m_lo_num);
    let mld = u128::from(p.m_lo_den);
    let mhn = u128::from(p.m_hi_num);
    let mhd = u128::from(p.m_hi_den);
    let lhn = u128::from(p.l_hi_num);
    let lhd = u128::from(p.l_hi_den);

    // Enforce 1 < m_lo < 3/2 < m_hi so convexity around M = 3/2 certifies global pruning.
    if 2u128 * mln >= 3u128 * mld || 2u128 * mhn <= 3u128 * mhd {
        return Err(CornerConeSubshockBoxReject::Domain);
    }

    let sublevel_empty_below_135_16 =
        u128::from(CONDUCTING_BOX_FLOOR_DEN) * rn < u128::from(CONDUCTING_BOX_FLOOR_NUM) * rd;

    let Some(m_lo_certified) = conducting_box_cubic_positive(rn, rd, mln, mld) else {
        return Err(CornerConeSubshockBoxReject::Overflow);
    };
    let Some(m_hi_certified) = conducting_box_cubic_positive(rn, rd, mhn, mhd) else {
        return Err(CornerConeSubshockBoxReject::Overflow);
    };

    // (5/4) * l_hi * m_lo >= r  <==>  5 * lhn * mln * rd >= 4 * rn * lhd * mld.
    let l_lhs = u256_mul_u128_exact(5u128 * lhn * mln, rd);
    let Some(l_rhs) = u256_mul_u64(u256_mul_u128_exact(rn, lhd * mld), 4) else {
        return Err(CornerConeSubshockBoxReject::Overflow);
    };
    let l_hi_certified = m_lo_certified && u256_le(l_rhs, l_lhs);
    let strictly_tighter_than_naive_l_bound = l_hi_certified && (lhn * rd < rn * lhd);

    Ok(ConductingBoxSublevelAudit {
        sublevel_empty_below_135_16,
        m_lo_certified,
        m_hi_certified,
        l_hi_certified,
        strictly_tighter_than_naive_l_bound,
    })
}
