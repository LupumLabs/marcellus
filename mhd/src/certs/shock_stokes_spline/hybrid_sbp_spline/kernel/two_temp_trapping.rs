//! All-blend, all-range 2T shock two-slab + ion-entropy trapping verification, sharp subcritical breakdown classification across `s = 63/50` and the exact
//! flat-ceiling sonic root `s_0` (sampled at `631/500` and `101/80`),
//! collapse-zone high-Mach cutoffs, and transonic downstream escape-face gating.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::HybridCertReject;
use crate::exact_limbs::{
    U512, u256_mul_u128_exact, u512_add, u512_from_u64, u512_from_u256, u512_le, u512_lt,
    u512_mul_u64, u512_mul_u128,
};

/// Inclusive numerator and denominator cap (`10_000`) for rational shock parameters so exact
/// high-degree cleared polynomials fit cleanly inside `U512`.
pub const MAX_SHOCK_RATIO_DEN: u64 = 10_000;

/// Exact rational parameters for [`verify_two_slab_entropy_trap`](super::super::verify_two_slab_entropy_trap) certifying positive whole-line
/// 2T shocks uniformly across `1 < s <= s_max`, `0 < a <= 1`, `lambda > 0`, and `0 < A <= a_mat`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoSlabTrapParams {
    /// Upper Mach-squared cutoff `s_max = s_num / s_den > 1` (e.g., `6/5` in the baseline or `5/4` in).
    pub s_num: u64,
    /// Positive denominator of `s_max`.
    pub s_den: u64,
    /// Symmetric slab radius ratio `rho = rho_num / rho_den > 1/2` (`r = rho * d`).
    pub rho_num: u64,
    /// Positive denominator of `rho`.
    pub rho_den: u64,
    /// Rational upper cap on scaled ion temperature `I / m^2 < i_cap_num / i_cap_den`.
    pub i_cap_num: u64,
    /// Positive denominator of `i_cap`.
    pub i_cap_den: u64,
    /// Positive transport-product cap `A <= a_mat_num / a_mat_den` (`5/2` weak, `1` canonical).
    pub a_mat_num: u64,
    /// Positive denominator of `a_mat`.
    pub a_mat_den: u64,
}

/// Verified geometry summary returned by [`verify_two_slab_entropy_trap`](super::super::verify_two_slab_entropy_trap).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoSlabTrapSummary {
    /// Scaled minimum ratio `X_lo = l / m = x_lo_num / x_lo_den` at `s = s_max`.
    pub x_lo_num: u64,
    /// Positive denominator of `X_lo`.
    pub x_lo_den: u64,
    /// Scaled maximum ratio `X_hi = h / m = x_hi_num / x_hi_den` at `s = s_max`.
    pub x_hi_num: u64,
    /// Positive denominator of `X_hi`.
    pub x_hi_den: u64,
}

/// Exact subcritical two-slab trapping classification returned by
/// [`classify_subcritical_two_slab_regime`](super::super::classify_subcritical_two_slab_regime).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SubcriticalTrapRegime {
    /// `1 < s <= 5/4` with `0 < A <= 5/2`: uniformly trapped for all `0 < a <= 1` and
    /// `lambda > 0` vithe two-slab + ion-entropy barrier (`rho = 33/64`, `I_cap = 319/1000`).
    CertifiedAllBlendAllRangeTrapped,
    /// Subcritical `(s, A)` outside the fixed threshold regions below (e.g., `5/4 < s < 63/50`,
    /// `63/50 <= s < s_0` with `A < 1`, or `1 < s <= 5/4` with `A > 5/2`). A caller-supplied box
    /// passed to [`verify_two_slab_entropy_trap`](super::super::verify_two_slab_entropy_trap) may still certify trapping (for instance
    /// `s = 5/4, A = 3` or `s = 63/50, A = 1/100`).
    UnclassifiedByFixedThresholds,
    /// `63/50 <= s < s_0` (where `s_0` solves `2048 (s + 3)^5 (9 - 5 s)^3 = (5 s + 3)^8`,
    /// approximately `1.261221`) with material coupling `A >= 1` (covering both canonical `A = 1`
    /// and weak Spitzer `A = 5/2`): downstream `D(u_+, e(m)/u_+^{2/3}) >= 0`, yet no constant-entropy
    /// two-slab box can simultaneously keep `D > 0` and beat adverse exchange as `a -> 0^+`.
    ExchangeVsSonicDisjointCertified,
    /// `s_0 <= s < 19/15` (e.g., `631/500` and `101/80`), material-independent (`A > 0`):
    /// strictly subcritical (`D(u_+, I_+) > 0`), yet the flat upper ceiling `w <= e(m)` already
    /// violates `D > 0` at `u_+` itself even as `A -> 0^+`.
    FlatEntropyCeilingSonicCollapse,
    /// `s >= 19/15` (material-independent): equality `s == 19/15` certifies a sonic downstream
    /// reservoir `D(u_+, I_+) == 0`, while strict `s > 19/15` is supercritical (`D(u_+, I_+) < 0`)
    /// and forces a finite interior sonic crossing.
    DownstreamSonicOrSupercritical,
}

/// Parameters for [`verify_collapse_high_mach_exclusion`](super::super::verify_collapse_high_mach_exclusion).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CollapseHighMachParams {
    /// Shock Mach squared `s = s_num / s_den`.
    pub s_num: u64,
    /// Positive denominator of `s`.
    pub s_den: u64,
    /// Blend parameter `a = a_num / a_den` in `(0, 1)`.
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Helmholtz filter length `lambda = lambda_num / lambda_den > 0`.
    pub lambda_num: u64,
    /// Positive denominator of `lambda`.
    pub lambda_den: u64,
}

/// Verdict returned by [`verify_collapse_high_mach_exclusion`](super::super::verify_collapse_high_mach_exclusion).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CollapseHighMachVerdict {
    /// Excluded by the long-range derivative-kernel bound (`s >= 6`, `lambda >= 1/3`, weak
    /// material collapse zone `67 * a <= 3`).
    ExcludedLongRange,
    /// Excluded by the short-range Cauchy-Schwarz modulus bound (`s >= 6`,
    /// `lambda <= a^{5/2} / 2^50`, valid for both weak and canonical materials).
    ExcludedShortRange,
    /// Lies inside the remaining intermediate-length or sub-`s = 6` window undecided by this criterion.
    IntermediateWindowOpen,
}

/// Rational exit-face upper bounds at `u = 3/4` for the transonic escape trap.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TransonicEscapeExitParams {
    /// Upper bound `T_exit <= t_num / t_den` (requires `< 39/160 = S(3/4)/2`).
    pub t_num: u64,
    /// Positive denominator of `T_exit`.
    pub t_den: u64,
    /// Signed upper bound `Q_exit <= q_num / q_den` (requires `< 0`).
    pub q_num: i64,
    /// Positive denominator of `Q_exit`.
    pub q_den: u64,
    /// Signed upper bound `P_exit <= p_num / p_den` (with `Q_exit + P_exit < 0` when
    /// `sqrt(a) * lambda <= 1`).
    pub p_num: i64,
    /// Positive denominator of `P_exit`.
    pub p_den: u64,
}

/// Checked `U512` power `base^exp` for small integer exponents.
const fn u512_pow_u64(base: u64, exp: u32) -> Option<U512> {
    let mut acc = u512_from_u64(1);
    let mut k = 0_u32;
    while k < exp {
        let Some(next) = u512_mul_u64(acc, base) else {
            return None;
        };
        acc = next;
        k += 1;
    }
    Some(acc)
}

/// Checked `U512` power `base^exp` for `u128` base.
const fn u512_pow_u128(base: u128, exp: u32) -> Option<U512> {
    let mut acc = u512_from_u64(1);
    let mut k = 0_u32;
    while k < exp {
        let Some(next) = u512_mul_u128(acc, base) else {
            return None;
        };
        acc = next;
        k += 1;
    }
    Some(acc)
}

/// Verify all five uniform cubed-rational inequalities of the all-blend, all-range two-slab +
/// ion-entropy trapping theorem across `1 < s <= s_max`, `0 < a <= 1`, `lambda > 0`, and
/// `0 < A <= a_mat` in exact division-free `U512`.
///
/// Certifies both the `s <= 6/5` (`rho = 9/16`, `i_cap = 12/37`) and the strict
/// extension `s <= 5/4` (`rho = 33/64`, `i_cap = 319/1000`).
pub const fn verify_two_slab_entropy_trap(
    params: TwoSlabTrapParams,
) -> Result<TwoSlabTrapSummary, HybridCertReject> {
    if params.s_den == 0
        || params.s_num <= params.s_den
        || params.s_num > MAX_SHOCK_RATIO_DEN
        || params.s_den > MAX_SHOCK_RATIO_DEN
        || params.rho_den == 0
        || params.rho_num > MAX_SHOCK_RATIO_DEN
        || params.rho_den > MAX_SHOCK_RATIO_DEN
        || 2 * params.rho_num <= params.rho_den
        || params.i_cap_num == 0
        || params.i_cap_den == 0
        || params.i_cap_num > MAX_SHOCK_RATIO_DEN
        || params.i_cap_den > MAX_SHOCK_RATIO_DEN
        || params.a_mat_num == 0
        || params.a_mat_den == 0
        || params.a_mat_num > MAX_SHOCK_RATIO_DEN
        || params.a_mat_den > MAX_SHOCK_RATIO_DEN
    {
        return Err(HybridCertReject::Domain);
    }

    // d/m = 6 (s_num - s_den) / (5 s_num + 3 s_den),
    // r/m = rho * (d/m) = rm_num / rm_den.
    let dm_num = 6 * (params.s_num - params.s_den);
    let dm_den = 5 * params.s_num + 3 * params.s_den;
    let rm_num = params.rho_num * dm_num;
    let rm_den = params.rho_den * dm_den;
    if rm_num >= rm_den {
        return Err(HybridCertReject::MarginFailed);
    }
    let x_lo_num = rm_den - rm_num;
    let x_hi_num = rm_den + rm_num;
    let x_den = rm_den;

    // 1. Cubed ion-temperature cap: (3/10)^3 < i_cap^3 * X_lo^2
    //    <=> 27 * i_cap_den^3 * x_den^2 < 1000 * i_cap_num^3 * x_lo_num^2.
    let Some(ic_d3) = u512_pow_u64(params.i_cap_den, 3) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(ic_n3) = u512_pow_u64(params.i_cap_num, 3) else {
        return Err(HybridCertReject::Overflow);
    };
    let x_den_sq = (x_den as u128) * (x_den as u128);
    let x_lo_sq = (x_lo_num as u128) * (x_lo_num as u128);
    let Some(c1_l0) = u512_mul_u64(ic_d3, 27) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(c1_lhs) = u512_mul_u128(c1_l0, x_den_sq) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(c1_r0) = u512_mul_u64(ic_n3, 1000) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(c1_rhs) = u512_mul_u128(c1_r0, x_lo_sq) else {
        return Err(HybridCertReject::Overflow);
    };
    if !u512_lt(c1_lhs, c1_rhs) {
        return Err(HybridCertReject::MarginFailed);
    }

    // 2. Sonic positivity D / m^2 = 2 X_lo^2 - (8/5) X_lo - (2/3) i_cap > 0
    //    <=> 30 * x_lo_num^2 * i_cap_den > 24 * x_lo_num * x_den * i_cap_den + 10 * i_cap_num * x_den^2.
    let d_lhs0 = u512_from_u256(u256_mul_u128_exact(x_lo_sq, 30));
    let Some(d_lhs) = u512_mul_u64(d_lhs0, params.i_cap_den) else {
        return Err(HybridCertReject::Overflow);
    };
    let x_lo_d = (x_lo_num as u128) * (x_den as u128);
    let d_r10 = u512_from_u256(u256_mul_u128_exact(x_lo_d, 24));
    let Some(d_r1) = u512_mul_u64(d_r10, params.i_cap_den) else {
        return Err(HybridCertReject::Overflow);
    };
    let d_r20 = u512_from_u256(u256_mul_u128_exact(x_den_sq, 10));
    let Some(d_r2) = u512_mul_u64(d_r20, params.i_cap_num) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(d_rhs) = u512_add(d_r1, d_r2) else {
        return Err(HybridCertReject::Overflow);
    };
    if !u512_lt(d_rhs, d_lhs) {
        return Err(HybridCertReject::MarginFailed);
    }

    // 3. Electron temperature positivity T / m^2 = X_hi * (8/5 - X_hi) - i_cap > 0
    //    <=> 8 * x_hi_num * x_den * i_cap_den > 5 * x_hi_num^2 * i_cap_den + 5 * i_cap_num * x_den^2.
    let x_hi_sq = (x_hi_num as u128) * (x_hi_num as u128);
    let x_hi_d = (x_hi_num as u128) * (x_den as u128);
    let t_lhs0 = u512_from_u256(u256_mul_u128_exact(x_hi_d, 8));
    let Some(t_lhs) = u512_mul_u64(t_lhs0, params.i_cap_den) else {
        return Err(HybridCertReject::Overflow);
    };
    let t_r10 = u512_from_u256(u256_mul_u128_exact(x_hi_sq, 5));
    let Some(t_r1) = u512_mul_u64(t_r10, params.i_cap_den) else {
        return Err(HybridCertReject::Overflow);
    };
    let t_r20 = u512_from_u256(u256_mul_u128_exact(x_den_sq, 5));
    let Some(t_r2) = u512_mul_u64(t_r20, params.i_cap_num) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(t_rhs) = u512_add(t_r1, t_r2) else {
        return Err(HybridCertReject::Overflow);
    };
    if !u512_lt(t_rhs, t_lhs) {
        return Err(HybridCertReject::MarginFailed);
    }

    // 4. Sharpened electron-fraction cap T_max(l) <= (11/20) S(l):
    //    (16/27) * (r/m)^3 <= (1/20) * X_lo^2 * (8/5 - X_lo)
    //    Requires 8 * x_den > 5 * x_lo_num and
    //    1600 * rm_num^3 <= 27 * x_lo_num^2 * (8 * x_den - 5 * x_lo_num).
    let eight_xd = 8 * (x_den as u128);
    let five_xlo = 5 * (x_lo_num as u128);
    if eight_xd <= five_xlo {
        return Err(HybridCertReject::MarginFailed);
    }
    let gap_85 = eight_xd - five_xlo;
    let Some(rm_n3) = u512_pow_u64(rm_num, 3) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(tf_lhs) = u512_mul_u64(rm_n3, 1600) else {
        return Err(HybridCertReject::Overflow);
    };
    let tf_r0 = u512_from_u256(u256_mul_u128_exact(x_lo_sq, 27));
    let Some(tf_rhs) = u512_mul_u128(tf_r0, gap_85) else {
        return Err(HybridCertReject::Overflow);
    };
    if !u512_le(tf_lhs, tf_rhs) {
        return Err(HybridCertReject::MarginFailed);
    }

    // 5. Strict inward velocity sign on u = l (divided by a * r^2):
    //    (4 * rho^2 - 1) / (2 * rho^2)
    //      > (2/3) * A_mat * (11/20) * (32/27) * ((8 * x_den - 5 * x_lo_num) / (5 * x_lo_num)) * (rm_num / x_lo_num)
    //    Simplify scalar constants: (2/3) * (11/20) * (32/27) / 5 = 176 / 2025.
    //    Cleared inequality:
    //      2025 * (4 * rho_num^2 - rho_den^2) * a_mat_den * x_lo_num^2
    //        > 352 * rho_num^2 * a_mat_num * (8 * x_den - 5 * x_lo_num) * rm_num.
    let rho_n2 = (params.rho_num as u128) * (params.rho_num as u128);
    let rho_d2 = (params.rho_den as u128) * (params.rho_den as u128);
    let four_rn2 = 4 * rho_n2;
    let q_excess = four_rn2 - rho_d2;
    let in_l0 = u512_from_u256(u256_mul_u128_exact(q_excess, 2025));
    let Some(in_l1) = u512_mul_u64(in_l0, params.a_mat_den) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(in_lhs) = u512_mul_u128(in_l1, x_lo_sq) else {
        return Err(HybridCertReject::Overflow);
    };

    let in_r0 = u512_from_u256(u256_mul_u128_exact(rho_n2, 352));
    let Some(in_r1) = u512_mul_u64(in_r0, params.a_mat_num) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(in_r2) = u512_mul_u128(in_r1, gap_85) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(in_rhs) = u512_mul_u64(in_r2, rm_num) else {
        return Err(HybridCertReject::Overflow);
    };
    if !u512_lt(in_rhs, in_lhs) {
        return Err(HybridCertReject::MarginFailed);
    }

    Ok(TwoSlabTrapSummary {
        x_lo_num,
        x_lo_den: x_den,
        x_hi_num,
        x_hi_den: x_den,
    })
}

/// Classify a rational shock strength `s = s_num / s_den > 1` and positive transport-product
/// coupling `A = a_mat_num / a_mat_den` (`kappa * nu = A * T / u^2`, e.g. `5/2` weak Spitzer or
/// `1` canonical) under the exact subcritical two-slab + ion-entropy barrier dichotomy
/// in division-free `U512`.
///
/// Requires `1 <= s_den < s_num <= MAX_SHOCK_RATIO_DEN` and `1 <= a_mat_num, a_mat_den <= MAX_SHOCK_RATIO_DEN`.
pub const fn classify_subcritical_two_slab_regime(
    s_num: u64,
    s_den: u64,
    a_mat_num: u64,
    a_mat_den: u64,
) -> Result<SubcriticalTrapRegime, HybridCertReject> {
    if s_den == 0
        || s_num <= s_den
        || s_num > MAX_SHOCK_RATIO_DEN
        || s_den > MAX_SHOCK_RATIO_DEN
        || a_mat_num == 0
        || a_mat_den == 0
        || a_mat_num > MAX_SHOCK_RATIO_DEN
        || a_mat_den > MAX_SHOCK_RATIO_DEN
    {
        return Err(HybridCertReject::Domain);
    }
    if 15 * s_num >= 19 * s_den {
        return Ok(SubcriticalTrapRegime::DownstreamSonicOrSupercritical);
    }
    if 4 * s_num <= 5 * s_den {
        if 2 * a_mat_num <= 5 * a_mat_den {
            return Ok(SubcriticalTrapRegime::CertifiedAllBlendAllRangeTrapped);
        }
        return Ok(SubcriticalTrapRegime::UnclassifiedByFixedThresholds);
    }

    // Check material-independent flat-ceiling sonic collapse at downstream reservoir u_+:
    // X_up^2 * (10 X_up^2 - 8 X_up)^3 < 1
    // <=> 2048 * (s_num + 3 * s_den)^5 * (9 * s_den - 5 * s_num)^3 < (5 * s_num + 3 * s_den)^8.
    let s_plus_3 = (s_num as u128) + 3 * (s_den as u128);
    let nine_minus_5s = 9 * (s_den as u128) - 5 * (s_num as u128);
    let five_s_plus_3 = 5 * (s_num as u128) + 3 * (s_den as u128);

    let Some(p5) = u512_pow_u128(s_plus_3, 5) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(p3) = u512_pow_u128(nine_minus_5s, 3) else {
        return Err(HybridCertReject::Overflow);
    };
    // p3 fits in u128 since nine_minus_5s < 90_000 -> p3 < 7.3e14.
    let p3_u128 = (p3[0] as u128) | ((p3[1] as u128) << 64);
    let Some(l0) = u512_mul_u64(p5, 2048) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(lhs) = u512_mul_u128(l0, p3_u128) else {
        return Err(HybridCertReject::Overflow);
    };
    let Some(rhs) = u512_pow_u128(five_s_plus_3, 8) else {
        return Err(HybridCertReject::Overflow);
    };

    if u512_lt(lhs, rhs) {
        Ok(SubcriticalTrapRegime::FlatEntropyCeilingSonicCollapse)
    } else if 50 * s_num >= 63 * s_den && a_mat_num >= a_mat_den {
        // exchange-vs-sonic disjointness is certified for all A >= 1 (both canonical A = 1
        // and weak Spitzer A = 5/2). For A < 1 (e.g. A = 1/100), adverse exchange is smaller and
        // the two-slab barrier can still succeed at s = 63/50.
        Ok(SubcriticalTrapRegime::ExchangeVsSonicDisjointCertified)
    } else {
        Ok(SubcriticalTrapRegime::UnclassifiedByFixedThresholds)
    }
}

/// Evaluate the explicit long-range (`s >= 6`, `lambda >= 1/3`, weak collapse zone
/// `67 * a <= 3`) and short-range (`s >= 6`, `2^100 * lambda^2 <= a^5`) high-Mach exclusion
/// cutoffs in exact division-free `U512`.
pub const fn verify_collapse_high_mach_exclusion(
    params: CollapseHighMachParams,
) -> Result<CollapseHighMachVerdict, HybridCertReject> {
    if params.s_den == 0
        || params.s_num <= params.s_den
        || params.a_num == 0
        || params.a_den == 0
        || params.a_num >= params.a_den
        || params.lambda_num == 0
        || params.lambda_den == 0
    {
        return Err(HybridCertReject::Domain);
    }

    // Both high-Mach cutoffs apply for s >= 6.
    if (params.s_num as u128) < 6 * (params.s_den as u128) {
        return Ok(CollapseHighMachVerdict::IntermediateWindowOpen);
    }

    // Long-range weak collapse zone: 67 * a <= 3 and 3 * lambda >= 1.
    let in_weak_collapse = 67 * (params.a_num as u128) <= 3 * (params.a_den as u128);
    let long_range = 3 * (params.lambda_num as u128) >= (params.lambda_den as u128);
    if in_weak_collapse && long_range {
        return Ok(CollapseHighMachVerdict::ExcludedLongRange);
    }

    // Short-range cutoff (both weak and canonical materials): lambda <= a^{5/2} / 2^50
    // <=> 2^100 * lambda_num^2 * a_den^5 <= a_num^5 * lambda_den^2.
    // Since a_num < a_den <= u64::MAX < 2^64 and lambda_den <= u64::MAX < 2^64, the right-hand
    // side is strictly below (2^64)^5 * (2^64)^2 = 2^448 < 2^512 and always fits in U512.
    // Consequently, any U512 overflow on the positive left-hand side proves LHS >= 2^512 > RHS,
    // cleanly failing the short-range cutoff (scale-invariant across equivalent fractions).
    let Some(a_num_5) = u512_pow_u64(params.a_num, 5) else {
        return Err(HybridCertReject::Overflow);
    };
    let lam_d2 = (params.lambda_den as u128) * (params.lambda_den as u128);
    let Some(short_rhs) = u512_mul_u128(a_num_5, lam_d2) else {
        return Err(HybridCertReject::Overflow);
    };

    let Some(a_den_5) = u512_pow_u64(params.a_den, 5) else {
        return Ok(CollapseHighMachVerdict::IntermediateWindowOpen);
    };
    let lam_n2 = (params.lambda_num as u128) * (params.lambda_num as u128);
    let two_50 = 1_u64 << 50;
    let Some(s0) = u512_mul_u128(a_den_5, lam_n2) else {
        return Ok(CollapseHighMachVerdict::IntermediateWindowOpen);
    };
    let Some(s1) = u512_mul_u64(s0, two_50) else {
        return Ok(CollapseHighMachVerdict::IntermediateWindowOpen);
    };
    let Some(short_lhs) = u512_mul_u64(s1, two_50) else {
        return Ok(CollapseHighMachVerdict::IntermediateWindowOpen);
    };
    if u512_le(short_lhs, short_rhs) {
        return Ok(CollapseHighMachVerdict::ExcludedShortRange);
    }

    Ok(CollapseHighMachVerdict::IntermediateWindowOpen)
}

/// Verify the downstream escape-face trapping inequalities at `u = 3/4` (`s = 3/2`,
/// `J = 7/5`, `S(3/4)/2 = 39/160`): `T_exit < 39/160`, `Q_exit < 0`, and `Q_exit + P_exit < 0`
/// (implying `B = Q + sqrt(a) * lambda * P < 0` whenever `0 < sqrt(a) * lambda <= 1` and `P >= 0`,
/// or for any `P` when both `Q < 0` and `Q + P < 0` because `B` lies between `Q` and `Q + P`).
pub const fn verify_transonic_escape_exit(
    params: TransonicEscapeExitParams,
) -> Result<(), HybridCertReject> {
    if params.t_den == 0 || params.q_den == 0 || params.p_den == 0 {
        return Err(HybridCertReject::Domain);
    }
    // T_exit < 39/160  <=>  160 * t_num < 39 * t_den.
    if 160 * (params.t_num as u128) >= 39 * (params.t_den as u128) {
        return Err(HybridCertReject::MarginFailed);
    }
    // Q_exit < 0.
    if params.q_num >= 0 {
        return Err(HybridCertReject::MarginFailed);
    }
    // If P_exit <= 0, then Q_exit < 0 immediately implies Q_exit + P_exit < 0 without arithmetic.
    if params.p_num <= 0 {
        return Ok(());
    }
    // For P_exit > 0: Q_exit + P_exit < 0 <=> |q_num| * p_den > p_num * q_den (unsigned u128,
    // zero addition, immune to signed i128 underflow at i64::MIN * u64::MAX).
    let lhs = (params.q_num.unsigned_abs() as u128) * (params.p_den as u128);
    let rhs = (params.p_num as u128) * (params.q_den as u128);
    if lhs <= rhs {
        return Err(HybridCertReject::MarginFailed);
    }
    Ok(())
}
