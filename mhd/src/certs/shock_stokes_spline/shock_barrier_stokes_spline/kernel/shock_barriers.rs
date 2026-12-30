//! Exact subcritical 2T shock Bernstein trapping barriers (extended to the semi-infinite ray
//! `A >= 3081 / 6314`), low-`A` violation witness, endpoint saddle/sink spectra, fast normal
//! linearization, and all-transonic-`s` pointwise escape.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::ShockBarrierStokesSplineReject;

/// Maximum integer numerator/denominator accepted by shock barrier verifiers.
pub const MAX_SHOCK_PARAM: u64 = 100_000;

/// Minimal cleared integer `A`-constant part `c_0` of the `(3, 6)` upper graph-normal Bernstein
/// polynomial `P_upper(t, v, A)` (`num = (c_0 + c_1 * A) * 768 / 5` relative to
/// `track1_certificate.json`).
pub(in crate::certs::shock_stokes_spline::shock_barrier_stokes_spline) const UPPER_C0: [[i64; 7];
    4] = [
    [0, 40_500, 66_960, 77_814, 71_424, 46_080, 0],
    [0, 13_500, 22_320, 23_778, 14_976, -7_200, -46_080],
    [0, -13_500, -24_480, -33_228, -40_416, -47_100, -54_720],
    [0, -40_500, -73_440, -93_204, -93_024, -64_980, 0],
];

/// Minimal cleared integer `A`-slope `c_1` of the `(3, 6)` upper graph-normal Bernstein
/// polynomial `P_upper(t, v, A)`. Every entry is `>= 0` (proving affine monotonicity in `A`).
pub(in crate::certs::shock_stokes_spline::shock_barrier_stokes_spline) const UPPER_C1: [[i64; 7];
    4] = [
    [145_800, 143_370, 134_892, 118_584, 92_352, 53_760, 0],
    [
        145_800, 158_490, 171_540, 184_581, 196_976, 207_680, 215_040,
    ],
    [
        145_800, 173_610, 206_892, 247_014, 295_804, 355_720, 430_080,
    ],
    [
        145_800, 188_730, 240_948, 303_939, 379_332, 468_900, 574_560,
    ],
];

/// Minimal cleared integer `A`-constant part `c_0` of the `(4, 4)` lower graph-normal Bernstein
/// polynomial `P_lower(t, v, A)`.
pub(in crate::certs::shock_stokes_spline::shock_barrier_stokes_spline) const LOWER_C0: [[i64; 5];
    5] = [
    [0, -56_700, -131_040, -225_792, -344_064],
    [0, -42_525, -100_170, -177_228, -278_784],
    [0, -28_350, -68_040, -122_688, -197_184],
    [0, -14_175, -34_650, -63_252, -102_144],
    [0, 0, 0, 0, 0],
];

/// Minimal cleared integer `A`-slope `c_1` of the `(4, 4)` lower graph-normal Bernstein
/// polynomial `P_lower(t, v, A)`. Every entry is strictly positive (`>= 87_808`).
pub(in crate::certs::shock_stokes_spline::shock_barrier_stokes_spline) const LOWER_C1: [[i64; 5];
    5] = [
    [362_880, 435_888, 522_432, 624_768, 745_472],
    [362_880, 410_076, 460_980, 515_112, 571_648],
    [362_880, 384_264, 400_296, 408_144, 404_096],
    [362_880, 358_452, 340_380, 303_864, 242_816],
    [362_880, 332_640, 281_232, 202_272, 87_808],
];

/// Parameters for [`verify_subcritical_shock_bernstein_ray`](super::super::verify_subcritical_shock_bernstein_ray) (`1 < s < 19 / 15`, `A > 0`;
/// independent numerator/denominator caps `1 <= s_den < s_num <= MAX_SHOCK_PARAM`,
/// `1 <= a_num, a_den <= MAX_SHOCK_PARAM`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubcriticalShockRayParams {
    /// Numerator of shock strength `s = s_num / s_den` (`1 < s < 19 / 15`).
    pub s_num: u64,
    /// Denominator of shock strength `s`.
    pub s_den: u64,
    /// Numerator of exchange parameter `A = a_num / a_den > 0`.
    pub a_num: u64,
    /// Denominator of exchange parameter `A`.
    pub a_den: u64,
}

/// Classification of the exchange parameter `A` relative to the family-wide Bernstein
/// threshold `3081 / 6314` and the `(t, v) = (1/2, 1)` low-`A` violation witness `1135 / 2424`.
///
/// The tensor Bernstein coordinates map the open subcritical shock family `s in (1, 19 / 15)` and
/// reduced velocity `u in [u_+(s), 1]` via `t = (u - u_+(s)) / (1 - u_+(s)) in [0, 1]` and
/// `v = (15 / 4) (s - 1) in (0, 1)`, where `v = 1` corresponds to the excluded sonic endpoint
/// `s = 19 / 15`. All three verdicts are family-level classifications in `A` (independent of the
/// queried `s`) evaluated on the four embedded coefficient tables (`UPPER_C0/C1`, `LOWER_C0/C1`).
/// Interpreting `CertifiedOnSemiInfiniteRay` or `ViolatedAtMidpointWitness` as physical 2T shock
/// graph-normal barrier statements is conditional on the reduced-model normalization and the
/// algebraic polynomial identities equating those tables with the factored inward-normal
/// expressions `(-Z_upper) / ((u - u_+)(1 - u))` and `Z_lower / (u - u_+)` (an independent premise
/// not re-derived inside this kernel); closing a full 2D forward-invariant trapping region
/// additionally requires controlling the remaining boundary near `u = 1` where `u' > 0` for
/// `B_lower(1) < T < T_-(s)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BernsteinRayVerdict {
    /// `A >= 3081 / 6314`: all 53 upper and lower Bernstein coefficients are nonnegative with
    /// strictly positive `(0, 0)` entries (and all 52 non-corner entries strictly positive for
    /// `A > 3081 / 6314`, with lower `(2, 4)` vanishing at the exact boundary `A == 3081 / 6314`),
    /// certifying the two curved graph-normal signs (`-Z_upper > 0` and `Z_lower > 0`) on
    /// `u in (u_+(s), 1)` across the subcritical family `1 < s < 19 / 15` (under the documented
    /// reduced-model and table-correspondence premises; remaining right-edge closure is external).
    CertifiedOnSemiInfiniteRay,
    /// `1135 / 2424 <= A < 3081 / 6314`: below the sharp family-wide Bernstein certificate
    /// threshold (at least one Bernstein coefficient is negative), though the boundary midpoint
    /// witness at `(t, v) = (1/2, 1)` is `>= 0`.
    BelowBernsteinThreshold,
    /// `A < 1135 / 2424`: family-level counterexample (independent of the queried `s`). The lower
    /// barrier inward-normal polynomial is strictly negative at the sonic-limit midpoint
    /// `(t, v) = (1/2, 1)`; by continuity in `v`, strict negativity persists for admissible
    /// interior subcritical shocks `v in (1 - eps, 1)` (i.e. `s < 19 / 15` sufficiently close to
    /// `19 / 15`), refuting family-wide lower-graph inward-normal positivity even when the queried
    /// `s` slice remains positive.
    ViolatedAtMidpointWitness,
}

/// Audit record for [`verify_subcritical_shock_bernstein_ray`](super::super::verify_subcritical_shock_bernstein_ray).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubcriticalShockRayAudit {
    /// Classification of `A` relative to `3081 / 6314` and the `(1/2, 1)` witness `1135 / 2424`.
    pub verdict: BernsteinRayVerdict,
    /// Certified that every `c_1` entry of both upper `(3, 6)` and lower `(4, 4)` Bernstein arrays
    /// is nonnegative (no upper cap on `A`).
    pub all_a_slopes_nonnegative: bool,
    /// Certified physical margins at `s`: `-5 s^2 + 18 s + 3 > 0`, `-25 s^2 + 90 s - 9 > 0`,
    /// `39 - 15 s > 0`, plus upstream saddle (`delta_- < 0`) and downstream sink (`delta_+ > 0`,
    /// `tau_+ < 0`).
    pub physical_margins_and_saddle_sink_certified: bool,
    /// Minimum scaled Bernstein value `min(c_0 * a_den + c_1 * a_num)` over the 27 non-corner
    /// upper entries (excluding the identically zero `(0, 6)` sonic-corner entry).
    pub min_upper_noncorner_scaled: i128,
    /// Minimum scaled Bernstein value `min(c_0 * a_den + c_1 * a_num)` over all 25 lower entries.
    pub min_lower_scaled: i128,
    /// Exact `[1, 4, 6, 4, 1]`-weighted evaluation of the `v = 1` lower graph-normal Bernstein
    /// column (`16 * a_den * P_lower(1/2, 1, A)`, where `P_lower` is the `(4, 4)` tensor Bernstein
    /// polynomial built from `LOWER_C0/C1`, distinct from the physical temperature graph
    /// `B_lower(s, u)`): strictly negative iff `A < 1135 / 2424` and zero at `A == 1135 / 2424`.
    pub lower_midpoint_scaled: i128,
}

/// Parameters for [`verify_transonic_halfspace_escape`](super::super::verify_transonic_halfspace_escape) (`s > 19 / 15`, `0 < a < 1`, `Q < 0`;
/// independent caps `1 <= s_num, s_den, a_den, q_den <= MAX_SHOCK_PARAM`, `1 <= a_num < a_den`,
/// `-MAX_SHOCK_PARAM <= q_num < 0`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TransonicEscapeParams {
    /// Numerator of transonic shock strength `s = s_num / s_den > 19 / 15`.
    pub s_num: u64,
    /// Denominator of shock strength `s`.
    pub s_den: u64,
    /// Numerator of blend fraction `a = a_num / a_den in (0, 1)`.
    pub a_num: u64,
    /// Denominator of blend fraction `a`.
    pub a_den: u64,
    /// Strictly negative numerator of heat flux `Q = q_num / q_den < 0`.
    pub q_num: i64,
    /// Positive denominator of heat flux `Q`.
    pub q_den: u64,
}

/// Audit record for [`verify_transonic_halfspace_escape`](super::super::verify_transonic_halfspace_escape).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TransonicEscapeAudit {
    /// Positive integer `(s_num + 3 * s_den) * (15 * s_num - 19 * s_den)` equal to
    /// `(-D_+) * 80 * s_num^2`, so exact `-D_+ = neg_d_plus_times_80_s_sq / (80 * s_num^2) > 0`.
    pub neg_d_plus_times_80_s_sq: u128,
    /// Strictly negative exact numerator `20 * q_num * s_num * (a_den - a_num)` of
    /// `kappa * u' = kappa_u_prime_num / kappa_u_prime_den`.
    pub kappa_u_prime_num: i128,
    /// Positive exact denominator `q_den * a_num * (15 * s_num - 19 * s_den)` of `kappa * u'`
    /// (with common factors `s_den` and `a_den` cancelled algebraically).
    pub kappa_u_prime_den: u128,
}

/// Parameters for [`verify_shock_fast_normal_spectrum`](super::super::verify_shock_fast_normal_spectrum): blend fraction `a = a_num / a_den in (0, 1)`
/// and candidate eigenvalue square `rho_sq = rho_sq_num / rho_sq_den` (independent caps
/// `1 <= a_num < a_den <= MAX_SHOCK_PARAM`, `1 <= rho_sq_num, rho_sq_den <= MAX_SHOCK_PARAM`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShockFastSpectrumParams {
    /// Numerator of blend fraction `a = a_num / a_den in (0, 1)`.
    pub a_num: u64,
    /// Denominator of blend fraction `a`.
    pub a_den: u64,
    /// Numerator of candidate squared fast eigenvalue `rho^2 = rho_sq_num / rho_sq_den`.
    pub rho_sq_num: u64,
    /// Denominator of candidate squared fast eigenvalue `rho^2`.
    pub rho_sq_den: u64,
}

/// Audit record for [`verify_shock_fast_normal_spectrum`](super::super::verify_shock_fast_normal_spectrum).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ShockFastSpectrumAudit {
    /// True iff `rho^2 == 1 / a`, matching the constant fast normal linearization `[[0, 1], [1/a, 0]]`
    /// of the critical manifold `M_0 = {Q = q(u), Y = 0}`.
    pub matches_fast_normal_eigenvalue_sq: bool,
}

/// Verify Track 1 subcritical shock upper/lower graph-normal Bernstein barriers extended to
/// the semi-infinite exchange ray `A >= 3081 / 6314`, physical margins, saddle/sink spectra, and
/// low-`A` violation witness.
///
/// Checks signs, affine `A`-slopes, and `(t, v) = (1/2, 1)` evaluation on `UPPER_C0/C1` and
/// `LOWER_C0/C1`, plus physical margins and saddle/sink spectral inequalities at `s`. The
/// reduced-model normalization, polynomial correspondence linking `UPPER_C0/C1` and `LOWER_C0/C1`
/// to `Z_upper` and `Z_lower`, and right-boundary closure of any 2D trapping region near `u = 1`
/// are explicit external premises documented on the boundary API and [`BernsteinRayVerdict`].
pub fn verify_subcritical_shock_bernstein_ray(
    params: SubcriticalShockRayParams,
) -> Result<SubcriticalShockRayAudit, ShockBarrierStokesSplineReject> {
    if params.s_den == 0
        || params.s_num <= params.s_den
        || params.s_num > MAX_SHOCK_PARAM
        || params.s_den > MAX_SHOCK_PARAM
        || params.a_num == 0
        || params.a_den == 0
        || params.a_num > MAX_SHOCK_PARAM
        || params.a_den > MAX_SHOCK_PARAM
    {
        return Err(ShockBarrierStokesSplineReject::Domain);
    }

    // Require subcritical shock strength 1 < s < 19 / 15.
    let s_n = params.s_num as i128;
    let s_d = params.s_den as i128;
    if 15_i128 * s_n >= 19_i128 * s_d {
        return Err(ShockBarrierStokesSplineReject::Domain);
    }

    // 1. Verify physical margin polynomials at s:
    //    -5 s^2 + 18 s + 3 > 0, -25 s^2 + 90 s - 9 > 0, 39 - 15 s > 0.
    let s_n2 = s_n * s_n;
    let s_d2 = s_d * s_d;
    let s_nd = s_n * s_d;
    let ion_floor = -5_i128 * s_n2 + 18_i128 * s_nd + 3_i128 * s_d2;
    let nt_margin = -25_i128 * s_n2 + 90_i128 * s_nd - 9_i128 * s_d2;
    let d_deriv = 39_i128 * s_d - 15_i128 * s_n;
    if ion_floor <= 0 || nt_margin <= 0 || d_deriv <= 0 {
        return Err(ShockBarrierStokesSplineReject::MarginFailed);
    }

    // 2. Verify upstream saddle (kappa^2 delta_- < 0) and downstream sink
    //    (kappa^2 delta_+ > 0 and kappa tau_+ < 0).
    let a_n = params.a_num as i128;
    let a_d = params.a_den as i128;
    // Upstream: delta_- = -3 A (s - 1) / (s (5 s - 4)) < 0 since s > 1 => 5 s - 4 > 0.
    if 5_i128 * s_n <= 4_i128 * s_d {
        return Err(ShockBarrierStokesSplineReject::MarginFailed);
    }
    // Downstream: delta_+ = -12 A (s - 1)(5 s - 1) / ((s + 3)(15 s - 19)) > 0 since 15 s - 19 < 0.
    // Trace: kappa tau_+ = -2 (A (25 s^2 - 50 s + 9) - 75 (s - 1)(s + 3)) / (5 (s + 3)(15 s - 19)).
    // Since denominator < 0 and leading factor -2 < 0, kappa tau_+ < 0 iff inner numerator < 0.
    let tau_plus_inner = a_n * (25_i128 * s_n2 - 50_i128 * s_nd + 9_i128 * s_d2)
        - 75_i128 * a_d * (s_n - s_d) * (s_n + 3_i128 * s_d);
    if tau_plus_inner >= 0 {
        return Err(ShockBarrierStokesSplineReject::MarginFailed);
    }

    // 3. Evaluate all 28 upper and 25 lower Bernstein entries at A = a_num / a_den, verifying
    //    that every A-slope c_1 >= 0 (semi-infinite ray monotonicity).
    let mut all_slopes_nn = true;
    let mut min_upper_noncorner = i128::MAX;
    let mut upper_all_nn = true;
    let mut i = 0_usize;
    while i < 4 {
        let mut j = 0_usize;
        while j < 7 {
            let c0 = UPPER_C0[i][j] as i128;
            let c1 = UPPER_C1[i][j] as i128;
            if c1 < 0 {
                all_slopes_nn = false;
            }
            let val = c0 * a_d + c1 * a_n;
            if i == 0 && j == 6 {
                if val != 0 {
                    return Err(ShockBarrierStokesSplineReject::MarginFailed);
                }
            } else {
                if val < min_upper_noncorner {
                    min_upper_noncorner = val;
                }
                if val < 0 {
                    upper_all_nn = false;
                }
            }
            j += 1;
        }
        i += 1;
    }

    let mut min_lower = i128::MAX;
    let mut lower_all_nn = true;
    let mid_weights: [i128; 5] = [1, 4, 6, 4, 1];
    let mut lower_midpoint_scaled = 0_i128;
    let mut li = 0_usize;
    while li < 5 {
        let mut lj = 0_usize;
        while lj < 5 {
            let c0 = LOWER_C0[li][lj] as i128;
            let c1 = LOWER_C1[li][lj] as i128;
            if c1 < 0 {
                all_slopes_nn = false;
            }
            let val = c0 * a_d + c1 * a_n;
            if lj == 4 {
                lower_midpoint_scaled += mid_weights[li] * val;
            }
            if val < min_lower {
                min_lower = val;
            }
            if val < 0 {
                lower_all_nn = false;
            }
            lj += 1;
        }
        li += 1;
    }

    if !all_slopes_nn {
        return Err(ShockBarrierStokesSplineReject::MarginFailed);
    }

    // Classify directly from the Bernstein entries and the (t, v) = (1/2, 1) weighted column sum,
    // cross-checking against the reduced thresholds A >= 3081 / 6314 and A < 1135 / 2424.
    let verdict = if upper_all_nn && lower_all_nn {
        if 6314_i128 * a_n < 3081_i128 * a_d {
            return Err(ShockBarrierStokesSplineReject::MarginFailed);
        }
        BernsteinRayVerdict::CertifiedOnSemiInfiniteRay
    } else if lower_midpoint_scaled < 0 {
        if 2424_i128 * a_n >= 1135_i128 * a_d {
            return Err(ShockBarrierStokesSplineReject::MarginFailed);
        }
        BernsteinRayVerdict::ViolatedAtMidpointWitness
    } else {
        if 2424_i128 * a_n < 1135_i128 * a_d {
            return Err(ShockBarrierStokesSplineReject::MarginFailed);
        }
        BernsteinRayVerdict::BelowBernsteinThreshold
    };

    Ok(SubcriticalShockRayAudit {
        verdict,
        all_a_slopes_nonnegative: all_slopes_nn,
        physical_margins_and_saddle_sink_certified: true,
        min_upper_noncorner_scaled: min_upper_noncorner,
        min_lower_scaled: min_lower,
        lower_midpoint_scaled,
    })
}

/// Verify pointwise escape into `u < u_+` across the entire transonic regime `s > 19 / 15`
/// (`a in (0, 1)`, `Q < 0`) at the positive state `(u_+, T_+, I = T_+, Q)`.
pub fn verify_transonic_halfspace_escape(
    params: TransonicEscapeParams,
) -> Result<TransonicEscapeAudit, ShockBarrierStokesSplineReject> {
    if params.s_den == 0
        || params.s_num > MAX_SHOCK_PARAM
        || params.s_den > MAX_SHOCK_PARAM
        || params.a_num == 0
        || params.a_den == 0
        || params.a_num >= params.a_den
        || params.a_den > MAX_SHOCK_PARAM
        || params.q_num >= 0
        || params.q_num.unsigned_abs() > MAX_SHOCK_PARAM
        || params.q_den == 0
        || params.q_den > MAX_SHOCK_PARAM
    {
        return Err(ShockBarrierStokesSplineReject::Domain);
    }

    let s_n = params.s_num as u128;
    let s_d = params.s_den as u128;
    // Require strictly transonic s > 19 / 15 so D_+ = -(s + 3)(15 s - 19)/(80 s^2) < 0.
    if 15_u128 * s_n <= 19_u128 * s_d {
        return Err(ShockBarrierStokesSplineReject::Domain);
    }

    let neg_d_plus_times_80_s_sq = (s_n + 3_u128 * s_d) * (15_u128 * s_n - 19_u128 * s_d);
    // Exact identity: kappa * u' = 20 * Q * s * (1 - a) / (a * (15 s - 19)).
    // Substitute Q = q_num / q_den, s = s_num / s_den, a = a_num / a_den:
    //   kappa * u' = [20 * q_num * s_num * (a_den - a_num)] / [q_den * a_num * (15 s_num - 19 s_den)].
    let kappa_u_prime_num = 20_i128
        * (params.q_num as i128)
        * (params.s_num as i128)
        * ((params.a_den - params.a_num) as i128);
    let kappa_u_prime_den =
        (params.q_den as u128) * (params.a_num as u128) * (15_u128 * s_n - 19_u128 * s_d);

    if kappa_u_prime_num >= 0 || kappa_u_prime_den == 0 {
        return Err(ShockBarrierStokesSplineReject::MarginFailed);
    }

    Ok(TransonicEscapeAudit {
        neg_d_plus_times_80_s_sq,
        kappa_u_prime_num,
        kappa_u_prime_den,
    })
}

/// Verify that a candidate squared fast normal eigenvalue satisfies `rho^2 == 1 / a` for the
/// small-`lambda` critical manifold `M_0 = {Q = q(u), Y = 0}`.
pub fn verify_shock_fast_normal_spectrum(
    params: ShockFastSpectrumParams,
) -> Result<ShockFastSpectrumAudit, ShockBarrierStokesSplineReject> {
    if params.a_num == 0
        || params.a_den == 0
        || params.a_num >= params.a_den
        || params.a_den > MAX_SHOCK_PARAM
        || params.rho_sq_num == 0
        || params.rho_sq_den == 0
        || params.rho_sq_num > MAX_SHOCK_PARAM
        || params.rho_sq_den > MAX_SHOCK_PARAM
    {
        return Err(ShockBarrierStokesSplineReject::Domain);
    }

    let matches = (params.rho_sq_num as u128) * (params.a_num as u128)
        == (params.rho_sq_den as u128) * (params.a_den as u128);

    Ok(ShockFastSpectrumAudit {
        matches_fast_normal_eigenvalue_sq: matches,
    })
}
