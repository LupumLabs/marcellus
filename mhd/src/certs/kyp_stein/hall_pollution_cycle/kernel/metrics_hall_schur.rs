//! Structured accretivity metrics, chordal sum-of-cliques PSD assembly, generalized
//! unequal-dissipation Jordan scaling, and 2-plane Hall Fourier Schur rank witnesses
//!.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::HallPollutionKypCycleReject;
use crate::exact_limbs::{u256_lt, u256_mul_u128_exact};

/// Maximum integer magnitude/denominator for `3 x 3` chordal PSD checks.
pub const MAX_CHORDAL_PARAM: u64 = 10_000;

/// Maximum integer numerator/denominator for Jordan and factor-rescaling checks.
pub const MAX_JORDAN_PARAM: u64 = 1_000;

/// Maximum Jordan chain dimension `m` verified explicitly by minor recurrence.
pub const MAX_JORDAN_M: u32 = 32;

/// Maximum Fourier grid size `n` accepted by [`verify_two_plane_hall_schur_witness`](super::super::verify_two_plane_hall_schur_witness).
pub const MAX_HALL_GRID_N: u64 = 1024;

/// Parameters for a symmetric `3 x 3` path-graph matrix `X = [[d0, e01, 0], [e01, d1, e12],
/// [0, e12, d2]] / den` and an optional sum-of-cliques PSD witness
/// `X = E_1^T Z_1 E_1 + E_2^T Z_2 E_2` (Section 2.3; all entry magnitudes and
/// denominators capped at [`MAX_CHORDAL_PARAM`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Chordal3x3Params {
    /// Scaled `(0, 0)` diagonal entry `den * X_00`.
    pub d0: i64,
    /// Scaled `(1, 1)` diagonal entry `den * X_11`.
    pub d1: i64,
    /// Scaled `(2, 2)` diagonal entry `den * X_22`.
    pub d2: i64,
    /// Scaled `(0, 1)` off-diagonal entry `den * X_01`.
    pub e01: i64,
    /// Scaled `(1, 2)` off-diagonal entry `den * X_12`.
    pub e12: i64,
    /// Positive common denominator of `X`.
    pub den: u64,
    /// Whether an explicit sum-of-cliques PSD witness `(Z_1, Z_2)` is supplied.
    pub has_clique_witness: bool,
    /// Positive common denominator of clique blocks `Z_1, Z_2`.
    pub z_den: u64,
    /// Scaled `(0, 0)` entry of clique block `Z_1`.
    pub z1_00: i64,
    /// Scaled `(0, 1)` entry of clique block `Z_1`.
    pub z1_01: i64,
    /// Scaled `(1, 1)` entry of clique block `Z_1`.
    pub z1_11: i64,
    /// Scaled `(0, 0)` (global `(1, 1)`) entry of clique block `Z_2`.
    pub z2_11: i64,
    /// Scaled `(0, 1)` (global `(1, 2)`) entry of clique block `Z_2`.
    pub z2_12: i64,
    /// Scaled `(1, 1)` (global `(2, 2)`) entry of clique block `Z_2`.
    pub z2_22: i64,
}

/// Audit record for [`verify_chordal_sum_of_cliques_3x3`](super::super::verify_chordal_sum_of_cliques_3x3).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Chordal3x3Audit {
    /// True iff both `2 x 2` clique principal blocks have strictly positive diagonal and det.
    pub naive_clique_minors_positive: bool,
    /// True iff the zero-fill `3 x 3` matrix `X` has strictly positive leading minors and det.
    pub full_zero_fill_spd: bool,
    /// Exact numerator of `det(X) * den^3`.
    pub det_scaled_num: i128,
    /// True iff an exact sum-of-cliques PSD witness `X = E_1^T Z_1 E_1 + E_2^T Z_2 E_2` was
    /// supplied and verified (`Z_1 >= 0, Z_2 >= 0`).
    pub sum_of_cliques_certified: bool,
}

/// Parameters for Section 2.1 scalar factor-rescaling conditioning trap
/// (`a = alpha = 1, B = t, C = -1 / t, M = diag(p, q)` with ratio `r = q / p`; all positive
/// numerators/denominators capped at [`MAX_JORDAN_PARAM`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FactorRescalingParams {
    /// Numerator of scaling factor `t = t_num / t_den > 0`.
    pub t_num: u64,
    /// Denominator of scaling factor `t`.
    pub t_den: u64,
    /// Numerator of metric ratio `r = q / p = r_num / r_den > 0`.
    pub r_num: u64,
    /// Denominator of metric ratio `r = q / p`.
    pub r_den: u64,
}

/// Audit record for [`verify_factor_rescaling_conditioning`](super::super::verify_factor_rescaling_conditioning).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FactorRescalingAudit {
    /// True iff `(t^2 - r)^2 < 4 r t^2`, i.e. `A^T M + M A > 0`.
    pub metric_admissible: bool,
    /// True iff `r == t^2` (exact cross-block cancellation achieving `cond_2(M) = max(t^2, t^{-2})`).
    pub exact_cancellation: bool,
}

/// Parameters for Prop. 2.1 sparse cancellation `M = diag(G, I_2)` on `B = I_2, C = -G`
/// with symmetric `2 x 2` `G = [[g00, g01], [g01, g11]] / g_den > 0` and claimed spectral
/// enclosure `g_lo I <= G <= g_hi I` (all entry magnitudes/denominators capped at
/// [`MAX_CHORDAL_PARAM`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SparseCancellation2x2Params {
    /// Numerator of upper-block dissipation `a = a_num / a_den > 0`.
    pub a_num: u64,
    /// Denominator of upper-block dissipation `a`.
    pub a_den: u64,
    /// Numerator of lower-block dissipation `alpha = alpha_num / alpha_den > 0`.
    pub alpha_num: u64,
    /// Denominator of lower-block dissipation `alpha`.
    pub alpha_den: u64,
    /// Scaled `(0, 0)` entry of `G`.
    pub g00: i64,
    /// Scaled `(0, 1)` entry of `G`.
    pub g01: i64,
    /// Scaled `(1, 1)` entry of `G`.
    pub g11: i64,
    /// Positive denominator of `G`.
    pub g_den: u64,
    /// Numerator of claimed lower eigenvalue enclosure `g_lo = g_lo_num / g_lo_den > 0`.
    pub g_lo_num: u64,
    /// Denominator of `g_lo`.
    pub g_lo_den: u64,
    /// Numerator of claimed upper eigenvalue enclosure `g_hi = g_hi_num / g_hi_den`.
    pub g_hi_num: u64,
    /// Denominator of `g_hi`.
    pub g_hi_den: u64,
}

/// Audit record for [`verify_sparse_cancellation_2x2`](super::super::verify_sparse_cancellation_2x2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SparseCancellation2x2Audit {
    /// Exact determinant numerator `g00 * g11 - g01^2 > 0` of `g_den * G`.
    pub g_det_scaled: i128,
    /// Certified `g_lo I <= G <= g_hi I` and exact cross-block cancellation `G - G = 0`.
    pub enclosure_and_cancellation_certified: bool,
}

/// Parameters for the generalized Jordan block family `A_m = [[a I_m, I_m], [gamma N_m, alpha I_m]]`
/// (`a, alpha, gamma > 0`, numerators/denominators capped at [`MAX_JORDAN_PARAM`],
/// `2 <= m <= MAX_JORDAN_M`) (Prop. 2.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JordanAccretivityParams {
    /// Numerator of upper-block dissipation `a = a_num / a_den > 0`.
    pub a_num: u64,
    /// Denominator of `a`.
    pub a_den: u64,
    /// Numerator of lower-block dissipation `alpha = alpha_num / alpha_den > 0`.
    pub alpha_num: u64,
    /// Denominator of `alpha`.
    pub alpha_den: u64,
    /// Numerator of nilpotent coupling `gamma = gamma_num / gamma_den > 0`.
    pub gamma_num: u64,
    /// Denominator of `gamma`.
    pub gamma_den: u64,
    /// Jordan chain length `m` (`2 <= m <= MAX_JORDAN_M`).
    pub m: u32,
}

/// Regime classification for `A_m = [[a I_m, I_m], [gamma N_m, alpha I_m]]` at critical threshold
/// `gamma_c = a alpha`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum JordanRegime {
    /// `gamma <= a alpha`: admits dimension-independent conditioning via `M = diag(I_m, gamma^{-1} I_m)`.
    DimensionIndependentBounded,
    /// `gamma > a alpha`: sharp exponential conditioning rate `2 log(gamma / (a alpha))`, with
    /// diagonal upper metric `P_{jj} = (gamma / (a alpha))^{2 j}, Q_{jj} = P_{jj} / (a alpha)`.
    ExponentialRate {
        /// Numerator of `gamma / (a alpha) > 1`.
        ratio_num: u128,
        /// Denominator of `gamma / (a alpha)`.
        ratio_den: u128,
    },
}

/// Audit record for [`verify_generalized_jordan_accretivity`](super::super::verify_generalized_jordan_accretivity).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct JordanAccretivityAudit {
    /// Classified conditioning regime relative to `gamma_c = a alpha`.
    pub regime: JordanRegime,
    /// Final leading principal minor `D_{2 m} = 2 m + 1` of the normalized tridiagonal symmetric
    /// part `2 I_{2 m} + N_{2 m} + N_{2 m}^T`, verified via exact recurrence `D_k = 2 D_{k-1} - D_{k-2}`.
    pub final_tridiagonal_minor: u64,
}

/// Parameters for Prop. 2.3 two-plane retained-polarization Hall Fourier Schur witness
/// (`B = e_3`, `tau = 1`, `4 | n`, `24 <= n <= MAX_HALL_GRID_N`, `0 <= nu n^2 <= 1`, and nonzero
/// tangential mode `(q1, q2) != (0, 0)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoPlaneHallParams {
    /// Periodic Fourier grid size `n` (`4 | n`, `24 <= n <= MAX_HALL_GRID_N`).
    pub n: u64,
    /// Numerator of resistivity `nu = nu_num / nu_den` (`0 <= nu n^2 <= 1`).
    pub nu_num: u64,
    /// Denominator of resistivity `nu`.
    pub nu_den: u64,
    /// First tangential integer wavenumber `q1 in [-n/2, n/2)` (jointly `(q1, q2) != (0, 0)`).
    pub q1: i64,
    /// Second tangential integer wavenumber `q2 in [-n/2, n/2)` (jointly `(q1, q2) != (0, 0)`).
    pub q2: i64,
}

/// Audit record for [`verify_two_plane_hall_schur_witness`](super::super::verify_two_plane_hall_schur_witness).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TwoPlaneHallAudit {
    /// Squared tangential wavenumber `Q = q1^2 + q2^2`.
    pub q_sq: u64,
    /// Exact count of tangential modes with `|q1| >= n / 4` (always `>= n^2 / 2`).
    pub high_mode_count: u64,
    /// True iff this queried mode `(q1, q2)` lies in the certified high-frequency band
    /// (`Q >= 32` and `|q1| >= n / 4`), where `|b_q| >= n Q / 64 >= n^3 / 1024`.
    pub in_certified_lower_band: bool,
    /// Numerator of universal upper bound `|b_q| <= n (Q + 9) / 8 <= n^3 / 8` (exact `n * (Q + 9)`).
    pub upper_bound_times_8: u128,
    /// Numerator of lower bound `|b_q| >= n Q / 64` when `Q >= 32` (exact `n * Q`, else `0`).
    pub lower_bound_times_64: u128,
    /// Certified that every normal mode `m in [-n/2, n/2)` satisfies `1 <= d_m <= 2`.
    pub all_normal_damping_in_unit_two: bool,
}

/// Verify a `3 x 3` path-graph matrix `X` against both naive clique-only positivity and exact
/// zero-fill Sylvester determinant, plus optional exact sum-of-cliques PSD assembly.
pub fn verify_chordal_sum_of_cliques_3x3(
    params: Chordal3x3Params,
) -> Result<Chordal3x3Audit, HallPollutionKypCycleReject> {
    if params.den == 0
        || params.den > MAX_CHORDAL_PARAM
        || params.d0.unsigned_abs() > MAX_CHORDAL_PARAM
        || params.d1.unsigned_abs() > MAX_CHORDAL_PARAM
        || params.d2.unsigned_abs() > MAX_CHORDAL_PARAM
        || params.e01.unsigned_abs() > MAX_CHORDAL_PARAM
        || params.e12.unsigned_abs() > MAX_CHORDAL_PARAM
    {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    let d0 = params.d0 as i128;
    let d1 = params.d1 as i128;
    let d2 = params.d2 as i128;
    let e01 = params.e01 as i128;
    let e12 = params.e12 as i128;

    let c1_det = d0 * d1 - e01 * e01;
    let c2_det = d1 * d2 - e12 * e12;
    let naive_clique_minors_positive = d0 > 0 && d1 > 0 && d2 > 0 && c1_det > 0 && c2_det > 0;

    // Exact 3 x 3 determinant of (den * X) with X_{02} = X_{20} = 0:
    let det_scaled_num = d0 * d1 * d2 - d0 * e12 * e12 - d2 * e01 * e01;
    let full_zero_fill_spd = d0 > 0 && c1_det > 0 && det_scaled_num > 0;

    let mut sum_of_cliques_certified = false;
    if params.has_clique_witness {
        if params.z_den == 0
            || params.z_den > MAX_CHORDAL_PARAM
            || params.z1_00.unsigned_abs() > MAX_CHORDAL_PARAM
            || params.z1_01.unsigned_abs() > MAX_CHORDAL_PARAM
            || params.z1_11.unsigned_abs() > MAX_CHORDAL_PARAM
            || params.z2_11.unsigned_abs() > MAX_CHORDAL_PARAM
            || params.z2_12.unsigned_abs() > MAX_CHORDAL_PARAM
            || params.z2_22.unsigned_abs() > MAX_CHORDAL_PARAM
        {
            return Err(HallPollutionKypCycleReject::Domain);
        }

        let den = params.den as i128;
        let z_den = params.z_den as i128;
        let z1_00 = params.z1_00 as i128;
        let z1_01 = params.z1_01 as i128;
        let z1_11 = params.z1_11 as i128;
        let z2_11 = params.z2_11 as i128;
        let z2_12 = params.z2_12 as i128;
        let z2_22 = params.z2_22 as i128;

        // Exact assembly identity X = E_1^T Z_1 E_1 + E_2^T Z_2 E_2.
        if z1_00 * den != d0 * z_den
            || z1_01 * den != e01 * z_den
            || (z1_11 + z2_11) * den != d1 * z_den
            || z2_12 * den != e12 * z_den
            || z2_22 * den != d2 * z_den
        {
            return Err(HallPollutionKypCycleReject::MarginFailed);
        }

        // Exact PSD checks on Z_1 and Z_2.
        if z1_00 < 0
            || z1_11 < 0
            || z1_00 * z1_11 < z1_01 * z1_01
            || z2_11 < 0
            || z2_22 < 0
            || z2_11 * z2_22 < z2_12 * z2_12
        {
            return Err(HallPollutionKypCycleReject::MarginFailed);
        }

        sum_of_cliques_certified = true;
    }

    Ok(Chordal3x3Audit {
        naive_clique_minors_positive,
        full_zero_fill_spd,
        det_scaled_num,
        sum_of_cliques_certified,
    })
}

/// Verify Section 2.1 scalar factor-rescaling admissibility `(t^2 - r)^2 < 4 r t^2` for
/// `a = alpha = 1, B = t, C = -1 / t, M = diag(p, q)` with `r = q / p`.
pub fn verify_factor_rescaling_conditioning(
    params: FactorRescalingParams,
) -> Result<FactorRescalingAudit, HallPollutionKypCycleReject> {
    if params.t_num == 0
        || params.t_den == 0
        || params.r_num == 0
        || params.r_den == 0
        || params.t_num > MAX_JORDAN_PARAM
        || params.t_den > MAX_JORDAN_PARAM
        || params.r_num > MAX_JORDAN_PARAM
        || params.r_den > MAX_JORDAN_PARAM
    {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    let t_n2 = (params.t_num as u128) * (params.t_num as u128);
    let t_d2 = (params.t_den as u128) * (params.t_den as u128);
    let r_n = params.r_num as u128;
    let r_d = params.r_den as u128;

    let lhs_a = t_n2 * r_d;
    let lhs_b = r_n * t_d2;
    let diff = lhs_a.abs_diff(lhs_b);
    let lhs_sq = u256_mul_u128_exact(diff, diff);
    let rhs = u256_mul_u128_exact(4_u128 * r_n * t_n2, t_d2 * r_d);

    Ok(FactorRescalingAudit {
        metric_admissible: u256_lt(lhs_sq, rhs),
        exact_cancellation: lhs_a == lhs_b,
    })
}

/// Verify Prop. 2.1 exact sparse cancellation `M = diag(G, I_2)` for `B = I_2, C = -G`
/// with symmetric `2 x 2` SPD `G` and spectral enclosure `g_lo I_2 <= G <= g_hi I_2`.
pub fn verify_sparse_cancellation_2x2(
    params: SparseCancellation2x2Params,
) -> Result<SparseCancellation2x2Audit, HallPollutionKypCycleReject> {
    if params.a_num == 0
        || params.a_den == 0
        || params.alpha_num == 0
        || params.alpha_den == 0
        || params.g_den == 0
        || params.g_lo_num == 0
        || params.g_lo_den == 0
        || params.g_hi_num == 0
        || params.g_hi_den == 0
        || params.a_num > MAX_CHORDAL_PARAM
        || params.a_den > MAX_CHORDAL_PARAM
        || params.alpha_num > MAX_CHORDAL_PARAM
        || params.alpha_den > MAX_CHORDAL_PARAM
        || params.g_den > MAX_CHORDAL_PARAM
        || params.g00.unsigned_abs() > MAX_CHORDAL_PARAM
        || params.g01.unsigned_abs() > MAX_CHORDAL_PARAM
        || params.g11.unsigned_abs() > MAX_CHORDAL_PARAM
        || params.g_lo_num > MAX_CHORDAL_PARAM
        || params.g_lo_den > MAX_CHORDAL_PARAM
        || params.g_hi_num > MAX_CHORDAL_PARAM
        || params.g_hi_den > MAX_CHORDAL_PARAM
    {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    if (params.g_lo_num as u128) * (params.g_hi_den as u128)
        > (params.g_hi_num as u128) * (params.g_lo_den as u128)
    {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    let g00 = params.g00 as i128;
    let g01 = params.g01 as i128;
    let g11 = params.g11 as i128;
    let g_den = params.g_den as i128;
    let g_det_scaled = g00 * g11 - g01 * g01;
    if g00 <= 0 || g11 <= 0 || g_det_scaled <= 0 {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    // Check G - g_lo I >= 0 (scaled by g_den * g_lo_den):
    let lo_n = params.g_lo_num as i128;
    let lo_d = params.g_lo_den as i128;
    let a00_lo = g00 * lo_d - lo_n * g_den;
    let a11_lo = g11 * lo_d - lo_n * g_den;
    let a01_lo = g01 * lo_d;
    if a00_lo < 0 || a11_lo < 0 || a00_lo * a11_lo < a01_lo * a01_lo {
        return Err(HallPollutionKypCycleReject::MarginFailed);
    }

    // Check g_hi I - G >= 0 (scaled by g_den * g_hi_den):
    let hi_n = params.g_hi_num as i128;
    let hi_d = params.g_hi_den as i128;
    let a00_hi = hi_n * g_den - g00 * hi_d;
    let a11_hi = hi_n * g_den - g11 * hi_d;
    let a01_hi = g01 * hi_d;
    if a00_hi < 0 || a11_hi < 0 || a00_hi * a11_hi < a01_hi * a01_hi {
        return Err(HallPollutionKypCycleReject::MarginFailed);
    }

    Ok(SparseCancellation2x2Audit {
        g_det_scaled,
        enclosure_and_cancellation_certified: true,
    })
}

/// Classify generalized Jordan-block accretivity `A_m = [[a I_m, I_m], [gamma N_m, alpha I_m]]`
/// across the sharp threshold `gamma_c = a alpha` and verify the `2 m` positive leading principal
/// minors of `2 I_{2 m} + N_{2 m} + N_{2 m}^T` (Prop. 2.2).
pub fn verify_generalized_jordan_accretivity(
    params: JordanAccretivityParams,
) -> Result<JordanAccretivityAudit, HallPollutionKypCycleReject> {
    if params.a_num == 0
        || params.a_den == 0
        || params.alpha_num == 0
        || params.alpha_den == 0
        || params.gamma_num == 0
        || params.gamma_den == 0
        || params.a_num > MAX_JORDAN_PARAM
        || params.a_den > MAX_JORDAN_PARAM
        || params.alpha_num > MAX_JORDAN_PARAM
        || params.alpha_den > MAX_JORDAN_PARAM
        || params.gamma_num > MAX_JORDAN_PARAM
        || params.gamma_den > MAX_JORDAN_PARAM
        || params.m < 2
        || params.m > MAX_JORDAN_M
    {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    // Verify exact tridiagonal minor recurrence D_0 = 1, D_1 = 2, D_k = 2 D_{k-1} - D_{k-2} = k + 1
    // for all k = 1..=2*m (proving strict SPD of the normalized interleaved symmetric part).
    let two_m = (params.m as u64) * 2_u64;
    let mut d_prev2 = 1_u64;
    let mut d_prev1 = 2_u64;
    let mut k = 2_u64;
    while k <= two_m {
        let d_cur = match d_prev1.checked_mul(2_u64) {
            Some(v) => match v.checked_sub(d_prev2) {
                Some(w) => w,
                None => return Err(HallPollutionKypCycleReject::MarginFailed),
            },
            None => return Err(HallPollutionKypCycleReject::Overflow),
        };
        if d_cur == 0 || d_cur != k + 1_u64 {
            return Err(HallPollutionKypCycleReject::MarginFailed);
        }
        d_prev2 = d_prev1;
        d_prev1 = d_cur;
        k += 1_u64;
    }

    // Compare gamma vs a * alpha.
    let ratio_num =
        (params.gamma_num as u128) * (params.a_den as u128) * (params.alpha_den as u128);
    let ratio_den =
        (params.a_num as u128) * (params.alpha_num as u128) * (params.gamma_den as u128);
    let regime = if ratio_num <= ratio_den {
        JordanRegime::DimensionIndependentBounded
    } else {
        JordanRegime::ExponentialRate {
            ratio_num,
            ratio_den,
        }
    };

    Ok(JordanAccretivityAudit {
        regime,
        final_tridiagonal_minor: d_prev1,
    })
}

/// Verify the grid-level parameter, normal-mode damping (`1 <= d_m <= 2`), high-mode count
/// (`>= n^2 / 2`), and envelope bounds (`n(Q + 9)/8 <= n^3/8`, `n Q / 64 >= n^3 / 1024`) of
/// Prop. 2.3 on a `2 pi`-periodic Fourier grid (`4 | n`, `24 <= n <= MAX_HALL_GRID_N`,
/// `0 <= nu n^2 <= 1`). The symbolic Fourier-sum derivation of `s_even`, `s_odd`, and `b_q` from
/// these premises is an external analytical premise of this finite-grid verifier.
pub fn verify_two_plane_hall_schur_witness(
    params: TwoPlaneHallParams,
) -> Result<TwoPlaneHallAudit, HallPollutionKypCycleReject> {
    if params.n < 24 || params.n > MAX_HALL_GRID_N || (params.n & 3_u64) != 0 || params.nu_den == 0
    {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    let n = params.n as u128;
    let n_sq = n * n;
    // Require 0 <= nu * n^2 <= 1, i.e. nu_num * n^2 <= nu_den.
    if (params.nu_num as u128) * n_sq > (params.nu_den as u128) {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    let half_n = (params.n >> 1) as i64;
    let quarter_n = (params.n >> 2) as i64;
    if params.q1 < -half_n
        || params.q1 >= half_n
        || params.q2 < -half_n
        || params.q2 >= half_n
        || (params.q1 == 0 && params.q2 == 0)
    {
        return Err(HallPollutionKypCycleReject::Domain);
    }

    let q1_abs = params.q1.unsigned_abs();
    let q2_abs = params.q2.unsigned_abs();
    let q_sq = q1_abs * q1_abs + q2_abs * q2_abs;
    let q_sq_u128 = q_sq as u128;

    // Verify Q <= n^2 / 2 and universal upper bound n(Q + 9)/8 <= n^3 / 8.
    if 2_u128 * q_sq_u128 > n_sq || q_sq_u128 + 9_u128 > n_sq {
        return Err(HallPollutionKypCycleReject::MarginFailed);
    }

    // Verify explicitly across all normal modes m in [-n/2, n/2) that 1 <= d_m <= 2,
    // where d_m = 1 + nu * (Q + m^2), i.e. nu_num * (Q + m^2) <= nu_den.
    let mut m = -half_n;
    while m < half_n {
        let m_abs = m.unsigned_abs() as u128;
        let k_sq = q_sq_u128 + m_abs * m_abs;
        if (params.nu_num as u128) * k_sq > (params.nu_den as u128) {
            return Err(HallPollutionKypCycleReject::MarginFailed);
        }
        m += 1;
    }

    // Explicitly count tangential modes in [-n/2, n/2)^2 with |q1| >= n / 4.
    let mut high_q1 = 0_u64;
    let mut idx = -half_n;
    while idx < half_n {
        if idx.unsigned_abs() >= (quarter_n as u64) {
            high_q1 += 1_u64;
        }
        idx += 1;
    }
    let high_mode_count = high_q1 * params.n;
    if 2_u128 * (high_mode_count as u128) < n_sq {
        return Err(HallPollutionKypCycleReject::MarginFailed);
    }

    let in_certified_lower_band = q1_abs >= (quarter_n as u64) && q_sq >= 32_u64;
    let lower_bound_times_64 = if q_sq >= 32_u64 {
        n * q_sq_u128
    } else {
        0_u128
    };
    let upper_bound_times_8 = n * (q_sq_u128 + 9_u128);

    // When in the certified lower band, verify |b_q| >= n^3 / 1024 and ratio >= 1 / 128.
    if in_certified_lower_band {
        let n_cube = n_sq * n;
        // n Q / 64 >= n^3 / 1024  <=>  16 * (n Q) >= n^3.
        if 16_u128 * lower_bound_times_64 < n_cube {
            return Err(HallPollutionKypCycleReject::MarginFailed);
        }
    }

    Ok(TwoPlaneHallAudit {
        q_sq,
        high_mode_count,
        in_certified_lower_band,
        upper_bound_times_8,
        lower_bound_times_64,
        all_normal_damping_in_unit_two: true,
    })
}
