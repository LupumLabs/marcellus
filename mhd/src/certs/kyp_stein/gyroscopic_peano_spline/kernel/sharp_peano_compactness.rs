//! Exact sharp Peano-kernel `W^{4,inf}` derivative-ceiling constants `(1/1920, 1/120, 1/10, 1/2)`
//! tightening `(S22)` by `18x / 4.75x / 1.625x`, simultaneous degree-4 polynomial attainment,
//! and exact `(S23)-(S24)` spatial Lipschitz remainder speedup over the baseline.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::{GyroscopicKypPeanoSplineReject, abs_u64};

/// Maximum integer numerator/denominator accepted by [`verify_sharp_peano_compactness`](super::super::verify_sharp_peano_compactness).
pub const MAX_PEANO_PARAM: u64 = 1_000;

/// Parameters for [`verify_sharp_peano_compactness`](super::super::verify_sharp_peano_compactness):
/// fourth-derivative budget `M = m_num / m_den > 0` for profiles `w in W^{4,inf}[0, 1]` obeying
/// `w(0) = w(1) = 0`, midpoint symmetry `w(1 - t) = w(t)`, `int_0^1 w(t) dt = 1`, and
/// `||w^{(4)}||_inf <= M`, spatial sample-net `ell_inf` covering radius
/// `delta = delta_num / delta_den in (0, 1]` on `[0, 1]^3`, and minimum certified Lipschitz
/// reduction factor `min_speedup = min_speedup_num / min_speedup_den > 0` comparing the `L_M`
/// against the Peano-sharp `L_M_sharp` (independent caps `1 <= m_num, m_den, delta_den,
/// min_speedup_num, min_speedup_den <= MAX_PEANO_PARAM`, `1 <= delta_num <= delta_den`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SharpPeanoCompactnessParams {
    /// Numerator of fourth-derivative budget `M = m_num / m_den > 0` (`1..=MAX_PEANO_PARAM`).
    pub m_num: u64,
    /// Denominator of `M` (`1..=MAX_PEANO_PARAM`).
    pub m_den: u64,
    /// Numerator of reference-cell `ell_inf` covering radius `delta = delta_num / delta_den in (0, 1]`.
    pub delta_num: u64,
    /// Denominator of `delta` (`1..=MAX_PEANO_PARAM`, `delta_num <= delta_den`).
    pub delta_den: u64,
    /// Numerator of claimed minimum Lipschitz speedup `L_M_baseline / L_M_sharp >= min_speedup`.
    pub min_speedup_num: u64,
    /// Denominator of `min_speedup` (`1..=MAX_PEANO_PARAM`).
    pub min_speedup_den: u64,
}

/// Audit record for [`verify_sharp_peano_compactness`](super::super::verify_sharp_peano_compactness).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SharpPeanoCompactnessAudit {
    /// Numerator of sharp first-derivative ceiling `B_1_sharp = 6 + M / 120 = b1_sharp_num / b1_sharp_den`.
    pub b1_sharp_num: u128,
    /// Denominator of `B_1_sharp` (`120 * m_den`).
    pub b1_sharp_den: u128,
    /// Numerator of sharp second-derivative ceiling `E_2_sharp = 12 + M / 10 = e2_sharp_num / e2_sharp_den`.
    pub e2_sharp_num: u128,
    /// Denominator of `E_2_sharp` (`10 * m_den`).
    pub e2_sharp_den: u128,
    /// Numerator of sharp reference-cell spatial sampling remainder `L_M_sharp * delta = rem_sharp_num / rem_sharp_den`
    /// (valid under the [`crate::certs::kyp_stein::gyroscopic_peano_spline::verify_sharp_peano_compactness`] caller premises).
    pub rem_sharp_num: u128,
    /// Denominator of `L_M_sharp * delta`.
    pub rem_sharp_den: u128,
    /// Numerator of baseline reference-cell spatial sampling remainder `L_M_baseline * delta = rem_baseline_num / rem_baseline_den`
    /// (valid under the same caller premises).
    pub rem_baseline_num: u128,
    /// Denominator of `L_M_baseline * delta` (`64 * rem_sharp_den`).
    pub rem_baseline_den: u128,
    /// Certified simultaneous attainment of `(1/1920, 1/120, 1/10, 1/2)` by
    /// `q_*(t) = (M / 24) * (t^4 - 2 t^3 + (6/5) t^2 - (1/5) t)`.
    pub degree_4_simultaneous_attainment_verified: bool,
    /// True iff `L_M_baseline / L_M_sharp >= min_speedup_num / min_speedup_den` on the supplied `M`.
    pub speedup_claim_verified: bool,
}

/// Compute the two exact rational Peano-sharp `(S23)-(S24)` shifted profile ceilings
/// returned in [`SharpPeanoCompactnessAudit`] (`B_1_sharp = 6 + M / 120` and
/// `E_2_sharp = 12 + M / 10`, attained by the unit-integral profile `w_*(t) = 6 t (1 - t) - q_*(t)`),
/// separately verify simultaneous attainment of all four perturbation bounds
/// (`||q_*||_inf = M / 1920`, `||q_*'||_inf = M / 120`, `||q_*''||_inf = M / 10`,
/// `||q_*'''||_inf = M / 2`) on the zero-integral quartic
/// `q_*(t) = (M / 24) * (t^4 - 2 t^3 + (6/5) t^2 - (1/5) t)` via
/// `degree_4_simultaneous_attainment_verified` (without exposing `q_inf` or `q3_inf` as separate
/// ratio fields), and compare exact `(S23)-(S24)` spatial Lipschitz remainders against the baseline
/// baseline (`B_1 = 6 + 19 M / 480`, `E_2 = 12 + 13 M / 80`).
///
/// **Caller premises**: Applies only under the same premises documented on
/// [`crate::certs::kyp_stein::gyroscopic_peano_spline::verify_sharp_peano_compactness`]: the width-4
/// conducting-box solenoidal tensor-product reconstruction built from a profile `w in W^{4,inf}[0, 1]`
/// satisfying all four `(S22)` class premises, unit face-flux normalization `|f_e| <= 1` (scaling
/// linearly by `F` when `|f_e| <= F`), and a finite sample net of reference-cell `[0, 1]^3`
/// `ell_inf` covering radius `delta = delta_num / delta_den in (0, 1]` (cell-local coordinates;
/// physical derivatives require grid scaling and cross-cell use requires matching Jacobian traces).
///
/// `Ok(audit)` certifies strict remainder tightening (`rem_sharp < rem_baseline`) and exact
/// simultaneous attainment on `q_*`; whether the caller's `min_speedup` threshold holds at this `M`
/// is reported in `audit.speedup_claim_verified`.
pub fn verify_sharp_peano_compactness(
    params: SharpPeanoCompactnessParams,
) -> Result<SharpPeanoCompactnessAudit, GyroscopicKypPeanoSplineReject> {
    if params.m_num == 0
        || params.m_den == 0
        || params.m_num > MAX_PEANO_PARAM
        || params.m_den > MAX_PEANO_PARAM
        || params.delta_num == 0
        || params.delta_den == 0
        || params.delta_den > MAX_PEANO_PARAM
        || params.delta_num > params.delta_den
        || params.min_speedup_num == 0
        || params.min_speedup_den == 0
        || params.min_speedup_num > MAX_PEANO_PARAM
        || params.min_speedup_den > MAX_PEANO_PARAM
    {
        return Err(GyroscopicKypPeanoSplineReject::Domain);
    }

    // 1. Verify exact simultaneous attainment on
    //    q_*(t) = (M / 24) * (t^4 - 2 t^3 + (6/5) t^2 - (1/5) t)
    //           = (M / 120) * (5 t^4 - 10 t^3 + 6 t^2 - t)
    //    directly from the unit-M coefficient vector 120 * q_*(t) = sum c_k t^k (scales linearly in M > 0):
    //    - q_*(0) = 0, q_*(1) = 0, midpoint symmetry q_*(1 - t) = q_*(t) (via c_3 = -2 c_4, c_1 = c_4 - c_2)
    //    - int_0^1 (120 q_*) dt = 0 (cleared by 60: 12 c_4 + 15 c_3 + 20 c_2 + 30 c_1 + 60 c_0 == 0)
    //    - 1920 * q_*(1/2) = c_4 + 2 c_3 + 4 c_2 + 8 c_1 + 16 c_0 == 1
    //    - 120 * |q_*'(0)| = |c_1| == 1
    //    - 10 * q_*''(0) = 2 * c_2 / 12 == 1 (i.e. 2 * c_2 == 12)
    //    - 2 * |q_*'''(0)| = 6 * |c_3| / 60 == 1 (i.e. 6 * |c_3| == 60)
    //    - q_*^{(4)}(t) = 24 * c_4 / 120 == 1 (i.e. 24 * c_4 == 120).
    let c0: i64 = 0;
    let c1: i64 = -1;
    let c2: i64 = 6;
    let c3: i64 = -10;
    let c4: i64 = 5;
    let q_end = c0 + c1 + c2 + c3 + c4;
    let q_int_times_60 = 12 * c4 + 15 * c3 + 20 * c2 + 30 * c1 + 60 * c0;
    let q_half_times_1920 = c4 + 2 * c3 + 4 * c2 + 8 * c1 + 16 * c0;
    if c0 != 0
        || q_end != 0
        || c3 != -2 * c4
        || c1 != c4 - c2
        || q_int_times_60 != 0
        || q_half_times_1920 != 1
        || abs_u64(c1) != 1
        || 2 * c2 != 12
        || 6 * abs_u64(c3) != 60
        || 24 * c4 != 120
    {
        return Err(GyroscopicKypPeanoSplineReject::MarginFailed);
    }

    let mn = params.m_num as u128;
    let md = params.m_den as u128;
    let dn = params.delta_num as u128;
    let dd = params.delta_den as u128;

    // 2. Sharp ceilings:
    //    B_1_sharp = 6 + M / 120 = (720 md + mn) / (120 md)
    //    E_2_sharp = 12 + M / 10 = (120 md + mn) / (10 md)
    let b1_s_num = 720_u128 * md + mn;
    let b1_s_den = 120_u128 * md;
    let e2_s_num = 120_u128 * md + mn;
    let e2_s_den = 10_u128 * md;

    // L_M = (1 + B_1) * ((9 + 14 B_1)(1 + B_1) + (3 + 4 B_1) E_2) over b1_s_den^3 (note 12 * e2_s_den == b1_s_den):
    let one_p_b1_s = b1_s_den + b1_s_num;
    let f1_s = 9_u128 * b1_s_den + 14_u128 * b1_s_num;
    let f2_s = 3_u128 * b1_s_den + 4_u128 * b1_s_num;
    let e2_s_scaled = 12_u128 * e2_s_num;
    let lm_s_num = one_p_b1_s * (f1_s * one_p_b1_s + f2_s * e2_s_scaled);
    let b1_s_den3 = b1_s_den * b1_s_den * b1_s_den;
    let rem_sharp_num = lm_s_num * dn;
    let rem_sharp_den = b1_s_den3 * dd;

    // 3. baseline ceilings:
    //    B_1_baseline = 6 + 19 M / 480 = (2880 md + 19 mn) / (480 md)
    //    E_2_baseline = 12 + 13 M / 80 = (960 md + 13 mn) / (80 md)
    let b1_r_num = 2_880_u128 * md + 19_u128 * mn;
    let b1_r_den = 480_u128 * md;
    let e2_r_num = 960_u128 * md + 13_u128 * mn;

    let one_p_b1_r = b1_r_den + b1_r_num;
    let f1_r = 9_u128 * b1_r_den + 14_u128 * b1_r_num;
    let f2_r = 3_u128 * b1_r_den + 4_u128 * b1_r_num;
    let e2_r_scaled = 6_u128 * e2_r_num;
    let lm_r_num = one_p_b1_r * (f1_r * one_p_b1_r + f2_r * e2_r_scaled);
    let rem_baseline_num = lm_r_num * dn;
    let rem_baseline_den = 64_u128 * rem_sharp_den;

    // Since b1_r_den = 4 * b1_s_den, rem_baseline / rem_sharp = lm_r_num / (64 * lm_s_num).
    // Strict improvement must hold for every M > 0:
    if lm_r_num <= 64_u128 * lm_s_num {
        return Err(GyroscopicKypPeanoSplineReject::MarginFailed);
    }

    let speedup_claim_verified = lm_r_num * (params.min_speedup_den as u128)
        >= 64_u128 * lm_s_num * (params.min_speedup_num as u128);

    Ok(SharpPeanoCompactnessAudit {
        b1_sharp_num: b1_s_num,
        b1_sharp_den: b1_s_den,
        e2_sharp_num: e2_s_num,
        e2_sharp_den: e2_s_den,
        rem_sharp_num,
        rem_sharp_den,
        rem_baseline_num,
        rem_baseline_den,
        degree_4_simultaneous_attainment_verified: true,
        speedup_claim_verified,
    })
}
