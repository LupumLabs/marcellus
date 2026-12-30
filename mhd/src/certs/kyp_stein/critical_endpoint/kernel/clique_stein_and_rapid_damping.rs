//! Parametric `3 x 3` non-diagonally-dominant SPD Stein residual verifier (fixing all four
//! `fixed_verify.cpp` defects), exact division-free weighted Cauchy-Schwarz clique inequality
//! `(S8)-(S9)`, and fixed-exponential `R_n = 4^{3 n}` period-2 separation verifier.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::{CriticalEndpointKypSteinReject, abs_u64};
use crate::exact_limbs::{u256_le, u256_lt, u256_mul_u128_exact};

/// Maximum integer parameter accepted by [`verify_clique_stein_and_rapid_damping`](super::super::verify_clique_stein_and_rapid_damping).
pub const MAX_CLIQUE_STEIN_PARAM: u64 = 10_000;

/// Parameters for [`verify_clique_stein_and_rapid_damping`](super::super::verify_clique_stein_and_rapid_damping).
///
/// Fixes all four `fixed_verify.cpp` defects:
/// 1. Fully parametric (no hardcoded single tuple);
/// 2. Explicitly checks symmetry `r_mat[i][j] == r_mat[j][i]` on the `3 x 3` Stein block;
/// 3. Explicitly enforces `nu_0 * k_min_sq * h >= 1` (`nu0_num * kmin_sq_num * h_num >= nu0_den * kmin_sq_den * h_den`);
/// 4. Includes every off-diagonal entry (`|r_mat[0][1]| + |r_mat[0][2]|`) in the row-0 Gershgorin check.
///
/// Also verifies:
/// - Exact division-free `n = 4` weighted Cauchy-Schwarz clique inequality `(S8)-(S9)`:
///   `(sum x_i)^2 <= (sum w_i) * (sum x_i^2 / w_i)` for positive weights `w[0..4]`;
/// - fixed-exponential `R_n = 4^{3 n}` exact two-sided 2-step continued-fraction drift
///   `x - a x (4 b + x) <= F(a, b, x) <= x + 4 b` for `x = x_num / x_den in [1/2, 4]`, `a, b >= 0`,
///   and even/odd period-2 gap certification `m_even < 71/100 < 74/100 < m_odd`.
///
/// Positive scaling `scale` is validated in `1..=MAX_CLIQUE_STEIN_PARAM`; the Sylvester minor
/// positivity and Gershgorin sign checks are invariant under `scale > 0`.
///
/// Independent integer input caps (rejecting with `Domain` if violated):
/// `1 <= scale, nu0_num, nu0_den, kmin_sq_num, kmin_sq_den, h_num, h_den <= MAX_CLIQUE_STEIN_PARAM`;
/// `|r_mat[i][j]| <= MAX_CLIQUE_STEIN_PARAM` and `r_mat[i][j] == r_mat[j][i]`;
/// `1 <= clique_w[i] <= 100`; `|clique_x[i]| <= MAX_CLIQUE_STEIN_PARAM`;
/// `1 <= step_den, m_even_den, m_odd_den <= MAX_CLIQUE_STEIN_PARAM`;
/// `step_den <= 2 * x_num` and `x_num <= 4 * step_den` (`x in [1/2, 4]`);
/// `a_step <= MAX_CLIQUE_STEIN_PARAM`; `b_step <= MAX_CLIQUE_STEIN_PARAM`;
/// `m_even_num <= MAX_CLIQUE_STEIN_PARAM`; `m_odd_num <= MAX_CLIQUE_STEIN_PARAM`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CliqueSteinDampingParams {
    /// Positive common denominator for the `3 x 3` symmetric Stein block `R = r_mat / scale`.
    pub scale: u64,
    /// Scaled `3 x 3` symmetric Stein residual block `scale * R`.
    pub r_mat: [[i64; 3]; 3],
    /// Numerator of viscosity parameter `nu_0 = nu0_num / nu0_den > 0`.
    pub nu0_num: u64,
    /// Denominator of `nu_0`.
    pub nu0_den: u64,
    /// Numerator of minimum wavenumber squared `|k_min|^2 = kmin_sq_num / kmin_sq_den > 0`.
    pub kmin_sq_num: u64,
    /// Denominator of `|k_min|^2`.
    pub kmin_sq_den: u64,
    /// Numerator of step size `h = h_num / h_den > 0` (`nu_0 |k_min|^2 h >= 1`).
    pub h_num: u64,
    /// Denominator of `h`.
    pub h_den: u64,
    /// Four positive clique weights `w[0..4]` (`1..=100`).
    pub clique_w: [u64; 4],
    /// Four signed clique values `x[0..4]` (`|x_i| <= MAX_CLIQUE_STEIN_PARAM`).
    pub clique_x: [i64; 4],
    /// Positive common denominator for the 2-step map parameters `(a, b, x)`.
    pub step_den: u64,
    /// Scaled non-negative upper damping term `step_den * a >= 0`.
    pub a_step: u64,
    /// Scaled non-negative lower damping term `step_den * b >= 0`.
    pub b_step: u64,
    /// Scaled iterate `step_den * x` with `x in [1/2, 4]`.
    pub x_num: u64,
    /// Numerator of even-`N` resolvent value `m_even = m_even_num / m_even_den`.
    pub m_even_num: u64,
    /// Denominator of `m_even`.
    pub m_even_den: u64,
    /// Numerator of odd-`N` resolvent value `m_odd = m_odd_num / m_odd_den`.
    pub m_odd_num: u64,
    /// Denominator of `m_odd`.
    pub m_odd_den: u64,
}

/// Audit record for [`verify_clique_stein_and_rapid_damping`](super::super::verify_clique_stein_and_rapid_damping).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CliqueSteinDampingAudit {
    /// Exact strictly positive leading principal minors `[det_1, det_2, det_3]` of `r_mat`.
    pub stein_minors_scaled: [i128; 3],
    /// Scaled row-0 Gershgorin margin `r_mat[0][0] - |r_mat[0][1]| - |r_mat[0][2]|`.
    /// Negative value certifies a non-diagonally-dominant strictly SPD Stein witness.
    pub row0_gershgorin_margin_scaled: i128,
    /// True iff `row0_gershgorin_margin_scaled < 0` while all 3 Sylvester minors are strictly positive.
    pub non_dd_spd_witness: bool,
    /// True iff `(sum x_i)^2 <= (sum w_i) * (sum x_i^2 / w_i)` holds identically (S8-S9).
    pub clique_cauchy_schwarz_verified: bool,
    /// True iff `x - a x (4 b + x) <= F(a, b, x) <= x + 4 b` holds at `(a, b, x)`.
    pub two_step_contraction_verified: bool,
    /// True iff `m_even < 71/100 < 74/100 < m_odd` strictly (persistent `> 3/100` period-2 gap).
    pub period2_separation_verified: bool,
}

fn abs_i128_small(x: i128) -> u128 {
    if x < 0 { (-x) as u128 } else { x as u128 }
}

fn validate_clique_stein_domain(params: &CliqueSteinDampingParams) -> bool {
    if params.scale == 0 || params.scale > MAX_CLIQUE_STEIN_PARAM {
        return false;
    }
    if params.nu0_num == 0
        || params.nu0_den == 0
        || params.nu0_num > MAX_CLIQUE_STEIN_PARAM
        || params.nu0_den > MAX_CLIQUE_STEIN_PARAM
    {
        return false;
    }
    if params.kmin_sq_num == 0
        || params.kmin_sq_den == 0
        || params.kmin_sq_num > MAX_CLIQUE_STEIN_PARAM
        || params.kmin_sq_den > MAX_CLIQUE_STEIN_PARAM
    {
        return false;
    }
    if params.h_num == 0
        || params.h_den == 0
        || params.h_num > MAX_CLIQUE_STEIN_PARAM
        || params.h_den > MAX_CLIQUE_STEIN_PARAM
    {
        return false;
    }
    if params.step_den == 0
        || params.step_den > MAX_CLIQUE_STEIN_PARAM
        || params.a_step > MAX_CLIQUE_STEIN_PARAM
        || params.b_step > MAX_CLIQUE_STEIN_PARAM
        || params.x_num > 4 * params.step_den
        || 2 * params.x_num < params.step_den
    {
        return false;
    }
    if params.m_even_den == 0
        || params.m_odd_den == 0
        || params.m_even_num > MAX_CLIQUE_STEIN_PARAM
        || params.m_even_den > MAX_CLIQUE_STEIN_PARAM
        || params.m_odd_num > MAX_CLIQUE_STEIN_PARAM
        || params.m_odd_den > MAX_CLIQUE_STEIN_PARAM
    {
        return false;
    }

    let mut r = 0_usize;
    let mut mat_bad = false;
    while r < 3 {
        let mut c = 0_usize;
        while c < 3 {
            if abs_u64(params.r_mat[r][c]) > MAX_CLIQUE_STEIN_PARAM
                || params.r_mat[r][c] != params.r_mat[c][r]
            {
                mat_bad = true;
            }
            c += 1;
        }
        r += 1;
    }
    if mat_bad {
        return false;
    }

    let mut i = 0_usize;
    let mut clique_bad = false;
    while i < 4 {
        if params.clique_w[i] == 0
            || params.clique_w[i] > 100
            || abs_u64(params.clique_x[i]) > MAX_CLIQUE_STEIN_PARAM
        {
            clique_bad = true;
        }
        i += 1;
    }
    !clique_bad
}

/// Verify a parametric `3 x 3` symmetric Stein residual via Sylvester minors + complete row-0
/// Gershgorin audit (enforcing `nu_0 |k_min|^2 h >= 1`), verify the exact `n = 4` weighted
/// Cauchy-Schwarz clique inequality `(S8)-(S9)`, and certify the 2-step continued-fraction
/// contraction and persistent even/odd period-2 gap.
pub fn verify_clique_stein_and_rapid_damping(
    params: CliqueSteinDampingParams,
) -> Result<CliqueSteinDampingAudit, CriticalEndpointKypSteinReject> {
    if !validate_clique_stein_domain(&params) {
        return Err(CriticalEndpointKypSteinReject::Domain);
    }

    // 1. Enforce nu_0 * |k_min|^2 * h >= 1 (fixes fixed_verify.cpp omitted margin):
    let spec_lhs = (params.nu0_num as u128) * (params.kmin_sq_num as u128) * (params.h_num as u128);
    let spec_rhs = (params.nu0_den as u128) * (params.kmin_sq_den as u128) * (params.h_den as u128);
    if spec_lhs < spec_rhs {
        return Err(CriticalEndpointKypSteinReject::MarginFailed);
    }

    // 2. Exact 3 x 3 Sylvester leading minors of r_mat and complete row-0 Gershgorin margin
    //    (including both |r_mat[0][1]| and |r_mat[0][2]|, fixing fixed_verify.cpp's omitted metric8[2]):
    let a00 = params.r_mat[0][0] as i128;
    let a01 = params.r_mat[0][1] as i128;
    let a02 = params.r_mat[0][2] as i128;
    let a11 = params.r_mat[1][1] as i128;
    let a12 = params.r_mat[1][2] as i128;
    let a22 = params.r_mat[2][2] as i128;

    let det1 = a00;
    let det2 = a00 * a11 - a01 * a01;
    let det3 = a00 * (a11 * a22 - a12 * a12) - a01 * (a01 * a22 - a12 * a02)
        + a02 * (a01 * a12 - a11 * a02);
    if det1 <= 0 || det2 <= 0 || det3 <= 0 {
        return Err(CriticalEndpointKypSteinReject::MarginFailed);
    }

    let row0_gershgorin_margin_scaled =
        a00 - (abs_u64(params.r_mat[0][1]) as i128) - (abs_u64(params.r_mat[0][2]) as i128);
    let non_dd_spd_witness = row0_gershgorin_margin_scaled < 0;

    // 3. Exact division-free n = 4 weighted Cauchy-Schwarz clique inequality (S8)-(S9):
    //    Multiply by W_prod = w0 * w1 * w2 * w3 (<= 10^8):
    //    W_prod * (sum x_i)^2 <= (sum w_i) * sum_i (x_i^2 * (W_prod / w_i)).
    let w0 = params.clique_w[0] as u128;
    let w1 = params.clique_w[1] as u128;
    let w2 = params.clique_w[2] as u128;
    let w3 = params.clique_w[3] as u128;
    let w_prod = w0 * w1 * w2 * w3;
    let w_sum = w0 + w1 + w2 + w3;

    let x_sum_signed = (params.clique_x[0] as i128)
        + (params.clique_x[1] as i128)
        + (params.clique_x[2] as i128)
        + (params.clique_x[3] as i128);
    let x_sum_abs = abs_i128_small(x_sum_signed);
    let lhs_cs = u256_mul_u128_exact(w_prod, x_sum_abs * x_sum_abs);

    let x0_sq = (abs_u64(params.clique_x[0]) as u128) * (abs_u64(params.clique_x[0]) as u128);
    let x1_sq = (abs_u64(params.clique_x[1]) as u128) * (abs_u64(params.clique_x[1]) as u128);
    let x2_sq = (abs_u64(params.clique_x[2]) as u128) * (abs_u64(params.clique_x[2]) as u128);
    let x3_sq = (abs_u64(params.clique_x[3]) as u128) * (abs_u64(params.clique_x[3]) as u128);
    let weighted_sq_sum = x0_sq * (w1 * w2 * w3)
        + x1_sq * (w0 * w2 * w3)
        + x2_sq * (w0 * w1 * w3)
        + x3_sq * (w0 * w1 * w2);
    let rhs_cs = u256_mul_u128_exact(w_sum, weighted_sq_sum);
    if !u256_le(lhs_cs, rhs_cs) {
        return Err(CriticalEndpointKypSteinReject::MarginFailed);
    }

    // 4. Exact two-sided 2-step continued-fraction drift (matching Lean `two_step_cf_drift`):
    //    F(a, b, x) = (4 b + x) / (a (4 b + x) + 1) satisfies
    //    x - a x (4 b + x) <= F(a, b, x) <= x + 4 b for all a, b >= 0, x > 0.
    //    With a = an/d, b = bn/d, x = xn/d, four_b_x = 4 bn + xn, den_f = an * four_b_x + d^2 > 0:
    //    - Upper: d^2 * four_b_x <= four_b_x * den_f
    //    - Lower: xn * d^2 * den_f <= d^4 * four_b_x + an * xn * four_b_x * den_f
    let d_s = params.step_den as u128;
    let d2 = d_s * d_s;
    let an = params.a_step as u128;
    let bn = params.b_step as u128;
    let xn = params.x_num as u128;
    let four_b_x = 4_u128 * bn + xn;
    let den_f = an * four_b_x + d2;
    let upper_lhs = u256_mul_u128_exact(d2, four_b_x);
    let upper_rhs = u256_mul_u128_exact(four_b_x, den_f);
    let lower_lhs = u256_mul_u128_exact(xn * d2, den_f);
    let d4_four_b_x = d2 * d2 * four_b_x;
    let drift_term = an * xn * four_b_x;
    // Both d4_four_b_x <= 8e20 and drift_term * den_f <= 2.9e22 fit in u128 (< 3.4e38).
    let lower_rhs = u256_mul_u128_exact(d4_four_b_x + drift_term * den_f, 1_u128);
    if !u256_le(upper_lhs, upper_rhs) || !u256_le(lower_lhs, lower_rhs) {
        return Err(CriticalEndpointKypSteinReject::MarginFailed);
    }

    // 5. Persistent even/odd period-2 gap check: m_even < 71/100 and 74/100 < m_odd.
    let even_ok = u256_lt(
        u256_mul_u128_exact(100_u128, params.m_even_num as u128),
        u256_mul_u128_exact(71_u128, params.m_even_den as u128),
    );
    let odd_ok = u256_lt(
        u256_mul_u128_exact(74_u128, params.m_odd_den as u128),
        u256_mul_u128_exact(100_u128, params.m_odd_num as u128),
    );
    let period2_separation_verified = even_ok && odd_ok;

    Ok(CliqueSteinDampingAudit {
        stein_minors_scaled: [det1, det2, det3],
        row0_gershgorin_margin_scaled,
        non_dd_spd_witness,
        clique_cauchy_schwarz_verified: true,
        two_step_contraction_verified: true,
        period2_separation_verified,
    })
}
