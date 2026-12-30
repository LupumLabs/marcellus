//! Exact 5-piece piecewise-constant zero-integral `j = 2` compact endpoint repair spline and
//! exact quartic dual `L^1` lower-bound verifier.
//!
//! Eliminates the `+7920 |b| delta^3` compensating bump while beating both the polynomial
//! constant `||r^{(4)}||_inf = 120` and the unique degree-8 zero-integral polynomial `300`.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::{GyroscopicKypPeanoSplineReject, abs_u64};

/// Maximum common denominator allowed for the 4 ordered repair knots `0 < x_1 < x_2 < x_3 < x_4 < 1`.
pub const MAX_REPAIR_KNOT_DEN: u64 = 100;

/// Maximum common denominator allowed for the 5 piecewise-constant fourth-derivative heights.
pub const MAX_REPAIR_HEIGHT_DEN: u64 = 10_000_000_000;

/// Maximum magnitude allowed for each scaled fourth-derivative height numerator `height_num[i]`.
pub const MAX_REPAIR_HEIGHT_NUM: u64 = 10_000_000_000_000;

/// Maximum integer numerator/denominator allowed for claimed primal upper / dual lower bounds.
pub const MAX_REPAIR_BOUND_PARAM: u64 = 1_000_000;

/// Parameters for [`verify_zero_integral_j2_repair_spline`](super::super::verify_zero_integral_j2_repair_spline).
///
/// Specifies 4 strictly ordered rational knots `x_j = knot_num[j] / knot_den`
/// (`0 < knot_num[0] < knot_num[1] < knot_num[2] < knot_num[3] < knot_den`), 5 rational piece
/// heights `h_i = height_num[i] / height_den` for the piecewise-constant fourth derivative `u(t)`
/// on `[0, x_1], [x_1, x_2], [x_2, x_3], [x_3, x_4], [x_4, 1]`, a claimed primal `L^inf` upper
/// bound `primal_ub = primal_ub_num / primal_ub_den`, and a claimed universal dual lower bound
/// `dual_lb = dual_lb_num / dual_lb_den`.
///
/// Independent integer input caps (rejecting with `Domain` if violated):
/// `5 <= knot_den <= MAX_REPAIR_KNOT_DEN`; `0 < knot_num[0] < knot_num[1] < knot_num[2] <
/// knot_num[3] < knot_den`; `1 <= height_den <= MAX_REPAIR_HEIGHT_DEN`;
/// `|height_num[i]| <= MAX_REPAIR_HEIGHT_NUM`; and
/// `1 <= primal_ub_num, primal_ub_den, dual_lb_num, dual_lb_den <= MAX_REPAIR_BOUND_PARAM`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroIntegralRepairParams {
    /// Four strictly increasing knot numerators `0 < k_0 < k_1 < k_2 < k_3 < knot_den`.
    pub knot_num: [u64; 4],
    /// Positive common denominator of the 4 knots (`5..=MAX_REPAIR_KNOT_DEN`).
    pub knot_den: u64,
    /// Five scaled piecewise-constant heights `height_den * h_i` (`|height_num[i]| <= MAX_REPAIR_HEIGHT_NUM`).
    pub height_num: [i64; 5],
    /// Positive common denominator of `height_num` (`1..=MAX_REPAIR_HEIGHT_DEN`).
    pub height_den: u64,
    /// Numerator of claimed primal `L^inf` upper bound `||u||_inf <= primal_ub`.
    pub primal_ub_num: u64,
    /// Denominator of `primal_ub` (`1..=MAX_REPAIR_BOUND_PARAM`).
    pub primal_ub_den: u64,
    /// Numerator of claimed universal dual lower bound `||u||_inf >= dual_lb` via `p_4(t) = prod (t - x_j)`.
    pub dual_lb_num: u64,
    /// Denominator of `dual_lb` (`1..=MAX_REPAIR_BOUND_PARAM`).
    pub dual_lb_den: u64,
}

/// Audit record for [`verify_zero_integral_j2_repair_spline`](super::super::verify_zero_integral_j2_repair_spline).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZeroIntegralRepairAudit {
    /// Certified all five exact moments `int_0^1 t^k u(t) dt == delta_{k, 1}` for `k = 0..=4`,
    /// guaranteeing that the fourth-order lift `r` on the nonnegative half-line `[0, +infty)`
    /// initialized with `r(0) = r'(0) = r'''(0) = 0, r''(0) = 1` satisfies `r^{(k)}(1) = 0`
    /// (`k = 0..3`, compactly supported in `[0, 1]` on `[0, +infty)`) and `int_0^1 r = 0`.
    pub all_five_moments_certified: bool,
    /// Maximum scaled piece height `max_i |height_num[i]|` (over `height_den`).
    pub max_abs_height_num: u64,
    /// Certified exact quartic dual `L^1` lower-bound numerator `60 * knot_den^2 * e_3` (where
    /// `e_3 = sum_{i<j<l} k_i k_j k_l` and `|c_1| / ||p_4||_1 = dual_ratio_num / dual_ratio_den`).
    pub dual_ratio_num: u128,
    /// Exact quartic dual `L^1` denominator `60 * knot_den^5 * ||p_4||_1 > 0`.
    pub dual_ratio_den: u128,
    /// True iff `primal_ub < 120` strictly (beating the degree-7 polynomial repair constant while
    /// eliminating its `+7920 |b| delta^3` compensating bump).
    pub beats_degree7_constant_120: bool,
}

fn eval_p4_antideriv_scaled(p: i128, e1: i128, e2: i128, e3: i128, e4: i128) -> i128 {
    // 60 * d^5 * int_0^{p/d} prod_{j=1}^4 (t - k_j / d) dt
    // = 12 p^5 - 15 e1 p^4 + 20 e2 p^3 - 30 e3 p^2 + 60 e4 p.
    let p2 = p * p;
    let p3 = p2 * p;
    let p4 = p2 * p2;
    let p5 = p4 * p;
    12_i128 * p5 - 15_i128 * e1 * p4 + 20_i128 * e2 * p3 - 30_i128 * e3 * p2 + 60_i128 * e4 * p
}

fn eval_repair_moment_scaled(pts: &[i128; 6], height_num: &[i64; 5], k: u32) -> i128 {
    let mut sum = 0_i128;
    let mut i = 0_usize;
    while i < 5 {
        let mut p_lo = 1_i128;
        let mut p_hi = 1_i128;
        let mut p = 0_u32;
        while p <= k {
            p_lo *= pts[i];
            p_hi *= pts[i + 1];
            p += 1;
        }
        sum += (height_num[i] as i128) * (p_hi - p_lo);
        i += 1;
    }
    sum
}

/// Verify an exact 5-piece piecewise-constant zero-integral `j = 2` compact endpoint repair
/// function `u = r^{(4)}` on 4 ordered rational knots together with the exact quartic dual `L^1`
/// lower bound `|c_1| / ||p_4||_1` valid for every measurable function satisfying the 5 moments
/// `int_0^1 t^k u(t) dt = delta_{k, 1}` (`k = 0..=4`).
///
/// `Ok(audit)` certifies all 5 exact moments, `||u||_inf <= primal_ub`, and
/// `dual_lb <= |c_1| / ||p_4||_1 <= primal_ub`; any failed moment or bound check returns
/// `Err(MarginFailed)`.
pub fn verify_zero_integral_j2_repair_spline(
    params: ZeroIntegralRepairParams,
) -> Result<ZeroIntegralRepairAudit, GyroscopicKypPeanoSplineReject> {
    if params.knot_den < 5
        || params.knot_den > MAX_REPAIR_KNOT_DEN
        || params.knot_num[0] == 0
        || params.knot_num[0] >= params.knot_num[1]
        || params.knot_num[1] >= params.knot_num[2]
        || params.knot_num[2] >= params.knot_num[3]
        || params.knot_num[3] >= params.knot_den
        || params.height_den == 0
        || params.height_den > MAX_REPAIR_HEIGHT_DEN
        || params.primal_ub_num == 0
        || params.primal_ub_den == 0
        || params.primal_ub_num > MAX_REPAIR_BOUND_PARAM
        || params.primal_ub_den > MAX_REPAIR_BOUND_PARAM
        || params.dual_lb_num == 0
        || params.dual_lb_den == 0
        || params.dual_lb_num > MAX_REPAIR_BOUND_PARAM
        || params.dual_lb_den > MAX_REPAIR_BOUND_PARAM
    {
        return Err(GyroscopicKypPeanoSplineReject::Domain);
    }

    let mut max_abs_height_num = 0_u64;
    let mut height_in_cap = true;
    let mut hi = 0_usize;
    while hi < 5 {
        let mag = abs_u64(params.height_num[hi]);
        if mag > MAX_REPAIR_HEIGHT_NUM {
            height_in_cap = false;
        }
        if mag > max_abs_height_num {
            max_abs_height_num = mag;
        }
        hi += 1;
    }
    if !height_in_cap {
        return Err(GyroscopicKypPeanoSplineReject::Domain);
    }

    let d = params.knot_den as i128;
    let pts: [i128; 6] = [
        0,
        params.knot_num[0] as i128,
        params.knot_num[1] as i128,
        params.knot_num[2] as i128,
        params.knot_num[3] as i128,
        d,
    ];

    // 1. Verify all 5 exact moments:
    //    sum_{i=0}^4 h_i * (x_{i+1}^{k+1} - x_i^{k+1}) / (k + 1) == delta_{k, 1} for k = 0..=4.
    //    Cleared by (k + 1) * height_den * d^{k+1}:
    let h_den_i = params.height_den as i128;
    let mut d_pow = 1_i128;
    let mut moments_ok = true;
    let mut k = 0_u32;
    while k < 5 {
        d_pow *= d;
        let sum = eval_repair_moment_scaled(&pts, &params.height_num, k);
        let target = if k == 1 {
            2_i128 * h_den_i * d_pow
        } else {
            0_i128
        };
        if sum != target {
            moments_ok = false;
        }
        k += 1;
    }
    if !moments_ok {
        return Err(GyroscopicKypPeanoSplineReject::MarginFailed);
    }

    // 2. Verify claimed primal L^inf upper bound max_i |h_i| <= primal_ub:
    if (max_abs_height_num as u128) * (params.primal_ub_den as u128)
        > (params.primal_ub_num as u128) * (params.height_den as u128)
    {
        return Err(GyroscopicKypPeanoSplineReject::MarginFailed);
    }

    // 3. Verify exact quartic dual L^1 lower bound from p_4(t) = prod_{j=0}^3 (t - k_j / d):
    let k0 = pts[1];
    let k1 = pts[2];
    let k2 = pts[3];
    let k3 = pts[4];
    let e1 = k0 + k1 + k2 + k3;
    let e2 = k0 * k1 + k0 * k2 + k0 * k3 + k1 * k2 + k1 * k3 + k2 * k3;
    let e3 = k0 * k1 * k2 + k0 * k1 * k3 + k0 * k2 * k3 + k1 * k2 * k3;
    let e4 = k0 * k1 * k2 * k3;

    // Signs of p_4 on [0, x_1], [x_1, x_2], [x_2, x_3], [x_3, x_4], [x_4, 1] are +, -, +, -, +.
    let signs: [i128; 5] = [1, -1, 1, -1, 1];
    let mut l1_scaled = 0_i128;
    let mut segs_positive = true;
    let mut seg = 0_usize;
    while seg < 5 {
        let f_lo = eval_p4_antideriv_scaled(pts[seg], e1, e2, e3, e4);
        let f_hi = eval_p4_antideriv_scaled(pts[seg + 1], e1, e2, e3, e4);
        let piece = signs[seg] * (f_hi - f_lo);
        if piece <= 0 {
            segs_positive = false;
        }
        l1_scaled += piece;
        seg += 1;
    }
    if !segs_positive {
        return Err(GyroscopicKypPeanoSplineReject::MarginFailed);
    }

    let dual_ratio_num = (60_i128 * d * d * e3) as u128;
    let dual_ratio_den = l1_scaled as u128;

    // Require dual_lb <= dual_ratio_num / dual_ratio_den <= primal_ub:
    if (params.dual_lb_num as u128) * dual_ratio_den > (params.dual_lb_den as u128) * dual_ratio_num
    {
        return Err(GyroscopicKypPeanoSplineReject::MarginFailed);
    }
    if dual_ratio_num * (params.primal_ub_den as u128)
        > (params.primal_ub_num as u128) * dual_ratio_den
    {
        return Err(GyroscopicKypPeanoSplineReject::MarginFailed);
    }

    let beats_degree7_constant_120 =
        (params.primal_ub_num as u128) < 120_u128 * (params.primal_ub_den as u128);

    Ok(ZeroIntegralRepairAudit {
        all_five_moments_certified: true,
        max_abs_height_num,
        dual_ratio_num,
        dual_ratio_den,
        beats_degree7_constant_120,
    })
}
