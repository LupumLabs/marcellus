//! Fixed-storage 125-cell / 300-face conducting-box circulation verifier and division-free `U256`
//! cubic interval exclusion verifier for universal `inf_{C^1} R(w) > 10`.
//!
//! `core`-only, zero heap allocations, explicit `while` loops, zero closures, zero `?`, zero
//! floats, and zero 128-bit division.

use super::StokesFortinSplineReject;
use crate::exact_limbs::{u256_lt, u256_mul_u128_exact};

/// Maximum rational parameter accepted by [`verify_spline_cubic_interval_exclusion`](super::super::verify_spline_cubic_interval_exclusion).
pub const MAX_SPLINE_INTERVAL_PARAM: u64 = 1_000_000_000;

/// Parameters for [`verify_conducting_box_circulation`](super::super::verify_conducting_box_circulation).
///
/// Uses the canonical 125-cell (`5 x 5 x 5`, `index(c0, c1, c2) = 25 c0 + 5 c1 + c2`), 300-face
/// interior conducting-box ordering: `axis in 0..3`, then lexicographic `(c0, c1, c2) in (0..5)^3`
/// skipping `c[axis] == 4`, with flow directed from `c` to `c + e_axis`.
///
/// Domain requirements: every entry of `flow`, `x_weights`, and `interior_m` lies in `{-1, 0, 1}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConductingBoxFlowParams {
    /// 300 signed unit-capacity face fluxes in `{-1, 0, 1}`.
    pub flow: [i8; 300],
    /// Four `x`-layer weights `a[0..4]` in `{-1, 0, 1}` (for `flow2*`, `[-1, 1, 1, -1]`).
    pub x_weights: [i8; 4],
    /// `3 x 3` interior transverse sign matrix `M[c1 - 1][c2 - 1]` in `{-1, 0, 1}`.
    pub interior_m: [[i8; 3]; 3],
}

/// Audit record for [`verify_conducting_box_circulation`](super::super::verify_conducting_box_circulation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConductingBoxFlowAudit {
    /// Number of nonzero interior face fluxes out of 300.
    pub nonzero_faces: u16,
    /// Maximum absolute face flux across all 300 faces (`<= 1`).
    pub max_abs_capacity: u8,
    /// Exact contraction `sum_{i=0}^3 x_weights[i] * (4 * phi_i)` in the `(1, x, x^2, F)` basis.
    pub x_basis_contraction: [i8; 4],
    /// Exact `(1, y, w(y)) x (1, z, w(z))` bilinear coefficient matrix of `16 * H(y, z)` induced by
    /// `interior_m` against `4 * psi = [[2, -2, -1], [2, 0, 2], [0, 2, -1]]`.
    pub h_basis_matrix_times_16: [[i16; 3]; 3],
}

fn contract_h_entry(m: &[[i8; 3]; 3], p: usize, q: usize) -> i16 {
    let psi4: [[i16; 3]; 3] = [[2, -2, -1], [2, 0, 2], [0, 2, -1]];
    let mut acc = 0_i16;
    let mut a = 0_usize;
    while a < 3 {
        let mut b = 0_usize;
        while b < 3 {
            acc += (m[a][b] as i16) * psi4[a][p] * psi4[b][q];
            b += 1;
        }
        a += 1;
    }
    acc
}

/// Verify an exact 125-cell / 300-face zero-divergence unit-capacity conducting-box circulation
/// and compute its exact width-4 `(4 * phi, 4 * psi)` basis contractions.
///
/// Certifies all four canonical circulations (`flow2`, `flow2*00`, `flow2*22`, `flow2**+`)
/// using fixed stack storage (`[i8; 125]` divergence counters, intermediate `|div| <= 6`).
pub fn verify_conducting_box_circulation(
    params: &ConductingBoxFlowParams,
) -> Result<ConductingBoxFlowAudit, StokesFortinSplineReject> {
    let mut domain_bad = false;
    let mut i = 0_usize;
    while i < 4 {
        if params.x_weights[i] < -1 || params.x_weights[i] > 1 {
            domain_bad = true;
        }
        i += 1;
    }
    let mut r = 0_usize;
    while r < 3 {
        let mut c = 0_usize;
        while c < 3 {
            if params.interior_m[r][c] < -1 || params.interior_m[r][c] > 1 {
                domain_bad = true;
            }
            c += 1;
        }
        r += 1;
    }
    if domain_bad {
        return Err(StokesFortinSplineReject::Domain);
    }

    let mut div = [0_i8; 125];
    let mut edge_idx = 0_usize;
    let mut nonzero_faces = 0_u16;
    let mut max_abs_capacity = 0_u8;
    let mut interior_mismatch = false;

    let mut axis = 0_usize;
    let mut c0 = 0_usize;
    let mut c1 = 0_usize;
    let mut c2 = 0_usize;
    let mut step = 0_usize;
    while step < 375 {
        let at_upper = (axis == 0 && c0 == 4) || (axis == 1 && c1 == 4) || (axis == 2 && c2 == 4);
        if !at_upper {
            let f = params.flow[edge_idx];
            if f < -1 || f > 1 {
                domain_bad = true;
            } else {
                let abs_f: u8 = if f < 0 { (-f) as u8 } else { f as u8 };
                if abs_f > max_abs_capacity {
                    max_abs_capacity = abs_f;
                }
                if f != 0 {
                    nonzero_faces += 1;
                }
                let u = 25 * c0 + 5 * c1 + c2;
                let v = if axis == 0 {
                    u + 25
                } else if axis == 1 {
                    u + 5
                } else {
                    u + 1
                };
                div[u] -= f;
                div[v] += f;
                if axis == 0 && c1 >= 1 && c1 <= 3 && c2 >= 1 && c2 <= 3 {
                    let expected = params.x_weights[c0] * params.interior_m[c1 - 1][c2 - 1];
                    if f != expected {
                        interior_mismatch = true;
                    }
                }
            }
            edge_idx += 1;
        }
        c2 += 1;
        if c2 == 5 {
            c2 = 0;
            c1 += 1;
            if c1 == 5 {
                c1 = 0;
                c0 += 1;
                if c0 == 5 {
                    c0 = 0;
                    axis += 1;
                }
            }
        }
        step += 1;
    }

    if domain_bad || edge_idx != 300 {
        return Err(StokesFortinSplineReject::Domain);
    }
    if interior_mismatch {
        return Err(StokesFortinSplineReject::MarginFailed);
    }

    let mut cell = 0_usize;
    let mut div_nonzero = false;
    while cell < 125 {
        if div[cell] != 0 {
            div_nonzero = true;
        }
        cell += 1;
    }
    if div_nonzero {
        return Err(StokesFortinSplineReject::MarginFailed);
    }

    // Exact coefficients of 4 * phi in (1, x, x^2, F):
    let phi4: [[i8; 4]; 4] = [[0, -2, 1, 1], [4, 0, -1, -3], [0, 2, -1, 3], [0, 0, 1, -1]];
    let mut x_basis_contraction = [0_i8; 4];
    let mut j = 0_usize;
    while j < 4 {
        let mut acc = 0_i8;
        let mut k = 0_usize;
        while k < 4 {
            acc += params.x_weights[k] * phi4[k][j];
            k += 1;
        }
        x_basis_contraction[j] = acc;
        j += 1;
    }

    // Exact coefficients of 4 * psi in (1, t, w):
    // psi_0 = (2 - 2 t - w) / 4, psi_1 = (2 + 2 w) / 4, psi_2 = (2 t - w) / 4.
    let mut h_basis_matrix_times_16 = [[0_i16; 3]; 3];
    let mut p = 0_usize;
    while p < 3 {
        let mut q = 0_usize;
        while q < 3 {
            h_basis_matrix_times_16[p][q] = contract_h_entry(&params.interior_m, p, q);
            q += 1;
        }
        p += 1;
    }

    Ok(ConductingBoxFlowAudit {
        nonzero_faces,
        max_abs_capacity,
        x_basis_contraction,
        h_basis_matrix_times_16,
    })
}

/// Parameters for [`verify_spline_cubic_interval_exclusion`](super::super::verify_spline_cubic_interval_exclusion).
///
/// Encodes a positive peak-height interval `[w_lo, w_hi] = [w_lo_num / w_den, w_hi_num / w_den]`
/// with `1 < w_lo <= w_hi <= 10` (`w_den < w_lo_num <= w_hi_num <= 10 * w_den`) and a certified
/// positive lower bound `lb = lb_num / lb_den > 0` on the normalized boundary-layer area integral
/// `(1 / n) sum_{i=0}^{n-1} (t_i + s_i) / (2 W^2)` so that any admissible `C^1` profile with
/// peak `W in [w_lo, w_hi]` must satisfy `1 <= W - 2 * lb * W^3`.
///
/// Independent integer caps (rejecting with `Domain` if violated):
/// `1 <= w_den, lb_num, lb_den <= MAX_SPLINE_INTERVAL_PARAM` and
/// `w_den < w_lo_num <= w_hi_num <= 10 * w_den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SplineIntervalExclusionParams {
    /// Lower endpoint numerator `w_lo_num` (`w_den < w_lo_num <= w_hi_num`).
    pub w_lo_num: u64,
    /// Upper endpoint numerator `w_hi_num` (`w_lo_num <= w_hi_num <= 10 * w_den`).
    pub w_hi_num: u64,
    /// Positive common denominator `w_den` (`1..=MAX_SPLINE_INTERVAL_PARAM`).
    pub w_den: u64,
    /// Positive lower-bound numerator `lb_num` (`1..=MAX_SPLINE_INTERVAL_PARAM`).
    pub lb_num: u64,
    /// Positive lower-bound denominator `lb_den` (`1..=MAX_SPLINE_INTERVAL_PARAM`).
    pub lb_den: u64,
}

/// Audit record for [`verify_spline_cubic_interval_exclusion`](super::super::verify_spline_cubic_interval_exclusion).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SplineIntervalExclusionAudit {
    /// True iff the interval-box criterion `w_hi - 2 * lb * w_lo^3 < 1` holds strictly.
    pub interval_box_excluded: bool,
    /// True iff the exact cubic maximum on `[w_lo, w_hi]` satisfies
    /// `max_{W in [w_lo, w_hi]} (W - 2 * lb * W^3) < 1` (either monotone decreasing at `w_lo`,
    /// monotone increasing at `w_hi`, or global peak `2 < 27 * lb`).
    pub calculus_extremum_excluded: bool,
    /// True iff `6 * lb * w_lo^2 >= 1` (`g'(W) <= 0` across `[w_lo, w_hi]`).
    pub decreasing_on_interval: bool,
    /// True iff `6 * lb * w_hi^2 <= 1` (`g'(W) >= 0` across `[w_lo, w_hi]`).
    pub increasing_on_interval: bool,
    /// True iff `2 < 27 * lb`, excluding EVERY `W > 0` unconditionally.
    pub global_peak_below_one: bool,
}

/// Exact division-free `U256` check of `w_hi / w_den - 2 * (lb_num / lb_den) * (w_lo / w_den)^3 < 1`,
/// i.e. `(w_hi - w_den) * w_den^2 * lb_den < 2 * lb_num * w_lo^3`.
fn cubic_box_lt_one(w_lo: u128, w_hi: u128, w_den: u128, lb_num: u128, lb_den: u128) -> bool {
    let lhs_a = (w_hi - w_den) * lb_den;
    let lhs_b = w_den * w_den;
    let lhs = u256_mul_u128_exact(lhs_a, lhs_b);

    let rhs_a = 2_u128 * lb_num * w_lo;
    let rhs_b = w_lo * w_lo;
    let rhs = u256_mul_u128_exact(rhs_a, rhs_b);

    u256_lt(lhs, rhs)
}

/// Verify the cubic exclusion inequality `W - 2 * lb * W^3 < 1` uniformly over every
/// peak height `W in [w_lo, w_hi]` using exact division-free `U256` arithmetic.
///
/// `Ok(audit)` guarantees that NO `W in [w_lo, w_hi]` can satisfy `1 <= W - 2 * lb * W^3`.
/// Returns `Err(MarginFailed)` if neither the interval-box nor the exact calculus extremum
/// criterion certifies exclusion.
pub fn verify_spline_cubic_interval_exclusion(
    params: SplineIntervalExclusionParams,
) -> Result<SplineIntervalExclusionAudit, StokesFortinSplineReject> {
    if params.w_den == 0
        || params.w_den > MAX_SPLINE_INTERVAL_PARAM
        || params.lb_num == 0
        || params.lb_num > MAX_SPLINE_INTERVAL_PARAM
        || params.lb_den == 0
        || params.lb_den > MAX_SPLINE_INTERVAL_PARAM
        || params.w_lo_num <= params.w_den
        || params.w_lo_num > params.w_hi_num
    {
        return Err(StokesFortinSplineReject::Domain);
    }
    let w_den = params.w_den as u128;
    let w_lo = params.w_lo_num as u128;
    let w_hi = params.w_hi_num as u128;
    if w_hi > 10_u128 * w_den {
        return Err(StokesFortinSplineReject::Domain);
    }
    let lb_num = params.lb_num as u128;
    let lb_den = params.lb_den as u128;

    // 1. Direct interval-box check: w_hi - 2 * lb * w_lo^3 < 1.
    //    Fits comfortably in u128 inputs to u256_mul_u128_exact since w_hi <= 10^10, lb_den <= 10^9:
    //    (w_hi - w_den) * lb_den <= 9 * 10^18, w_den^2 <= 10^18, 2 * lb_num * w_lo <= 2 * 10^19, w_lo^2 <= 10^20.
    let interval_box_excluded = cubic_box_lt_one(w_lo, w_hi, w_den, lb_num, lb_den);

    // 2. Exact calculus extremum on [w_lo, w_hi]:
    //    g'(W) = 1 - 6 * lb * W^2.
    //    decreasing_on_interval <=> 6 * lb_num * w_lo^2 >= lb_den * w_den^2.
    //    increasing_on_interval <=> 6 * lb_num * w_hi^2 <= lb_den * w_den^2.
    let six_lb_wlo2 = u256_mul_u128_exact(6_u128 * lb_num, w_lo * w_lo);
    let six_lb_whi2 = u256_mul_u128_exact(6_u128 * lb_num, w_hi * w_hi);
    let lb_den_wden2 = u256_mul_u128_exact(lb_den, w_den * w_den);

    let decreasing_on_interval = !u256_lt(six_lb_wlo2, lb_den_wden2);
    let increasing_on_interval = !u256_lt(lb_den_wden2, six_lb_whi2);
    let global_peak_below_one = 2_u128 * lb_den < 27_u128 * lb_num;

    let lo_lt_one = cubic_box_lt_one(w_lo, w_lo, w_den, lb_num, lb_den);
    let hi_lt_one = cubic_box_lt_one(w_hi, w_hi, w_den, lb_num, lb_den);

    let calculus_extremum_excluded = global_peak_below_one
        || (decreasing_on_interval && lo_lt_one)
        || (increasing_on_interval && hi_lt_one);

    if !interval_box_excluded && !calculus_extremum_excluded {
        return Err(StokesFortinSplineReject::MarginFailed);
    }

    Ok(SplineIntervalExclusionAudit {
        interval_box_excluded,
        calculus_extremum_excluded,
        decreasing_on_interval,
        increasing_on_interval,
        global_peak_below_one,
    })
}
