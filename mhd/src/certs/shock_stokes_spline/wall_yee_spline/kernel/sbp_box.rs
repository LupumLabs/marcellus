//! Collocated diagonal-norm SBP conducting-box kernels and universal
//! cohomology-vs-checkerboard cokernel diagnostics.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit
//! `while` loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::WallCertReject;
use crate::exact_limbs::{u256_add, u256_le, u256_mul_u64, u256_mul_u128_exact};

/// Inclusive node-interval cap (`128`) for [`verify_sbp_1d_operator_contract`](super::super::verify_sbp_1d_operator_contract) so exact
/// polynomial-moment and skew-boundary scans stay strictly bounded in `i128`.
pub const MAX_SBP_BOX_INTERVALS: usize = 128;

/// Collocated diagonal-norm 1D SBP family.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SbpBoxOrder {
    /// Second-order interior / first-order boundary SBP 2/1 (`n >= 2`, weights `[1/2, 1, ..., 1/2]`,
    /// exact row `L^1` norm `2`, first-moment norm `1`).
    Sbp21,
    /// Fourth-order interior / second-order boundary SBP 4/2 (`n >= 8`, weights `[17, 59, 43, 49]/48`,
    /// exact row `L^1` cap `59/17`, first-moment cap `42/17`).
    Sbp42,
}

/// Verified contract summary for a 1D collocated diagonal-norm SBP operator on `n + 1` nodes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Sbp1DContractSummary {
    /// Verified SBP order.
    pub order: SbpBoxOrder,
    /// Number of grid intervals `n` (`n + 1` nodes).
    pub intervals: usize,
    /// Exact integer scale of the diagonal quadrature weights `W` (`2` for SBP 2/1, `48` for SBP 4/2).
    pub weight_scale: u64,
    /// Exact integer scale of the skew-boundary product `Q = W D` (`2` for SBP 2/1, `96` for SBP 4/2).
    pub q_scale: u64,
    /// Numerator of the exact max row `L^1` norm `||D||_inf = row_l1_num / row_l1_den`.
    pub row_l1_num: u64,
    /// Denominator of the exact max row `L^1` norm (`1` for SBP 2/1, `17` for SBP 4/2).
    pub row_l1_den: u64,
    /// Numerator of the exact max weighted first-moment row norm `row_m1_num / row_m1_den`.
    pub row_m1_num: u64,
    /// Denominator of the exact max weighted first-moment row norm (`1` for SBP 2/1, `17` for SBP 4/2).
    pub row_m1_den: u64,
    /// Exact 1D cokernel dimension `dim ker(D|_{int}^T) = (n + 1) - (n - 1) = 2`.
    pub cokernel_dim_1d: usize,
    /// Minimum 3D tensor-product pressure checkerboard cokernel dimension `2^3 = 8`.
    pub checkerboard_min_dim_3d: usize,
}

/// Parameters for the polarized `O(h + dt^2)` collocated SBP stability constant check:
/// `(alpha_num / alpha_den) * (L_x + L_y + L_z) + curl_h_max / 2 <= cap`
/// where `alpha = 63 / 17` for `Sbp42` and `alpha = 2 / 1` for `Sbp21`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SbpPolarizedStabilityParams {
    /// Collocated SBP order (`Sbp21` or `Sbp42`).
    pub order: SbpBoxOrder,
    /// Scaled directional drift Lipschitz bounds `(L_x, L_y, L_z)` over common denominator `scale_den`.
    pub drift_lipschitz_num: [u64; 3],
    /// Scaled sup-norm `||curl H||_inf` numerator over `scale_den`.
    pub curl_h_max_num: u64,
    /// Target stability constant cap numerator over `scale_den`.
    pub cap_num: u64,
    /// Positive common denominator `scale_den > 0`.
    pub scale_den: u64,
}

/// Exact integer weight `W_i * weight_scale` for node `i in 0..=n`.
const fn sbp_weight_scaled(order: SbpBoxOrder, n: usize, i: usize) -> i64 {
    let dist = if i <= n - i { i } else { n - i };
    match order {
        SbpBoxOrder::Sbp21 => {
            if dist == 0 {
                1
            } else {
                2
            }
        }
        SbpBoxOrder::Sbp42 => match dist {
            0 => 17,
            1 => 59,
            2 => 43,
            3 => 49,
            _ => 48,
        },
    }
}

/// Exact integer entry `Q_{i,j} * q_scale` where `Q = W D` (`q_scale = 2` for SBP 2/1, `96` for SBP 4/2).
const fn sbp_q_scaled(order: SbpBoxOrder, n: usize, i: usize, j: usize) -> i64 {
    match order {
        SbpBoxOrder::Sbp21 => {
            if i == 0 {
                if j == 0 {
                    -1
                } else if j == 1 {
                    1
                } else {
                    0
                }
            } else if i == n {
                if j == n - 1 {
                    -1
                } else if j == n {
                    1
                } else {
                    0
                }
            } else if j + 1 == i {
                -1
            } else if j == i + 1 {
                1
            } else {
                0
            }
        }
        SbpBoxOrder::Sbp42 => {
            if i <= 3 {
                match (i, j) {
                    (0, 0) => -48,
                    (0, 1) => 59,
                    (0, 2) => -8,
                    (0, 3) => -3,
                    (1, 0) => -59,
                    (1, 2) => 59,
                    (2, 0) => 8,
                    (2, 1) => -59,
                    (2, 3) => 59,
                    (2, 4) => -8,
                    (3, 0) => 3,
                    (3, 2) => -59,
                    (3, 4) => 64,
                    (3, 5) => -8,
                    _ => 0,
                }
            } else if i + 3 >= n {
                let ri = n - i;
                let rj = n - j;
                -sbp_q_scaled(order, n, ri, rj)
            } else if j + 2 == i {
                8
            } else if j + 1 == i {
                -64
            } else if j == i + 1 {
                64
            } else if j == i + 2 {
                -8
            } else {
                0
            }
        }
    }
}

/// Verify the complete 1D collocated diagonal-norm SBP contract (`Sbp21` for `n >= 2` or
/// `Sbp42` for `n >= 8`, up to `MAX_SBP_BOX_INTERVALS`) in exact `i128` without division:
/// 1. Exact SBP skew-boundary identity `Q_{ij} + Q_{ji} == q_scale * ((i==j==n) - (i==j==0))`,
/// 2. Exact polynomial differentiation moments (`deg <= 1` on boundaries / `<= 2` interior for SBP 2/1;
///    `deg <= 2` on boundaries / `<= 4` interior for SBP 4/2) via `sum_j Q_{ij} (j - i)^k == (k==1) * W_i * (q_scale / weight_scale)`,
/// 3. Exact row `L^1` and first-moment norms (`2, 1` for SBP 2/1; `59/17, 42/17` for SBP 4/2),
///    checking both upper-bound validity across all rows and exact attainment by at least one row,
/// 4. Returns the universal cokernel counts `(cokernel_dim_1d = 2, checkerboard_min_dim_3d = 8)`.
pub const fn verify_sbp_1d_operator_contract(
    order: SbpBoxOrder,
    n: usize,
) -> Result<Sbp1DContractSummary, WallCertReject> {
    let min_n: usize = match order {
        SbpBoxOrder::Sbp21 => 2,
        SbpBoxOrder::Sbp42 => 8,
    };
    if n < min_n || n > MAX_SBP_BOX_INTERVALS {
        return Err(WallCertReject::Domain);
    }

    let (weight_scale, q_scale, ratio, row_l1_num, row_l1_den, row_m1_num, row_m1_den): (
        u64,
        u64,
        i128,
        u64,
        u64,
        u64,
        u64,
    ) = match order {
        SbpBoxOrder::Sbp21 => (2, 2, 1, 2, 1, 1, 1),
        SbpBoxOrder::Sbp42 => (48, 96, 2, 59, 17, 42, 17),
    };

    let nodes = n + 1;
    let mut attained_l1 = false;
    let mut attained_m1 = false;
    let mut i = 0_usize;
    while i < nodes {
        let wi = sbp_weight_scaled(order, n, i) as i128;
        let dist = if i <= n - i { i } else { n - i };
        let max_k: usize = match order {
            SbpBoxOrder::Sbp21 => {
                if dist == 0 {
                    1
                } else {
                    2
                }
            }
            SbpBoxOrder::Sbp42 => {
                if dist < 4 {
                    2
                } else {
                    4
                }
            }
        };

        // Check skew-boundary identity and accumulate row L^1 and M^1 numerators.
        let mut row_l1_q = 0_i128;
        let mut row_m1_q = 0_i128;
        let mut j = 0_usize;
        while j < nodes {
            let qij = sbp_q_scaled(order, n, i, j) as i128;
            let qji = sbp_q_scaled(order, n, j, i) as i128;
            let expected_sbp: i128 = if i == j && i == n {
                q_scale as i128
            } else if i == j && i == 0 {
                -(q_scale as i128)
            } else {
                0
            };
            if qij + qji != expected_sbp {
                return Err(WallCertReject::MarginFailed);
            }
            let abs_q = qij.abs();
            row_l1_q += abs_q;
            let shift = if j >= i {
                (j - i) as i128
            } else {
                (i - j) as i128
            };
            row_m1_q += abs_q * shift;
            j += 1;
        }

        // Cross-multiplied exact row norms: (row_l1_q / (ratio * wi)) <= row_l1_num / row_l1_den
        // with exact attainment tracked across rows.
        let l1_lhs = row_l1_q * (row_l1_den as i128);
        let l1_rhs = (row_l1_num as i128) * ratio * wi;
        if l1_lhs > l1_rhs {
            return Err(WallCertReject::MarginFailed);
        }
        if l1_lhs == l1_rhs {
            attained_l1 = true;
        }
        let m1_lhs = row_m1_q * (row_m1_den as i128);
        let m1_rhs = (row_m1_num as i128) * ratio * wi;
        if m1_lhs > m1_rhs {
            return Err(WallCertReject::MarginFailed);
        }
        if m1_lhs == m1_rhs {
            attained_m1 = true;
        }

        // Exact polynomial differentiation moments: sum_j Q_{ij} (j - i)^k == (k==1) * ratio * wi.
        let mut k = 0_usize;
        while k <= max_k {
            let mut sum_m = 0_i128;
            let mut jj = 0_usize;
            while jj < nodes {
                let qij = sbp_q_scaled(order, n, i, jj) as i128;
                if qij != 0 {
                    let diff = (jj as i128) - (i as i128);
                    let mut pow = 1_i128;
                    let mut p = 0_usize;
                    while p < k {
                        pow *= diff;
                        p += 1;
                    }
                    sum_m += qij * pow;
                }
                jj += 1;
            }
            let expected_m = if k == 1 { ratio * wi } else { 0 };
            if sum_m != expected_m {
                return Err(WallCertReject::MarginFailed);
            }
            k += 1;
        }

        i += 1;
    }

    if !attained_l1 || !attained_m1 {
        return Err(WallCertReject::MarginFailed);
    }

    Ok(Sbp1DContractSummary {
        order,
        intervals: n,
        weight_scale,
        q_scale,
        row_l1_num,
        row_l1_den,
        row_m1_num,
        row_m1_den,
        cokernel_dim_1d: 2,
        checkerboard_min_dim_3d: 8,
    })
}

/// Doubled symmetric two-point Maxwell stress flux `2 * T_{ij}(a, c) = a_j c_i + c_j a_i - delta_{ij} (a . c)`.
const fn two_point_maxwell_x2(i: usize, j: usize, a: [i128; 3], c: [i128; 3]) -> i128 {
    let diag = if i == j {
        a[0] * c[0] + a[1] * c[1] + a[2] * c[2]
    } else {
        0
    };
    a[j] * c[i] + c[j] * a[i] - diag
}

/// Verify the exact pointwise two-point Maxwell stress identity on collocated SBP boxes
/// (valid on arbitrary stretched tensor-product grids):
/// `f_i + b_i * div_b == sum_{j=0}^2 (2 * T_{ij}(b, d_j b))` for `i = 0, 1, 2`.
///
/// Inputs `b`, `dx`, `dy`, `dz` must satisfy `|entry| <= 2^50` so all products fit in `i128`.
pub const fn verify_sbp_two_point_maxwell_pointwise(
    b: [i64; 3],
    dx: [i64; 3],
    dy: [i64; 3],
    dz: [i64; 3],
) -> Result<[i128; 3], WallCertReject> {
    let cap = 1_i64 << 50;
    let mut k = 0_usize;
    while k < 3 {
        if b[k] < -cap
            || b[k] > cap
            || dx[k] < -cap
            || dx[k] > cap
            || dy[k] < -cap
            || dy[k] > cap
            || dz[k] < -cap
            || dz[k] > cap
        {
            return Err(WallCertReject::Domain);
        }
        k += 1;
    }

    let bv = [b[0] as i128, b[1] as i128, b[2] as i128];
    let db = [
        [dx[0] as i128, dx[1] as i128, dx[2] as i128],
        [dy[0] as i128, dy[1] as i128, dy[2] as i128],
        [dz[0] as i128, dz[1] as i128, dz[2] as i128],
    ];

    let j_curl = [
        db[1][2] - db[2][1],
        db[2][0] - db[0][2],
        db[0][1] - db[1][0],
    ];
    let div_b = db[0][0] + db[1][1] + db[2][2];
    let lorentz = [
        j_curl[1] * bv[2] - j_curl[2] * bv[1],
        j_curl[2] * bv[0] - j_curl[0] * bv[2],
        j_curl[0] * bv[1] - j_curl[1] * bv[0],
    ];

    let mut out = [0_i128; 3];
    let mut i = 0_usize;
    while i < 3 {
        let lhs = lorentz[i] + bv[i] * div_b;
        let rhs = two_point_maxwell_x2(i, 0, bv, db[0])
            + two_point_maxwell_x2(i, 1, bv, db[1])
            + two_point_maxwell_x2(i, 2, bv, db[2]);
        if lhs != rhs {
            return Err(WallCertReject::MarginFailed);
        }
        out[i] = lhs;
        i += 1;
    }

    Ok(out)
}

/// Verify the conducting-wall normal-only traction identity on a wall perpendicular to
/// `wall_axis in 0..3`: requires `b[wall_axis] == 0`, verifies both tangential diagonal fluxes
/// `2 * T_{i, wall_axis}(b, b) == 0` (`i != wall_axis`), and returns the exact doubled normal
/// pressure `2 * T_{wall_axis, wall_axis}(b, b) = -(|b_t|^2)`.
pub const fn verify_sbp_normal_only_wall_traction(
    b: [i64; 3],
    wall_axis: usize,
) -> Result<i128, WallCertReject> {
    if wall_axis >= 3 {
        return Err(WallCertReject::Domain);
    }
    let cap = 1_i64 << 50;
    let mut k = 0_usize;
    while k < 3 {
        if b[k] < -cap || b[k] > cap {
            return Err(WallCertReject::Domain);
        }
        k += 1;
    }
    if b[wall_axis] != 0 {
        return Err(WallCertReject::DivergenceFailed);
    }
    let bv = [b[0] as i128, b[1] as i128, b[2] as i128];
    let mut i = 0_usize;
    while i < 3 {
        if i != wall_axis && two_point_maxwell_x2(i, wall_axis, bv, bv) != 0 {
            return Err(WallCertReject::MarginFailed);
        }
        i += 1;
    }
    Ok(two_point_maxwell_x2(wall_axis, wall_axis, bv, bv))
}

/// Verify the polarized `O(h + dt^2)` collocated SBP stability constant bound in exact `U256`:
/// - `Sbp42`: `(63 / 17) * (L_x + L_y + L_z) + curl_h_max / 2 <= cap`
///   (`126 * (L_x + L_y + L_z) + 17 * curl_h_max <= 34 * cap`),
/// - `Sbp21`: `2 * (L_x + L_y + L_z) + curl_h_max / 2 <= cap`
///   (`4 * (L_x + L_y + L_z) + curl_h_max <= 2 * cap`).
pub const fn verify_sbp_polarized_stability_constant(
    params: SbpPolarizedStabilityParams,
) -> Result<(), WallCertReject> {
    if params.scale_den == 0 {
        return Err(WallCertReject::Domain);
    }
    let sum_l = (params.drift_lipschitz_num[0] as u128)
        + (params.drift_lipschitz_num[1] as u128)
        + (params.drift_lipschitz_num[2] as u128);
    let (c_l, c_h, c_cap): (u64, u64, u64) = match params.order {
        SbpBoxOrder::Sbp21 => (4, 1, 2),
        SbpBoxOrder::Sbp42 => (126, 17, 34),
    };
    let lhs_l = u256_mul_u128_exact(sum_l, c_l as u128);
    let Some(lhs_h) = u256_mul_u64([params.curl_h_max_num, 0, 0, 0], c_h) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(lhs) = u256_add(lhs_l, lhs_h) else {
        return Err(WallCertReject::Overflow);
    };
    let Some(rhs) = u256_mul_u64([params.cap_num, 0, 0, 0], c_cap) else {
        return Err(WallCertReject::Overflow);
    };
    if !u256_le(lhs, rhs) {
        return Err(WallCertReject::MarginFailed);
    }
    Ok(())
}
