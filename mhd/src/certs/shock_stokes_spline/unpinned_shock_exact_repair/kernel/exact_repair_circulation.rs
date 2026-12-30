//! Exact sextic endpoint-repair root isolation (`9 C^6 - 54 C^5 - 63 C^4 + 36 C^3 - 9 C^2 - 6 C - 1`),
//! exact 300-face 125-cell conducting-box circulation verification defeating the quartic
//! two-pattern spline witness (`1_431_896_709 / 134_217_728 > 10`), and exact 5-cell bulk/wall
//! `F_3` extraction.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::UnpinnedShockRepairReject;
use crate::exact_limbs::{
    U512, u256_lt, u256_mul_u128_exact, u512_add, u512_from_u64, u512_lt, u512_mul_u64,
};

/// Inclusive numerator cap (`10^18`) for exact `U512` sextic endpoint-repair root brackets
/// (accommodates the 16-digit isolating interval `69300993432242463 / 10^16`.. `69300993432242464 / 10^16`).
pub const MAX_SEXTIC_NUM: u64 = 1_000_000_000_000_000_000;

/// Inclusive denominator cap (`10^16`) for exact `U512` sextic endpoint-repair root brackets.
pub const MAX_SEXTIC_DEN: u64 = 10_000_000_000_000_000;

/// Exact integer denominator `2^30 = 1_073_741_824` used for exact quartic-witness evaluation
/// at local coordinates `(1/4, 3/4, 3/4)` inside the central cell `(2, 2, 2)` of a 5-cell
/// conducting-box face array.
pub const QUARTIC_EVAL_SCALE_2_30: u64 = 1_073_741_824;

/// the complete 300-face integer conducting-box circulation (`12` interior `5 x 5` planes:
/// `x = 1..4` indexed by `(y, z)`, `y = 1..4` indexed by `(x, z)`, `z = 1..4` indexed by `(x, y)`),
/// with `246` nonzero entries in `{-1, 1}`, exact zero divergence in all `125` cells, and exact
/// zero exterior boundary flux.
pub const CANONICAL_300FACE_PLANES: [[[i8; 5]; 5]; 12] = [
    // x plane 1
    [
        [1, -1, 1, -1, -1],
        [-1, 1, -1, 1, 1],
        [-1, -1, 1, -1, 0],
        [1, 1, -1, -1, 1],
        [0, 0, 1, 1, -1],
    ],
    // x plane 2
    [
        [-1, 0, 1, -1, -1],
        [1, -1, 1, -1, 0],
        [-1, 1, -1, 1, 1],
        [0, -1, 1, 1, 0],
        [0, 1, 1, -1, -1],
    ],
    // x plane 3
    [
        [1, -1, 0, 0, -1],
        [0, 1, -1, -1, 1],
        [-1, -1, 1, 1, 0],
        [0, -1, 1, 1, 1],
        [-1, 1, 1, -1, -1],
    ],
    // x plane 4
    [
        [1, 0, -1, -1, 1],
        [0, -1, 1, 1, 0],
        [-1, 1, -1, -1, 1],
        [-1, 1, -1, -1, 1],
        [0, 1, 1, 0, -1],
    ],
    // y plane 1
    [
        [-1, 1, 0, 0, 1],
        [1, -1, 1, 1, -1],
        [-1, 1, -1, -1, 1],
        [-1, 1, 1, -1, -1],
        [1, -1, 0, -1, 1],
    ],
    // y plane 2
    [
        [-1, 0, 1, 1, -1],
        [0, -1, 1, 1, 1],
        [-1, -1, 1, 1, -1],
        [0, 1, -1, -1, -1],
        [1, -1, 1, 0, 0],
    ],
    // y plane 3
    [
        [1, 1, 0, 0, 0],
        [-1, -1, 1, 1, -1],
        [0, -1, 1, -1, 1],
        [-1, 1, 1, -1, -1],
        [1, -1, 1, -1, 0],
    ],
    // y plane 4
    [
        [1, 0, 1, -1, 0],
        [1, -1, 0, 0, -1],
        [-1, 1, -1, 1, -1],
        [1, -1, 1, 1, 0],
        [1, -1, -1, -1, 1],
    ],
    // z plane 1
    [
        [0, 1, -1, -1, 1],
        [1, -1, 1, -1, 1],
        [-1, 1, -1, 1, 0],
        [1, -1, 1, -1, 0],
        [0, 0, -1, -1, 1],
    ],
    // z plane 2
    [
        [0, 1, -1, -1, 1],
        [1, 1, -1, 1, -1],
        [-1, 1, 1, -1, 1],
        [-1, 1, -1, -1, -1],
        [1, -1, 0, 0, 1],
    ],
    // z plane 3
    [
        [-1, 1, -1, -1, 1],
        [0, -1, 1, 0, -1],
        [1, 1, -1, 1, 0],
        [-1, 1, -1, 1, 0],
        [0, -1, -1, 1, 1],
    ],
    // z plane 4
    [
        [0, -1, 1, 1, -1],
        [-1, 1, -1, -1, 1],
        [1, -1, 1, -1, 1],
        [1, -1, 1, 1, 0],
        [0, -1, -1, 0, 0],
    ],
];

/// Parameters for [`verify_sextic_endpoint_repair_bracket`](super::super::verify_sextic_endpoint_repair_bracket):
/// rational interval `[lo, hi]` (`6 <= lo < hi`) isolating the unique positive root `C_*` of
/// `P(C) = 9 C^6 - 54 C^5 - 63 C^4 + 36 C^3 - 9 C^2 - 6 C - 1 = 0`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SexticRepairBracketParams {
    /// Lower endpoint numerator (`lo_num <= MAX_SEXTIC_NUM`, `lo_num >= 6 * lo_den`).
    pub lo_num: u64,
    /// Positive lower endpoint denominator (`1 <= lo_den <= MAX_SEXTIC_DEN`).
    pub lo_den: u64,
    /// Upper endpoint numerator (`hi_num <= MAX_SEXTIC_NUM`, `lo < hi`).
    pub hi_num: u64,
    /// Positive upper endpoint denominator (`1 <= hi_den <= MAX_SEXTIC_DEN`).
    pub hi_den: u64,
}

/// Verified root-isolation summary returned by [`verify_sextic_endpoint_repair_bracket`](super::super::verify_sextic_endpoint_repair_bracket).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SexticRepairBracketAudit {
    /// True iff `lo > 693 / 100` and `hi < 694 / 100` (inside the standard `6.93..6.94` window).
    pub inside_693_to_694_window: bool,
    /// True iff `hi - lo <= 1 / 10^15` (15-digit or finer isolation).
    pub width_at_most_1e_minus_15: bool,
}

/// Audit summary returned by [`verify_5cell_conducting_box_circulation`](super::super::verify_5cell_conducting_box_circulation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConductingBoxCirculationAudit {
    /// Number of nonzero interior face entries out of `300`.
    pub nonzero_face_count: u32,
    /// Exact numerator of `partial_x B_x(1/4, 3/4, 3/4)` over `QUARTIC_EVAL_SCALE_2_30 = 2^30`.
    pub dx_scaled_2_30: i64,
    /// Exact numerator of `partial_y B_x(1/4, 3/4, 3/4)` over `2^30`.
    pub dy_scaled_2_30: i64,
    /// Exact numerator of `partial_z B_x(1/4, 3/4, 3/4)` over `2^30`.
    pub dz_scaled_2_30: i64,
    /// Exact `|dx| + |dy| + |dz|` scaled by `2^30`.
    pub abs_row_sum_scaled_2_30: u64,
    /// True iff the exact `L^1` Jacobian row sum at `(1/4, 3/4, 3/4)` strictly exceeds `10`.
    pub exceeds_ten_at_dyadic_point: bool,
}

/// Audit summary returned by [`verify_300face_circulation_and_f3_extraction`](super::super::verify_300face_circulation_and_f3_extraction).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct F3ExtractionAudit {
    /// Full 300-face circulation audit on `CANONICAL_300FACE_PLANES`.
    pub circulation: ConductingBoxCirculationAudit,
    /// True iff both 5-cell `F_3` extraction circulations (`h = (-1, 1, -1, 1, 0)` on bulk cell
    /// `(2, 2, 2)` over `y in 1..=3, z in 1..=3`, and `h = (1, -1, 1, -1, 0)` on `(y = 0, z = 0)`
    /// boundary wall cell `(2, 0, 0)` over the one-sided tangential stencil `y in 0..=2, z in 0..=2`)
    /// have exact unit cap, exact zero divergence on all `125` cells, and exact local tangential
    /// stencil `(1, -1, 1)` across all `4 x 3 x 3` stencil faces. Under any partition-of-unity
    /// tensor-product spline basis, that stencil reconstructs `B_x = 1 - 2 * psi_1(y)` (`-w(y)`
    /// for the symmetric bulk basis `psi_1^{bulk} = (1 + w) / 2`, and `1 - 2 * psi_1^{wall}(y)`
    /// for the one-sided wall basis, where `B_x(0) = 1 + 4 p_0`).
    pub bulk_and_wall_f3_extraction_verified: bool,
}

fn u512_pow_u64(base: u64, exp: u32) -> Result<U512, UnpinnedShockRepairReject> {
    let mut acc = u512_from_u64(1);
    let mut i = 0_u32;
    while i < exp {
        acc = match u512_mul_u64(acc, base) {
            Some(v) => v,
            None => return Err(UnpinnedShockRepairReject::Overflow),
        };
        i += 1;
    }
    Ok(acc)
}

fn u512_term(
    coeff: u64,
    n: u64,
    n_exp: u32,
    d: u64,
    d_exp: u32,
) -> Result<U512, UnpinnedShockRepairReject> {
    let mut acc = u512_from_u64(coeff);
    let mut i = 0_u32;
    while i < n_exp {
        acc = match u512_mul_u64(acc, n) {
            Some(v) => v,
            None => return Err(UnpinnedShockRepairReject::Overflow),
        };
        i += 1;
    }
    let mut j = 0_u32;
    while j < d_exp {
        acc = match u512_mul_u64(acc, d) {
            Some(v) => v,
            None => return Err(UnpinnedShockRepairReject::Overflow),
        };
        j += 1;
    }
    Ok(acc)
}

/// Evaluate the sign of `d^6 * P(n / d)` for
/// `P(C) = 9 C^6 - 54 C^5 - 63 C^4 + 36 C^3 - 9 C^2 - 6 C - 1`
/// in exact `U512` arithmetic (`-1` if `< 0`, `0` if `== 0`, `1` if `> 0`).
fn sextic_sign_u512(n: u64, d: u64) -> Result<i8, UnpinnedShockRepairReject> {
    // Positive terms: 9 n^6 + 36 n^3 d^3.
    let p6 = match u512_term(9, n, 6, d, 0) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let p3 = match u512_term(36, n, 3, d, 3) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let pos = match u512_add(p6, p3) {
        Some(v) => v,
        None => return Err(UnpinnedShockRepairReject::Overflow),
    };

    // Negative terms: 54 n^5 d + 63 n^4 d^2 + 9 n^2 d^4 + 6 n d^5 + d^6.
    let n5 = match u512_term(54, n, 5, d, 1) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let n4 = match u512_term(63, n, 4, d, 2) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let n2 = match u512_term(9, n, 2, d, 4) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let n1 = match u512_term(6, n, 1, d, 5) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let n0 = match u512_pow_u64(d, 6) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    let neg01 = match u512_add(n5, n4) {
        Some(v) => v,
        None => return Err(UnpinnedShockRepairReject::Overflow),
    };
    let neg012 = match u512_add(neg01, n2) {
        Some(v) => v,
        None => return Err(UnpinnedShockRepairReject::Overflow),
    };
    let neg0123 = match u512_add(neg012, n1) {
        Some(v) => v,
        None => return Err(UnpinnedShockRepairReject::Overflow),
    };
    let neg = match u512_add(neg0123, n0) {
        Some(v) => v,
        None => return Err(UnpinnedShockRepairReject::Overflow),
    };

    if u512_lt(pos, neg) {
        Ok(-1)
    } else if u512_lt(neg, pos) {
        Ok(1)
    } else {
        Ok(0)
    }
}

/// Verify an exact rational isolating bracket `[lo, hi]` (`6 <= lo < hi`) for the unique positive
/// root `C_*` of `P(C) = 9 C^6 - 54 C^5 - 63 C^4 + 36 C^3 - 9 C^2 - 6 C - 1 = 0`, checking `P(lo) < 0 < P(hi)` in exact `U512` arithmetic. Global uniqueness (`P < 0` on
/// `[0, 6]` and strict monotonicity on `[6, +infinity)`) is established separately in Lean 4; see
/// also [`crate::certs::shock_stokes_spline::unpinned_shock_exact_repair::verify_sextic_endpoint_repair_bracket`].
pub fn verify_sextic_endpoint_repair_bracket(
    params: SexticRepairBracketParams,
) -> Result<SexticRepairBracketAudit, UnpinnedShockRepairReject> {
    if params.lo_den == 0
        || params.hi_den == 0
        || params.lo_den > MAX_SEXTIC_DEN
        || params.hi_den > MAX_SEXTIC_DEN
        || params.lo_num > MAX_SEXTIC_NUM
        || params.hi_num > MAX_SEXTIC_NUM
    {
        return Err(UnpinnedShockRepairReject::Domain);
    }

    // Require 6 <= lo < hi so P is strictly increasing on [lo, hi] (and < 0 on [0, 6]).
    let lo_n = params.lo_num as u128;
    let lo_d = params.lo_den as u128;
    let hi_n = params.hi_num as u128;
    let hi_d = params.hi_den as u128;
    if lo_n < 6_u128 * lo_d {
        return Err(UnpinnedShockRepairReject::Domain);
    }
    let lo_cross = lo_n * hi_d;
    let hi_cross = hi_n * lo_d;
    if lo_cross >= hi_cross {
        return Err(UnpinnedShockRepairReject::Domain);
    }

    let s_lo = match sextic_sign_u512(params.lo_num, params.lo_den) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let s_hi = match sextic_sign_u512(params.hi_num, params.hi_den) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if s_lo >= 0 || s_hi <= 0 {
        return Err(UnpinnedShockRepairReject::MarginFailed);
    }

    let inside_693_to_694_window =
        100_u128 * lo_n > 693_u128 * lo_d && 100_u128 * hi_n < 694_u128 * hi_d;

    // hi - lo <= 1 / 10^15 <=> 10^15 * (hi_n * lo_d - lo_n * hi_d) <= lo_d * hi_d.
    let diff = hi_cross - lo_cross;
    let lhs_w = u256_mul_u128_exact(1_000_000_000_000_000_u128, diff);
    let rhs_w = u256_mul_u128_exact(lo_d, hi_d);
    let width_at_most_1e_minus_15 = !u256_lt(rhs_w, lhs_w);

    Ok(SexticRepairBracketAudit {
        inside_693_to_694_window,
        width_at_most_1e_minus_15,
    })
}

fn face_val(planes: &[[[i8; 5]; 5]; 12], axis: usize, x: usize, y: usize, z: usize) -> i8 {
    let q = if axis == 0 {
        x
    } else if axis == 1 {
        y
    } else {
        z
    };
    if q == 0 || q == 5 {
        return 0;
    }
    if axis == 0 {
        planes[q - 1][y][z]
    } else if axis == 1 {
        planes[4 + q - 1][x][z]
    } else {
        planes[8 + q - 1][x][y]
    }
}

/// Verify any 5-cell conducting-box interior face array `planes` (`300` entries in `{-1, 0, 1}`,
/// exterior normal faces implicitly `0`): enforces unit cap `|f| <= 1`, exact zero discrete
/// divergence in all `125` cells, and evaluates the quartic relaxed witness at local
/// coordinates `(1/4, 3/4, 3/4)` inside the central cell `(2, 2, 2)` (using its `4 x 3 x 3`
/// interior x-face stencil `planes[0..4][1..4][1..4]`) over `2^30`.
pub fn verify_5cell_conducting_box_circulation(
    planes: &[[[i8; 5]; 5]; 12],
) -> Result<ConductingBoxCirculationAudit, UnpinnedShockRepairReject> {
    let mut nonzero_face_count: u32 = 0;
    let mut p = 0_usize;
    while p < 12 {
        let mut r = 0_usize;
        while r < 5 {
            let mut c = 0_usize;
            while c < 5 {
                let v = planes[p][r][c];
                if v != -1 && v != 0 && v != 1 {
                    return Err(UnpinnedShockRepairReject::Domain);
                }
                if v != 0 {
                    nonzero_face_count += 1;
                }
                c += 1;
            }
            r += 1;
        }
        p += 1;
    }

    // Verify exact zero divergence on all 5 x 5 x 5 = 125 cells.
    let mut x = 0_usize;
    while x < 5 {
        let mut y = 0_usize;
        while y < 5 {
            let mut z = 0_usize;
            while z < 5 {
                let div: i32 = (face_val(planes, 0, x + 1, y, z) as i32
                    - face_val(planes, 0, x, y, z) as i32)
                    + (face_val(planes, 1, x, y + 1, z) as i32
                        - face_val(planes, 1, x, y, z) as i32)
                    + (face_val(planes, 2, x, y, z + 1) as i32
                        - face_val(planes, 2, x, y, z) as i32);
                if div != 0 {
                    return Err(UnpinnedShockRepairReject::IdentityFailed);
                }
                z += 1;
            }
            y += 1;
        }
        x += 1;
    }

    // Exact quartic relaxed witness basis values at (1/4, 3/4, 3/4):
    // phi(1/4)   * 4096 = [-297, 3579, 901, -87]
    // phi'(1/4)  * 1024 = [-99, -983, 1239, -157]
    // psi(3/4)   * 1024 = [-157, 1082, 99]
    // psi'(3/4)  * 64   = [23, -110, 87]
    let px: [i64; 4] = [-297, 3579, 901, -87];
    let dpx: [i64; 4] = [-99, -983, 1239, -157];
    let py: [i64; 3] = [-157, 1082, 99];
    let dpy: [i64; 3] = [23, -110, 87];

    let mut dx_sum: i64 = 0;
    let mut dy_sum: i64 = 0;
    let mut dz_sum: i64 = 0;
    let mut i = 0_usize;
    while i < 4 {
        let mut j = 0_usize;
        while j < 3 {
            let mut k = 0_usize;
            while k < 3 {
                let f = planes[i][j + 1][k + 1] as i64;
                dx_sum += f * dpx[i] * py[j] * py[k];
                dy_sum += f * px[i] * dpy[j] * py[k];
                dz_sum += f * px[i] * py[j] * dpy[k];
                k += 1;
            }
            j += 1;
        }
        i += 1;
    }

    // dx_sum is already scaled by 1024^3 = 2^30; dy_sum and dz_sum by 4096 * 64 * 1024 = 2^28.
    let dx_scaled = dx_sum;
    let dy_scaled = dy_sum * 4;
    let dz_scaled = dz_sum * 4;
    let abs_row_sum =
        dx_scaled.unsigned_abs() + dy_scaled.unsigned_abs() + dz_scaled.unsigned_abs();
    let exceeds_ten = abs_row_sum > 10_u64 * QUARTIC_EVAL_SCALE_2_30;

    Ok(ConductingBoxCirculationAudit {
        nonzero_face_count,
        dx_scaled_2_30: dx_scaled,
        dy_scaled_2_30: dy_scaled,
        dz_scaled_2_30: dz_scaled,
        abs_row_sum_scaled_2_30: abs_row_sum,
        exceeds_ten_at_dyadic_point: exceeds_ten,
    })
}

pub(crate) fn build_planar_f3_planes(h: [i8; 5]) -> [[[i8; 5]; 5]; 12] {
    let mut planes: [[[i8; 5]; 5]; 12] = [[[0; 5]; 5]; 12];
    let mut q = 1_usize;
    while q <= 4 {
        let mut y = 0_usize;
        while y < 5 {
            let mut z = 0_usize;
            while z < 5 {
                planes[q - 1][y][z] = h[y];
                z += 1;
            }
            y += 1;
        }
        q += 1;
    }
    let mut y = 1_usize;
    let mut cum: i8 = 0;
    while y <= 4 {
        cum += h[y - 1];
        let mut z = 0_usize;
        while z < 5 {
            // x = 0 column: -cum; x = 4 column: +cum.
            planes[4 + y - 1][0][z] = -cum;
            planes[4 + y - 1][4][z] = cum;
            z += 1;
        }
        y += 1;
    }
    planes
}

pub(crate) fn verify_planar_f3_stencil(
    planes: &[[[i8; 5]; 5]; 12],
    y_start: usize,
    z_start: usize,
) -> bool {
    if y_start > 2 || z_start > 2 {
        return false;
    }
    // Verify unit cap and exact zero divergence in all 125 cells.
    if verify_5cell_conducting_box_circulation(planes).is_err() {
        return false;
    }

    // Verify full 4 x 3 x 3 local target cell tangential coefficients equal (1, -1, 1)
    // across all x_plane = 1..=4, y in y_start..y_start+3, z in z_start..z_start+3.
    let expected: [i8; 3] = [1, -1, 1];
    let mut xi = 0_usize;
    while xi < 4 {
        let mut yj = 0_usize;
        while yj < 3 {
            let mut zk = 0_usize;
            while zk < 3 {
                if planes[xi][y_start + yj][z_start + zk] != expected[yj] {
                    return false;
                }
                zk += 1;
            }
            yj += 1;
        }
        xi += 1;
    }
    true
}

/// Replay the complete embedded 300-face conducting-box circulation (`CANONICAL_300FACE_PLANES`)
/// and verify both 5-cell divergence-free `F_3` extraction stencils: bulk cell `(2, 2, 2)` on
/// `y in 1..=3, z in 1..=3`, and boundary wall cell `(2, 0, 0)` (adjacent to `y = 0` and `z = 0`)
/// on its full one-sided tangential stencil `y in 0..=2, z in 0..=2`. Under a partition-of-unity
/// tensor-product spline basis, the verified `(1, -1, 1)` stencil reconstructs
/// `B_x = 1 - 2 * psi_1^{bulk}(y) = -w(y)` in the bulk cell and `B_x = 1 - 2 * psi_1^{wall}(y)`
/// in the wall cell.
pub fn verify_300face_circulation_and_f3_extraction()
-> Result<F3ExtractionAudit, UnpinnedShockRepairReject> {
    let circulation = match verify_5cell_conducting_box_circulation(&CANONICAL_300FACE_PLANES) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    if !circulation.exceeds_ten_at_dyadic_point {
        return Err(UnpinnedShockRepairReject::MarginFailed);
    }
    let bulk_planes = build_planar_f3_planes([-1, 1, -1, 1, 0]);
    let wall_planes = build_planar_f3_planes([1, -1, 1, -1, 0]);
    let bulk_ok = verify_planar_f3_stencil(&bulk_planes, 1, 1);
    let wall_ok = verify_planar_f3_stencil(&wall_planes, 0, 0);
    if !bulk_ok || !wall_ok {
        return Err(UnpinnedShockRepairReject::IdentityFailed);
    }
    Ok(F3ExtractionAudit {
        circulation,
        bulk_and_wall_f3_extraction_verified: true,
    })
}
