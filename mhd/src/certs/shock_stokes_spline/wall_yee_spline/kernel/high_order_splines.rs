//! High-order `C^2` solenoidal spline kernels (`B5`, `B7`, `B7a`, `B9Unit`, `B9Dyadic`, `C6`),
//! trace-free `3 x 3` Jacobian algebraic envelopes, and width-4 quadratic
//! parity rigidity / degree-9 sub-12 certificates.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit
//! `while` loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::WallCertReject;

/// Inclusive denominator cap (`64`) for [`eval_1d_high_order_c2_spline_exact`](super::super::eval_1d_high_order_c2_spline_exact).
/// Guarantees `48 * t_den^9 <= 48 * 2^54 < 2^60`, fitting cleanly in `i128` without overflow.
pub const MAX_HIGH_ORDER_SPLINE_DEN: u64 = 64;

/// Family of exact-integer `C^2` solenoidal nodal/histopolation splines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HighOrderSplineKind {
    /// Width-4 quadratic `C^2` degree-5 baseline (`B5`, bulk den `2`, wall den `4`).
    B5,
    /// Width-4 quadratic `C^2` degree-7 spline (`B7`, `eta1 = 11/8`, bulk den `8`,
    /// Bernstein upper bound `11334125710573 / 901943132160 < 12.567`).
    B7,
    /// Width-4 quadratic `C^2` degree-7 spline (`B7a`, `eta1 = 1/8`, bulk den `8`,
    /// Bernstein upper bound `< 13.987`).
    B7a,
    /// Width-4 quadratic `C^2` degree-9 spline (`eta1 = 1, eta3 = 1`, bulk den `2`,
    /// reusing `B5` wall cell; global Bernstein upper bound `25713760273483 / 2164663517184 < 12`).
    B9Unit,
    /// Width-4 quadratic `C^2` degree-9 spline (`eta1 = 1, eta3 = 5/4`, bulk den `4`,
    /// reusing `B5` wall cell; dyadic global Bernstein upper bound `198432235 / 16777216 < 11.828`).
    B9Dyadic,
    /// Width-6 cubic `C^2` degree-6 spline (`C6`, bulk/wall den `48`, near-wall den `12`,
    /// Bernstein upper bound `182/9`).
    C6,
}

/// Exact rational 1D evaluation of a high-order `C^2` solenoidal spline at `t = t_num / t_den`.
///
/// Every entry is scaled by `common_den = table_den * t_den^deg > 0`:
/// - `node_num[0..node_len]` stores `common_den * phi_j(t)` (summing to `common_den`),
/// - `dnode_num[0..node_len]` stores `common_den * phi'_j(t)`,
/// - `edge_num[0..edge_len]` stores `common_den * psi_k(t)` (summing to `common_den`),
/// - `dedge_num[0..edge_len]` stores `common_den * psi'_k(t)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HighOrderSplineEval1D {
    /// Positive common integer denominator `table_den * t_den^deg`.
    pub common_den: i128,
    /// Global index of the first active node in the stencil.
    pub first_node: usize,
    /// Active nodal basis count (`4`, `5`, or `6`).
    pub node_len: usize,
    /// Active histopolation edge count (`node_len - 1`).
    pub edge_len: usize,
    /// Scaled nodal values `common_den * phi_j(t)` (trailing unused slots are `0`).
    pub node_num: [i128; 6],
    /// Scaled nodal derivatives `common_den * phi'_j(t)` (trailing unused slots are `0`).
    pub dnode_num: [i128; 6],
    /// Scaled histopolation edge values `common_den * psi_k(t)` (trailing unused slots are `0`).
    pub edge_num: [i128; 5],
    /// Scaled edge derivatives `common_den * psi'_k(t)` (trailing unused slots are `0`).
    pub dedge_num: [i128; 5],
}

/// Verified algebraic envelopes for a trace-free `3 x 3` Jacobian matrix.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TraceFreeJacobianEnvelope {
    /// Exact total entry `L^1` norm `sum_{i,j} |A_{ij}|` (`<= min(8 * entry_cap, 3 * row_cap)`).
    pub total_l1: u128,
    /// Exact squared Frobenius norm `sum_{i,j} A_{ij}^2` (`<= min(8 * entry_cap^2, 3 * row_cap^2)`).
    pub frob_sq: u128,
    /// Exact diagonal `L^1` norm `|A_{00}| + |A_{11}| + |A_{22}|` (`<= 2 * entry_cap`).
    pub diag_l1: u128,
    /// Exact diagonal squared Frobenius norm `A_{00}^2 + A_{11}^2 + A_{22}^2` (`<= 2 * entry_cap^2`).
    pub diag_frob_sq: u128,
    /// Maximum row `L^1` norm `max_i sum_j |A_{ij}|` (`<= row_cap`).
    pub max_row_l1: u128,
}

/// Parity classification of a width-4 `C^2` quadratic spline perturbation
/// `g(t) = t^3 (1 - t)^3 (c0 + c1 s + c2 s^2 + c3 s^3)` (`s = 2t - 1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Width4ParityClass {
    /// Reflection-symmetric (`c0 == 0 && c2 == 0`) with `c3 == 0` (degree `<= 8`):
    /// subject to the even-degree uniform solenoidal floor `> 37/3`.
    SymmetricDegLe8FloorOver37Thirds,
    /// Reflection-symmetric (`c0 == 0 && c2 == 0`) with `c3 != 0` (degree `9`):
    /// escapes the degree-`<= 8` floor (`B9Unit` / `B9Dyadic` achieve `< 12`).
    SymmetricDeg9Sub12Capable,
    /// Contains an even-parity mode (`c0 != 0 || c2 != 0`), breaking cell reflection symmetry.
    AsymmetricModePresent,
}

/// Evaluate polynomial `sum_{k=0}^{deg} c[k] * (u_num / t_den)^k` scaled by `t_den^deg`.
const fn eval_poly10_scaled(coeffs: [i64; 10], deg: usize, u_num: i128, t_den: i128) -> i128 {
    let mut acc = 0_i128;
    let mut p_num = 1_i128;
    let mut k = 0_usize;
    while k <= deg {
        let mut p_den = 1_i128;
        let mut j = k;
        while j < deg {
            p_den *= t_den;
            j += 1;
        }
        acc += (coeffs[k] as i128) * p_num * p_den;
        p_num *= u_num;
        k += 1;
    }
    acc
}

/// Evaluate first derivative `sum_{k=1}^{deg} k * c[k] * (u_num / t_den)^(k-1)` scaled by `t_den^deg`.
const fn eval_dpoly10_scaled(coeffs: [i64; 10], deg: usize, u_num: i128, t_den: i128) -> i128 {
    let mut acc = 0_i128;
    let mut p_num = 1_i128;
    let mut k = 1_usize;
    while k <= deg {
        let mut p_den = 1_i128;
        let mut j = k - 1;
        while j < deg {
            p_den *= t_den;
            j += 1;
        }
        acc += (k as i128) * (coeffs[k] as i128) * p_num * p_den;
        p_num *= u_num;
        k += 1;
    }
    acc
}

/// Evaluate second derivative `sum_{k=2}^{deg} k*(k-1)*c[k]*(u_num/t_den)^(k-2)` scaled by `t_den^deg`.
const fn eval_ddpoly10_scaled(coeffs: [i64; 10], deg: usize, u_num: i128, t_den: i128) -> i128 {
    let mut acc = 0_i128;
    let mut p_num = 1_i128;
    let mut k = 2_usize;
    while k <= deg {
        let mut p_den = 1_i128;
        let mut j = k - 2;
        while j < deg {
            p_den *= t_den;
            j += 1;
        }
        acc += (k as i128) * ((k - 1) as i128) * (coeffs[k] as i128) * p_num * p_den;
        p_num *= u_num;
        k += 1;
    }
    acc
}

const B_WALL_STAGE0: [[i64; 10]; 4] = [
    [4, -5, 2, -6, 8, -3, 0, 0, 0, 0],
    [0, 5, -4, 18, -24, 9, 0, 0, 0, 0],
    [0, 1, 2, -18, 24, -9, 0, 0, 0, 0],
    [0, -1, 0, 6, -8, 3, 0, 0, 0, 0],
];

const B5_BULK_STAGE1: [[i64; 10]; 4] = [
    [0, -1, 1, 3, -5, 2, 0, 0, 0, 0],
    [2, 0, -2, -9, 15, -6, 0, 0, 0, 0],
    [0, 1, 1, 9, -15, 6, 0, 0, 0, 0],
    [0, 0, 0, -3, 5, -2, 0, 0, 0, 0],
];

const B7_BULK_STAGE1: [[i64; 10]; 4] = [
    [0, -4, 4, 23, -75, 107, -77, 22, 0, 0],
    [8, 0, -8, -69, 225, -321, 231, -66, 0, 0],
    [0, 4, 4, 69, -225, 321, -231, 66, 0, 0],
    [0, 0, 0, -23, 75, -107, 77, -22, 0, 0],
];

const B7A_BULK_STAGE1: [[i64; 10]; 4] = [
    [0, -4, 4, 13, -25, 17, -7, 2, 0, 0],
    [8, 0, -8, -39, 75, -51, 21, -6, 0, 0],
    [0, 4, 4, 39, -75, 51, -21, 6, 0, 0],
    [0, 0, 0, -13, 25, -17, 7, -2, 0, 0],
];

const B9_UNIT_BULK_STAGE1: [[i64; 10]; 4] = [
    [0, -1, 1, 7, -33, 86, -140, 136, -72, 16],
    [2, 0, -2, -21, 99, -258, 420, -408, 216, -48],
    [0, 1, 1, 21, -99, 258, -420, 408, -216, 48],
    [0, 0, 0, -7, 33, -86, 140, -136, 72, -16],
];

const B9_DYADIC_BULK_STAGE1: [[i64; 10]; 4] = [
    [0, -2, 2, 15, -75, 205, -343, 338, -180, 40],
    [4, 0, -4, -45, 225, -615, 1029, -1014, 540, -120],
    [0, 2, 2, 45, -225, 615, -1029, 1014, -540, 120],
    [0, 0, 0, -15, 75, -205, 343, -338, 180, -40],
];

const C6_STAGE0: [[i64; 10]; 6] = [
    [48, -70, 21, -35, 63, -27, 0, 0, 0, 0],
    [0, 78, -21, 123, -231, 99, 0, 0, 0, 0],
    [0, 12, -30, -150, 294, -126, 0, 0, 0, 0],
    [0, -20, 30, 62, -126, 54, 0, 0, 0, 0],
    [0, -6, 9, 9, -21, 9, 0, 0, 0, 0],
    [0, 6, -9, -9, 21, -9, 0, 0, 0, 0],
];

const C6_STAGE1: [[i64; 10]; 6] = [
    [0, -4, 6, -1, -1, 0, 0, 0, 0, 0],
    [12, -6, -12, 2, 4, 0, 0, 0, 0, 0],
    [0, 12, 6, 0, -6, 0, 0, 0, 0, 0],
    [0, -2, 0, -2, 4, 0, 0, 0, 0, 0],
    [0, 0, 0, 1, -1, 0, 0, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
];

const C6_STAGE2: [[i64; 10]; 6] = [
    [0, 4, -12, 13, -7, 3, -1, 0, 0, 0],
    [0, -32, 72, -55, 21, -9, 3, 0, 0, 0],
    [48, 0, -120, 82, -14, 6, -2, 0, 0, 0],
    [0, 32, 72, -46, -14, 6, -2, 0, 0, 0],
    [0, -4, -12, 1, 21, -9, 3, 0, 0, 0],
    [0, 0, 0, 5, -7, 3, -1, 0, 0, 0],
];

/// Evaluate a high-order `C^2` solenoidal spline (`B5`, `B7`, `B7a`, `B9Unit`, `B9Dyadic`, `C6`)
/// at rational `t = t_num / t_den in [0, 1]` (`1 <= t_den <= MAX_HIGH_ORDER_SPLINE_DEN`) on cell
/// `cell` of an `n_cells`-cell bounded axis (`n_cells >= 3` for `B*`, `n_cells >= 5` for `C6`).
///
/// Reflects right-half cells (`n_cells - 1 - cell < cell`) exactly via `u = 1 - t`, reversing
/// stencil indices and negating odd-order derivative signs so histopolation and `C^2` seams hold.
pub const fn eval_1d_high_order_c2_spline_exact(
    kind: HighOrderSplineKind,
    cell: usize,
    n_cells: usize,
    t_num: u64,
    t_den: u64,
) -> Result<HighOrderSplineEval1D, WallCertReject> {
    let min_cells: usize = match kind {
        HighOrderSplineKind::C6 => 5,
        _ => 3,
    };
    if n_cells < min_cells
        || cell >= n_cells
        || t_den == 0
        || t_den > MAX_HIGH_ORDER_SPLINE_DEN
        || t_num > t_den
    {
        return Err(WallCertReject::Domain);
    }

    let mirrored = n_cells - 1 - cell;
    let reverse = mirrored < cell;
    let dist = if reverse { mirrored } else { cell };
    let max_stage: usize = match kind {
        HighOrderSplineKind::C6 => 2,
        _ => 1,
    };
    let stage = if dist < max_stage { dist } else { max_stage };
    let left_first = dist - stage;

    let (table_den, node_len, deg, rows): (i128, usize, usize, [[i64; 10]; 6]) = match kind {
        HighOrderSplineKind::B5 => {
            if stage == 0 {
                (
                    4,
                    4,
                    5,
                    [
                        B_WALL_STAGE0[0],
                        B_WALL_STAGE0[1],
                        B_WALL_STAGE0[2],
                        B_WALL_STAGE0[3],
                        [0; 10],
                        [0; 10],
                    ],
                )
            } else {
                (
                    2,
                    4,
                    5,
                    [
                        B5_BULK_STAGE1[0],
                        B5_BULK_STAGE1[1],
                        B5_BULK_STAGE1[2],
                        B5_BULK_STAGE1[3],
                        [0; 10],
                        [0; 10],
                    ],
                )
            }
        }
        HighOrderSplineKind::B7 => {
            if stage == 0 {
                (
                    4,
                    4,
                    5,
                    [
                        B_WALL_STAGE0[0],
                        B_WALL_STAGE0[1],
                        B_WALL_STAGE0[2],
                        B_WALL_STAGE0[3],
                        [0; 10],
                        [0; 10],
                    ],
                )
            } else {
                (
                    8,
                    4,
                    7,
                    [
                        B7_BULK_STAGE1[0],
                        B7_BULK_STAGE1[1],
                        B7_BULK_STAGE1[2],
                        B7_BULK_STAGE1[3],
                        [0; 10],
                        [0; 10],
                    ],
                )
            }
        }
        HighOrderSplineKind::B7a => {
            if stage == 0 {
                (
                    4,
                    4,
                    5,
                    [
                        B_WALL_STAGE0[0],
                        B_WALL_STAGE0[1],
                        B_WALL_STAGE0[2],
                        B_WALL_STAGE0[3],
                        [0; 10],
                        [0; 10],
                    ],
                )
            } else {
                (
                    8,
                    4,
                    7,
                    [
                        B7A_BULK_STAGE1[0],
                        B7A_BULK_STAGE1[1],
                        B7A_BULK_STAGE1[2],
                        B7A_BULK_STAGE1[3],
                        [0; 10],
                        [0; 10],
                    ],
                )
            }
        }
        HighOrderSplineKind::B9Unit => {
            if stage == 0 {
                (
                    4,
                    4,
                    5,
                    [
                        B_WALL_STAGE0[0],
                        B_WALL_STAGE0[1],
                        B_WALL_STAGE0[2],
                        B_WALL_STAGE0[3],
                        [0; 10],
                        [0; 10],
                    ],
                )
            } else {
                (
                    2,
                    4,
                    9,
                    [
                        B9_UNIT_BULK_STAGE1[0],
                        B9_UNIT_BULK_STAGE1[1],
                        B9_UNIT_BULK_STAGE1[2],
                        B9_UNIT_BULK_STAGE1[3],
                        [0; 10],
                        [0; 10],
                    ],
                )
            }
        }
        HighOrderSplineKind::B9Dyadic => {
            if stage == 0 {
                (
                    4,
                    4,
                    5,
                    [
                        B_WALL_STAGE0[0],
                        B_WALL_STAGE0[1],
                        B_WALL_STAGE0[2],
                        B_WALL_STAGE0[3],
                        [0; 10],
                        [0; 10],
                    ],
                )
            } else {
                (
                    4,
                    4,
                    9,
                    [
                        B9_DYADIC_BULK_STAGE1[0],
                        B9_DYADIC_BULK_STAGE1[1],
                        B9_DYADIC_BULK_STAGE1[2],
                        B9_DYADIC_BULK_STAGE1[3],
                        [0; 10],
                        [0; 10],
                    ],
                )
            }
        }
        HighOrderSplineKind::C6 => {
            if stage == 0 {
                (48, 6, 5, C6_STAGE0)
            } else if stage == 1 {
                (12, 5, 4, C6_STAGE1)
            } else {
                (48, 6, 6, C6_STAGE2)
            }
        }
    };

    let d = t_den as i128;
    let u_num = if reverse {
        (t_den - t_num) as i128
    } else {
        t_num as i128
    };
    let mut d_pow = 1_i128;
    let mut k = 0_usize;
    while k < deg {
        d_pow *= d;
        k += 1;
    }
    let common_den = table_den * d_pow;
    let edge_len = node_len - 1;

    let mut raw_phi = [0_i128; 6];
    let mut raw_dphi = [0_i128; 6];
    let mut raw_ddphi = [0_i128; 6];
    let mut j = 0_usize;
    while j < node_len {
        raw_phi[j] = eval_poly10_scaled(rows[j], deg, u_num, d);
        raw_dphi[j] = eval_dpoly10_scaled(rows[j], deg, u_num, d);
        raw_ddphi[j] = eval_ddpoly10_scaled(rows[j], deg, u_num, d);
        j += 1;
    }

    let mut raw_psi = [0_i128; 5];
    let mut raw_dpsi = [0_i128; 5];
    let mut acc_psi = 0_i128;
    let mut acc_dpsi = 0_i128;
    let mut e = 0_usize;
    while e < edge_len {
        acc_psi -= raw_dphi[e];
        acc_dpsi -= raw_ddphi[e];
        raw_psi[e] = acc_psi;
        raw_dpsi[e] = acc_dpsi;
        e += 1;
    }

    let first_node = if reverse {
        n_cells - (left_first + node_len - 1)
    } else {
        left_first
    };

    let mut node_num = [0_i128; 6];
    let mut dnode_num = [0_i128; 6];
    let mut edge_num = [0_i128; 5];
    let mut dedge_num = [0_i128; 5];

    if reverse {
        let mut r = 0_usize;
        while r < node_len {
            let src = node_len - 1 - r;
            node_num[r] = raw_phi[src];
            dnode_num[r] = -raw_dphi[src];
            r += 1;
        }
        let mut re = 0_usize;
        while re < edge_len {
            let src = edge_len - 1 - re;
            edge_num[re] = raw_psi[src];
            dedge_num[re] = -raw_dpsi[src];
            re += 1;
        }
    } else {
        let mut r = 0_usize;
        while r < node_len {
            node_num[r] = raw_phi[r];
            dnode_num[r] = raw_dphi[r];
            r += 1;
        }
        let mut re = 0_usize;
        while re < edge_len {
            edge_num[re] = raw_psi[re];
            dedge_num[re] = raw_dpsi[re];
            re += 1;
        }
    }

    // Fail-closed self-check of partition of unity and exact histopolation identity.
    let mut sum_phi = 0_i128;
    let mut sum_psi = 0_i128;
    let mut idx = 0_usize;
    while idx < node_len {
        sum_phi += node_num[idx];
        let left_e = if idx > 0 { edge_num[idx - 1] } else { 0 };
        let right_e = if idx < edge_len { edge_num[idx] } else { 0 };
        if dnode_num[idx] != left_e - right_e {
            return Err(WallCertReject::DivergenceFailed);
        }
        idx += 1;
    }
    let mut eidx = 0_usize;
    while eidx < edge_len {
        sum_psi += edge_num[eidx];
        eidx += 1;
    }
    if sum_phi != common_den || sum_psi != common_den {
        return Err(WallCertReject::MarginFailed);
    }

    Ok(HighOrderSplineEval1D {
        common_den,
        first_node,
        node_len,
        edge_len,
        node_num,
        dnode_num,
        edge_num,
        dedge_num,
    })
}

/// Verify exact algebraic envelopes on a trace-free `3 x 3` integer Jacobian matrix
/// (`matrix[0][0] + matrix[1][1] + matrix[2][2] == 0`) with entry cap `|A_{ij}| <= entry_cap`
/// and row `L^1` cap `sum_j |A_{ij}| <= row_cap`.
///
/// Certifies:
/// - `diag_l1 <= 2 * entry_cap` and `diag_frob_sq <= 2 * entry_cap^2`,
/// - `total_l1 <= 8 * entry_cap` and `frob_sq <= 8 * entry_cap^2`,
/// - `total_l1 <= 3 * row_cap` and `frob_sq <= 3 * row_cap^2`.
pub const fn verify_trace_free_3x3_jacobian_envelope(
    matrix: [[i64; 3]; 3],
    entry_cap: u64,
    row_cap: u64,
) -> Result<TraceFreeJacobianEnvelope, WallCertReject> {
    let trace = (matrix[0][0] as i128) + (matrix[1][1] as i128) + (matrix[2][2] as i128);
    if trace != 0 {
        return Err(WallCertReject::DivergenceFailed);
    }
    let ec = entry_cap as u128;
    let rc = row_cap as u128;
    let mut total_l1 = 0_u128;
    let mut frob_sq = 0_u128;
    let mut diag_l1 = 0_u128;
    let mut diag_frob_sq = 0_u128;
    let mut max_row_l1 = 0_u128;

    let mut i = 0_usize;
    while i < 3 {
        let mut row_l1 = 0_u128;
        let mut j = 0_usize;
        while j < 3 {
            let a = matrix[i][j].unsigned_abs() as u128;
            if a > ec {
                return Err(WallCertReject::MarginFailed);
            }
            let Some(sq) = a.checked_mul(a) else {
                return Err(WallCertReject::Overflow);
            };
            let Some(next_row) = row_l1.checked_add(a) else {
                return Err(WallCertReject::Overflow);
            };
            row_l1 = next_row;
            let Some(next_tot) = total_l1.checked_add(a) else {
                return Err(WallCertReject::Overflow);
            };
            total_l1 = next_tot;
            let Some(next_frob) = frob_sq.checked_add(sq) else {
                return Err(WallCertReject::Overflow);
            };
            frob_sq = next_frob;
            if i == j {
                let Some(next_dl1) = diag_l1.checked_add(a) else {
                    return Err(WallCertReject::Overflow);
                };
                diag_l1 = next_dl1;
                let Some(next_dfrob) = diag_frob_sq.checked_add(sq) else {
                    return Err(WallCertReject::Overflow);
                };
                diag_frob_sq = next_dfrob;
            }
            j += 1;
        }
        if row_l1 > rc {
            return Err(WallCertReject::MarginFailed);
        }
        if row_l1 > max_row_l1 {
            max_row_l1 = row_l1;
        }
        i += 1;
    }

    // Upper bounds exceeding u128::MAX cannot reject any representable u128 summary, so
    // saturating multiplication preserves soundness without false Overflow rejections.
    let ec_sq = ec.saturating_mul(ec);
    let rc_sq = rc.saturating_mul(rc);
    let ec2 = ec.saturating_mul(2);
    let ec8 = ec.saturating_mul(8);
    let rc3 = rc.saturating_mul(3);
    let ec_sq2 = ec_sq.saturating_mul(2);
    let ec_sq8 = ec_sq.saturating_mul(8);
    let rc_sq3 = rc_sq.saturating_mul(3);

    if diag_l1 > ec2
        || diag_frob_sq > ec_sq2
        || total_l1 > ec8
        || frob_sq > ec_sq8
        || total_l1 > rc3
        || frob_sq > rc_sq3
    {
        return Err(WallCertReject::MarginFailed);
    }

    Ok(TraceFreeJacobianEnvelope {
        total_l1,
        frob_sq,
        diag_l1,
        diag_frob_sq,
        max_row_l1,
    })
}

/// Classify a width-4 `C^2` quadratic spline perturbation
/// `delta_j(t) = c_j * t^3 (1 - t)^3 (c0 + c1 s + c2 s^2 + c3 s^3)` (`s = 2t - 1`)
/// under the even-degree parity rigidity theorem and degree-9 sub-12 escape.
pub const fn classify_width4_c2_parity_perturbation(
    c0: i64,
    c1: i64,
    c2: i64,
    c3: i64,
) -> Width4ParityClass {
    let _ = c1;
    if c0 != 0 || c2 != 0 {
        Width4ParityClass::AsymmetricModePresent
    } else if c3 == 0 {
        Width4ParityClass::SymmetricDegLe8FloorOver37Thirds
    } else {
        Width4ParityClass::SymmetricDeg9Sub12Capable
    }
}
