//! Period-4, `d = 4` Gram-anchored cyclic Stein verifier and rank-2 dual constant-metric
//! refutation in exact division-free signed integer arithmetic.
//!
//! Designed for fast Charon/Aeneas extraction: `core`-only, zero heap allocations, loop-free
//! straight-line 4-element helpers, zero closures, zero `?`, zero floats, and zero division.

use super::FiniteBandKypStokesBoxReject;

/// Inclusive entry magnitude cap (`1_000`) for `A_0`, `A_0^{-1}`, and `U`.
pub const MAX_STEIN4_SMALL_ENTRY: i64 = 1_000;

/// Inclusive entry magnitude cap (`10_000`) for Gram factors `B_{j,1..3}`.
pub const MAX_STEIN4_GRAM_ENTRY: i64 = 10_000;

/// Inclusive entry magnitude cap (`10_000_000`) for cyclic SPD metrics `N_0..3`.
pub const MAX_STEIN4_METRIC_ENTRY: i64 = 10_000_000;

/// Inclusive positive anchor scale cap (`64`) for `B_{j,0} = anchor_scale * U`.
pub const MAX_STEIN4_ANCHOR_SCALE: i64 = 64;

/// Inclusive positive residual scale cap (`10_000`) for `4 * N_j - A_j^T N_{j+1} A_j = residual_scale * R`.
pub const MAX_STEIN4_RESIDUAL_SCALE: i64 = 10_000;

/// Row-major `4 x 4` integer matrix.
pub type Mat4 = [[i64; 4]; 4];

/// Parameters for [`verify_period4_gram_anchored_stein`](super::super::verify_period4_gram_anchored_stein).
///
/// Certifies a 4-phase cyclic discrete-time propagator `T_j = (1/2) A_j` with
/// `A_0 = a0`, `A_1 = a0^T`, `A_2 = a0_inv^T`, `A_3 = a0_inv` (nonnormality is not required for
/// `Ok`, and is separately witnessed when `constant_metric_refuted_by_rank2_dual` holds):
/// 1. Exact unimodular inverse `a0 * a0_inv == I_4` (implying 4-phase monodromy
///    `T_3 T_2 T_1 T_0 = (1/16) I_4`).
/// 2. Invertible upper-triangular factor `u_mat` (`u_mat[i][i] != 0`, `u_mat[i][j] == 0`
///    for `i > j`), guaranteeing strict SPD of `R = U^T U`.
/// 3. Exact 4-block Gram decomposition `N_j = (anchor_scale * U)^T (anchor_scale * U) +
///    sum_{t=0}^2 B_{j,t}^T B_{j,t}` for each `j in 0..4`, guaranteeing strict SPD and symmetry of
///    all four cyclic metrics `N_0..3` without computing Sylvester minors.
/// 4. Exact cyclic Stein identities `4 * N_j - A_j^T N_{(j+1)%4} A_j == residual_scale * (U^T U)`
///    for all `j in 0..4` (equivalently `P_j - T_j^T P_{(j+1)%4} T_j = R > 0` with
///    `P_j = (4 / residual_scale) N_j`).
/// 5. Exact row-0 Gershgorin margin of `R = U^T U` and exact rank-2 dual refuting every constant
///    SPD metric `P` for `(T_0, T_1)` when `A_0` has unit `(0, 0)/(1, 1)` entries, zero lower-left
///    and auxiliary column-1/row-0 coupling, and `|a0[0][1]| >= 3`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Period4GramSteinParams {
    /// Phase-0 integer factor `A_0` (`T_0 = (1/2) A_0`).
    pub a0: Mat4,
    /// Exact integer inverse `A_0^{-1}` (`A_0 * A_0^{-1} = I_4`).
    pub a0_inv: Mat4,
    /// Invertible upper-triangular factor `U` defining residual `R = U^T U`.
    pub u_mat: Mat4,
    /// Positive anchor multiplier `anchor_scale` (`1..=64`) for `B_{j,0} = anchor_scale * U`.
    pub anchor_scale: i64,
    /// Positive residual multiplier `residual_scale` (`1..=10_000`) for `4 N_j - A_j^T N_{j+1} A_j = residual_scale * R`.
    pub residual_scale: i64,
    /// Phase-0 symmetric SPD metric `N_0`.
    pub n0: Mat4,
    /// Phase-1 symmetric SPD metric `N_1`.
    pub n1: Mat4,
    /// Phase-2 symmetric SPD metric `N_2`.
    pub n2: Mat4,
    /// Phase-3 symmetric SPD metric `N_3`.
    pub n3: Mat4,
    /// Remaining three Gram factors `(B_{0,1}, B_{0,2}, B_{0,3})` for `N_0`.
    pub b0_rest: [Mat4; 3],
    /// Remaining three Gram factors `(B_{1,1}, B_{1,2}, B_{1,3})` for `N_1`.
    pub b1_rest: [Mat4; 3],
    /// Remaining three Gram factors `(B_{2,1}, B_{2,2}, B_{2,3})` for `N_2`.
    pub b2_rest: [Mat4; 3],
    /// Remaining three Gram factors `(B_{3,1}, B_{3,2}, B_{3,3})` for `N_3`.
    pub b3_rest: [Mat4; 3],
}

/// Exact audit returned by [`verify_period4_gram_anchored_stein`](super::super::verify_period4_gram_anchored_stein).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Period4GramSteinAudit {
    /// Exact row-0 Gershgorin margin `R_{00} - |R_{01}| - |R_{02}| - |R_{03}|` of `R = U^T U`.
    pub row0_gershgorin_margin: i64,
    /// `true` iff `row0_gershgorin_margin < 0` (non-diagonally-dominant strict SPD residual `R`).
    pub row0_non_diagonally_dominant: bool,
    /// `true` iff `a0` matches the sufficient upper-shear pattern whose exact rank-2 dual refutes
    /// every constant SPD metric `P` for `(T_0, T_1)` (`false` leaves constant-metric feasibility
    /// unresolved).
    pub constant_metric_refuted_by_rank2_dual: bool,
}

fn abs_i128(x: i128) -> i128 {
    if x < 0 { -x } else { x }
}

fn in_abs_cap(x: i64, cap: i64) -> bool {
    x >= -cap && x <= cap
}

fn row_in_cap(r: &[i64; 4], cap: i64) -> bool {
    in_abs_cap(r[0], cap) && in_abs_cap(r[1], cap) && in_abs_cap(r[2], cap) && in_abs_cap(r[3], cap)
}

fn mat4_in_cap(m: &Mat4, cap: i64) -> bool {
    row_in_cap(&m[0], cap)
        && row_in_cap(&m[1], cap)
        && row_in_cap(&m[2], cap)
        && row_in_cap(&m[3], cap)
}

fn b3_in_cap(b: &[Mat4; 3], cap: i64) -> bool {
    mat4_in_cap(&b[0], cap) && mat4_in_cap(&b[1], cap) && mat4_in_cap(&b[2], cap)
}

fn upper_triangular_invertible(u: &Mat4) -> bool {
    u[0][0] != 0
        && u[1][1] != 0
        && u[2][2] != 0
        && u[3][3] != 0
        && u[1][0] == 0
        && u[2][0] == 0
        && u[2][1] == 0
        && u[3][0] == 0
        && u[3][1] == 0
        && u[3][2] == 0
}

fn stein4_domain_ok(p: &Period4GramSteinParams) -> bool {
    if p.anchor_scale < 1 || p.anchor_scale > MAX_STEIN4_ANCHOR_SCALE {
        return false;
    }
    if p.residual_scale < 1 || p.residual_scale > MAX_STEIN4_RESIDUAL_SCALE {
        return false;
    }
    if !mat4_in_cap(&p.a0, MAX_STEIN4_SMALL_ENTRY)
        || !mat4_in_cap(&p.a0_inv, MAX_STEIN4_SMALL_ENTRY)
        || !mat4_in_cap(&p.u_mat, MAX_STEIN4_SMALL_ENTRY)
    {
        return false;
    }
    if !upper_triangular_invertible(&p.u_mat) {
        return false;
    }
    if !mat4_in_cap(&p.n0, MAX_STEIN4_METRIC_ENTRY)
        || !mat4_in_cap(&p.n1, MAX_STEIN4_METRIC_ENTRY)
        || !mat4_in_cap(&p.n2, MAX_STEIN4_METRIC_ENTRY)
        || !mat4_in_cap(&p.n3, MAX_STEIN4_METRIC_ENTRY)
    {
        return false;
    }
    b3_in_cap(&p.b0_rest, MAX_STEIN4_GRAM_ENTRY)
        && b3_in_cap(&p.b1_rest, MAX_STEIN4_GRAM_ENTRY)
        && b3_in_cap(&p.b2_rest, MAX_STEIN4_GRAM_ENTRY)
        && b3_in_cap(&p.b3_rest, MAX_STEIN4_GRAM_ENTRY)
}

fn mul_entry(a: &Mat4, b: &Mat4, i: usize, j: usize) -> i128 {
    (a[i][0] as i128) * (b[0][j] as i128)
        + (a[i][1] as i128) * (b[1][j] as i128)
        + (a[i][2] as i128) * (b[2][j] as i128)
        + (a[i][3] as i128) * (b[3][j] as i128)
}

fn mat4_mul_is_id_row(a: &Mat4, b: &Mat4, i: usize) -> bool {
    let e0: i128 = if i == 0 { 1 } else { 0 };
    let e1: i128 = if i == 1 { 1 } else { 0 };
    let e2: i128 = if i == 2 { 1 } else { 0 };
    let e3: i128 = if i == 3 { 1 } else { 0 };
    mul_entry(a, b, i, 0) == e0
        && mul_entry(a, b, i, 1) == e1
        && mul_entry(a, b, i, 2) == e2
        && mul_entry(a, b, i, 3) == e3
}

fn mat4_mul_is_id(a: &Mat4, b: &Mat4) -> bool {
    mat4_mul_is_id_row(a, b, 0)
        && mat4_mul_is_id_row(a, b, 1)
        && mat4_mul_is_id_row(a, b, 2)
        && mat4_mul_is_id_row(a, b, 3)
}

fn gram_entry(m: &Mat4, i: usize, j: usize) -> i128 {
    (m[0][i] as i128) * (m[0][j] as i128)
        + (m[1][i] as i128) * (m[1][j] as i128)
        + (m[2][i] as i128) * (m[2][j] as i128)
        + (m[3][i] as i128) * (m[3][j] as i128)
}

fn gram_anchor_entry_ok(
    n: &Mat4,
    u: &Mat4,
    anchor_sq: i128,
    b_rest: &[Mat4; 3],
    i: usize,
    j: usize,
) -> bool {
    let rhs = anchor_sq * gram_entry(u, i, j)
        + gram_entry(&b_rest[0], i, j)
        + gram_entry(&b_rest[1], i, j)
        + gram_entry(&b_rest[2], i, j);
    (n[i][j] as i128) == rhs
}

fn gram_anchor_row_ok(n: &Mat4, u: &Mat4, anchor_sq: i128, b_rest: &[Mat4; 3], i: usize) -> bool {
    gram_anchor_entry_ok(n, u, anchor_sq, b_rest, i, 0)
        && gram_anchor_entry_ok(n, u, anchor_sq, b_rest, i, 1)
        && gram_anchor_entry_ok(n, u, anchor_sq, b_rest, i, 2)
        && gram_anchor_entry_ok(n, u, anchor_sq, b_rest, i, 3)
}

fn gram_anchor_ok(n: &Mat4, u: &Mat4, anchor_sq: i128, b_rest: &[Mat4; 3]) -> bool {
    gram_anchor_row_ok(n, u, anchor_sq, b_rest, 0)
        && gram_anchor_row_ok(n, u, anchor_sq, b_rest, 1)
        && gram_anchor_row_ok(n, u, anchor_sq, b_rest, 2)
        && gram_anchor_row_ok(n, u, anchor_sq, b_rest, 3)
}

fn a_entry(a: &Mat4, transposed: bool, r: usize, c: usize) -> i128 {
    if transposed {
        a[c][r] as i128
    } else {
        a[r][c] as i128
    }
}

fn conj_quad_entry(a: &Mat4, transposed: bool, n_next: &Mat4, i: usize, j: usize) -> i128 {
    // Computes (A^T * N_next * A)_{i, j} = sum_{p, q} A_{p, i} * N_next[p][q] * A_{q, j}
    let a0j = a_entry(a, transposed, 0, j);
    let a1j = a_entry(a, transposed, 1, j);
    let a2j = a_entry(a, transposed, 2, j);
    let a3j = a_entry(a, transposed, 3, j);

    let y0 = (n_next[0][0] as i128) * a0j
        + (n_next[0][1] as i128) * a1j
        + (n_next[0][2] as i128) * a2j
        + (n_next[0][3] as i128) * a3j;
    let y1 = (n_next[1][0] as i128) * a0j
        + (n_next[1][1] as i128) * a1j
        + (n_next[1][2] as i128) * a2j
        + (n_next[1][3] as i128) * a3j;
    let y2 = (n_next[2][0] as i128) * a0j
        + (n_next[2][1] as i128) * a1j
        + (n_next[2][2] as i128) * a2j
        + (n_next[2][3] as i128) * a3j;
    let y3 = (n_next[3][0] as i128) * a0j
        + (n_next[3][1] as i128) * a1j
        + (n_next[3][2] as i128) * a2j
        + (n_next[3][3] as i128) * a3j;

    a_entry(a, transposed, 0, i) * y0
        + a_entry(a, transposed, 1, i) * y1
        + a_entry(a, transposed, 2, i) * y2
        + a_entry(a, transposed, 3, i) * y3
}

fn stein_step_row_ok(
    n_cur: &Mat4,
    n_next: &Mat4,
    a: &Mat4,
    transposed: bool,
    u: &Mat4,
    res_scale: i128,
    i: usize,
) -> bool {
    let ok0 = 4 * (n_cur[i][0] as i128) - conj_quad_entry(a, transposed, n_next, i, 0)
        == res_scale * gram_entry(u, i, 0);
    let ok1 = 4 * (n_cur[i][1] as i128) - conj_quad_entry(a, transposed, n_next, i, 1)
        == res_scale * gram_entry(u, i, 1);
    let ok2 = 4 * (n_cur[i][2] as i128) - conj_quad_entry(a, transposed, n_next, i, 2)
        == res_scale * gram_entry(u, i, 2);
    let ok3 = 4 * (n_cur[i][3] as i128) - conj_quad_entry(a, transposed, n_next, i, 3)
        == res_scale * gram_entry(u, i, 3);
    ok0 && ok1 && ok2 && ok3
}

fn stein_step_ok(
    n_cur: &Mat4,
    n_next: &Mat4,
    a: &Mat4,
    transposed: bool,
    u: &Mat4,
    res_scale: i128,
) -> bool {
    stein_step_row_ok(n_cur, n_next, a, transposed, u, res_scale, 0)
        && stein_step_row_ok(n_cur, n_next, a, transposed, u, res_scale, 1)
        && stein_step_row_ok(n_cur, n_next, a, transposed, u, res_scale, 2)
        && stein_step_row_ok(n_cur, n_next, a, transposed, u, res_scale, 3)
}

fn check_rank2_constant_metric_dual(a0: &Mat4) -> bool {
    // Requires A_0 e_1 = [s, 1, 0, 0]^T and A_1 e_0 = A_0^T e_0 = [1, s, 0, 0]^T with |s| >= 3.
    let s = a0[0][1] as i128;
    a0[0][0] == 1
        && a0[1][1] == 1
        && a0[1][0] == 0
        && a0[2][1] == 0
        && a0[3][1] == 0
        && a0[0][2] == 0
        && a0[0][3] == 0
        && abs_i128(s) >= 3
}

/// Verify a period-4, `4 x 4` Gram-anchored cyclic Stein certificate (`A_0 * A_0^{-1} = I_4`,
/// `N_j = (anchor_scale * U)^T (anchor_scale * U) + sum_{t=1}^3 B_{j,t}^T B_{j,t}`, and
/// `4 * N_j - A_j^T N_{(j+1)%4} A_j = residual_scale * (U^T U)` for `j = 0..4`), plus the row-0
/// Gershgorin margin of `R = U^T U` and an optional rank-2 dual flag refuting every constant SPD
/// metric when `A_0` satisfies the upper-shear sufficient pattern.
pub fn verify_period4_gram_anchored_stein(
    params: Period4GramSteinParams,
) -> Result<Period4GramSteinAudit, FiniteBandKypStokesBoxReject> {
    if !stein4_domain_ok(&params) {
        return Err(FiniteBandKypStokesBoxReject::Domain);
    }

    if !mat4_mul_is_id(&params.a0, &params.a0_inv) {
        return Err(FiniteBandKypStokesBoxReject::MarginFailed);
    }

    let anchor_sq = (params.anchor_scale as i128) * (params.anchor_scale as i128);
    if !gram_anchor_ok(&params.n0, &params.u_mat, anchor_sq, &params.b0_rest)
        || !gram_anchor_ok(&params.n1, &params.u_mat, anchor_sq, &params.b1_rest)
        || !gram_anchor_ok(&params.n2, &params.u_mat, anchor_sq, &params.b2_rest)
        || !gram_anchor_ok(&params.n3, &params.u_mat, anchor_sq, &params.b3_rest)
    {
        return Err(FiniteBandKypStokesBoxReject::MarginFailed);
    }

    let res_scale = params.residual_scale as i128;
    // A_0 = a0, A_1 = a0^T, A_2 = a0_inv^T, A_3 = a0_inv.
    if !stein_step_ok(
        &params.n0,
        &params.n1,
        &params.a0,
        false,
        &params.u_mat,
        res_scale,
    ) || !stein_step_ok(
        &params.n1,
        &params.n2,
        &params.a0,
        true,
        &params.u_mat,
        res_scale,
    ) || !stein_step_ok(
        &params.n2,
        &params.n3,
        &params.a0_inv,
        true,
        &params.u_mat,
        res_scale,
    ) || !stein_step_ok(
        &params.n3,
        &params.n0,
        &params.a0_inv,
        false,
        &params.u_mat,
        res_scale,
    ) {
        return Err(FiniteBandKypStokesBoxReject::MarginFailed);
    }

    let r00 = gram_entry(&params.u_mat, 0, 0);
    let r01 = gram_entry(&params.u_mat, 0, 1);
    let r02 = gram_entry(&params.u_mat, 0, 2);
    let r03 = gram_entry(&params.u_mat, 0, 3);
    let margin_i128 = r00 - abs_i128(r01) - abs_i128(r02) - abs_i128(r03);
    let row0_gershgorin_margin = margin_i128 as i64;
    let row0_non_diagonally_dominant = margin_i128 < 0;
    let constant_metric_refuted_by_rank2_dual = check_rank2_constant_metric_dual(&params.a0);

    Ok(Period4GramSteinAudit {
        row0_gershgorin_margin,
        row0_non_diagonally_dominant,
        constant_metric_refuted_by_rank2_dual,
    })
}
