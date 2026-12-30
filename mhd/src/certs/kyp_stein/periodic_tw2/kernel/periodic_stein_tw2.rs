//! Period-2 nonnormal transient-growth cyclic Stein certificate and `4 x 4`
//! relabeling-invariant treewidth-2 total feasibility collapse certificate.
//!
//! `core`-only, zero heap allocations, zero floats, zero division, and Aeneas-ready.

use super::{PeriodicSteinKypTw2Reject, abs_i64_to_u64, in_sym_cap_i64};

/// Maximum magnitude of cleared integer entries in `A_0, A_1` (`|A_ij| <= 16`).
pub const MAX_STEIN_A_ENTRY: i64 = 16;

/// Maximum magnitude of cleared integer entries in `N_0, N_1` (`|N_ij| <= 16_384`).
pub const MAX_STEIN_N_ENTRY: i64 = 16_384;

/// Maximum magnitude of cleared integer entries in `R, U, u_j, V` (`|entry| <= 4`).
pub const MAX_STEIN_SMALL_ENTRY: i64 = 4;

/// Maximum drift strength parameter `|k_num|, k_den` for treewidth-2 checks (`10_000`).
pub const MAX_TW2_K_PARAM: u64 = 10_000;

/// Parameters for [`verify_periodic_transient_stein`](super::super::verify_periodic_transient_stein).
///
/// Rational convention:
/// - Propagators `T_j = A_j / d_t` (`1 <= d_t <= 16`, `|A_j[i][k]| <= 16`),
/// - Metrics `P_j = N_j / d_p` (`1 <= d_p <= 16_384`, `|N_j[i][k]| <= 16_384`),
/// - Common Stein residual `R` with cleared identity `d_t^2 * N_j - A_j^T N_{1-j} A_j = scale_r * R`
///   where `scale_r = d_t^2 * d_p` (e.g., `36 * 1320 = 47_520`),
/// - Unimodular Gram factor `U` with `U^T U = R` and `|det(U)| = 1`,
/// - Dual vectors `u_0, u_1` and rank-2 Gram factor `V` (`3 x 2`) satisfying
///   `sum_j (A_j u_j)(A_j u_j)^T - d_t^2 sum_j u_j u_j^T = dual_scale * V V^T` (`dual_scale >= 1`),
/// - Metric spectral enclosure `lo_shift * I < N_j < hi_shift * I` (`0 < lo_shift < hi_shift <= 32_768`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicTransientSteinParams {
    /// Positive denominator `d_t` of propagators `T_j = A_j / d_t` (`1..=16`).
    pub d_t: i64,
    /// Positive denominator `d_p` of metrics `P_j = N_j / d_p` (`1..=16_384`).
    pub d_p: i64,
    /// Two `3 x 3` integer propagator numerators `A_0, A_1` (`|entry| <= 16`).
    pub a_mats: [[[i64; 3]; 3]; 2],
    /// Two `3 x 3` symmetric integer metric numerators `N_0, N_1` (`|entry| <= 16_384`).
    pub n_mats: [[[i64; 3]; 3]; 2],
    /// Common `3 x 3` symmetric integer residual `R` (`|entry| <= 4`).
    pub r_mat: [[i64; 3]; 3],
    /// Unimodular `3 x 3` integer Gram factor `U` with `U^T U = R` (`|entry| <= 4`).
    pub u_mat: [[i64; 3]; 3],
    /// Two dual test vectors `u_0, u_1` (`|entry| <= 4`) refuting every constant SPD metric `P`.
    pub dual_vecs: [[i64; 3]; 2],
    /// `3 x 2` integer dual Gram factor `V` (`|entry| <= 4`).
    pub dual_v: [[i64; 2]; 3],
    /// Positive integer multiplier `dual_scale` in `sum (A_j u_j)(A_j u_j)^T - d_t^2 sum u_j u_j^T = dual_scale * V V^T` (`1..=1_000`).
    pub dual_scale: i64,
    /// Lower spectral shift `lo_shift` checking `N_j - lo_shift * I > 0` (`1..=32_767`).
    pub lo_shift: i64,
    /// Upper spectral shift `hi_shift` checking `hi_shift * I - N_j > 0` (`lo_shift < hi_shift <= 32_768`).
    pub hi_shift: i64,
}

/// Audit record for [`verify_periodic_transient_stein`](super::super::verify_periodic_transient_stein).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicTransientSteinAudit {
    /// Leading principal minors `[d1, d2, d3]` of `N_0` and `N_1`.
    pub metric_minors: [[i64; 3]; 2],
    /// Exact row-0 Gershgorin margin `R_{00} - |R_{01}| - |R_{02}|` (strictly negative on non-DD `R`).
    pub row0_gershgorin_margin: i64,
    /// Exact transient squared norms `[||A_0 e_1||^2, ||A_1 e_0||^2]` (both strictly `> d_t^2`).
    pub transient_col_norm_sq: [i64; 2],
    /// True iff `N_0 != N_1` (strictly time-varying metrics) and both `A_0, A_1` are nonnormal.
    pub varying_nonnormal_verified: bool,
    /// True iff the rank-2 PSD dual surplus excludes every single constant SPD metric `P`
    /// satisfying BOTH simultaneous one-step Stein inequalities `P - T_0^T P T_0 > 0` and
    /// `P - T_1^T P T_1 > 0`.
    pub no_common_metric_dual_verified: bool,
}

/// Parameters for [`verify_treewidth2_total_collapse_d4`](super::super::verify_treewidth2_total_collapse_d4).
///
/// Audits the unimodular `4 x 4` integer matrix `W_4` (`W_4 * W_4_inv = I_4`), two-frequency skew
/// matrix `J_4 = diag(J_2, 2 J_2)`, generator `S_4 = W_4_inv * J_4 * W_4`, uniform `K_4`
/// (treewidth-3) metric `M_4 = W_4^T W_4`, strict positivity of all 16 entries of `U^T U` and
/// `V^T V`, and whether the caller's dimensionless drift-to-damping ratio `|K| = k_num / k_den`
/// meets the exact relabeling-invariant treewidth-`<= 2` total-infeasibility threshold
/// `|K| >= 4 * max_col_sq` for the unit-damped drift `A_K = -I_4 + K * S_4` and Lyapunov
/// inequality `A_K^T P + P A_K <= 0` (`P > 0`). For a generally damped system
/// `A = -alpha * I_4 + beta * S_4` (`alpha > 0`), callers MUST pass `|K| = |beta| / alpha`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Treewidth2CollapseParams {
    /// Unimodular `4 x 4` integer matrix `W_4` (`|entry| <= 4`).
    pub w4: [[i64; 4]; 4],
    /// Claimed exact integer inverse `W_4^{-1}` (`|entry| <= 4`).
    pub w4_inv: [[i64; 4]; 4],
    /// Numerator of unsigned dimensionless drift-to-damping ratio `|K| = |beta| / alpha = k_num / k_den` (`0..=10_000`).
    pub k_num: u64,
    /// Positive denominator of `|K|` (`1..=10_000`).
    pub k_den: u64,
}

/// Audit record for [`verify_treewidth2_total_collapse_d4`](super::super::verify_treewidth2_total_collapse_d4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Treewidth2CollapseAudit {
    /// Minimum entry across all 16 entries of `U^T U` (must be `>= 1` for collapse).
    pub min_utu_entry: i64,
    /// Minimum entry across all 16 entries of `V^T V` (must be `>= 1` for collapse).
    pub min_vtv_entry: i64,
    /// Maximum column squared Euclidean norm `max_j ||w_j||_2^2` across the 4 columns of `W_4`.
    pub max_col_sq_norm: i64,
    /// Sufficient certification cutoff `4 * max_col_sq_norm` (`24` for the canonical `W_4`)
    /// for the unit-damped drift `A_K = -I_4 + K * S_4` at or above which NO SPD `P` with any zero
    /// entry `P_{ij} = 0` (hence NO treewidth-`<= 2` metric under ANY vertex relabeling) satisfies
    /// `A_K^T P + P A_K <= 0`.
    pub collapse_threshold: u64,
    /// True iff `k_num >= collapse_threshold * k_den`, certifying that no treewidth-`<= 2` SPD
    /// metric satisfies `A_K^T P + P A_K <= 0` for `A_K = -I_4 + K * S_4` (or equivalently
    /// `A = -alpha * I_4 + beta * S_4` with `|beta| / alpha = k_num / k_den`). A `false` value
    /// means the sufficient cutoff was not met and leaves feasibility unresolved.
    pub total_tw2_infeasibility_certified: bool,
}

const fn det3_i64(m: &[[i64; 3]; 3]) -> i64 {
    m[0][0] * m[1][1] * m[2][2] + m[0][1] * m[1][2] * m[2][0] + m[0][2] * m[1][0] * m[2][1]
        - m[0][2] * m[1][1] * m[2][0]
        - m[0][1] * m[1][0] * m[2][2]
        - m[0][0] * m[1][2] * m[2][1]
}

const fn sym3_minors_positive(m: &[[i64; 3]; 3]) -> (bool, [i64; 3]) {
    let mut sym = true;
    let mut i = 0_usize;
    while i < 3 {
        let mut j = 0_usize;
        while j < 3 {
            if m[i][j] != m[j][i] {
                sym = false;
            }
            j += 1;
        }
        i += 1;
    }
    let d1 = m[0][0];
    let d2 = m[0][0] * m[1][1] - m[0][1] * m[1][0];
    let d3 = det3_i64(m);
    (sym && d1 > 0 && d2 > 0 && d3 > 0, [d1, d2, d3])
}

/// Verify the period-2 nonnormal transient-growth cyclic Stein certificate and rank-2 PSD
/// dual surplus in signed 64-bit integer arithmetic (proven intermediate bound `< 2^48`, zero
/// division, zero heap allocation).
pub fn verify_periodic_transient_stein(
    params: PeriodicTransientSteinParams,
) -> Result<PeriodicTransientSteinAudit, PeriodicSteinKypTw2Reject> {
    if params.d_t < 1
        || params.d_t > MAX_STEIN_A_ENTRY
        || params.d_p < 1
        || params.d_p > MAX_STEIN_N_ENTRY
        || params.dual_scale < 1
        || params.dual_scale > 1_000
        || params.lo_shift < 1
        || params.lo_shift >= params.hi_shift
        || params.hi_shift > 32_768
    {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }

    // Validate all matrix and vector entry caps before any arithmetic.
    let mut caps_ok = true;
    let mut i = 0_usize;
    while i < 3 {
        let mut j = 0_usize;
        while j < 3 {
            if !in_sym_cap_i64(params.r_mat[i][j], MAX_STEIN_SMALL_ENTRY)
                || !in_sym_cap_i64(params.u_mat[i][j], MAX_STEIN_SMALL_ENTRY)
                || !in_sym_cap_i64(params.a_mats[0][i][j], MAX_STEIN_A_ENTRY)
                || !in_sym_cap_i64(params.a_mats[1][i][j], MAX_STEIN_A_ENTRY)
                || !in_sym_cap_i64(params.n_mats[0][i][j], MAX_STEIN_N_ENTRY)
                || !in_sym_cap_i64(params.n_mats[1][i][j], MAX_STEIN_N_ENTRY)
            {
                caps_ok = false;
            }
            j += 1;
        }
        if !in_sym_cap_i64(params.dual_vecs[0][i], MAX_STEIN_SMALL_ENTRY)
            || !in_sym_cap_i64(params.dual_vecs[1][i], MAX_STEIN_SMALL_ENTRY)
            || !in_sym_cap_i64(params.dual_v[i][0], MAX_STEIN_SMALL_ENTRY)
            || !in_sym_cap_i64(params.dual_v[i][1], MAX_STEIN_SMALL_ENTRY)
        {
            caps_ok = false;
        }
        i += 1;
    }
    if !caps_ok {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }

    // Validate symmetry of R, N_0, and N_1 as part of domain validation.
    let mut sym_ok = true;
    let mut sr = 0_usize;
    while sr < 3 {
        let mut sc = sr + 1;
        while sc < 3 {
            if params.r_mat[sr][sc] != params.r_mat[sc][sr]
                || params.n_mats[0][sr][sc] != params.n_mats[0][sc][sr]
                || params.n_mats[1][sr][sc] != params.n_mats[1][sc][sr]
            {
                sym_ok = false;
            }
            sc += 1;
        }
        sr += 1;
    }
    if !sym_ok {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }

    // Check R SPD, U^T U = R, |det U| = 1, and strict negative row-0 Gershgorin margin.
    let (r_spd, _) = sym3_minors_positive(&params.r_mat);
    let det_u = det3_i64(&params.u_mat);
    if !r_spd || (det_u != 1 && det_u != -1) {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }
    let off01 = abs_i64_to_u64(params.r_mat[0][1]) as i64;
    let off02 = abs_i64_to_u64(params.r_mat[0][2]) as i64;
    let row0_margin = params.r_mat[0][0] - off01 - off02;
    if row0_margin >= 0 {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }

    let mut gram_ok = true;
    let mut metrics_differ = false;
    let mut r_idx = 0_usize;
    while r_idx < 3 {
        let mut c_idx = 0_usize;
        while c_idx < 3 {
            let mut acc = 0_i64;
            let mut k = 0_usize;
            while k < 3 {
                acc += params.u_mat[k][r_idx] * params.u_mat[k][c_idx];
                k += 1;
            }
            if acc != params.r_mat[r_idx][c_idx] {
                gram_ok = false;
            }
            if params.n_mats[0][r_idx][c_idx] != params.n_mats[1][r_idx][c_idx] {
                metrics_differ = true;
            }
            c_idx += 1;
        }
        r_idx += 1;
    }
    if !gram_ok || !metrics_differ {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }

    // Verify both metrics SPD, enclosure lo_shift * I < N_j < hi_shift * I, nonnormality,
    // transient growth, and exact cyclic Stein identities.
    let dt_sq = params.d_t * params.d_t;
    let scale_r = dt_sq * params.d_p;
    let mut metric_minors = [[0_i64; 3]; 2];
    let mut transient_col_norm_sq = [0_i64; 2];
    let mut all_phases_ok = true;

    let mut phase = 0_usize;
    while phase < 2 {
        let next_phase = 1 - phase;
        let (n_spd, minors) = sym3_minors_positive(&params.n_mats[phase]);
        metric_minors[phase] = minors;
        if !n_spd {
            all_phases_ok = false;
        }

        let mut lo_mat = [[0_i64; 3]; 3];
        let mut hi_mat = [[0_i64; 3]; 3];
        let mut a = 0_usize;
        while a < 3 {
            let mut b = 0_usize;
            while b < 3 {
                let diag_lo = if a == b { params.lo_shift } else { 0 };
                let diag_hi = if a == b { params.hi_shift } else { 0 };
                lo_mat[a][b] = params.n_mats[phase][a][b] - diag_lo;
                hi_mat[a][b] = diag_hi - params.n_mats[phase][a][b];
                b += 1;
            }
            a += 1;
        }
        let (lo_ok, _) = sym3_minors_positive(&lo_mat);
        let (hi_ok, _) = sym3_minors_positive(&hi_mat);
        if !lo_ok || !hi_ok {
            all_phases_ok = false;
        }

        let mut nonnormal = false;
        let mut stein_ok = true;
        let mut row = 0_usize;
        while row < 3 {
            let mut col = 0_usize;
            while col < 3 {
                let mut ata = 0_i64;
                let mut aat = 0_i64;
                let mut quad = 0_i64;
                let mut l = 0_usize;
                while l < 3 {
                    ata += params.a_mats[phase][l][row] * params.a_mats[phase][l][col];
                    aat += params.a_mats[phase][row][l] * params.a_mats[phase][col][l];
                    let mut m = 0_usize;
                    while m < 3 {
                        quad += params.a_mats[phase][l][row]
                            * params.n_mats[next_phase][l][m]
                            * params.a_mats[phase][m][col];
                        m += 1;
                    }
                    l += 1;
                }
                if ata != aat {
                    nonnormal = true;
                }
                if dt_sq * params.n_mats[phase][row][col] - quad != scale_r * params.r_mat[row][col]
                {
                    stein_ok = false;
                }
                col += 1;
            }
            row += 1;
        }
        if !nonnormal || !stein_ok {
            all_phases_ok = false;
        }

        // Transient column growth check: phase 0 checks col 1, phase 1 checks col 0.
        let tcol = if phase == 0 { 1_usize } else { 0_usize };
        let mut col_sq = 0_i64;
        let mut k = 0_usize;
        while k < 3 {
            let e = params.a_mats[phase][k][tcol];
            col_sq += e * e;
            k += 1;
        }
        transient_col_norm_sq[phase] = col_sq;
        if col_sq <= dt_sq {
            all_phases_ok = false;
        }
        phase += 1;
    }

    if !all_phases_ok {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }

    // Verify dual PSD surplus: sum_j (A_j u_j)(A_j u_j)^T - d_t^2 sum_j u_j u_j^T = dual_scale * V V^T
    // with nonzero V so tr(P * V V^T) > 0 for every P > 0.
    let mut y = [[0_i64; 3]; 2];
    let mut ph = 0_usize;
    while ph < 2 {
        let mut r = 0_usize;
        while r < 3 {
            let mut s = 0_i64;
            let mut c = 0_usize;
            while c < 3 {
                s += params.a_mats[ph][r][c] * params.dual_vecs[ph][c];
                c += 1;
            }
            y[ph][r] = s;
            r += 1;
        }
        ph += 1;
    }

    let mut dual_ok = true;
    let mut r = 0_usize;
    while r < 3 {
        let mut c = 0_usize;
        while c < 3 {
            let lhs = y[0][r] * y[0][c] + y[1][r] * y[1][c]
                - dt_sq
                    * (params.dual_vecs[0][r] * params.dual_vecs[0][c]
                        + params.dual_vecs[1][r] * params.dual_vecs[1][c]);
            let rhs = params.dual_scale
                * (params.dual_v[r][0] * params.dual_v[c][0]
                    + params.dual_v[r][1] * params.dual_v[c][1]);
            if lhs != rhs {
                dual_ok = false;
            }
            c += 1;
        }
        r += 1;
    }
    // Enforce exact rank-2 surplus: at least one 2 x 2 minor of the 3 x 2 factor V must be nonzero.
    let v_minor_01 =
        params.dual_v[0][0] * params.dual_v[1][1] - params.dual_v[0][1] * params.dual_v[1][0];
    let v_minor_02 =
        params.dual_v[0][0] * params.dual_v[2][1] - params.dual_v[0][1] * params.dual_v[2][0];
    let v_minor_12 =
        params.dual_v[1][0] * params.dual_v[2][1] - params.dual_v[1][1] * params.dual_v[2][0];
    let v_rank_two = v_minor_01 != 0 || v_minor_02 != 0 || v_minor_12 != 0;
    if !dual_ok || !v_rank_two {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }

    Ok(PeriodicTransientSteinAudit {
        metric_minors,
        row0_gershgorin_margin: row0_margin,
        transient_col_norm_sq,
        varying_nonnormal_verified: true,
        no_common_metric_dual_verified: true,
    })
}

/// Check that every entry of a 4-element integer row lies in `[-4, 4]`.
fn check_row4_cap4(row: &[i64; 4]) -> bool {
    if !in_sym_cap_i64(row[0], 4) {
        return false;
    }
    if !in_sym_cap_i64(row[1], 4) {
        return false;
    }
    if !in_sym_cap_i64(row[2], 4) {
        return false;
    }
    in_sym_cap_i64(row[3], 4)
}

/// Check that every entry of a `4 x 4` integer matrix lies in `[-4, 4]`.
fn check_mat4_cap4(m: &[[i64; 4]; 4]) -> bool {
    if !check_row4_cap4(&m[0]) {
        return false;
    }
    if !check_row4_cap4(&m[1]) {
        return false;
    }
    if !check_row4_cap4(&m[2]) {
        return false;
    }
    check_row4_cap4(&m[3])
}

/// Check one row of `A * B = I_4`.
fn check_inv_row(a_row: &[i64; 4], b: &[[i64; 4]; 4], r: usize) -> bool {
    let p0 = a_row[0] * b[0][0] + a_row[1] * b[1][0] + a_row[2] * b[2][0] + a_row[3] * b[3][0];
    let p1 = a_row[0] * b[0][1] + a_row[1] * b[1][1] + a_row[2] * b[2][1] + a_row[3] * b[3][1];
    let p2 = a_row[0] * b[0][2] + a_row[1] * b[1][2] + a_row[2] * b[2][2] + a_row[3] * b[3][2];
    let p3 = a_row[0] * b[0][3] + a_row[1] * b[1][3] + a_row[2] * b[2][3] + a_row[3] * b[3][3];
    let e0 = if r == 0 { 1_i64 } else { 0_i64 };
    let e1 = if r == 1 { 1_i64 } else { 0_i64 };
    let e2 = if r == 2 { 1_i64 } else { 0_i64 };
    let e3 = if r == 3 { 1_i64 } else { 0_i64 };
    if p0 != e0 {
        return false;
    }
    if p1 != e1 {
        return false;
    }
    if p2 != e2 {
        return false;
    }
    p3 == e3
}

/// Check exact `4 x 4` integer matrix inverse `A * B = I_4`.
fn check_mat4_inv_eq_id(a: &[[i64; 4]; 4], b: &[[i64; 4]; 4]) -> bool {
    if !check_inv_row(&a[0], b, 0) {
        return false;
    }
    if !check_inv_row(&a[1], b, 1) {
        return false;
    }
    if !check_inv_row(&a[2], b, 2) {
        return false;
    }
    check_inv_row(&a[3], b, 3)
}

/// Build row `r` of `M_4 = W_4^T W_4`.
fn build_m4_row(w4: &[[i64; 4]; 4], r: usize) -> [i64; 4] {
    [
        w4[0][r] * w4[0][0] + w4[1][r] * w4[1][0] + w4[2][r] * w4[2][0] + w4[3][r] * w4[3][0],
        w4[0][r] * w4[0][1] + w4[1][r] * w4[1][1] + w4[2][r] * w4[2][1] + w4[3][r] * w4[3][1],
        w4[0][r] * w4[0][2] + w4[1][r] * w4[1][2] + w4[2][r] * w4[2][2] + w4[3][r] * w4[3][2],
        w4[0][r] * w4[0][3] + w4[1][r] * w4[1][3] + w4[2][r] * w4[2][3] + w4[3][r] * w4[3][3],
    ]
}

/// Build row `r` of `S_4 = W_4^{-1} J_4 W_4` from `w4_inv[r]` and `jw = J_4 W_4`.
fn build_s4_row(inv_row: &[i64; 4], jw: &[[i64; 4]; 4]) -> [i64; 4] {
    [
        inv_row[0] * jw[0][0]
            + inv_row[1] * jw[1][0]
            + inv_row[2] * jw[2][0]
            + inv_row[3] * jw[3][0],
        inv_row[0] * jw[0][1]
            + inv_row[1] * jw[1][1]
            + inv_row[2] * jw[2][1]
            + inv_row[3] * jw[3][1],
        inv_row[0] * jw[0][2]
            + inv_row[1] * jw[1][2]
            + inv_row[2] * jw[2][2]
            + inv_row[3] * jw[3][2],
        inv_row[0] * jw[0][3]
            + inv_row[1] * jw[1][3]
            + inv_row[2] * jw[2][3]
            + inv_row[3] * jw[3][3],
    ]
}

/// Compute `M_4 = W_4^T W_4` and `S_4 = W_4^{-1} J_4 W_4` for `J_4 = diag(J_2, 2 J_2)`.
fn build_m4_and_s4(w4: &[[i64; 4]; 4], w4_inv: &[[i64; 4]; 4]) -> ([[i64; 4]; 4], [[i64; 4]; 4]) {
    let jw: [[i64; 4]; 4] = [
        [-w4[1][0], -w4[1][1], -w4[1][2], -w4[1][3]],
        [w4[0][0], w4[0][1], w4[0][2], w4[0][3]],
        [-2 * w4[3][0], -2 * w4[3][1], -2 * w4[3][2], -2 * w4[3][3]],
        [2 * w4[2][0], 2 * w4[2][1], 2 * w4[2][2], 2 * w4[2][3]],
    ];
    let m4: [[i64; 4]; 4] = [
        build_m4_row(w4, 0),
        build_m4_row(w4, 1),
        build_m4_row(w4, 2),
        build_m4_row(w4, 3),
    ];
    let s4: [[i64; 4]; 4] = [
        build_s4_row(&w4_inv[0], &jw),
        build_s4_row(&w4_inv[1], &jw),
        build_s4_row(&w4_inv[2], &jw),
        build_s4_row(&w4_inv[3], &jw),
    ];
    (m4, s4)
}

/// Check one entry `(r, c)` of `S_4^T M_4 + M_4 S_4 = 0`.
fn check_s4_skew_entry(s4: &[[i64; 4]; 4], m4: &[[i64; 4]; 4], r: usize, c: usize) -> bool {
    let acc = (s4[0][r] * m4[0][c] + m4[r][0] * s4[0][c])
        + (s4[1][r] * m4[1][c] + m4[r][1] * s4[1][c])
        + (s4[2][r] * m4[2][c] + m4[r][2] * s4[2][c])
        + (s4[3][r] * m4[3][c] + m4[r][3] * s4[3][c]);
    acc == 0
}

/// Check one row `r` of `S_4^T M_4 + M_4 S_4 = 0`.
fn check_s4_skew_row(s4: &[[i64; 4]; 4], m4: &[[i64; 4]; 4], r: usize) -> bool {
    if !check_s4_skew_entry(s4, m4, r, 0) {
        return false;
    }
    if !check_s4_skew_entry(s4, m4, r, 1) {
        return false;
    }
    if !check_s4_skew_entry(s4, m4, r, 2) {
        return false;
    }
    check_s4_skew_entry(s4, m4, r, 3)
}

/// Check exact skew-symmetry `S_4^T M_4 + M_4 S_4 = 0`.
fn check_s4_skew_in_m4(s4: &[[i64; 4]; 4], m4: &[[i64; 4]; 4]) -> bool {
    if !check_s4_skew_row(s4, m4, 0) {
        return false;
    }
    if !check_s4_skew_row(s4, m4, 1) {
        return false;
    }
    if !check_s4_skew_row(s4, m4, 2) {
        return false;
    }
    check_s4_skew_row(s4, m4, 3)
}

/// Minimum of two `i64` values via a tiny helper so Aeneas joins cleanly.
fn min_i64(a: i64, b: i64) -> i64 {
    if a < b { a } else { b }
}

/// Maximum of two `i64` values via a tiny helper so Aeneas joins cleanly.
fn max_i64(a: i64, b: i64) -> i64 {
    if a > b { a } else { b }
}

/// Row extrema `(min_utu_row, min_vtv_row)` for index `i`.
fn tw2_gram_row_mins(w4: &[[i64; 4]; 4], i: usize) -> (i64, i64) {
    let u0 = w4[0][i] * w4[0][0] + w4[1][i] * w4[1][0];
    let u1 = w4[0][i] * w4[0][1] + w4[1][i] * w4[1][1];
    let u2 = w4[0][i] * w4[0][2] + w4[1][i] * w4[1][2];
    let u3 = w4[0][i] * w4[0][3] + w4[1][i] * w4[1][3];
    let v0 = w4[2][i] * w4[2][0] + w4[3][i] * w4[3][0];
    let v1 = w4[2][i] * w4[2][1] + w4[3][i] * w4[3][1];
    let v2 = w4[2][i] * w4[2][2] + w4[3][i] * w4[3][2];
    let v3 = w4[2][i] * w4[2][3] + w4[3][i] * w4[3][3];
    (
        min_i64(min_i64(u0, u1), min_i64(u2, u3)),
        min_i64(min_i64(v0, v1), min_i64(v2, v3)),
    )
}

/// Compute `(min_utu, min_vtv, max_col_sq)` over all pairs `(i, j)` in `{0, 1, 2, 3}`.
fn tw2_gram_extrema(w4: &[[i64; 4]; 4], m4: &[[i64; 4]; 4]) -> (i64, i64, i64) {
    let (u0, v0) = tw2_gram_row_mins(w4, 0);
    let (u1, v1) = tw2_gram_row_mins(w4, 1);
    let (u2, v2) = tw2_gram_row_mins(w4, 2);
    let (u3, v3) = tw2_gram_row_mins(w4, 3);
    let min_utu = min_i64(min_i64(u0, u1), min_i64(u2, u3));
    let min_vtv = min_i64(min_i64(v0, v1), min_i64(v2, v3));
    let max_col_sq = max_i64(max_i64(m4[0][0], m4[1][1]), max_i64(m4[2][2], m4[3][3]));
    (min_utu, min_vtv, max_col_sq)
}

/// Verify the unimodular `4 x 4` relabeling-invariant treewidth-2 total-feasibility-collapse
/// witness (`W_4 * W_4^{-1} = I_4`, `S_4^T M_4 + M_4 S_4 = 0`, `U^T U >= 1`, `V^T V >= 1`, and
/// `|K| >= 4 * max_j ||w_j||_2^2`).
pub fn verify_treewidth2_total_collapse_d4(
    params: Treewidth2CollapseParams,
) -> Result<Treewidth2CollapseAudit, PeriodicSteinKypTw2Reject> {
    if params.k_den == 0 || params.k_den > MAX_TW2_K_PARAM || params.k_num > MAX_TW2_K_PARAM {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }
    if !check_mat4_cap4(&params.w4) || !check_mat4_cap4(&params.w4_inv) {
        return Err(PeriodicSteinKypTw2Reject::Domain);
    }
    if !check_mat4_inv_eq_id(&params.w4, &params.w4_inv) {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }

    let (m4, s4) = build_m4_and_s4(&params.w4, &params.w4_inv);
    if !check_s4_skew_in_m4(&s4, &m4) {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }

    let (min_utu, min_vtv, max_col_sq) = tw2_gram_extrema(&params.w4, &m4);
    if min_utu < 1 || min_vtv < 1 || max_col_sq < 1 {
        return Err(PeriodicSteinKypTw2Reject::MarginFailed);
    }

    let collapse_threshold = (4_u64) * (max_col_sq as u64);
    let total_tw2_infeasibility_certified =
        (params.k_num as u128) >= (collapse_threshold as u128) * (params.k_den as u128);

    Ok(Treewidth2CollapseAudit {
        min_utu_entry: min_utu,
        min_vtv_entry: min_vtv,
        max_col_sq_norm: max_col_sq,
        collapse_threshold,
        total_tw2_infeasibility_certified,
    })
}
