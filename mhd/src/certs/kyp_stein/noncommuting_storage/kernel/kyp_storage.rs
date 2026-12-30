//! Noncommuting matrix-channel KYP rank-1 dual brackets, operator-weight skew-commutator
//! breakdown threshold, exact 2-phase periodic Stein storage, generalized sparse-graph
//! correlation floors, and exact complex-interval memory budgets.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::NoncommutingKypStorageReject;
use crate::exact_limbs::{U512, u256_le, u256_lt, u256_mul_u128_exact, u256_mul_wide, u512_lt};

/// Inclusive cap (`64`) for KYP channel parameters (`alpha`, `kappa`, `e_scale`, matrix entries,
/// and dual vector entries).
pub const MAX_KYP_PARAM: u64 = 64;

/// Inclusive cap (`1_000`) for KYP scalar weights/bounds and operator-weight / correlation
/// rational parameters.
pub const MAX_STORAGE_PARAM: u64 = 1_000;

/// Inclusive dimension cap (`65_536`) for periodic storage memory-budget audits.
pub const MAX_MEMORY_DIM: u64 = 65_536;

/// Inclusive period cap (`256`) for periodic storage memory-budget audits.
pub const MAX_PERIOD_PHASES: u64 = 256;

/// Fixed complex rectangular binary64 interval entry size (`32` bytes = 4 x `f64` endpoints).
const COMPLEX_INTERVAL_BYTES: u64 = 32;

/// Fixed 64 MiB reserve included in the baseline peak verifier memory models.
const VERIFIER_RESERVE_BYTES: u64 = 64 * 1024 * 1024;

/// Parameters for [`verify_noncommuting_kyp_rank1_bracket`](super::super::verify_noncommuting_kyp_rank1_bracket) (`(K9)-(K11)`):
/// verifies a rational lower/upper bracket `[t_lo, t_hi]` on
/// `inf_{c in (c_-, c_+)} lambda_max(N_E(c) / Delta(c))` for `2 x 2` rational channel matrices
/// `E_p = e_p / e_scale`, `E_d = e_d / e_scale`, where
/// `N_E(c) = (kappa^2 E_p^T E_p - E_d^T E_d) + c (E_p^T E_d + E_d^T E_p + 4 alpha E_d^T E_d)`
/// and `Delta(c) = kappa^2 (4 alpha c - 1) - c^2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoncommutingKypParams {
    /// Positive numerator of coercivity `alpha = alpha_num / alpha_den` (`<= MAX_KYP_PARAM`).
    pub alpha_num: u64,
    /// Positive denominator of `alpha` (`<= MAX_KYP_PARAM`).
    pub alpha_den: u64,
    /// Positive numerator of KYP gain `kappa = kappa_num / kappa_den` (`<= MAX_KYP_PARAM`).
    pub kappa_num: u64,
    /// Positive denominator of `kappa` (`<= MAX_KYP_PARAM`).
    pub kappa_den: u64,
    /// Positive common denominator of `E_p` and `E_d` (`1 <= e_scale <= MAX_KYP_PARAM`).
    pub e_scale: u64,
    /// Row-major `2 x 2` integer numerators `[e00, e01, e10, e11]` of `E_p` (`|.| <= MAX_KYP_PARAM`).
    pub e_p: [i64; 4],
    /// Row-major `2 x 2` integer numerators `[e00, e01, e10, e11]` of `E_d` (`|.| <= MAX_KYP_PARAM`).
    pub e_d: [i64; 4],
    /// Positive numerator of admissible scalar weight `c_rat = c_num / c_den` (`<= MAX_STORAGE_PARAM`).
    pub c_num: u64,
    /// Positive denominator of `c_rat` (`<= MAX_STORAGE_PARAM`).
    pub c_den: u64,
    /// Nonnegative numerator of certified lower bound `t_lo = t_lo_num / t_lo_den` (`<= MAX_STORAGE_PARAM`).
    pub t_lo_num: u64,
    /// Positive denominator of `t_lo` (`<= MAX_STORAGE_PARAM`).
    pub t_lo_den: u64,
    /// Nonnegative numerator of certified upper bound `t_hi = t_hi_num / t_hi_den` (`<= MAX_STORAGE_PARAM`).
    pub t_hi_num: u64,
    /// Positive denominator of `t_hi` (`<= MAX_STORAGE_PARAM`).
    pub t_hi_den: u64,
    /// Nonzero integer dual witness vector `z = [z0, z1]` (`|z_i| <= MAX_KYP_PARAM`).
    pub z: [i64; 2],
}

/// Verified bracket summary returned by [`verify_noncommuting_kyp_rank1_bracket`](super::super::verify_noncommuting_kyp_rank1_bracket).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NoncommutingKypAudit {
    /// True iff `[A, B] != 0` (genuinely noncommuting channel pencil).
    pub noncommuting: bool,
    /// True iff `t_lo > 0` and the quadratic vertex `c_v` lies strictly inside `(c_-, c_+)`,
    /// requiring the discriminant gate `(K10)` rather than automatic endpoint positivity.
    pub vertex_inside_interval: bool,
    /// True iff `t_lo == t_hi` (exact global optimum certified with zero gap).
    pub exact_optimum_attained: bool,
}

/// Parameters for [`classify_operator_weight_kyp_commutator`](super::super::classify_operator_weight_kyp_commutator) (`(K15)-(K16)` and):
/// high-space diagonal weight `C = diag(c_1, c_2)` and uniformly accretive skew-coupled block
/// `D = alpha I_2 + omega [[0, -1], [1, 0]]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OperatorWeightKypParams {
    /// Positive numerator of `alpha = alpha_num / alpha_den` (`<= MAX_STORAGE_PARAM`).
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Positive numerator of `kappa = kappa_num / kappa_den`.
    pub kappa_num: u64,
    /// Positive denominator of `kappa`.
    pub kappa_den: u64,
    /// Positive numerator of `c_1 = c1_num / c1_den` with `Delta(c_1) > 0`.
    pub c1_num: u64,
    /// Positive denominator of `c_1`.
    pub c1_den: u64,
    /// Positive numerator of `c_2 = c2_num / c2_den` with `Delta(c_2) > 0`.
    pub c2_num: u64,
    /// Positive denominator of `c_2`.
    pub c2_den: u64,
    /// Signed numerator of skew coupling `omega = omega_num / omega_den`.
    pub omega_num: i64,
    /// Positive denominator of `omega`.
    pub omega_den: u64,
}

/// Exact SPD classification of the weighted dissipation Schur complement `K_D(C)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OperatorWeightKypVerdict {
    /// `4 kappa^4 (c_1 - c_2)^2 omega^2 < Delta(c_1) Delta(c_2)`: `K_D(C) > 0` strictly.
    SpdAdmissible,
    /// `4 kappa^4 (c_1 - c_2)^2 omega^2 == Delta(c_1) Delta(c_2)`: exact singular boundary.
    SingularBoundary,
    /// `4 kappa^4 (c_1 - c_2)^2 omega^2 > Delta(c_1) Delta(c_2)`: indefinite commutator breakdown.
    IndefiniteBreakdown,
}

/// Parameters for [`verify_periodic_stein_two_phase`](super::super::verify_periodic_stein_two_phase):
/// verifies `P_0 > 0`, `P_1 > 0`, `P_0 - T_0^T P_1 T_0 - eps I_2 >= 0`, and
/// `P_1 - T_1^T P_0 T_1 - eps I_2 >= 0` on a 2-phase (or repeated 1-phase) `2 x 2` rational cycle.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicSteinParams {
    /// Positive common denominator of `T_0` and `T_1` (`1 <= t_scale <= MAX_KYP_PARAM`).
    pub t_scale: u64,
    /// Row-major `2 x 2` integer numerators of `T_0` (`|.| <= MAX_KYP_PARAM`).
    pub t0: [i64; 4],
    /// Row-major `2 x 2` integer numerators of `T_1` (`|.| <= MAX_KYP_PARAM`).
    pub t1: [i64; 4],
    /// Positive common denominator of `P_0` and `P_1` (`1 <= p_scale <= MAX_KYP_PARAM`).
    pub p_scale: u64,
    /// Symmetric `2 x 2` integer numerators `[p00, p01, p11]` of `P_0` (`|.| <= 4_096`).
    pub p0_sym: [i64; 3],
    /// Symmetric `2 x 2` integer numerators `[p00, p01, p11]` of `P_1` (`|.| <= 4_096`).
    pub p1_sym: [i64; 3],
    /// Positive numerator of margin `eps = eps_num / eps_den` (`1 <= eps_num <= MAX_KYP_PARAM`).
    pub eps_num: u64,
    /// Positive denominator of `eps` (`1 <= eps_den <= MAX_KYP_PARAM`).
    pub eps_den: u64,
}

/// Audit summary returned by [`verify_periodic_stein_two_phase`](super::super::verify_periodic_stein_two_phase).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicSteinAudit {
    /// True iff both Stein residuals `P_j - T_j^T P_{j+1} T_j - eps I_2` are strictly SPD.
    pub strict_margin_both_phases: bool,
}

/// Parameters for [`classify_sparse_graph_correlation_floor`](super::super::classify_sparse_graph_correlation_floor) (`(PS5)` and):
/// principal `2 x 2` SPD submatrix `P_I = [[a, c], [c, b]]` (`a, b > 0, c^2 < a b`) against
/// embedded index-2 nilpotent `T_r = r p q^*` (`p = (e_i - e_j)/sqrt(2), q = (e_i + e_j)/sqrt(2)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SparseGraphCorrelationParams {
    /// Positive numerator of scaling `r = r_num / r_den` (`<= MAX_STORAGE_PARAM`).
    pub r_num: u64,
    /// Positive denominator of `r`.
    pub r_den: u64,
    /// Positive numerator of `a = P_{ii} = a_num / a_den`.
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Positive numerator of `b = P_{jj} = b_num / b_den`.
    pub b_num: u64,
    /// Positive denominator of `b`.
    pub b_den: u64,
    /// Signed numerator of off-diagonal entry `c = P_{ij} = c_num / c_den`.
    pub c_num: i64,
    /// Positive denominator of `c`.
    pub c_den: u64,
}

/// Classification of the principal-submatrix and off-diagonal correlation lower bounds for
/// the shared-storage Stein inequality `P - T_r^T P T_r > 0` (same storage matrix `P` on both
/// sides; does not prohibit a diagonal individual phase `P_j` in a phase-varying cycle `P_0 != P_1`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SparseGraphCorrelationVerdict {
    /// True iff `r^2 (a + b - 2 c)^2 < 4 (a b - c^2)` (exact necessary condition on `P_I` for
    /// shared-storage `P - T_r^T P T_r > 0`).
    pub principal_submatrix_admissible: bool,
    /// True iff `c / sqrt(a b) > (r^2 - 1) / (r^2 + 1)` (universal `a, b`-independent correlation
    /// floor for shared-storage `P - T_r^T P T_r > 0`).
    pub meets_correlation_floor: bool,
    /// True iff `r >= 1` and `c <= 0` (`(PS5)` zero-entry & nonpositive-entry trap for
    /// shared-storage `P - T_r^T P T_r > 0`).
    pub blocked_by_nonpositive_offdiag: bool,
}

/// Periodic storage representation schemes modeled in the baseline H3b `(PS9)-(PS11)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PeriodicMemoryScheme {
    /// Banded/chordal `L D L^*` with half-bandwidth `w` and streamed transition half-bandwidth `b_t`.
    Band {
        /// Factor half-bandwidth `w < d`.
        half_bandwidth: u64,
        /// Transition half-bandwidth `b_t` with `w + 2 b_t < d`.
        transition_half_bandwidth: u64,
    },
    /// Banded base (`w`) plus rank-`r` signed update and streamed transition half-bandwidth `b_t`.
    Hybrid {
        /// Base factor half-bandwidth `w < d`.
        half_bandwidth: u64,
        /// Update rank `1 <= r <= d`.
        update_rank: u64,
        /// Transition half-bandwidth `b_t` with `w + 2 b_t < d`.
        transition_half_bandwidth: u64,
    },
    /// Nested lower-triangular HSS factor padded to `D = next_pow2(d)`, leaf `2^leaf_log2`, rank `r`.
    Hss {
        /// Power-of-two leaf exponent (`1 <= leaf_log2 <= 10`, leaf `= 2^leaf_log2`, `2 * leaf <= D`).
        leaf_log2: u32,
        /// Uniform off-diagonal HSS rank `1 <= r <= 2^leaf_log2`.
        rank: u64,
    },
    /// Packed dense Hermitian storage `d (d + 1) / 2` scalars per phase (peak modeled as all-phase payload).
    DensePacked,
}

/// Parameters for [`audit_periodic_storage_memory_budget`](super::super::audit_periodic_storage_memory_budget) (`(PS9)-(PS11)`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicMemoryBudgetParams {
    /// Subsystem state dimension `2 <= d <= MAX_MEMORY_DIM` (`65_536`).
    pub dimension: u64,
    /// Periodic cycle length `1 <= M <= MAX_PERIOD_PHASES` (`256`).
    pub phases: u64,
    /// Representation and verifier peak workspace scheme.
    pub scheme: PeriodicMemoryScheme,
    /// Strict byte ceiling (e.g., `1_073_741_824` for 1 GiB).
    pub cap_bytes: u64,
}

/// Exact integer byte accounting summary returned by [`audit_periodic_storage_memory_budget`](super::super::audit_periodic_storage_memory_budget).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicMemoryBudgetAudit {
    /// Allocated complex-interval scalar count for one stored factor phase.
    pub factor_scalars_per_phase: u64,
    /// Total all-phase factor payload bytes (`32 * M * factor_scalars_per_phase`).
    pub all_phase_payload_bytes: u64,
    /// Two-phase resident factor bytes (`32 * 2 * factor_scalars_per_phase`).
    pub two_phase_bytes: u64,
    /// Modeled verifier peak bytes (including 64 MiB reserve for Band/Hybrid/Hss).
    pub modeled_peak_bytes: u64,
    /// True iff `modeled_peak_bytes < cap_bytes`.
    pub fits_strictly_below_cap: bool,
}

fn check_pos_cap(v: u64, cap: u64) -> Result<u64, NoncommutingKypStorageReject> {
    if v == 0 || v > cap {
        Err(NoncommutingKypStorageReject::Domain)
    } else {
        Ok(v)
    }
}

fn check_nonneg_cap(v: u64, cap: u64) -> Result<u64, NoncommutingKypStorageReject> {
    if v > cap {
        Err(NoncommutingKypStorageReject::Domain)
    } else {
        Ok(v)
    }
}

fn check_signed_cap(v: i64, cap: u64) -> Result<i64, NoncommutingKypStorageReject> {
    if v.unsigned_abs() > cap {
        Err(NoncommutingKypStorageReject::Domain)
    } else {
        Ok(v)
    }
}

/// Exact `2 x 2` symmetric PSD check (`m00 >= 0`, `m11 >= 0`, `m00 * m11 >= m01^2`) using `U256`.
fn is_2x2_sym_psd(m00: i128, m01: i128, m11: i128) -> bool {
    if m00 < 0 || m11 < 0 {
        return false;
    }
    let diag_prod = u256_mul_u128_exact(m00 as u128, m11 as u128);
    let off = m01.unsigned_abs();
    let off_sq = u256_mul_u128_exact(off, off);
    u256_le(off_sq, diag_prod)
}

/// Exact `2 x 2` symmetric SPD check (`m00 > 0`, `m11 > 0`, `m00 * m11 > m01^2`) using `U256`.
fn is_2x2_sym_spd(m00: i128, m01: i128, m11: i128) -> bool {
    if m00 <= 0 || m11 <= 0 {
        return false;
    }
    let diag_prod = u256_mul_u128_exact(m00 as u128, m11 as u128);
    let off = m01.unsigned_abs();
    let off_sq = u256_mul_u128_exact(off, off);
    u256_lt(off_sq, diag_prod)
}

/// Compute `M^T N` for `2 x 2` row-major integer matrices `[m00, m01, m10, m11]`.
fn mat2_transpose_mul(m: [i64; 4], n: [i64; 4]) -> [i128; 4] {
    let m00 = m[0] as i128;
    let m01 = m[1] as i128;
    let m10 = m[2] as i128;
    let m11 = m[3] as i128;
    let n00 = n[0] as i128;
    let n01 = n[1] as i128;
    let n10 = n[2] as i128;
    let n11 = n[3] as i128;
    [
        m00 * n00 + m10 * n10,
        m00 * n01 + m10 * n11,
        m01 * n00 + m11 * n10,
        m01 * n01 + m11 * n11,
    ]
}

/// Verify the exact rational rank-1 dual lower bound `(K9)-(K10)` and `2 x 2` PSD upper
/// residual `(K11)` for the noncommuting matrix-channel minimax problem.
pub fn verify_noncommuting_kyp_rank1_bracket(
    params: NoncommutingKypParams,
) -> Result<NoncommutingKypAudit, NoncommutingKypStorageReject> {
    let al_n = match check_pos_cap(params.alpha_num, MAX_KYP_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let al_d = match check_pos_cap(params.alpha_den, MAX_KYP_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let kp_n = match check_pos_cap(params.kappa_num, MAX_KYP_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let kp_d = match check_pos_cap(params.kappa_den, MAX_KYP_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let scale = match check_pos_cap(params.e_scale, MAX_KYP_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let c_n = match check_pos_cap(params.c_num, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let c_d = match check_pos_cap(params.c_den, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let t_lo_n = match check_nonneg_cap(params.t_lo_num, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let t_lo_d = match check_pos_cap(params.t_lo_den, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let t_hi_n = match check_nonneg_cap(params.t_hi_num, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let t_hi_d = match check_pos_cap(params.t_hi_den, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };

    let mut idx = 0_usize;
    while idx < 4 {
        if check_signed_cap(params.e_p[idx], MAX_KYP_PARAM).is_err()
            || check_signed_cap(params.e_d[idx], MAX_KYP_PARAM).is_err()
        {
            return Err(NoncommutingKypStorageReject::Domain);
        }
        idx += 1;
    }
    if check_signed_cap(params.z[0], MAX_KYP_PARAM).is_err()
        || check_signed_cap(params.z[1], MAX_KYP_PARAM).is_err()
    {
        return Err(NoncommutingKypStorageReject::Domain);
    }
    let z0 = params.z[0] as i128;
    let z1 = params.z[1] as i128;
    let z_norm_sq = (z0 * z0 + z1 * z1) as u128;
    if z_norm_sq == 0 {
        return Err(NoncommutingKypStorageReject::Domain);
    }

    // Require mu = 4 alpha^2 kappa^2 - 1 > 0 and t_lo <= t_hi.
    if 4_u128 * al_n * al_n * kp_n * kp_n <= al_d * al_d * kp_d * kp_d {
        return Err(NoncommutingKypStorageReject::Domain);
    }
    if t_lo_n * t_hi_d > t_hi_n * t_lo_d {
        return Err(NoncommutingKypStorageReject::Domain);
    }

    // Check Delta(c_rat) = kappa^2 (4 alpha c_rat - 1) - c_rat^2 > 0.
    // Numerator over alpha_den * kappa_den^2 * c_den^2.
    let kp_n2 = (kp_n * kp_n) as i128;
    let kp_d2 = (kp_d * kp_d) as i128;
    let al_n_i = al_n as i128;
    let al_d_i = al_d as i128;
    let c_n_i = c_n as i128;
    let c_d_i = c_d as i128;
    let delta_c_num =
        kp_n2 * (4 * al_n_i * c_n_i - al_d_i * c_d_i) * c_d_i - c_n_i * c_n_i * al_d_i * kp_d2;
    if delta_c_num <= 0 {
        return Err(NoncommutingKypStorageReject::Domain);
    }

    // Exact integer Gram matrices (scaled by e_scale^2):
    // P = E_p^T E_p, D = E_d^T E_d, X = E_p^T E_d + E_d^T E_p.
    let p_gram = mat2_transpose_mul(params.e_p, params.e_p);
    let d_gram = mat2_transpose_mul(params.e_d, params.e_d);
    let pd = mat2_transpose_mul(params.e_p, params.e_d);
    let dp = mat2_transpose_mul(params.e_d, params.e_p);

    // A = A_int / (kappa_den^2 * scale^2), B = B_int / (alpha_den * scale^2).
    let mut a_int = [0_i128; 4];
    let mut b_int = [0_i128; 4];
    let mut k = 0_usize;
    while k < 4 {
        a_int[k] = kp_n2 * p_gram[k] - kp_d2 * d_gram[k];
        b_int[k] = al_d_i * (pd[k] + dp[k]) + 4 * al_n_i * d_gram[k];
        k += 1;
    }

    // Check [A, B] != 0 using symmetric 2 x 2 identity:
    // (AB - BA)_{01} = (a00 - a11) * b01 - a01 * (b00 - b11).
    let comm_01 = (a_int[0] - a_int[3]) * b_int[1] - a_int[1] * (b_int[0] - b_int[3]);
    let noncommuting = comm_01 != 0;

    // Upper PSD check (K11): t_hi * Delta(c_rat) I - (A + c_rat B) >= 0.
    // Common positive denominator: t_hi_den * alpha_den * kappa_den^2 * c_den^2 * scale^2.
    let scale2 = (scale * scale) as i128;
    let t_hi_n_i = t_hi_n as i128;
    let t_hi_d_i = t_hi_d as i128;
    let diag_add = t_hi_n_i * delta_c_num * scale2;
    let a_scale = t_hi_d_i * al_d_i * c_d_i * c_d_i;
    let b_scale = t_hi_d_i * kp_d2 * c_d_i * c_n_i;

    let r00 = diag_add - a_scale * a_int[0] - b_scale * b_int[0];
    let r01 = -a_scale * a_int[1] - b_scale * b_int[1];
    let r11 = diag_add - a_scale * a_int[3] - b_scale * b_int[3];
    if !is_2x2_sym_psd(r00, r01, r11) {
        return Err(NoncommutingKypStorageReject::MarginFailed);
    }

    // Lower rank-1 dual check (K9)-(K10).
    // Endpoint positivity N(c_-) >= 0 and N(c_+) >= 0 holds identically for every E_p, E_d, z:
    // at Delta(c_+-) = 0, 4 alpha c_+- - 1 = c_+-^2 / kappa^2, so
    // z^T N_E(c_+-) z = ||kappa E_p z + (c_+- / kappa) E_d z||^2 >= 0.
    let mut vertex_inside_interval = false;
    if t_lo_n > 0 {
        let az_num = z0 * z0 * a_int[0] + 2 * z0 * z1 * a_int[1] + z1 * z1 * a_int[3];
        let bz_num = z0 * z0 * b_int[0] + 2 * z0 * z1 * b_int[1] + z1 * z1 * b_int[3];
        let z_s2 = (z_norm_sq as i128) * scale2;
        let t_lo_n_i = t_lo_n as i128;
        let t_lo_d_i = t_lo_d as i128;

        // p = 4 alpha kappa^2 t_lo - b_z = p_num / (alpha_den * kappa_den^2 * t_lo_den * z_norm_sq * scale^2).
        let p_num = 4 * al_n_i * kp_n2 * t_lo_n_i * z_s2 - bz_num * kp_d2 * t_lo_d_i;
        // Vertex c_v = p_num / cv_den, cv_den = 2 * t_lo_num * alpha_den * kappa_den^2 * z_norm_sq * scale^2.
        let cv_den = 2 * t_lo_n_i * al_d_i * kp_d2 * z_s2;

        // Test sign of Delta(c_v):
        // Delta(c_v) > 0 <=> kappa_num^2 * (4 alpha_num * p_num - alpha_den * cv_den) * cv_den
        //                    > p_num^2 * alpha_den * kappa_den^2.
        let lin_term = 4 * al_n_i * p_num - al_d_i * cv_den;
        if lin_term > 0 {
            let lhs_u = u256_mul_u128_exact((kp_n * kp_n) * (lin_term as u128), cv_den as u128);
            let p_abs = p_num.unsigned_abs();
            let rhs_u = u256_mul_u128_exact(p_abs * p_abs, al_d * kp_d * kp_d);
            if u256_lt(rhs_u, lhs_u) {
                vertex_inside_interval = true;
                // Require (K10): 4 t_lo (a_z + kappa^2 t_lo) >= p^2.
                let q_num = az_num * t_lo_d_i + kp_n2 * t_lo_n_i * z_s2;
                if q_num < 0 {
                    return Err(NoncommutingKypStorageReject::MarginFailed);
                }
                let disc_lhs = u256_mul_u128_exact(
                    4_u128 * t_lo_n * (q_num as u128),
                    al_d * al_d * kp_d * kp_d * (z_s2 as u128),
                );
                let disc_rhs = u256_mul_u128_exact(p_abs, p_abs);
                if u256_lt(disc_lhs, disc_rhs) {
                    return Err(NoncommutingKypStorageReject::MarginFailed);
                }
            }
        }
    }

    Ok(NoncommutingKypAudit {
        noncommuting,
        vertex_inside_interval,
        exact_optimum_attained: t_lo_n * t_hi_d == t_hi_n * t_lo_d,
    })
}

/// Exact root-free classification of the skew-commutator breakdown threshold
/// `4 kappa^4 (c_1 - c_2)^2 omega^2` vs. `Delta(c_1) Delta(c_2)` for `K_D(C)` (`(K15)`).
pub fn classify_operator_weight_kyp_commutator(
    params: OperatorWeightKypParams,
) -> Result<OperatorWeightKypVerdict, NoncommutingKypStorageReject> {
    let al_n = match check_pos_cap(params.alpha_num, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let al_d = match check_pos_cap(params.alpha_den, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let kp_n = match check_pos_cap(params.kappa_num, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let kp_d = match check_pos_cap(params.kappa_den, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let c1_n = match check_pos_cap(params.c1_num, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let c1_d = match check_pos_cap(params.c1_den, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let c2_n = match check_pos_cap(params.c2_num, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let c2_d = match check_pos_cap(params.c2_den, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let om_n = match check_signed_cap(params.omega_num, MAX_STORAGE_PARAM) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let om_d = match check_pos_cap(params.omega_den, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };

    if 4_u128 * al_n * al_n * kp_n * kp_n <= al_d * al_d * kp_d * kp_d {
        return Err(NoncommutingKypStorageReject::Domain);
    }

    // Delta(c_i) = d_i_num / (alpha_den * kappa_den^2 * c_i_den^2).
    let kp_n2 = (kp_n * kp_n) as i128;
    let kp_d2 = (kp_d * kp_d) as i128;
    let al_n_i = al_n as i128;
    let al_d_i = al_d as i128;
    let d1_num = kp_n2 * (4 * al_n_i * (c1_n as i128) - al_d_i * (c1_d as i128)) * (c1_d as i128)
        - (c1_n as i128) * (c1_n as i128) * al_d_i * kp_d2;
    let d2_num = kp_n2 * (4 * al_n_i * (c2_n as i128) - al_d_i * (c2_d as i128)) * (c2_d as i128)
        - (c2_n as i128) * (c2_n as i128) * al_d_i * kp_d2;
    if d1_num <= 0 || d2_num <= 0 {
        return Err(NoncommutingKypStorageReject::Domain);
    }

    // Compare 4 * kappa^4 * (c_1 - c_2)^2 * omega^2 against Delta(c_1) * Delta(c_2).
    // LHS denominator: kappa_den^4 * c1_den^2 * c2_den^2 * omega_den^2.
    // RHS denominator: alpha_den^2 * kappa_den^4 * c1_den^2 * c2_den^2.
    // After cancelling kappa_den^4 * c1_den^2 * c2_den^2:
    // LHS_scaled = 4 * kappa_num^4 * (c1_n * c2_d - c2_n * c1_d)^2 * omega_num^2 * alpha_den^2
    // RHS_scaled = d1_num * d2_num * omega_den^2.
    let c_diff = ((c1_n as i128) * (c2_d as i128) - (c2_n as i128) * (c1_d as i128)).unsigned_abs();
    let om_abs = om_n.unsigned_abs() as u128;
    let kp_n4 = kp_n * kp_n * kp_n * kp_n;

    let lhs_a = u256_mul_u128_exact(4_u128 * kp_n4, c_diff * c_diff);
    let lhs_b = u256_mul_u128_exact(om_abs * om_abs, al_d * al_d);
    let lhs: U512 = u256_mul_wide(lhs_a, lhs_b);

    let rhs_a = u256_mul_u128_exact(d1_num as u128, d2_num as u128);
    let rhs_b = u256_mul_u128_exact(om_d * om_d, 1);
    let rhs: U512 = u256_mul_wide(rhs_a, rhs_b);

    if u512_lt(lhs, rhs) {
        Ok(OperatorWeightKypVerdict::SpdAdmissible)
    } else if lhs == rhs {
        Ok(OperatorWeightKypVerdict::SingularBoundary)
    } else {
        Ok(OperatorWeightKypVerdict::IndefiniteBreakdown)
    }
}

/// Exact `2 x 2` quadratic congruence `T^T P T` for integer `T = [t00, t01, t10, t11]` and
/// symmetric `P = [p00, p01, p11]`, returning `[q00, q01, q11]`.
fn congruence_t_p_t(t: [i64; 4], p: [i64; 3]) -> [i128; 3] {
    let t00 = t[0] as i128;
    let t01 = t[1] as i128;
    let t10 = t[2] as i128;
    let t11 = t[3] as i128;
    let p00 = p[0] as i128;
    let p01 = p[1] as i128;
    let p11 = p[2] as i128;

    // P * T columns:
    let pt00 = p00 * t00 + p01 * t10;
    let pt10 = p01 * t00 + p11 * t10;
    let pt01 = p00 * t01 + p01 * t11;
    let pt11 = p01 * t01 + p11 * t11;

    let q00 = t00 * pt00 + t10 * pt10;
    let q01 = t00 * pt01 + t10 * pt11;
    let q11 = t01 * pt01 + t11 * pt11;
    [q00, q01, q11]
}

/// Verify an exact 2-phase (or constant-phase) `2 x 2` periodic Stein certificate:
/// `P_0 > 0`, `P_1 > 0`, `P_0 - T_0^T P_1 T_0 - eps I >= 0`, `P_1 - T_1^T P_0 T_1 - eps I >= 0`
/// (`(PS4)` and varying 2-phase cycle).
pub fn verify_periodic_stein_two_phase(
    params: PeriodicSteinParams,
) -> Result<PeriodicSteinAudit, NoncommutingKypStorageReject> {
    let t_scale = match check_pos_cap(params.t_scale, MAX_KYP_PARAM) {
        Ok(v) => v as i128,
        Err(e) => return Err(e),
    };
    let p_scale = match check_pos_cap(params.p_scale, MAX_KYP_PARAM) {
        Ok(v) => v as i128,
        Err(e) => return Err(e),
    };
    let eps_n = match check_pos_cap(params.eps_num, MAX_KYP_PARAM) {
        Ok(v) => v as i128,
        Err(e) => return Err(e),
    };
    let eps_d = match check_pos_cap(params.eps_den, MAX_KYP_PARAM) {
        Ok(v) => v as i128,
        Err(e) => return Err(e),
    };

    let mut i = 0_usize;
    while i < 4 {
        if check_signed_cap(params.t0[i], MAX_KYP_PARAM).is_err()
            || check_signed_cap(params.t1[i], MAX_KYP_PARAM).is_err()
        {
            return Err(NoncommutingKypStorageReject::Domain);
        }
        i += 1;
    }
    let mut j = 0_usize;
    while j < 3 {
        if check_signed_cap(params.p0_sym[j], 4_096).is_err()
            || check_signed_cap(params.p1_sym[j], 4_096).is_err()
        {
            return Err(NoncommutingKypStorageReject::Domain);
        }
        j += 1;
    }

    // Verify P_0 > 0 and P_1 > 0 strictly.
    if !is_2x2_sym_spd(
        params.p0_sym[0] as i128,
        params.p0_sym[1] as i128,
        params.p0_sym[2] as i128,
    ) || !is_2x2_sym_spd(
        params.p1_sym[0] as i128,
        params.p1_sym[1] as i128,
        params.p1_sym[2] as i128,
    ) {
        return Err(NoncommutingKypStorageReject::Domain);
    }

    // Common denominator for R_j = P_j - T_j^T P_{j+1} T_j - eps I:
    // t_scale^2 * p_scale * eps_d.
    let ts2 = t_scale * t_scale;
    let q0 = congruence_t_p_t(params.t0, params.p1_sym);
    let q1 = congruence_t_p_t(params.t1, params.p0_sym);

    let r0_00 = (params.p0_sym[0] as i128) * ts2 * eps_d - q0[0] * eps_d - eps_n * ts2 * p_scale;
    let r0_01 = (params.p0_sym[1] as i128) * ts2 * eps_d - q0[1] * eps_d;
    let r0_11 = (params.p0_sym[2] as i128) * ts2 * eps_d - q0[2] * eps_d - eps_n * ts2 * p_scale;

    let r1_00 = (params.p1_sym[0] as i128) * ts2 * eps_d - q1[0] * eps_d - eps_n * ts2 * p_scale;
    let r1_01 = (params.p1_sym[1] as i128) * ts2 * eps_d - q1[1] * eps_d;
    let r1_11 = (params.p1_sym[2] as i128) * ts2 * eps_d - q1[2] * eps_d - eps_n * ts2 * p_scale;

    if !is_2x2_sym_psd(r0_00, r0_01, r0_11) || !is_2x2_sym_psd(r1_00, r1_01, r1_11) {
        return Err(NoncommutingKypStorageReject::MarginFailed);
    }

    let strict = is_2x2_sym_spd(r0_00, r0_01, r0_11) && is_2x2_sym_spd(r1_00, r1_01, r1_11);
    Ok(PeriodicSteinAudit {
        strict_margin_both_phases: strict,
    })
}

/// Classify an SPD `2 x 2` principal submatrix `P_I = [[a, c], [c, b]]` against the universal
/// embedded-nilpotent shared-storage Stein obstruction (`P - T_r^T P T_r > 0` with `T_r = r p q^*`,
/// generalizing `(PS5)`). Does not apply to an isolated phase `P_j` of a phase-varying cycle.
pub fn classify_sparse_graph_correlation_floor(
    params: SparseGraphCorrelationParams,
) -> Result<SparseGraphCorrelationVerdict, NoncommutingKypStorageReject> {
    let r_n = match check_pos_cap(params.r_num, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let r_d = match check_pos_cap(params.r_den, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let a_n = match check_pos_cap(params.a_num, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let a_d = match check_pos_cap(params.a_den, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let b_n = match check_pos_cap(params.b_num, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let b_d = match check_pos_cap(params.b_den, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };
    let c_n = match check_signed_cap(params.c_num, MAX_STORAGE_PARAM) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let c_d = match check_pos_cap(params.c_den, MAX_STORAGE_PARAM) {
        Ok(v) => v as u128,
        Err(e) => return Err(e),
    };

    // Enforce SPD principal submatrix: a * b > c^2.
    let c_abs = c_n.unsigned_abs() as u128;
    let ab_num = a_n * b_n * c_d * c_d;
    let c2_num = c_abs * c_abs * a_d * b_d;
    if ab_num <= c2_num {
        return Err(NoncommutingKypStorageReject::Domain);
    }
    let det_num = ab_num - c2_num; // over a_d * b_d * c_d^2.

    // Check principal submatrix inequality: r^2 * (a + b - 2 c)^2 < 4 * (a b - c^2).
    // a + b - 2 c = s_num / (a_d * b_d * c_d).
    let s_num = (a_n * b_d * c_d) as i128 + (b_n * a_d * c_d) as i128
        - 2 * (c_n as i128) * ((a_d * b_d) as i128);
    let s_abs = s_num.unsigned_abs();
    // LHS = r_n^2 * s_abs^2 / (r_d^2 * a_d^2 * b_d^2 * c_d^2)
    // RHS = 4 * det_num / (a_d * b_d * c_d^2)
    // Multiply both by r_d^2 * a_d^2 * b_d^2 * c_d^2:
    let stein_lhs = u256_mul_u128_exact(r_n * r_n, s_abs * s_abs);
    let stein_rhs = u256_mul_u128_exact(4_u128 * det_num, r_d * r_d * a_d * b_d);
    let principal_submatrix_admissible = u256_lt(stein_lhs, stein_rhs);

    // Universal correlation floor: rho = c / sqrt(a b) > (r^2 - 1) / (r^2 + 1).
    let r_n2 = r_n * r_n;
    let r_d2 = r_d * r_d;
    let sum_r = r_n2 + r_d2;
    let meets_correlation_floor = if r_n2 > r_d2 {
        if c_n <= 0 {
            false
        } else {
            let diff_r = r_n2 - r_d2;
            let lhs = u256_mul_u128_exact(sum_r * sum_r, c_abs * c_abs * a_d * b_d);
            let rhs = u256_mul_u128_exact(diff_r * diff_r, a_n * b_n * c_d * c_d);
            u256_lt(rhs, lhs)
        }
    } else if r_n2 == r_d2 {
        c_n > 0
    } else if c_n >= 0 {
        true
    } else {
        let diff_r = r_d2 - r_n2;
        let lhs = u256_mul_u128_exact(sum_r * sum_r, c_abs * c_abs * a_d * b_d);
        let rhs = u256_mul_u128_exact(diff_r * diff_r, a_n * b_n * c_d * c_d);
        u256_lt(lhs, rhs)
    };

    Ok(SparseGraphCorrelationVerdict {
        principal_submatrix_admissible,
        meets_correlation_floor,
        blocked_by_nonpositive_offdiag: r_n >= r_d && c_n <= 0,
    })
}

fn checked_add_u64(a: u64, b: u64) -> Result<u64, NoncommutingKypStorageReject> {
    match a.checked_add(b) {
        Some(v) => Ok(v),
        None => Err(NoncommutingKypStorageReject::Overflow),
    }
}

fn checked_sub_u64(a: u64, b: u64) -> Result<u64, NoncommutingKypStorageReject> {
    match a.checked_sub(b) {
        Some(v) => Ok(v),
        None => Err(NoncommutingKypStorageReject::Overflow),
    }
}

fn checked_mul_u64(a: u64, b: u64) -> Result<u64, NoncommutingKypStorageReject> {
    match a.checked_mul(b) {
        Some(v) => Ok(v),
        None => Err(NoncommutingKypStorageReject::Overflow),
    }
}

fn checked_band_scalars(d: u64, w: u64) -> Result<u64, NoncommutingKypStorageReject> {
    if w >= d {
        return Err(NoncommutingKypStorageReject::Domain);
    }
    let wp1 = match checked_add_u64(w, 1) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let d_wp1 = match checked_mul_u64(d, wp1) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let tri = match checked_mul_u64(w, wp1) {
        Ok(v) => v >> 1,
        Err(e) => return Err(e),
    };
    checked_sub_u64(d_wp1, tri)
}

/// Exact integer byte accounting for the periodic complex-interval storage models
/// `(PS9)-(PS11)` (`32` bytes per complex interval scalar): `Band`, `Hybrid`, and `Hss` include
/// workspace plus the fixed `64 MiB` verifier reserve in `modeled_peak_bytes`, whereas
/// `DensePacked` models only `all_phase_payload_bytes` (without the reserve).
///
/// Missing the strict byte ceiling (`modeled_peak_bytes >= cap_bytes`) returns `Ok` with
/// `fits_strictly_below_cap: false` rather than `Err(NoncommutingKypStorageReject::MarginFailed)`.
pub fn audit_periodic_storage_memory_budget(
    params: PeriodicMemoryBudgetParams,
) -> Result<PeriodicMemoryBudgetAudit, NoncommutingKypStorageReject> {
    if params.dimension < 2
        || params.dimension > MAX_MEMORY_DIM
        || params.phases == 0
        || params.phases > MAX_PERIOD_PHASES
    {
        return Err(NoncommutingKypStorageReject::Domain);
    }
    let d = params.dimension;
    let m = params.phases;

    let (factor_scalars, peak_bytes) = match params.scheme {
        PeriodicMemoryScheme::Band {
            half_bandwidth,
            transition_half_bandwidth,
        } => {
            let f_w = match checked_band_scalars(d, half_bandwidth) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            // Enforce w + 2 * b_t < d before doubling b_t so oversized b_t reports Domain.
            if transition_half_bandwidth > ((d - 1 - half_bandwidth) >> 1) {
                return Err(NoncommutingKypStorageReject::Domain);
            }
            let two_bt = match checked_mul_u64(transition_half_bandwidth, 2) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let v_res = match checked_add_u64(two_bt, half_bandwidth) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let f_v = match checked_band_scalars(d, v_res) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let trans_w = match checked_add_u64(two_bt, 1) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            // 32 * [M * f_b(d, w) + 8 * f_b(d, v) + 2 * d * (2*b_t + 1) + 8 * d] + 64 MiB.
            let t0 = match checked_mul_u64(m, f_w) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let t1 = match checked_mul_u64(f_v, 8) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let two_d = match checked_mul_u64(d, 2) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let t2 = match checked_mul_u64(two_d, trans_w) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let t3 = match checked_mul_u64(d, 8) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let s01 = match checked_add_u64(t0, t1) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let s012 = match checked_add_u64(s01, t2) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let total_scalars = match checked_add_u64(s012, t3) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let payload_bytes = match checked_mul_u64(total_scalars, COMPLEX_INTERVAL_BYTES) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let peak = match checked_add_u64(payload_bytes, VERIFIER_RESERVE_BYTES) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            (f_w, peak)
        }
        PeriodicMemoryScheme::Hybrid {
            half_bandwidth,
            update_rank,
            transition_half_bandwidth,
        } => {
            if update_rank == 0 || update_rank > d {
                return Err(NoncommutingKypStorageReject::Domain);
            }
            let f_w = match checked_band_scalars(d, half_bandwidth) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let r_plus_1 = match checked_add_u64(update_rank, 1) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let r_tri = match checked_mul_u64(update_rank, r_plus_1) {
                Ok(v) => v >> 1,
                Err(e) => return Err(e),
            };
            let d_r = match checked_mul_u64(d, update_rank) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let fw_dr = match checked_add_u64(f_w, d_r) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let f_hyb = match checked_add_u64(fw_dr, r_tri) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            // Enforce w + 2 * b_t < d before doubling b_t so oversized b_t reports Domain.
            if transition_half_bandwidth > ((d - 1 - half_bandwidth) >> 1) {
                return Err(NoncommutingKypStorageReject::Domain);
            }
            let two_bt = match checked_mul_u64(transition_half_bandwidth, 2) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let v_res = match checked_add_u64(two_bt, half_bandwidth) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let f_v = match checked_band_scalars(d, v_res) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let u_rank = match checked_mul_u64(update_rank, 2) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let trans_w = match checked_add_u64(two_bt, 1) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            // 32 * [M * f_{b+r} + f_b(d, v) + 2*d*(2r) + (2r)^2 + 2*d*(2*b_t+1) + 16*d] + 64 MiB.
            let t0 = match checked_mul_u64(m, f_hyb) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let two_d = match checked_mul_u64(d, 2) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let t2 = match checked_mul_u64(two_d, u_rank) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let t3 = match checked_mul_u64(u_rank, u_rank) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let t4 = match checked_mul_u64(two_d, trans_w) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let t5 = match checked_mul_u64(d, 16) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let s0 = match checked_add_u64(t0, f_v) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let s1 = match checked_add_u64(s0, t2) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let s2 = match checked_add_u64(s1, t3) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let s3 = match checked_add_u64(s2, t4) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let total_scalars = match checked_add_u64(s3, t5) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let payload_bytes = match checked_mul_u64(total_scalars, COMPLEX_INTERVAL_BYTES) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let peak = match checked_add_u64(payload_bytes, VERIFIER_RESERVE_BYTES) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            (f_hyb, peak)
        }
        PeriodicMemoryScheme::Hss { leaf_log2, rank } => {
            if leaf_log2 == 0 || leaf_log2 > 10 {
                return Err(NoncommutingKypStorageReject::Domain);
            }
            let leaf = 1_u64 << leaf_log2;
            if rank == 0 || rank > leaf {
                return Err(NoncommutingKypStorageReject::Domain);
            }
            let mut big_d = 1_u64;
            while big_d < d {
                big_d = match checked_mul_u64(big_d, 2) {
                    Ok(v) => v,
                    Err(e) => return Err(e),
                };
            }
            if big_d < leaf.saturating_mul(2) {
                return Err(NoncommutingKypStorageReject::Domain);
            }
            let q = big_d >> leaf_log2;
            // q >= 2 since big_d >= 2 * leaf, so 5 * q - 9 >= 1.
            // f_HSS = D*(leaf + 1)/2 + 2*D*r + (5*q - 9)*r^2.
            let h0 = match checked_mul_u64(big_d >> 1, leaf + 1) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let two_big_d = match checked_mul_u64(big_d, 2) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let h1 = match checked_mul_u64(two_big_d, rank) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let r_sq = match checked_mul_u64(rank, rank) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let h2 = match checked_mul_u64(5_u64 * q - 9_u64, r_sq) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let h01 = match checked_add_u64(h0, h1) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let f_hss = match checked_add_u64(h01, h2) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            // 32 * [(M + 4) * f_HSS + 16 * D] + 64 MiB.
            let m_plus_4 = match checked_add_u64(m, 4) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let s0 = match checked_mul_u64(m_plus_4, f_hss) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let s1 = match checked_mul_u64(big_d, 16) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let total_scalars = match checked_add_u64(s0, s1) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let payload_bytes = match checked_mul_u64(total_scalars, COMPLEX_INTERVAL_BYTES) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let peak = match checked_add_u64(payload_bytes, VERIFIER_RESERVE_BYTES) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            (f_hss, peak)
        }
        PeriodicMemoryScheme::DensePacked => {
            let d_plus_1 = match checked_add_u64(d, 1) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let f_dense = match checked_mul_u64(d, d_plus_1) {
                Ok(v) => v >> 1,
                Err(e) => return Err(e),
            };
            let m_dense = match checked_mul_u64(m, f_dense) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            let all_bytes = match checked_mul_u64(m_dense, COMPLEX_INTERVAL_BYTES) {
                Ok(v) => v,
                Err(e) => return Err(e),
            };
            (f_dense, all_bytes)
        }
    };

    let m_fac = match checked_mul_u64(m, factor_scalars) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let all_phase_payload_bytes = match checked_mul_u64(m_fac, COMPLEX_INTERVAL_BYTES) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let two_fac = match checked_mul_u64(factor_scalars, 2) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };
    let two_phase_bytes = match checked_mul_u64(two_fac, COMPLEX_INTERVAL_BYTES) {
        Ok(v) => v,
        Err(e) => return Err(e),
    };

    Ok(PeriodicMemoryBudgetAudit {
        factor_scalars_per_phase: factor_scalars,
        all_phase_payload_bytes,
        two_phase_bytes,
        modeled_peak_bytes: peak_bytes,
        fits_strictly_below_cap: peak_bytes < params.cap_bytes,
    })
}
