//! `core`-only, Charon/Aeneas-ready verification kernels for spectral-imbalance KYP phase
//! transitions, division-free rescaled-Schur `4 x 4` SPD checks, general period-4 SDD cyclic
//! Stein witnesses, and sparse nonnormal diagonal-metric / Bloch inverse certificates.
//!
//! Every entry point is loop-free and uses checked/bounded exact integer arithmetic in `i128` and
//! `u128` with explicit caller caps that rule out overflow unconditionally. Companion
//! real-analytic theorems live in `Mhd.Frontiers.NonintertwinedKypImbalanceAndIrreducibleSteinFrontiers`.

/// Exact `4 x 4` signed integer matrix in row-major order.
pub type Mat4 = [[i64; 4]; 4];

/// Exact `3 x 3` signed integer matrix in row-major order.
pub type Mat3 = [[i64; 3]; 3];

/// Exact `2 x 2` signed integer matrix in row-major order.
pub type Mat2 = [[i64; 2]; 2];

/// Exact `4 x 4` wide integer matrix in row-major order for intermediate products.
type Mat4Wide = [[i128; 4]; 4];

/// Cap on numerators and denominators in [`verify_spectral_imbalance_kyp_refutation`](super::verify_spectral_imbalance_kyp_refutation).
pub const MAX_KYP_IMBALANCE_PARAM: u64 = 10_000;

/// Cap on matrix entries in [`verify_rescaled_schur_spd4`](super::verify_rescaled_schur_spd4).
pub const MAX_SCHUR_ENTRY: i64 = 100_000;

/// Cap on positive rescaling factors in [`verify_rescaled_schur_spd4`](super::verify_rescaled_schur_spd4).
pub const MAX_SCHUR_SCALE: i64 = 100_000;

/// Cap on per-phase denominators `d_j` in [`verify_general_period4_sdd_stein`](super::verify_general_period4_sdd_stein).
pub const MAX_STEIN_DEN: i64 = 1_024;

/// Cap on propagator matrix entries `|A_j[r][c]|` in [`verify_general_period4_sdd_stein`](super::verify_general_period4_sdd_stein).
pub const MAX_STEIN_A_ENTRY: i64 = 1_024;

/// Cap on cyclic metric entries `|N_j[r][c]|` in [`verify_general_period4_sdd_stein`](super::verify_general_period4_sdd_stein).
pub const MAX_STEIN_N_ENTRY: i64 = 100_000;

/// Cap on matrix, diagonal weight, and Bloch parameters in
/// [`verify_sparse_nonnormal_diagonal_metric`](super::verify_sparse_nonnormal_diagonal_metric).
pub const MAX_DIAG_METRIC_ENTRY: i64 = 10_000;

/// Rejection reasons returned by the `core`-only kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpectralImbalanceKypSteinReject {
    /// Positivity, sign, symmetry, or parameter cap validation failed.
    Domain,
    /// Algebraic identity, strict diagonal dominance, or skew-symmetry verification failed.
    CertificateFailed,
}

/// Parameters for [`verify_spectral_imbalance_kyp_refutation`](super::verify_spectral_imbalance_kyp_refutation).
///
/// Represents rational `a = a_num / a_den`, `b = b_num / b_den`, `det(Q) = det_q_sign in {-1, +1}`,
/// positive `sigma = sigma_num / sigma_den`, KYP target `t = t_num / t_den`, and single-frequency
/// onset probe `W = w_num / w_den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpectralImbalanceKypParams {
    /// Numerator of upper-block skew scalar `a`.
    pub a_num: i64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Numerator of lower-block skew scalar `b`.
    pub b_num: i64,
    /// Positive denominator of `b`.
    pub b_den: u64,
    /// Determinant sign `det(Q)` of the orthogonal coupling block (`+1` or `-1`).
    pub det_q_sign: i8,
    /// Positive numerator of off-diagonal singular value `sigma`.
    pub sigma_num: u64,
    /// Positive denominator of `sigma`.
    pub sigma_den: u64,
    /// Positive numerator of KYP target `t`.
    pub t_num: u64,
    /// Positive denominator of `t`.
    pub t_den: u64,
    /// Positive numerator of single-frequency onset probe `W`.
    pub w_num: u64,
    /// Positive denominator of `W`.
    pub w_den: u64,
}

/// Audit summary returned by [`verify_spectral_imbalance_kyp_refutation`](super::verify_spectral_imbalance_kyp_refutation).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpectralImbalanceKypAudit {
    /// `true` iff `t < 4 / 3` (`3 * t_num < 4 * t_den`).
    pub below_four_thirds: bool,
    /// `true` iff `p_+ >= 7 / 12`, equivalently `35 * (a - b * det(Q))^2 >= 4 * sigma^2`.
    pub imbalance_meets_seven_twelfths: bool,
    /// `true` iff `p_+ > 7 / 12`, equivalently `35 * (a - b * det(Q))^2 > 4 * sigma^2`.
    pub imbalance_strictly_above_seven_twelfths: bool,
    /// `true` iff both `t < 4 / 3` and `35 * (a - b * det(Q))^2 >= 4 * sigma^2`, certifying
    /// all-frequency two-point KYP infeasibility for every symmetric 10-parameter `C`.
    pub all_omega_kyp_refuted: bool,
    /// `true` iff `128 * W^2 > 147`, certifying canonical single-frequency onset.
    pub canonical_single_freq_onset_above_147_128: bool,
    /// Exact numerator margin `35 * ((a_num * b_den - det_q * b_num * a_den) * sigma_den)^2 -
    /// 4 * (sigma_num * a_den * b_den)^2`.
    pub imbalance_margin_num: i128,
}

/// Parameters for [`verify_rescaled_schur_spd4`](super::verify_rescaled_schur_spd4).
///
/// Encodes a symmetric `4 x 4` integer matrix `m` together with positive rescaling integers
/// `(s1, s2, s3)` and reduced symmetric Schur complements `(b3, b2, b1)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RescaledSchurSpd4Params {
    /// Target `4 x 4` symmetric integer matrix.
    pub m: Mat4,
    /// Positive rescaling factor for step `4 -> 3`.
    pub s1: i64,
    /// Reduced `3 x 3` symmetric Schur complement satisfying `s1 * b3 = m[0][0] * m_tail - c c^T`.
    pub b3: Mat3,
    /// Positive rescaling factor for step `3 -> 2`.
    pub s2: i64,
    /// Reduced `2 x 2` symmetric Schur complement satisfying `s2 * b2 = b3[0][0] * b3_tail - c c^T`.
    pub b2: Mat2,
    /// Positive rescaling factor for step `2 -> 1`.
    pub s3: i64,
    /// Reduced `1 x 1` Schur complement satisfying `s3 * b1 = b2[0][0] * b2[1][1] - b2[1][0]^2`.
    pub b1: i64,
}

/// Audit summary returned by [`verify_rescaled_schur_spd4`](super::verify_rescaled_schur_spd4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RescaledSchurSpd4Audit {
    /// Minimum pivot among `(m[0][0], b3[0][0], b2[0][0], b1)`, guaranteed strictly positive.
    pub min_pivot: i64,
    /// Exact product `s1 * s2 * s3` of the three division-free rescaling denominators.
    pub total_scale_product: u128,
    /// Always `true` on `Ok`: certifies strict SPD of `m` via three rescaled Schur steps.
    pub strict_spd_certified: bool,
}

/// Parameters for [`verify_general_period4_sdd_stein`](super::verify_general_period4_sdd_stein).
///
/// Represents four cyclic propagators `T_j = (1 / d_j) * A_j` (`j = 0, 1, 2, 3`) and four
/// symmetric integer metrics `N_0..N_3`, each certified strictly positive definite via a
/// division-free [`RescaledSchurSpd4Params`] witness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GeneralPeriod4SddSteinParams {
    /// Positive integer denominators `[d_0, d_1, d_2, d_3]` for the four phases.
    pub dens: [i64; 4],
    /// Integer numerator matrices `[A_0, A_1, A_2, A_3]`.
    pub a_mats: [Mat4; 4],
    /// Symmetric SPD cyclic Lyapunov metrics `[N_0, N_1, N_2, N_3]` with rescaled-Schur witnesses.
    pub n_metrics: [RescaledSchurSpd4Params; 4],
}

/// Audit summary returned by [`verify_general_period4_sdd_stein`](super::verify_general_period4_sdd_stein).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GeneralPeriod4SddSteinAudit {
    /// Minimum rescaled-Schur pivot across all four metrics `N_0..N_3` (`> 0`).
    pub min_metric_pivot: i64,
    /// Minimum strict diagonal dominance margin across all four cyclic residuals `R_0..R_3` (`> 0`).
    pub min_residual_sdd_margin: i128,
    /// Exact trace of the integer monodromy `M = A_3 * A_2 * A_1 * A_0`.
    pub monodromy_trace: i128,
    /// Exact off-diagonal L1 norm of `M = A_3 * A_2 * A_1 * A_0`.
    pub monodromy_offdiag_l1: u128,
    /// `true` iff at least one phase matrix `A_j` satisfies `A_j^T A_j != A_j A_j^T`.
    pub any_phase_nonnormal: bool,
    /// `true` iff the integer monodromy `M` satisfies `M^T M != M M^T`.
    pub monodromy_nonnormal: bool,
    /// Always `true` on `Ok`: certifies strict SPD of all `N_j` and all residuals `R_j`.
    pub strict_contraction_certified: bool,
}

/// Parameters for [`verify_sparse_nonnormal_diagonal_metric`](super::verify_sparse_nonnormal_diagonal_metric).
///
/// Verifies exact `P`-skew-symmetry `S_hat^T P + P S_hat = 0` for a diagonal metric
/// `P = diag(p_diag)` and a `4 x 4` generator `s_hat`, alongside the exact 3D Bloch inverse
/// denominator `(a^2 + s^2) > 0` for `a = bloch_a_num / bloch_a_den`, `s = bloch_s_num / bloch_s_den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SparseNonnormalDiagMetricParams {
    /// `4 x 4` integer generator `S_hat`.
    pub s_hat: Mat4,
    /// Strictly positive diagonal entries of the treewidth-0 Lyapunov metric `P = diag(p_diag)`.
    pub p_diag: [i64; 4],
    /// Numerator of Bloch scalar part `a`.
    pub bloch_a_num: i64,
    /// Positive denominator of Bloch scalar part `a`.
    pub bloch_a_den: u64,
    /// Numerator of Bloch skew part `s`.
    pub bloch_s_num: i64,
    /// Positive denominator of Bloch skew part `s`.
    pub bloch_s_den: u64,
}

/// Audit summary returned by [`verify_sparse_nonnormal_diagonal_metric`](super::verify_sparse_nonnormal_diagonal_metric).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SparseNonnormalDiagMetricAudit {
    /// `true` iff `S_hat^T S_hat != S_hat S_hat^T`.
    pub s_hat_nonnormal: bool,
    /// Minimum entry of `p_diag` (`> 0`).
    pub min_p_diag: i64,
    /// Maximum entry of `p_diag` (`>= min_p_diag`).
    pub max_p_diag: i64,
    /// `true` iff `bloch_s_num != 0` (nonzero antisymmetric part in `(a I + s [u]_x)^{-1}`).
    pub bloch_antisymmetric_part_nonzero: bool,
    /// Strictly positive numerator `(a_num * s_den)^2 + (s_num * a_den)^2` of `a^2 + s^2`.
    pub bloch_inverse_denom_num: u128,
    /// Always `true` on `Ok`: certifies `P > 0` diagonal, `S_hat^T P + P S_hat = 0`, and
    /// invertibility of `a I + s [u]_x` on `R^3` (`a != 0` and `a^2 + s^2 > 0`).
    pub p_skew_certified: bool,
}

fn abs_le_i64(x: i64, cap: i64) -> bool {
    x >= -cap && x <= cap
}

fn abs_i128(x: i128) -> i128 {
    if x < 0 { -x } else { x }
}

fn min_i64(a: i64, b: i64) -> i64 {
    if a < b { a } else { b }
}

fn max_i64(a: i64, b: i64) -> i64 {
    if a > b { a } else { b }
}

fn min_i128(a: i128, b: i128) -> i128 {
    if a < b { a } else { b }
}

fn mat4_row_bounded(row: [i64; 4], cap: i64) -> bool {
    abs_le_i64(row[0], cap)
        && abs_le_i64(row[1], cap)
        && abs_le_i64(row[2], cap)
        && abs_le_i64(row[3], cap)
}

fn mat4_bounded(m: Mat4, cap: i64) -> bool {
    mat4_row_bounded(m[0], cap)
        && mat4_row_bounded(m[1], cap)
        && mat4_row_bounded(m[2], cap)
        && mat4_row_bounded(m[3], cap)
}

fn mat3_bounded(m: Mat3, cap: i64) -> bool {
    abs_le_i64(m[0][0], cap)
        && abs_le_i64(m[0][1], cap)
        && abs_le_i64(m[0][2], cap)
        && abs_le_i64(m[1][0], cap)
        && abs_le_i64(m[1][1], cap)
        && abs_le_i64(m[1][2], cap)
        && abs_le_i64(m[2][0], cap)
        && abs_le_i64(m[2][1], cap)
        && abs_le_i64(m[2][2], cap)
}

fn mat2_bounded(m: Mat2, cap: i64) -> bool {
    abs_le_i64(m[0][0], cap)
        && abs_le_i64(m[0][1], cap)
        && abs_le_i64(m[1][0], cap)
        && abs_le_i64(m[1][1], cap)
}

fn mat4_is_symmetric(m: Mat4) -> bool {
    m[0][1] == m[1][0]
        && m[0][2] == m[2][0]
        && m[0][3] == m[3][0]
        && m[1][2] == m[2][1]
        && m[1][3] == m[3][1]
        && m[2][3] == m[3][2]
}

fn mat3_is_symmetric(m: Mat3) -> bool {
    m[0][1] == m[1][0] && m[0][2] == m[2][0] && m[1][2] == m[2][1]
}

fn mat2_is_symmetric(m: Mat2) -> bool {
    m[0][1] == m[1][0]
}

fn mat4_to_wide(m: Mat4) -> Mat4Wide {
    [
        [
            m[0][0] as i128,
            m[0][1] as i128,
            m[0][2] as i128,
            m[0][3] as i128,
        ],
        [
            m[1][0] as i128,
            m[1][1] as i128,
            m[1][2] as i128,
            m[1][3] as i128,
        ],
        [
            m[2][0] as i128,
            m[2][1] as i128,
            m[2][2] as i128,
            m[2][3] as i128,
        ],
        [
            m[3][0] as i128,
            m[3][1] as i128,
            m[3][2] as i128,
            m[3][3] as i128,
        ],
    ]
}

fn mat4_wide_transpose(a: Mat4Wide) -> Mat4Wide {
    [
        [a[0][0], a[1][0], a[2][0], a[3][0]],
        [a[0][1], a[1][1], a[2][1], a[3][1]],
        [a[0][2], a[1][2], a[2][2], a[3][2]],
        [a[0][3], a[1][3], a[2][3], a[3][3]],
    ]
}

fn mat4_wide_mul_entry(a: Mat4Wide, b: Mat4Wide, r: usize, c: usize) -> i128 {
    a[r][0] * b[0][c] + a[r][1] * b[1][c] + a[r][2] * b[2][c] + a[r][3] * b[3][c]
}

fn mat4_wide_mul_row(a: Mat4Wide, b: Mat4Wide, r: usize) -> [i128; 4] {
    [
        mat4_wide_mul_entry(a, b, r, 0),
        mat4_wide_mul_entry(a, b, r, 1),
        mat4_wide_mul_entry(a, b, r, 2),
        mat4_wide_mul_entry(a, b, r, 3),
    ]
}

fn mat4_wide_mul(a: Mat4Wide, b: Mat4Wide) -> Mat4Wide {
    [
        mat4_wide_mul_row(a, b, 0),
        mat4_wide_mul_row(a, b, 1),
        mat4_wide_mul_row(a, b, 2),
        mat4_wide_mul_row(a, b, 3),
    ]
}

fn mat4_wide_eq_row(a: [i128; 4], b: [i128; 4]) -> bool {
    a[0] == b[0] && a[1] == b[1] && a[2] == b[2] && a[3] == b[3]
}

fn mat4_wide_eq(a: Mat4Wide, b: Mat4Wide) -> bool {
    mat4_wide_eq_row(a[0], b[0])
        && mat4_wide_eq_row(a[1], b[1])
        && mat4_wide_eq_row(a[2], b[2])
        && mat4_wide_eq_row(a[3], b[3])
}

fn mat4_wide_is_nonnormal(a: Mat4Wide) -> bool {
    let at = mat4_wide_transpose(a);
    let ata = mat4_wide_mul(at, a);
    let aat = mat4_wide_mul(a, at);
    !mat4_wide_eq(ata, aat)
}

fn mat4_wide_sdd_min_margin(m: Mat4Wide) -> i128 {
    let m0 = m[0][0] - abs_i128(m[0][1]) - abs_i128(m[0][2]) - abs_i128(m[0][3]);
    let m1 = m[1][1] - abs_i128(m[1][0]) - abs_i128(m[1][2]) - abs_i128(m[1][3]);
    let m2 = m[2][2] - abs_i128(m[2][0]) - abs_i128(m[2][1]) - abs_i128(m[2][3]);
    let m3 = m[3][3] - abs_i128(m[3][0]) - abs_i128(m[3][1]) - abs_i128(m[3][2]);
    min_i128(min_i128(m0, m1), min_i128(m2, m3))
}

fn stein_phase_residual(d: i64, a: Mat4, n_cur: Mat4, n_next: Mat4) -> Mat4Wide {
    let d2 = (d as i128) * (d as i128);
    let aw = mat4_to_wide(a);
    let atw = mat4_wide_transpose(aw);
    let n_next_w = mat4_to_wide(n_next);
    let quad = mat4_wide_mul(atw, mat4_wide_mul(n_next_w, aw));
    let n_cur_w = mat4_to_wide(n_cur);
    [
        [
            d2 * n_cur_w[0][0] - quad[0][0],
            d2 * n_cur_w[0][1] - quad[0][1],
            d2 * n_cur_w[0][2] - quad[0][2],
            d2 * n_cur_w[0][3] - quad[0][3],
        ],
        [
            d2 * n_cur_w[1][0] - quad[1][0],
            d2 * n_cur_w[1][1] - quad[1][1],
            d2 * n_cur_w[1][2] - quad[1][2],
            d2 * n_cur_w[1][3] - quad[1][3],
        ],
        [
            d2 * n_cur_w[2][0] - quad[2][0],
            d2 * n_cur_w[2][1] - quad[2][1],
            d2 * n_cur_w[2][2] - quad[2][2],
            d2 * n_cur_w[2][3] - quad[2][3],
        ],
        [
            d2 * n_cur_w[3][0] - quad[3][0],
            d2 * n_cur_w[3][1] - quad[3][1],
            d2 * n_cur_w[3][2] - quad[3][2],
            d2 * n_cur_w[3][3] - quad[3][3],
        ],
    ]
}

/// Verify the sharp spectral-imbalance two-point KYP phase transition (`p_+ >= 7 / 12` iff
/// `35 * (a - b * det(Q))^2 >= 4 * sigma^2`) and the canonical single-frequency onset (`128 W^2 > 147`).
pub fn verify_spectral_imbalance_kyp_refutation(
    params: SpectralImbalanceKypParams,
) -> Result<SpectralImbalanceKypAudit, SpectralImbalanceKypSteinReject> {
    let cap_i64 = MAX_KYP_IMBALANCE_PARAM as i64;
    let domain_ok = abs_le_i64(params.a_num, cap_i64)
        && params.a_den >= 1
        && params.a_den <= MAX_KYP_IMBALANCE_PARAM
        && abs_le_i64(params.b_num, cap_i64)
        && params.b_den >= 1
        && params.b_den <= MAX_KYP_IMBALANCE_PARAM
        && (params.det_q_sign == 1 || params.det_q_sign == -1)
        && params.sigma_num >= 1
        && params.sigma_num <= MAX_KYP_IMBALANCE_PARAM
        && params.sigma_den >= 1
        && params.sigma_den <= MAX_KYP_IMBALANCE_PARAM
        && params.t_num >= 1
        && params.t_num <= MAX_KYP_IMBALANCE_PARAM
        && params.t_den >= 1
        && params.t_den <= MAX_KYP_IMBALANCE_PARAM
        && params.w_num >= 1
        && params.w_num <= MAX_KYP_IMBALANCE_PARAM
        && params.w_den >= 1
        && params.w_den <= MAX_KYP_IMBALANCE_PARAM;
    if !domain_ok {
        return Err(SpectralImbalanceKypSteinReject::Domain);
    }

    let a_num = params.a_num as i128;
    let a_den = params.a_den as i128;
    let b_num = params.b_num as i128;
    let b_den = params.b_den as i128;
    let dq = params.det_q_sign as i128;
    let s_num = params.sigma_num as i128;
    let s_den = params.sigma_den as i128;

    let delta_num = a_num * b_den - dq * b_num * a_den;
    let delta_den = a_den * b_den;
    let lhs_root = delta_num * s_den;
    let rhs_root = s_num * delta_den;
    let lhs = 35 * lhs_root * lhs_root;
    let rhs = 4 * rhs_root * rhs_root;
    let margin = lhs - rhs;

    let below_four_thirds = 3u128 * (params.t_num as u128) < 4u128 * (params.t_den as u128);
    let imbalance_meets_seven_twelfths = margin >= 0;
    let imbalance_strictly_above_seven_twelfths = margin > 0;
    let all_omega_kyp_refuted = below_four_thirds && imbalance_meets_seven_twelfths;

    let wn = params.w_num as u128;
    let wd = params.w_den as u128;
    let canonical_single_freq_onset_above_147_128 = 128u128 * wn * wn > 147u128 * wd * wd;

    Ok(SpectralImbalanceKypAudit {
        below_four_thirds,
        imbalance_meets_seven_twelfths,
        imbalance_strictly_above_seven_twelfths,
        all_omega_kyp_refuted,
        canonical_single_freq_onset_above_147_128,
        imbalance_margin_num: margin,
    })
}

fn check_schur_4_to_3(m: Mat4, s1: i64, b3: Mat3) -> bool {
    let p = m[0][0] as i128;
    let s = s1 as i128;
    s * (b3[0][0] as i128) == p * (m[1][1] as i128) - (m[1][0] as i128) * (m[1][0] as i128)
        && s * (b3[0][1] as i128) == p * (m[1][2] as i128) - (m[1][0] as i128) * (m[2][0] as i128)
        && s * (b3[0][2] as i128) == p * (m[1][3] as i128) - (m[1][0] as i128) * (m[3][0] as i128)
        && s * (b3[1][0] as i128) == p * (m[2][1] as i128) - (m[2][0] as i128) * (m[1][0] as i128)
        && s * (b3[1][1] as i128) == p * (m[2][2] as i128) - (m[2][0] as i128) * (m[2][0] as i128)
        && s * (b3[1][2] as i128) == p * (m[2][3] as i128) - (m[2][0] as i128) * (m[3][0] as i128)
        && s * (b3[2][0] as i128) == p * (m[3][1] as i128) - (m[3][0] as i128) * (m[1][0] as i128)
        && s * (b3[2][1] as i128) == p * (m[3][2] as i128) - (m[3][0] as i128) * (m[2][0] as i128)
        && s * (b3[2][2] as i128) == p * (m[3][3] as i128) - (m[3][0] as i128) * (m[3][0] as i128)
}

fn check_schur_3_to_2(b3: Mat3, s2: i64, b2: Mat2) -> bool {
    let p = b3[0][0] as i128;
    let s = s2 as i128;
    s * (b2[0][0] as i128) == p * (b3[1][1] as i128) - (b3[1][0] as i128) * (b3[1][0] as i128)
        && s * (b2[0][1] as i128)
            == p * (b3[1][2] as i128) - (b3[1][0] as i128) * (b3[2][0] as i128)
        && s * (b2[1][0] as i128)
            == p * (b3[2][1] as i128) - (b3[2][0] as i128) * (b3[1][0] as i128)
        && s * (b2[1][1] as i128)
            == p * (b3[2][2] as i128) - (b3[2][0] as i128) * (b3[2][0] as i128)
}

fn check_schur_2_to_1(b2: Mat2, s3: i64, b1: i64) -> bool {
    let p = b2[0][0] as i128;
    let s = s3 as i128;
    s * (b1 as i128) == p * (b2[1][1] as i128) - (b2[1][0] as i128) * (b2[1][0] as i128)
}

/// Verify strict positive definiteness of a symmetric `4 x 4` integer matrix via three
/// division-free rescaled Schur complement steps (`s_k * B_{next} = p_k * B_{tail} - c c^T`).
pub fn verify_rescaled_schur_spd4(
    params: RescaledSchurSpd4Params,
) -> Result<RescaledSchurSpd4Audit, SpectralImbalanceKypSteinReject> {
    let domain_ok = mat4_bounded(params.m, MAX_SCHUR_ENTRY)
        && mat3_bounded(params.b3, MAX_SCHUR_ENTRY)
        && mat2_bounded(params.b2, MAX_SCHUR_ENTRY)
        && params.s1 >= 1
        && params.s1 <= MAX_SCHUR_SCALE
        && params.s2 >= 1
        && params.s2 <= MAX_SCHUR_SCALE
        && params.s3 >= 1
        && params.s3 <= MAX_SCHUR_SCALE
        && params.m[0][0] >= 1
        && params.b3[0][0] >= 1
        && params.b2[0][0] >= 1
        && params.b1 >= 1
        && params.b1 <= MAX_SCHUR_ENTRY
        && mat4_is_symmetric(params.m)
        && mat3_is_symmetric(params.b3)
        && mat2_is_symmetric(params.b2);
    if !domain_ok {
        return Err(SpectralImbalanceKypSteinReject::Domain);
    }

    let ok_43 = check_schur_4_to_3(params.m, params.s1, params.b3);
    let ok_32 = check_schur_3_to_2(params.b3, params.s2, params.b2);
    let ok_21 = check_schur_2_to_1(params.b2, params.s3, params.b1);
    if !(ok_43 && ok_32 && ok_21) {
        return Err(SpectralImbalanceKypSteinReject::CertificateFailed);
    }

    let min_pivot = min_i64(
        min_i64(params.m[0][0], params.b3[0][0]),
        min_i64(params.b2[0][0], params.b1),
    );
    let total_scale_product = (params.s1 as u128) * (params.s2 as u128) * (params.s3 as u128);

    Ok(RescaledSchurSpd4Audit {
        min_pivot,
        total_scale_product,
        strict_spd_certified: true,
    })
}

/// Verify a general period-4, `4 x 4` cyclic Stein certificate with arbitrary per-phase
/// denominators `d_0..d_3`, certifying strict SPD of all four metrics `N_j` via division-free
/// rescaled Schur complements and strict diagonal dominance of all four exact residuals
/// `R_j = d_j^2 * N_j - A_j^T N_{(j+1)%4} A_j`.
pub fn verify_general_period4_sdd_stein(
    params: GeneralPeriod4SddSteinParams,
) -> Result<GeneralPeriod4SddSteinAudit, SpectralImbalanceKypSteinReject> {
    let dens_ok = params.dens[0] >= 1
        && params.dens[0] <= MAX_STEIN_DEN
        && params.dens[1] >= 1
        && params.dens[1] <= MAX_STEIN_DEN
        && params.dens[2] >= 1
        && params.dens[2] <= MAX_STEIN_DEN
        && params.dens[3] >= 1
        && params.dens[3] <= MAX_STEIN_DEN;
    let a_ok = mat4_bounded(params.a_mats[0], MAX_STEIN_A_ENTRY)
        && mat4_bounded(params.a_mats[1], MAX_STEIN_A_ENTRY)
        && mat4_bounded(params.a_mats[2], MAX_STEIN_A_ENTRY)
        && mat4_bounded(params.a_mats[3], MAX_STEIN_A_ENTRY);
    let n_bounds_ok = mat4_bounded(params.n_metrics[0].m, MAX_STEIN_N_ENTRY)
        && mat4_bounded(params.n_metrics[1].m, MAX_STEIN_N_ENTRY)
        && mat4_bounded(params.n_metrics[2].m, MAX_STEIN_N_ENTRY)
        && mat4_bounded(params.n_metrics[3].m, MAX_STEIN_N_ENTRY);
    if !(dens_ok && a_ok && n_bounds_ok) {
        return Err(SpectralImbalanceKypSteinReject::Domain);
    }

    let s0 = verify_rescaled_schur_spd4(params.n_metrics[0])?;
    let s1 = verify_rescaled_schur_spd4(params.n_metrics[1])?;
    let s2 = verify_rescaled_schur_spd4(params.n_metrics[2])?;
    let s3 = verify_rescaled_schur_spd4(params.n_metrics[3])?;
    let min_metric_pivot = min_i64(
        min_i64(s0.min_pivot, s1.min_pivot),
        min_i64(s2.min_pivot, s3.min_pivot),
    );

    let n0 = params.n_metrics[0].m;
    let n1 = params.n_metrics[1].m;
    let n2 = params.n_metrics[2].m;
    let n3 = params.n_metrics[3].m;

    let r0 = stein_phase_residual(params.dens[0], params.a_mats[0], n0, n1);
    let r1 = stein_phase_residual(params.dens[1], params.a_mats[1], n1, n2);
    let r2 = stein_phase_residual(params.dens[2], params.a_mats[2], n2, n3);
    let r3 = stein_phase_residual(params.dens[3], params.a_mats[3], n3, n0);
    let mr0 = mat4_wide_sdd_min_margin(r0);
    let mr1 = mat4_wide_sdd_min_margin(r1);
    let mr2 = mat4_wide_sdd_min_margin(r2);
    let mr3 = mat4_wide_sdd_min_margin(r3);
    let min_residual_sdd_margin = min_i128(min_i128(mr0, mr1), min_i128(mr2, mr3));

    if min_residual_sdd_margin <= 0 {
        return Err(SpectralImbalanceKypSteinReject::CertificateFailed);
    }

    let a0w = mat4_to_wide(params.a_mats[0]);
    let a1w = mat4_to_wide(params.a_mats[1]);
    let a2w = mat4_to_wide(params.a_mats[2]);
    let a3w = mat4_to_wide(params.a_mats[3]);
    let any_phase_nonnormal = mat4_wide_is_nonnormal(a0w)
        || mat4_wide_is_nonnormal(a1w)
        || mat4_wide_is_nonnormal(a2w)
        || mat4_wide_is_nonnormal(a3w);

    let m01 = mat4_wide_mul(a1w, a0w);
    let m012 = mat4_wide_mul(a2w, m01);
    let mono = mat4_wide_mul(a3w, m012);
    let monodromy_trace = mono[0][0] + mono[1][1] + mono[2][2] + mono[3][3];
    let monodromy_offdiag_l1 = (abs_i128(mono[0][1])
        + abs_i128(mono[0][2])
        + abs_i128(mono[0][3])
        + abs_i128(mono[1][0])
        + abs_i128(mono[1][2])
        + abs_i128(mono[1][3])
        + abs_i128(mono[2][0])
        + abs_i128(mono[2][1])
        + abs_i128(mono[2][3])
        + abs_i128(mono[3][0])
        + abs_i128(mono[3][1])
        + abs_i128(mono[3][2])) as u128;
    let monodromy_nonnormal = mat4_wide_is_nonnormal(mono);

    Ok(GeneralPeriod4SddSteinAudit {
        min_metric_pivot,
        min_residual_sdd_margin,
        monodromy_trace,
        monodromy_offdiag_l1,
        any_phase_nonnormal,
        monodromy_nonnormal,
        strict_contraction_certified: true,
    })
}

fn check_p_skew_pair(s_hat: Mat4, p_diag: [i64; 4], r: usize, c: usize) -> bool {
    (p_diag[r] as i128) * (s_hat[r][c] as i128) + (s_hat[c][r] as i128) * (p_diag[c] as i128) == 0
}

/// Verify exact `P`-skew-symmetry `S_hat^T P + P S_hat = 0` for a treewidth-0 positive diagonal
/// metric `P = diag(p_diag)` and a `4 x 4` generator `S_hat`, plus exact 3D invertibility
/// (`a != 0` and `a^2 + s^2 > 0`) of `(a I + s [u]_x)`.
pub fn verify_sparse_nonnormal_diagonal_metric(
    params: SparseNonnormalDiagMetricParams,
) -> Result<SparseNonnormalDiagMetricAudit, SpectralImbalanceKypSteinReject> {
    let cap_u64 = MAX_DIAG_METRIC_ENTRY as u64;
    let domain_ok = mat4_bounded(params.s_hat, MAX_DIAG_METRIC_ENTRY)
        && params.p_diag[0] >= 1
        && params.p_diag[0] <= MAX_DIAG_METRIC_ENTRY
        && params.p_diag[1] >= 1
        && params.p_diag[1] <= MAX_DIAG_METRIC_ENTRY
        && params.p_diag[2] >= 1
        && params.p_diag[2] <= MAX_DIAG_METRIC_ENTRY
        && params.p_diag[3] >= 1
        && params.p_diag[3] <= MAX_DIAG_METRIC_ENTRY
        && abs_le_i64(params.bloch_a_num, MAX_DIAG_METRIC_ENTRY)
        && params.bloch_a_num != 0
        && params.bloch_a_den >= 1
        && params.bloch_a_den <= cap_u64
        && abs_le_i64(params.bloch_s_num, MAX_DIAG_METRIC_ENTRY)
        && params.bloch_s_den >= 1
        && params.bloch_s_den <= cap_u64;
    if !domain_ok {
        return Err(SpectralImbalanceKypSteinReject::Domain);
    }

    let p_skew_ok = check_p_skew_pair(params.s_hat, params.p_diag, 0, 0)
        && check_p_skew_pair(params.s_hat, params.p_diag, 1, 1)
        && check_p_skew_pair(params.s_hat, params.p_diag, 2, 2)
        && check_p_skew_pair(params.s_hat, params.p_diag, 3, 3)
        && check_p_skew_pair(params.s_hat, params.p_diag, 0, 1)
        && check_p_skew_pair(params.s_hat, params.p_diag, 0, 2)
        && check_p_skew_pair(params.s_hat, params.p_diag, 0, 3)
        && check_p_skew_pair(params.s_hat, params.p_diag, 1, 2)
        && check_p_skew_pair(params.s_hat, params.p_diag, 1, 3)
        && check_p_skew_pair(params.s_hat, params.p_diag, 2, 3);
    if !p_skew_ok {
        return Err(SpectralImbalanceKypSteinReject::CertificateFailed);
    }

    let s_hat_nonnormal = mat4_wide_is_nonnormal(mat4_to_wide(params.s_hat));
    let min_p_diag = min_i64(
        min_i64(params.p_diag[0], params.p_diag[1]),
        min_i64(params.p_diag[2], params.p_diag[3]),
    );
    let max_p_diag = max_i64(
        max_i64(params.p_diag[0], params.p_diag[1]),
        max_i64(params.p_diag[2], params.p_diag[3]),
    );

    let a_term = (params.bloch_a_num as i128) * (params.bloch_s_den as i128);
    let s_term = (params.bloch_s_num as i128) * (params.bloch_a_den as i128);
    let bloch_inverse_denom_num = (a_term * a_term + s_term * s_term) as u128;

    Ok(SparseNonnormalDiagMetricAudit {
        s_hat_nonnormal,
        min_p_diag,
        max_p_diag,
        bloch_antisymmetric_part_nonzero: params.bloch_s_num != 0,
        bloch_inverse_denom_num,
        p_skew_certified: true,
    })
}
