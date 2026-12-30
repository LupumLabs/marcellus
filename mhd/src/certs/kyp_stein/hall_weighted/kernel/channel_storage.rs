//! Channel-weighted high-block KYP closure, signed-channel dual noncommutative
//! completion dichotomy, three-regime orthogonal matrix minimax, universal
//! periodic rank-amortization condition barrier and `< 1 GiB` temporal budgets, exact
//! Haynsworth signed-inertia indefinite-base KYP verification, and chordal-path Sylvester minor
//! collapse.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

use super::HallWeightedReject;
use crate::exact_limbs::{
    U256, U512, u256_add, u256_le, u256_mul_u128, u256_mul_u128_exact, u256_sub, u512_add,
    u512_from_u64, u512_from_u256, u512_le, u512_lt, u512_mul_u64, u512_mul_u128, u512_sub,
};

/// Inclusive numerator/denominator cap (`100_000`) for [`verify_robust_channel_kyp_closure`](super::super::verify_robust_channel_kyp_closure).
pub const MAX_CHANNEL_PARAM: u64 = 100_000;

/// Inclusive magnitude/denominator cap (`10_000`) for [`classify_signed_channel_kyp_optimum`](super::super::classify_signed_channel_kyp_optimum)
/// and [`classify_orthogonal_two_channel_minimax`](super::super::classify_orthogonal_two_channel_minimax).
pub const MAX_SIGNED_CHANNEL_PARAM: u64 = 10_000;

/// Inclusive period cap (`10_000`) for [`verify_periodic_amortization_and_temporal_budget`](super::super::verify_periodic_amortization_and_temporal_budget).
pub const MAX_PERIOD_M: u64 = 10_000;

/// Inclusive low-block real dimension cap (`16_384`) for temporal storage budgeting.
pub const MAX_TEMPORAL_DIM: u64 = 16_384;

/// Strict workstation temporal allocation cap (`1 GiB = 2^30` bytes) enforced by
/// [`verify_periodic_amortization_and_temporal_budget`](super::super::verify_periodic_amortization_and_temporal_budget).
pub const MAX_TEMPORAL_BUDGET_BYTES: u64 = 1_u64 << 30;

/// Inclusive diagonal-base dimension cap (`8`) for [`verify_haynsworth_signed_inertia_kyp`](super::super::verify_haynsworth_signed_inertia_kyp).
pub const MAX_INERTIA_DIM: usize = 8;

/// Inclusive integer magnitude/scale cap (`100`) for [`verify_haynsworth_signed_inertia_kyp`](super::super::verify_haynsworth_signed_inertia_kyp).
pub const MAX_INERTIA_PARAM: u64 = 100;

/// Inclusive chain length cap (`32`) for [`verify_chordal_path_spd`](super::super::verify_chordal_path_spd).
pub const MAX_CHORDAL_N: usize = 32;

/// Inclusive numerator/denominator cap (`100`) for [`verify_chordal_path_spd`](super::super::verify_chordal_path_spd).
pub const MAX_CHORDAL_PARAM: u64 = 100;

/// Parameters for [`verify_robust_channel_kyp_closure`](super::super::verify_robust_channel_kyp_closure):
/// verifies the division-free separate-channel optimum `mu_L * (4 alpha^2 kappa^2 - 1) > (p + 2 alpha d)^2`
/// attained at `c_* = (2 alpha kappa^2 p + d) / (p + 2 alpha d)` and audits a caller-supplied
/// candidate storage weight `c = c_num / c_den` for the coupled KYP Schur penalty
/// `N_E(c) = kappa^2 E_p^* E_p + c (E_p^* E_d + E_d^* E_p) + (4 alpha c - 1) E_d^* E_d` and
/// high-block determinant `Delta(c) = kappa^2 (4 alpha c - 1) - c^2`.
///
/// See [`crate::certs::kyp_stein::hall_weighted::verify_robust_channel_kyp_closure`] for full caller premises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RobustChannelKypParams {
    /// Positive high-block coercivity `alpha = alpha_num / alpha_den`.
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Positive high-block gain `kappa = kappa_num / kappa_den` obeying `2 * alpha * kappa > 1`.
    pub kappa_num: u64,
    /// Positive denominator of `kappa`.
    pub kappa_den: u64,
    /// Nonnegative `p`-channel cross-coupling norm `p = p_num / p_den` (`p` and `d` not both zero).
    pub p_num: u64,
    /// Positive denominator of `p`.
    pub p_den: u64,
    /// Nonnegative `d`-channel cross-coupling norm `d = d_num / d_den` (`p` and `d` not both zero).
    pub d_num: u64,
    /// Positive denominator of `d`.
    pub d_den: u64,
    /// Positive low-block Gram floor `mu_L = mu_l_num / mu_l_den`.
    pub mu_l_num: u64,
    /// Positive denominator of `mu_L`.
    pub mu_l_den: u64,
    /// Positive candidate storage weight `c = c_num / c_den` to audit directly.
    pub c_num: u64,
    /// Positive denominator of `c`.
    pub c_den: u64,
}

/// Exact audit returned by [`verify_robust_channel_kyp_closure`](super::super::verify_robust_channel_kyp_closure).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RobustChannelKypSummary {
    /// `true` iff the optimal robust gate `mu_L * mu > (p + 2 alpha d)^2` holds.
    pub optimal_gate_passes: bool,
    /// `true` iff the candidate weight `c` lies inside the positive-definite interval `Delta(c) > 0`.
    pub candidate_in_pd_interval: bool,
    /// `true` iff `Delta(c) > 0` and `mu_L * Delta(c) > kappa^2 p^2 + 2 c p d + (4 alpha c - 1) d^2`.
    pub candidate_gate_passes: bool,
    /// `true` iff `c == c_* = (2 alpha kappa^2 p + d) / (p + 2 alpha d)` identically.
    pub candidate_equals_c_star: bool,
}

/// Parameters for [`classify_signed_channel_kyp_optimum`](super::super::classify_signed_channel_kyp_optimum):
/// classifies any signed scalar/aligned channel pair `E_p = e_p U`, `E_d = e_d U`
/// (`||U||_2 = 1`, `(e_p, e_d) != (0, 0)`) across the exact two-regime dichotomy governed by
/// `Q_sign = kappa^2 e_p^2 + 4 alpha kappa^2 e_p e_d + e_d^2`.
///
/// See [`crate::certs::kyp_stein::hall_weighted::classify_signed_channel_kyp_optimum`] for full caller premises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedChannelParams {
    /// Positive high-block coercivity `alpha = alpha_num / alpha_den`.
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Positive high-block gain `kappa = kappa_num / kappa_den` obeying `2 * alpha * kappa > 1`.
    pub kappa_num: u64,
    /// Positive denominator of `kappa`.
    pub kappa_den: u64,
    /// Signed `p`-channel scalar `e_p = ep_num / ep_den` (`ep_num` and `ed_num` not both zero).
    pub ep_num: i64,
    /// Positive denominator of `e_p`.
    pub ep_den: u64,
    /// Signed `d`-channel scalar `e_d = ed_num / ed_den`.
    pub ed_num: i64,
    /// Positive denominator of `e_d`.
    pub ed_den: u64,
    /// Positive low-block Gram floor `mu_L = mu_l_num / mu_l_den`.
    pub mu_l_num: u64,
    /// Positive denominator of `mu_L`.
    pub mu_l_den: u64,
}

/// Exact classification of signed channel KYP optimization.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SignedChannelRegime {
    /// `Q_sign > 0`: unique interior optimum `c_*^(1) = (2 alpha kappa^2 e_p + e_d) / (e_p + 2 alpha e_d)`
    /// inside `(c_min, c_max)` attaining `(e_p + 2 alpha e_d)^2 / mu`.
    PrimaryBranchInterior {
        /// `true` iff `e_p * e_d < 0`, so `c_*^(1)` strictly exits `[c_d, c_p]` while staying inside `(c_min, c_max)`.
        exits_cd_cp_interval: bool,
        /// `true` iff `mu_L * mu > (e_p + 2 alpha e_d)^2`.
        coupled_gate_passes: bool,
    },
    /// `Q_sign < 0`: `c_*^(1)` exits `(c_min, c_max)` (or diverges when `e_p + 2 alpha e_d == 0`);
    /// unique interior optimum is the dual branch `c_*^(2) = -kappa^2 e_p / e_d` attaining `e_d^2 / kappa^2`.
    DualBranchInterior {
        /// `true` iff `e_p + 2 alpha e_d == 0` (exact vertical asymptote of the primary branch).
        primary_vertical_asymptote: bool,
        /// `true` iff `mu_L * kappa^2 > e_d^2`.
        coupled_gate_passes: bool,
    },
    /// `Q_sign == 0`: no interior minimizer exists; infimum `e_d^2 / kappa^2 = (e_p + 2 alpha e_d)^2 / mu`
    /// is approached only at the singular PD boundary `c_+/-`.
    SingularBoundaryUnattained {
        /// `true` iff `mu_L * kappa^2 > e_d^2` (so an interior weight close to `c_+/-` strictly certifies).
        strict_infimum_gate_passes: bool,
    },
}

/// Parameters for [`classify_orthogonal_two_channel_minimax`](super::super::classify_orthogonal_two_channel_minimax):
/// classifies the exact matrix minimax `min_{Delta(c) > 0} lambda_max(M(c))` over admissible
/// storage weights satisfying `Delta(c) = kappa^2 (4 alpha c - 1) - c^2 > 0` for orthogonal
/// channels `E_p = diag(p, 0)`, `E_d = diag(0, d)` (`p > 0, d > 0`).
///
/// See [`crate::certs::kyp_stein::hall_weighted::classify_orthogonal_two_channel_minimax`] for full caller premises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OrthogonalChannelParams {
    /// Positive high-block coercivity `alpha = alpha_num / alpha_den`.
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Positive high-block gain `kappa = kappa_num / kappa_den` obeying `2 * alpha * kappa > 1`.
    pub kappa_num: u64,
    /// Positive denominator of `kappa`.
    pub kappa_den: u64,
    /// Positive mode-1 `p`-channel amplitude `p = p_num / p_den`.
    pub p_num: u64,
    /// Positive denominator of `p`.
    pub p_den: u64,
    /// Positive mode-2 `d`-channel amplitude `d = d_num / d_den`.
    pub d_num: u64,
    /// Positive denominator of `d`.
    pub d_den: u64,
    /// Positive low-block Gram floor `mu_L = mu_l_num / mu_l_den`.
    pub mu_l_num: u64,
    /// Positive denominator of `mu_L`.
    pub mu_l_den: u64,
}

/// Exact three-regime classification of orthogonal two-channel minimax KYP.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum OrthogonalChannelRegime {
    /// `kappa^2 p^2 <= d^2`: `d`-channel dominates at `c_d = 1 / (2 alpha)`, value `4 alpha^2 d^2 / mu`.
    DDominatedAtCd {
        /// `true` iff `mu_L * mu > 4 alpha^2 d^2`.
        coupled_gate_passes: bool,
    },
    /// `d^2 < kappa^2 p^2 < (8 alpha^2 kappa^2 - 1) d^2`: strict incompatibility crossover at
    /// `c_eq = (kappa^2 p^2 + d^2) / (4 alpha d^2) in (c_d, c_p)`.
    IncompatibleCrossoverAtCeq {
        /// `true` iff `mu_L * (16 alpha^2 kappa^4 p^2 d^2 - (kappa^2 p^2 + d^2)^2) > 16 alpha^2 kappa^2 p^2 d^4`.
        coupled_gate_passes: bool,
    },
    /// `kappa^2 p^2 >= (8 alpha^2 kappa^2 - 1) d^2`: `p`-channel dominates at `c_p = 2 alpha kappa^2`, value `p^2 / mu`.
    PDominatedAtCp {
        /// `true` iff `mu_L * mu > p^2`.
        coupled_gate_passes: bool,
    },
}

/// Parameters for [`verify_periodic_amortization_and_temporal_budget`](super::super::verify_periodic_amortization_and_temporal_budget).
///
/// See [`crate::certs::kyp_stein::hall_weighted::verify_periodic_amortization_and_temporal_budget`] for
/// full caller premises (including the `T_unit` obstruction family, complex nilpotent index `r`,
/// and `< MAX_TEMPORAL_BUDGET_BYTES = 1 GiB` hard reservation cap).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicAmortizationParams {
    /// Positive trajectory period `1 <= period_m <= MAX_PERIOD_M`.
    pub period_m: u64,
    /// Number of active non-diagonal phases `1 <= active_phases_s <= period_m`.
    pub active_phases_s: u64,
    /// Claimed positive max storage norm `P_max = p_max_num / p_max_den`.
    pub p_max_num: u64,
    /// Positive denominator of `P_max`.
    pub p_max_den: u64,
    /// Claimed positive step Lyapunov margin `eps = eps_num / eps_den`.
    pub eps_num: u64,
    /// Positive denominator of `eps`.
    pub eps_den: u64,
    /// Real low-block dimension `2 <= d_low <= MAX_TEMPORAL_DIM` (`>= 2` so non-diagonal phases exist).
    pub d_low: u64,
    /// Nilpotency index `1 <= nilpotent_index_r <= d_low` for the minimax static rank formula
    /// over complex index-`r` nilpotents of dimension `d_low`.
    pub nilpotent_index_r: u64,
    /// Proposed positive low-rank correction rank `1 <= rank_r <= d_low` for the temporal
    /// allocation formula (`>= 1` so the `active_phases_s` non-diagonal phases are representable).
    pub rank_r: u64,
    /// Positive caller byte budget (`budget_bytes > 0`; enforced together with strict
    /// `temporal_allocation_bytes < MAX_TEMPORAL_BUDGET_BYTES = 1 GiB`).
    pub budget_bytes: u64,
}

/// Exact audit summary returned by
/// [`verify_periodic_amortization_and_temporal_budget`](super::super::verify_periodic_amortization_and_temporal_budget).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PeriodicAmortizationSummary {
    /// `true` iff `P_max / eps == 1 + ceil(M / s)` exactly (attaining the exact minimax
    /// `T_unit` condition floor over all `s`-active-phase placements).
    pub attains_optimal_condition_floor: bool,
    /// `true` iff `s == 1`, `M >= 2`, and `P_max / eps < 3 M / 2` (strictly sharpening the
    /// single-phase witness; feasible for `M >= 3` since `1 + M == 3 M / 2` at `M = 2`).
    pub strictly_beats_single_phase_ratio: bool,
    /// Exact worst-case static correction rank `d_low - ceil(d_low / nilpotent_index_r)` for
    /// complex index-`r` nilpotents of dimension `d_low`.
    pub worst_case_static_nilpotent_rank: u64,
    /// Exact temporal allocation `B_LR = 64 * ((M + 1)(d(r + 1) + r) + 8 d r + 12 r^2 + 8 d) + 128 MiB`.
    pub temporal_allocation_bytes: u64,
}

/// Parameters for [`verify_haynsworth_signed_inertia_kyp`](super::super::verify_haynsworth_signed_inertia_kyp):
/// computes exact Haynsworth inertia for `K = K_0 + Y H Y^T` where `K_0 = diag(k_num[i] / scale)`
/// (`1 <= dim <= MAX_INERTIA_DIM`, all `k_num[i] != 0`), `H = diag(h_num[j] / scale)`
/// (`rank in {1, 2}`, all `h_num[j] != 0`), and `Y_{i, j} = y_num[i][j] / scale`.
///
/// Trailing array slots (`dim..MAX_INERTIA_DIM` in `k_num`/`y_num` and `rank..2` in
/// `h_num`/`y_num[i]`) are ignored. See
/// [`crate::certs::kyp_stein::hall_weighted::verify_haynsworth_signed_inertia_kyp`] for full caller premises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HaynsworthSignedInertiaParams {
    /// Active ambient dimension `1 <= dim <= MAX_INERTIA_DIM` (`8`).
    pub dim: usize,
    /// Active update rank `rank in {1, 2}`.
    pub rank: usize,
    /// Shared positive integer scale `1 <= scale <= MAX_INERTIA_PARAM` (`100`).
    pub scale: u64,
    /// Nonzero scaled diagonal entries of `K_0 * scale` for `0..dim` (slots `>= dim` ignored).
    pub k_num: [i64; MAX_INERTIA_DIM],
    /// Nonzero scaled diagonal entries of `H * scale` for `0..rank` (slots `>= rank` ignored).
    pub h_num: [i64; 2],
    /// Scaled factor matrix entries `Y_{i, j} * scale` for `0..dim`, `0..rank` (trailing slots ignored).
    pub y_num: [[i64; 2]; MAX_INERTIA_DIM],
}

/// Exact Haynsworth inertia audit returned by [`verify_haynsworth_signed_inertia_kyp`](super::super::verify_haynsworth_signed_inertia_kyp).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HaynsworthInertiaAudit {
    /// Positive eigenvalue count of `K_0`.
    pub base_pos: u8,
    /// Negative eigenvalue count of `K_0`.
    pub base_neg: u8,
    /// Positive eigenvalue count of the small Haynsworth matrix `S = -H - H Y^T K_0^{-1} Y H`.
    pub small_pos: u8,
    /// Negative eigenvalue count of `S`.
    pub small_neg: u8,
    /// Zero eigenvalue count of `S`.
    pub small_zero: u8,
    /// Exact positive eigenvalue count of `K = K_0 + Y H Y^T`.
    pub full_pos: u8,
    /// Exact negative eigenvalue count of `K`.
    pub full_neg: u8,
    /// Exact zero eigenvalue count of `K`.
    pub full_zero: u8,
    /// `true` iff `S` itself is strictly positive definite (`small_pos == rank`).
    pub small_is_spd: bool,
    /// `true` iff the full updated matrix `K` is strictly positive definite (`full_pos == dim && full_neg == 0 && full_zero == 0`).
    pub full_is_spd: bool,
}

/// Exact audit returned by [`verify_chordal_path_spd`](super::super::verify_chordal_path_spd) for the `N x N` tridiagonal path
/// matrix `K_N(a)` with unit diagonal and uniform off-diagonal `|a| = a_num / a_den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ChordalPathAudit {
    /// `true` iff every `2 x 2` edge clique is strictly SPD (`|a| < 1`, or `N == 1`).
    pub all_two_cliques_spd: bool,
    /// `true` iff every leading principal minor `Delta_1..Delta_N` is strictly positive.
    pub full_matrix_spd: bool,
    /// Smallest prefix order `k in 2..=N` whose principal minor is `<= 0`, or `None` if SPD.
    pub first_failing_prefix: Option<u64>,
}

const fn valid_pos_ch(num: u64, den: u64) -> bool {
    num >= 1 && den >= 1 && num <= MAX_CHANNEL_PARAM && den <= MAX_CHANNEL_PARAM
}

const fn valid_nonneg_ch(num: u64, den: u64) -> bool {
    den >= 1 && num <= MAX_CHANNEL_PARAM && den <= MAX_CHANNEL_PARAM
}

const fn valid_pos_signed_ch(num: u64, den: u64) -> bool {
    num >= 1 && den >= 1 && num <= MAX_SIGNED_CHANNEL_PARAM && den <= MAX_SIGNED_CHANNEL_PARAM
}

/// Signed `U512` magnitude-sign pair (`neg == false` when magnitude is zero).
#[derive(Clone, Copy)]
struct SignedU512 {
    neg: bool,
    mag: U512,
}

const fn u512_is_zero(a: U512) -> bool {
    a[0] == 0
        && a[1] == 0
        && a[2] == 0
        && a[3] == 0
        && a[4] == 0
        && a[5] == 0
        && a[6] == 0
        && a[7] == 0
}

const fn su512_sub(a: SignedU512, b: SignedU512) -> Option<SignedU512> {
    let neg_b = SignedU512 {
        neg: if u512_is_zero(b.mag) { false } else { !b.neg },
        mag: b.mag,
    };
    su512_add(a, neg_b)
}

const fn su512_add(a: SignedU512, b: SignedU512) -> Option<SignedU512> {
    if a.neg == b.neg {
        let Some(sum) = u512_add(a.mag, b.mag) else {
            return None;
        };
        let neg = if u512_is_zero(sum) { false } else { a.neg };
        Some(SignedU512 { neg, mag: sum })
    } else if u512_le(b.mag, a.mag) {
        let Some(diff) = u512_sub(a.mag, b.mag) else {
            return None;
        };
        let neg = if u512_is_zero(diff) { false } else { a.neg };
        Some(SignedU512 { neg, mag: diff })
    } else {
        let Some(diff) = u512_sub(b.mag, a.mag) else {
            return None;
        };
        let neg = if u512_is_zero(diff) { false } else { b.neg };
        Some(SignedU512 { neg, mag: diff })
    }
}

const fn su512_mul_u64(a: SignedU512, k: u64) -> Option<SignedU512> {
    let Some(prod) = u512_mul_u64(a.mag, k) else {
        return None;
    };
    let neg = if u512_is_zero(prod) { false } else { a.neg };
    Some(SignedU512 { neg, mag: prod })
}

/// Verify the closed-form separate-channel optimum `c_* = (2 alpha kappa^2 p + d) / (p + 2 alpha d)`
/// and audit a caller-supplied rational storage weight `c`.
///
/// See [`crate::certs::kyp_stein::hall_weighted::verify_robust_channel_kyp_closure`] for full caller premises.
pub fn verify_robust_channel_kyp_closure(
    params: RobustChannelKypParams,
) -> Result<RobustChannelKypSummary, HallWeightedReject> {
    if !valid_pos_ch(params.alpha_num, params.alpha_den)
        || !valid_pos_ch(params.kappa_num, params.kappa_den)
        || !valid_nonneg_ch(params.p_num, params.p_den)
        || !valid_nonneg_ch(params.d_num, params.d_den)
        || (params.p_num == 0 && params.d_num == 0)
        || !valid_pos_ch(params.mu_l_num, params.mu_l_den)
        || !valid_pos_ch(params.c_num, params.c_den)
    {
        return Err(HallWeightedReject::Domain);
    }

    let a_n = params.alpha_num as u128;
    let a_d = params.alpha_den as u128;
    let k_n = params.kappa_num as u128;
    let k_d = params.kappa_den as u128;
    let p_n = params.p_num as u128;
    let p_d = params.p_den as u128;
    let d_n = params.d_num as u128;
    let d_d = params.d_den as u128;
    let ml_n = params.mu_l_num as u128;
    let ml_d = params.mu_l_den as u128;
    let c_n = params.c_num as u128;
    let c_d = params.c_den as u128;

    // Require mu = 4 alpha^2 kappa^2 - 1 > 0.
    let a2_n = a_n * a_n;
    let a2_d = a_d * a_d;
    let k2_n = k_n * k_n;
    let k2_d = k_d * k_d;
    let four_a2k2 = 4_u128 * a2_n * k2_n;
    let mu_d = a2_d * k2_d;
    if four_a2k2 <= mu_d {
        return Err(HallWeightedReject::Domain);
    }
    let mu_n = four_a2k2 - mu_d;

    // 1. Optimal robust coupled Schur gate: mu_L * mu > (p + 2 alpha d)^2.
    let u_n = p_n * a_d * d_d + 2_u128 * a_n * d_n * p_d;
    let u_d = p_d * a_d * d_d;
    let lhs_opt_base: U256 = u256_mul_u128_exact(u_d, u_d);
    let Some(lhs_opt_step) = u512_mul_u128(u512_from_u256(lhs_opt_base), mu_n) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(lhs_opt) = u512_mul_u128(lhs_opt_step, ml_n) else {
        return Err(HallWeightedReject::Overflow);
    };
    let rhs_opt_base: U256 = u256_mul_u128_exact(u_n, u_n);
    let Some(rhs_opt_step) = u512_mul_u128(u512_from_u256(rhs_opt_base), mu_d) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(rhs_opt) = u512_mul_u128(rhs_opt_step, ml_d) else {
        return Err(HallWeightedReject::Overflow);
    };
    let optimal_gate_passes = u512_lt(rhs_opt, lhs_opt);

    // 2. Check c == c_* = (2 alpha kappa^2 p + d) / (p + 2 alpha d).
    let lhs_eq = c_n * u_n * k2_d;
    let v_scaled = 2_u128 * a_n * k2_n * p_n * d_d + d_n * a_d * k2_d * p_d;
    let rhs_eq = c_d * v_scaled;
    let candidate_equals_c_star = lhs_eq == rhs_eq;

    // 3. Check Delta(c) = kappa^2 (4 alpha c - 1) - c^2 > 0 and candidate coupled gate.
    let four_ac = 4_u128 * a_n * c_n;
    let ad_cd = a_d * c_d;
    if four_ac <= ad_cd {
        return Ok(RobustChannelKypSummary {
            optimal_gate_passes,
            candidate_in_pd_interval: false,
            candidate_gate_passes: false,
            candidate_equals_c_star,
        });
    }
    let g_n = four_ac - ad_cd;
    let c2_n = c_n * c_n;
    let c2_d = c_d * c_d;
    let delta_pos = k2_n * g_n * c2_d;
    let delta_neg = c2_n * k2_d * ad_cd;
    if delta_pos <= delta_neg {
        return Ok(RobustChannelKypSummary {
            optimal_gate_passes,
            candidate_in_pd_interval: false,
            candidate_gate_passes: false,
            candidate_equals_c_star,
        });
    }
    let delta_n = delta_pos - delta_neg;
    let delta_d = k2_d * ad_cd * c2_d;

    // N_E(c) = kappa^2 p^2 + 2 c p d + (4 alpha c - 1) d^2 over D_ne = k2_d * p_d^2 * d_d^2 * a_d * c_d.
    let p2_n = p_n * p_n;
    let p2_d = p_d * p_d;
    let d2_n = d_n * d_n;
    let d2_d = d_d * d_d;
    let d_ne: U256 = u256_mul_u128_exact(k2_d * p2_d, d2_d * ad_cd);
    let t1: U256 = u256_mul_u128_exact(k2_n * p2_n, d2_d * ad_cd);
    let t2: U256 = u256_mul_u128_exact(2_u128 * c_n * p_n * d_n, k2_d * p_d * d_d * a_d);
    let t3: U256 = u256_mul_u128_exact(g_n * d2_n, k2_d * p2_d);
    let Some(t12) = u256_add(t1, t2) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(n_ne) = u256_add(t12, t3) else {
        return Err(HallWeightedReject::Overflow);
    };

    // Compare mu_L * Delta(c) > N_E(c):
    // ml_n * delta_n * D_ne > n_ne * ml_d * delta_d.
    let Some(cand_lhs_1) = u512_mul_u128(u512_from_u256(d_ne), delta_n) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(cand_lhs) = u512_mul_u128(cand_lhs_1, ml_n) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(cand_rhs_1) = u512_mul_u128(u512_from_u256(n_ne), delta_d) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(cand_rhs) = u512_mul_u128(cand_rhs_1, ml_d) else {
        return Err(HallWeightedReject::Overflow);
    };
    let candidate_gate_passes = u512_lt(cand_rhs, cand_lhs);

    Ok(RobustChannelKypSummary {
        optimal_gate_passes,
        candidate_in_pd_interval: true,
        candidate_gate_passes,
        candidate_equals_c_star,
    })
}

/// Classify the exact two-regime signed-channel KYP dichotomy governed by
/// `Q_sign = kappa^2 e_p^2 + 4 alpha kappa^2 e_p e_d + e_d^2`.
///
/// See [`crate::certs::kyp_stein::hall_weighted::classify_signed_channel_kyp_optimum`] for full caller premises.
pub fn classify_signed_channel_kyp_optimum(
    params: SignedChannelParams,
) -> Result<SignedChannelRegime, HallWeightedReject> {
    let ep_abs = params.ep_num.unsigned_abs();
    let ed_abs = params.ed_num.unsigned_abs();
    if !valid_pos_signed_ch(params.alpha_num, params.alpha_den)
        || !valid_pos_signed_ch(params.kappa_num, params.kappa_den)
        || !valid_pos_signed_ch(params.mu_l_num, params.mu_l_den)
        || params.ep_den == 0
        || params.ep_den > MAX_SIGNED_CHANNEL_PARAM
        || ep_abs > MAX_SIGNED_CHANNEL_PARAM
        || params.ed_den == 0
        || params.ed_den > MAX_SIGNED_CHANNEL_PARAM
        || ed_abs > MAX_SIGNED_CHANNEL_PARAM
        || (ep_abs == 0 && ed_abs == 0)
    {
        return Err(HallWeightedReject::Domain);
    }

    let a_n = params.alpha_num as u128;
    let a_d = params.alpha_den as u128;
    let k_n = params.kappa_num as u128;
    let k_d = params.kappa_den as u128;
    let ep_a = ep_abs as u128;
    let ep_d = params.ep_den as u128;
    let ed_a = ed_abs as u128;
    let ed_d = params.ed_den as u128;
    let ml_n = params.mu_l_num as u128;
    let ml_d = params.mu_l_den as u128;

    let four_a2k2 = 4_u128 * a_n * a_n * k_n * k_n;
    let mu_d = a_d * a_d * k_d * k_d;
    if four_a2k2 <= mu_d {
        return Err(HallWeightedReject::Domain);
    }
    let mu_n = four_a2k2 - mu_d;

    let opposite_signs =
        (params.ep_num < 0 && params.ed_num > 0) || (params.ep_num > 0 && params.ed_num < 0);

    // Cleared numerator of Q_sign = kappa^2 e_p^2 + 4 alpha kappa^2 e_p e_d + e_d^2:
    let pos_part =
        k_n * k_n * ep_a * ep_a * a_d * ed_d * ed_d + ed_a * ed_a * k_d * k_d * a_d * ep_d * ep_d;
    let cross_mag = 4_u128 * a_n * k_n * k_n * ep_a * ed_a * ep_d * ed_d;

    // Evaluate |u| = |e_p + 2 alpha e_d| over u_d = ep_d * a_d * ed_d.
    let u_t1 = ep_a * a_d * ed_d;
    let u_t2 = 2_u128 * a_n * ed_a * ep_d;
    let u_abs = if opposite_signs {
        u_t1.abs_diff(u_t2)
    } else {
        u_t1 + u_t2
    };
    let u_d = ep_d * a_d * ed_d;

    if !opposite_signs || pos_part > cross_mag {
        // Regime 1 (Q_sign > 0): primary branch interior optimum, penalty = u^2 / mu.
        let lhs_base: U256 = u256_mul_u128_exact(u_d, u_d);
        let Some(lhs_1) = u512_mul_u128(u512_from_u256(lhs_base), mu_n) else {
            return Err(HallWeightedReject::Overflow);
        };
        let Some(lhs) = u512_mul_u128(lhs_1, ml_n) else {
            return Err(HallWeightedReject::Overflow);
        };
        let rhs_base: U256 = u256_mul_u128_exact(u_abs, u_abs);
        let Some(rhs_1) = u512_mul_u128(u512_from_u256(rhs_base), mu_d) else {
            return Err(HallWeightedReject::Overflow);
        };
        let Some(rhs) = u512_mul_u128(rhs_1, ml_d) else {
            return Err(HallWeightedReject::Overflow);
        };
        Ok(SignedChannelRegime::PrimaryBranchInterior {
            exits_cd_cp_interval: opposite_signs,
            coupled_gate_passes: u512_lt(rhs, lhs),
        })
    } else {
        // Dual / boundary penalty is e_d^2 / kappa^2; gate is mu_L * kappa^2 > e_d^2.
        let lhs = u256_mul_u128_exact(ml_n * k_n * k_n, ed_d * ed_d);
        let rhs = u256_mul_u128_exact(ml_d * k_d * k_d, ed_a * ed_a);
        let dual_passes = crate::exact_limbs::u256_lt(rhs, lhs);
        if pos_part < cross_mag {
            Ok(SignedChannelRegime::DualBranchInterior {
                primary_vertical_asymptote: u_abs == 0,
                coupled_gate_passes: dual_passes,
            })
        } else {
            Ok(SignedChannelRegime::SingularBoundaryUnattained {
                strict_infimum_gate_passes: dual_passes,
            })
        }
    }
}

/// Classify the exact three-regime minimax `min_{Delta(c) > 0} lambda_max(M(c))` over
/// admissible storage weights (`Delta(c) = kappa^2 (4 alpha c - 1) - c^2 > 0`) for orthogonal
/// matrix channels `E_p = diag(p, 0)`, `E_d = diag(0, d)` (`p > 0, d > 0`).
///
/// See [`crate::certs::kyp_stein::hall_weighted::classify_orthogonal_two_channel_minimax`] for full caller premises.
pub fn classify_orthogonal_two_channel_minimax(
    params: OrthogonalChannelParams,
) -> Result<OrthogonalChannelRegime, HallWeightedReject> {
    if !valid_pos_signed_ch(params.alpha_num, params.alpha_den)
        || !valid_pos_signed_ch(params.kappa_num, params.kappa_den)
        || !valid_pos_signed_ch(params.p_num, params.p_den)
        || !valid_pos_signed_ch(params.d_num, params.d_den)
        || !valid_pos_signed_ch(params.mu_l_num, params.mu_l_den)
    {
        return Err(HallWeightedReject::Domain);
    }

    let a_n = params.alpha_num as u128;
    let a_d = params.alpha_den as u128;
    let k_n = params.kappa_num as u128;
    let k_d = params.kappa_den as u128;
    let p_n = params.p_num as u128;
    let p_d = params.p_den as u128;
    let d_n = params.d_num as u128;
    let d_d = params.d_den as u128;
    let ml_n = params.mu_l_num as u128;
    let ml_d = params.mu_l_den as u128;

    let a2_n = a_n * a_n;
    let a2_d = a_d * a_d;
    let k2_n = k_n * k_n;
    let k2_d = k_d * k_d;
    let four_a2k2 = 4_u128 * a2_n * k2_n;
    let mu_d = a2_d * k2_d;
    if four_a2k2 <= mu_d {
        return Err(HallWeightedReject::Domain);
    }
    let mu_n = four_a2k2 - mu_d;

    let kp2_n = k2_n * p_n * p_n * d_d * d_d;
    let d2_n = d_n * d_n * k2_d * p_d * p_d;

    if kp2_n <= d2_n {
        // Regime I: d-dominated at c_d; gate mu_L * mu > 4 alpha^2 d^2.
        let lhs = u256_mul_u128_exact(ml_n * mu_n, a2_d * d_d * d_d);
        let rhs = u256_mul_u128_exact(4_u128 * a2_n * d_n * d_n, ml_d * mu_d);
        return Ok(OrthogonalChannelRegime::DDominatedAtCd {
            coupled_gate_passes: crate::exact_limbs::u256_lt(rhs, lhs),
        });
    }

    // Regime III threshold: kappa^2 p^2 >= (8 alpha^2 kappa^2 - 1) d^2.
    let eight_a2k2_minus_1 = 8_u128 * a2_n * k2_n - mu_d;
    let lhs_r3 = u256_mul_u128_exact(kp2_n, a2_d);
    let rhs_r3 = u256_mul_u128_exact(eight_a2k2_minus_1, d_n * d_n * p_d * p_d);
    if u256_le(rhs_r3, lhs_r3) {
        // Regime III: p-dominated at c_p; gate mu_L * mu > p^2.
        let lhs = u256_mul_u128_exact(ml_n * mu_n, p_d * p_d);
        let rhs = u256_mul_u128_exact(p_n * p_n, ml_d * mu_d);
        return Ok(OrthogonalChannelRegime::PDominatedAtCp {
            coupled_gate_passes: crate::exact_limbs::u256_lt(rhs, lhs),
        });
    }

    // Regime II: strict incompatibility crossover at c_eq = (kappa^2 p^2 + d^2) / (4 alpha d^2).
    // Gate: mu_L * (16 alpha^2 kappa^4 p^2 d^2 - (kappa^2 p^2 + d^2)^2) > 16 alpha^2 kappa^2 p^2 d^4.
    // Over common denominator a_d^2 * k_d^4 * p_d^4 * d_d^4:
    //   16 alpha^2 kappa^4 p^2 d^2 -> 16 * a2_n * (k2_n * p_n^2 * d_d^2) * (k2_n * d_n^2 * p_d^2),
    //   (kappa^2 p^2 + d^2)^2      -> a2_d * (kp2_n + d2_n)^2,
    //   16 alpha^2 kappa^2 p^2 d^4 -> 16 * a2_n * (k2_n * p_n^2) * (k2_d * p_d^2) * d_n^4.
    let s_sum = kp2_n + d2_n;
    let term_pos_base: U256 = u256_mul_u128_exact(kp2_n, k2_n * d_n * d_n * p_d * p_d);
    let Some(term_pos) = u256_mul_u128(term_pos_base, 16_u128 * a2_n) else {
        return Err(HallWeightedReject::Overflow);
    };
    let s_sq: U256 = u256_mul_u128_exact(s_sum, s_sum);
    let Some(term_neg) = u256_mul_u128(s_sq, a2_d) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(denom_orth) = u256_sub(term_pos, term_neg) else {
        return Err(HallWeightedReject::MarginFailed);
    };

    // Numerator: 16 * a2_n * (k2_n * p_n^2) * (k2_d * p_d^2) * d_n^4.
    let kp_prod: U256 = u256_mul_u128_exact(k2_n * p_n * p_n, k2_d * p_d * p_d);
    let Some(num_step) = u256_mul_u128(kp_prod, 16_u128 * a2_n) else {
        return Err(HallWeightedReject::Overflow);
    };
    let d4_n = d_n * d_n * d_n * d_n;
    let Some(num_orth) = u512_mul_u128(u512_from_u256(num_step), d4_n) else {
        return Err(HallWeightedReject::Overflow);
    };

    let Some(lhs_gate) = u512_mul_u128(u512_from_u256(denom_orth), ml_n) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(rhs_gate) = u512_mul_u128(num_orth, ml_d) else {
        return Err(HallWeightedReject::Overflow);
    };

    Ok(OrthogonalChannelRegime::IncompatibleCrossoverAtCeq {
        coupled_gate_passes: u512_lt(rhs_gate, lhs_gate),
    })
}

/// Verify the exact minimax periodic rank-amortization condition barrier
/// `P_max / eps >= 1 + ceil(M / s)`, compute the worst-case static nilpotent rank
/// `d_low - ceil(d_low / r)`, and audit the `< 1 GiB` temporal allocation formula
/// (`temporal_allocation_bytes <= params.budget_bytes` and strictly `< MAX_TEMPORAL_BUDGET_BYTES`).
///
/// See [`crate::certs::kyp_stein::hall_weighted::verify_periodic_amortization_and_temporal_budget`] for
/// full caller premises.
pub fn verify_periodic_amortization_and_temporal_budget(
    params: PeriodicAmortizationParams,
) -> Result<PeriodicAmortizationSummary, HallWeightedReject> {
    if params.period_m == 0
        || params.period_m > MAX_PERIOD_M
        || params.active_phases_s == 0
        || params.active_phases_s > params.period_m
        || !valid_pos_ch(params.p_max_num, params.p_max_den)
        || !valid_pos_ch(params.eps_num, params.eps_den)
        || params.d_low < 2
        || params.d_low > MAX_TEMPORAL_DIM
        || params.nilpotent_index_r == 0
        || params.nilpotent_index_r > params.d_low
        || params.rank_r == 0
        || params.rank_r > params.d_low
        || params.budget_bytes == 0
    {
        return Err(HallWeightedReject::Domain);
    }

    // 1. exact minimax condition barrier: P_max / eps >= 1 + ceil(M / s), where
    //    ceil(M / s) is the smallest possible longest cyclic gap between s active phases in Z / M Z.
    let ceil_gap = 1_u64 + (params.period_m - 1_u64) / params.active_phases_s;
    let lhs_cond = (params.p_max_num as u128) * (params.eps_den as u128);
    let rhs_cond =
        ((1_u64 + ceil_gap) as u128) * (params.eps_num as u128) * (params.p_max_den as u128);
    if lhs_cond < rhs_cond {
        return Err(HallWeightedReject::MarginFailed);
    }
    let attains_optimal_condition_floor = lhs_cond == rhs_cond;

    let strictly_beats_single_phase_ratio = if params.active_phases_s == 1 && params.period_m >= 2 {
        let lhs_single_phase = 2_u128 * (params.p_max_num as u128) * (params.eps_den as u128);
        let rhs_single_phase = 3_u128
            * (params.period_m as u128)
            * (params.eps_num as u128)
            * (params.p_max_den as u128);
        lhs_single_phase < rhs_single_phase
    } else {
        false
    };

    // 2. worst-case static nilpotent correction rank: d_low - ceil(d_low / r).
    let ceil_blocks = 1_u64 + (params.d_low - 1_u64) / params.nilpotent_index_r;
    let worst_case_static_nilpotent_rank = params.d_low - ceil_blocks;

    // 3. temporal allocation formula:
    // B_LR = 64 * ((M + 1) * (d * (r + 1) + r) + 8 * d * r + 12 * r^2 + 8 * d) + 128 * 2^20.
    let m1 = params.period_m + 1;
    let d = params.d_low;
    let r = params.rank_r;
    let Some(d_r1) = d.checked_mul(r + 1) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(snap_scalars) = d_r1.checked_add(r) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(snaps_total) = m1.checked_mul(snap_scalars) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(eight_d) = 8_u64.checked_mul(d) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(work_dr) = eight_d.checked_mul(r) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(r_sq) = r.checked_mul(r) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(work_r2) = 12_u64.checked_mul(r_sq) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(work_d) = 8_u64.checked_mul(d) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(s1) = snaps_total.checked_add(work_dr) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(s2) = s1.checked_add(work_r2) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(total_scalars) = s2.checked_add(work_d) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(scaled_bytes) = 64_u64.checked_mul(total_scalars) else {
        return Err(HallWeightedReject::Overflow);
    };
    let reserve_128mib: u64 = 128_u64 << 20;
    let Some(temporal_allocation_bytes) = scaled_bytes.checked_add(reserve_128mib) else {
        return Err(HallWeightedReject::Overflow);
    };

    if temporal_allocation_bytes > params.budget_bytes
        || temporal_allocation_bytes >= MAX_TEMPORAL_BUDGET_BYTES
    {
        return Err(HallWeightedReject::MarginFailed);
    }

    Ok(PeriodicAmortizationSummary {
        attains_optimal_condition_floor,
        strictly_beats_single_phase_ratio,
        worst_case_static_nilpotent_rank,
        temporal_allocation_bytes,
    })
}

/// Exact inertia `(n_pos, n_neg, n_zero)` of a symmetric `2 x 2` integer matrix
/// `[[m00, m01], [m01, m11]]` using exact signed `U256` determinant computation.
const fn inertia_sym_2x2_i128(m00: i128, m01: i128, m11: i128) -> (u8, u8, u8) {
    let diag_mag: U256 = u256_mul_u128_exact(m00.unsigned_abs(), m11.unsigned_abs());
    let diag_neg = (m00 < 0 && m11 > 0) || (m00 > 0 && m11 < 0);
    let off_mag: U256 = u256_mul_u128_exact(m01.unsigned_abs(), m01.unsigned_abs());

    // det = diag - off_mag (off_mag >= 0).
    let det_sign: i8 = if diag_neg {
        // diag <= 0 and off_mag >= 0; since diag_neg => both m00, m11 != 0 => diag < 0.
        -1
    } else if crate::exact_limbs::u256_lt(off_mag, diag_mag) {
        1
    } else if crate::exact_limbs::u256_lt(diag_mag, off_mag) {
        -1
    } else {
        0
    };

    if det_sign > 0 {
        if m00 > 0 { (2, 0, 0) } else { (0, 2, 0) }
    } else if det_sign < 0 {
        (1, 1, 0)
    } else {
        // det == 0: rank 1 or rank 0; sign of trace m00 + m11 determines inertia.
        if m00 > 0 || m11 > 0 {
            (1, 0, 1)
        } else if m00 < 0 || m11 < 0 {
            (0, 1, 1)
        } else {
            (0, 0, 2)
        }
    }
}

/// Verify and the exact Haynsworth signed-inertia update for an invertible diagonal
/// base `K_0` plus a signed rank-`r` (`r in {1, 2}`) update `Y H Y^T`.
///
/// See [`crate::certs::kyp_stein::hall_weighted::verify_haynsworth_signed_inertia_kyp`] for full caller premises.
pub fn verify_haynsworth_signed_inertia_kyp(
    params: HaynsworthSignedInertiaParams,
) -> Result<HaynsworthInertiaAudit, HallWeightedReject> {
    if params.dim == 0
        || params.dim > MAX_INERTIA_DIM
        || (params.rank != 1 && params.rank != 2)
        || params.scale == 0
        || params.scale > MAX_INERTIA_PARAM
    {
        return Err(HallWeightedReject::Domain);
    }

    let mut base_pos = 0_u8;
    let mut base_neg = 0_u8;
    let mut prod_abs = 1_u128;
    let mut i = 0_usize;
    while i < params.dim {
        let ki = params.k_num[i];
        let ka = ki.unsigned_abs();
        if ki == 0 || ka > MAX_INERTIA_PARAM {
            return Err(HallWeightedReject::Domain);
        }
        if ki > 0 {
            base_pos += 1;
        } else {
            base_neg += 1;
        }
        prod_abs *= ka as u128;
        let mut j = 0_usize;
        while j < params.rank {
            if params.y_num[i][j].unsigned_abs() > MAX_INERTIA_PARAM {
                return Err(HallWeightedReject::Domain);
            }
            j += 1;
        }
        i += 1;
    }

    let mut neg_h_pos = 0_u8;
    let mut neg_h_neg = 0_u8;
    let mut j = 0_usize;
    while j < params.rank {
        let hj = params.h_num[j];
        if hj == 0 || hj.unsigned_abs() > MAX_INERTIA_PARAM {
            return Err(HallWeightedReject::Domain);
        }
        // Inertia of (-H): positive iff h_j < 0, negative iff h_j > 0.
        if hj < 0 {
            neg_h_pos += 1;
        } else {
            neg_h_neg += 1;
        }
        j += 1;
    }

    // Assemble cleared integer matrix M = (scale^3 * prod_abs) * (-H - H Y^T K_0^{-1} Y H).
    // Division-free via prod_except_i = prod_{idx != i} |k_num[idx]|.
    let s2 = (params.scale as i128) * (params.scale as i128);
    let mut m = [[0_i128; 2]; 2];
    let mut a = 0_usize;
    while a < params.rank {
        let mut b = 0_usize;
        while b < params.rank {
            let mut sum_yky = 0_i128;
            let mut idx = 0_usize;
            while idx < params.dim {
                let mut prod_except = 1_i128;
                let mut other = 0_usize;
                while other < params.dim {
                    if other != idx {
                        prod_except *= params.k_num[other].unsigned_abs() as i128;
                    }
                    other += 1;
                }
                let sign_k: i128 = if params.k_num[idx] > 0 { 1 } else { -1 };
                let term = sign_k
                    * (params.y_num[idx][a] as i128)
                    * (params.y_num[idx][b] as i128)
                    * prod_except;
                sum_yky += term;
                idx += 1;
            }
            let ha = params.h_num[a] as i128;
            let hb = params.h_num[b] as i128;
            let diag_part = if a == b {
                -ha * s2 * (prod_abs as i128)
            } else {
                0_i128
            };
            m[a][b] = diag_part - ha * hb * sum_yky;
            b += 1;
        }
        a += 1;
    }

    let (small_pos, small_neg, small_zero) = if params.rank == 1 {
        if m[0][0] > 0 {
            (1, 0, 0)
        } else if m[0][0] < 0 {
            (0, 1, 0)
        } else {
            (0, 0, 1)
        }
    } else {
        inertia_sym_2x2_i128(m[0][0], m[0][1], m[1][1])
    };

    // Haynsworth signed-inertia conservation: In(K) = In(K_0) + In(S) - In(-H).
    let Some(full_pos) = (base_pos + small_pos).checked_sub(neg_h_pos) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(full_neg) = (base_neg + small_neg).checked_sub(neg_h_neg) else {
        return Err(HallWeightedReject::Overflow);
    };
    let full_zero = small_zero;

    let small_is_spd = (small_pos as usize) == params.rank && small_neg == 0 && small_zero == 0;
    let full_is_spd = (full_pos as usize) == params.dim && full_neg == 0 && full_zero == 0;

    Ok(HaynsworthInertiaAudit {
        base_pos,
        base_neg,
        small_pos,
        small_neg,
        small_zero,
        full_pos,
        full_neg,
        full_zero,
        small_is_spd,
        full_is_spd,
    })
}

/// Audit the exact chordal path Sylvester minors `D_0 = 1`, `D_1 = q`,
/// `D_k = q * D_{k-1} - p^2 * D_{k-2}` for strict positive definiteness of the `N x N`
/// tridiagonal path matrix `K_N(p / q)`.
///
/// See [`crate::certs::kyp_stein::hall_weighted::verify_chordal_path_spd`] for full caller premises.
pub fn verify_chordal_path_spd(
    a_num: u64,
    a_den: u64,
    chain_len_n: usize,
) -> Result<ChordalPathAudit, HallWeightedReject> {
    if a_den == 0
        || a_num > MAX_CHORDAL_PARAM
        || a_den > MAX_CHORDAL_PARAM
        || chain_len_n == 0
        || chain_len_n > MAX_CHORDAL_N
    {
        return Err(HallWeightedReject::Domain);
    }

    let all_two_cliques_spd = chain_len_n == 1 || a_num < a_den;
    if chain_len_n == 1 {
        return Ok(ChordalPathAudit {
            all_two_cliques_spd: true,
            full_matrix_spd: true,
            first_failing_prefix: None,
        });
    }

    let p_sq = a_num * a_num;
    let mut d_prev2 = SignedU512 {
        neg: false,
        mag: u512_from_u64(1),
    };
    let mut d_prev1 = SignedU512 {
        neg: false,
        mag: u512_from_u64(a_den),
    };

    let mut first_failing_prefix: Option<u64> = None;
    let mut k = 2_usize;
    while k <= chain_len_n {
        let Some(t1) = su512_mul_u64(d_prev1, a_den) else {
            return Err(HallWeightedReject::Overflow);
        };
        let Some(t2) = su512_mul_u64(d_prev2, p_sq) else {
            return Err(HallWeightedReject::Overflow);
        };
        let Some(d_cur) = su512_sub(t1, t2) else {
            return Err(HallWeightedReject::Overflow);
        };
        if (d_cur.neg || u512_is_zero(d_cur.mag)) && first_failing_prefix.is_none() {
            first_failing_prefix = Some(k as u64);
        }
        d_prev2 = d_prev1;
        d_prev1 = d_cur;
        k += 1;
    }

    Ok(ChordalPathAudit {
        all_two_cliques_spd,
        full_matrix_spd: first_failing_prefix.is_none(),
        first_failing_prefix,
    })
}
