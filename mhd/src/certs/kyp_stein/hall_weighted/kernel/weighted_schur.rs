//! Non-Hermitian perturbed skew-accretive weighted-metric Schur certification,
//! scalar-weight rescue vs two-mode ratio-spread obstruction, normal-Gram singular
//! floor and 4D rotation collapse audit, validated Schur transfer, Fourier-shift
//! block-Schur contraction, Chebyshev separator crossover, and `< 4 GiB` spatial memory budgets
//!.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(
    clippy::manual_range_contains,
    clippy::question_mark,
    clippy::too_many_arguments
)]

use super::HallWeightedReject;
use crate::exact_limbs::{
    U256, u256_le, u256_lt, u256_mul_u128_exact, u512_from_u256, u512_le, u512_lt, u512_mul_u128,
};

/// Inclusive numerator/denominator cap (`1_000_000`) for weighted energy, normal-Gram, and transfer gates.
pub const MAX_WEIGHTED_SCHUR_PARAM: u64 = 1_000_000;

/// Inclusive numerator/denominator cap (`10_000`) for [`verify_weighted_skew_rescue_and_spread_barrier`](super::super::verify_weighted_skew_rescue_and_spread_barrier).
pub const MAX_RESCUE_PARAM: u64 = 10_000;

/// Inclusive power-step cap (`64`) for exact contraction powering `q_H^k <= tol`.
pub const MAX_CONTRACTION_STEPS: u64 = 64;

/// Inclusive numerator/denominator cap (`1_000_000_000`) for the contraction tolerance `tol`
/// in [`verify_fourier_shift_contraction_and_spatial_budget`](super::super::verify_fourier_shift_contraction_and_spatial_budget) (enforced when `steps > 0`).
pub const MAX_CONTRACTION_TOL_PARAM: u64 = 1_000_000_000;

/// Inclusive 3D cubic grid cap (`256`) for spatial memory budgeting.
pub const MAX_SPATIAL_GRID_N: u64 = 256;

/// Inclusive low-subspace dimension cap (`8_192`) for spatial memory budgeting.
pub const MAX_SPATIAL_LOW_DIM: u64 = 8_192;

/// Strict workstation spatial reservation cap (`4 GiB = 4 * 2^30` bytes) enforced by
/// [`verify_fourier_shift_contraction_and_spatial_budget`](super::super::verify_fourier_shift_contraction_and_spatial_budget).
pub const MAX_SPATIAL_BUDGET_BYTES: u64 = 4_u64 << 30;

/// Parameters for [`verify_perturbed_skew_energy_floor`](super::super::verify_perturbed_skew_energy_floor):
/// verifies the all-angle universal energy certificate `a > sigma`, `alpha > sigma`,
/// `4 * (a - sigma) * (alpha - sigma) > delta^2` and opposite-Schur diagonal-block inverse bounds
/// `dh_upper >= 4 * a / (4 * a * alpha - delta^2)` and `dl_upper >= 4 * alpha / (4 * a * alpha - delta^2)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PerturbedSkewEnergyParams {
    /// Positive low-block accretivity floor `a = a_num / a_den <= Re F`.
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Positive high-block accretivity floor `alpha = alpha_num / alpha_den <= Re D`.
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Nonnegative weighted skew-defect bound `delta = delta_num / delta_den >= ||C_rho + B_rho^*||_2`.
    pub delta_num: u64,
    /// Positive denominator of `delta`.
    pub delta_den: u64,
    /// Proposed strict lower singular bound `sigma = sigma_num / sigma_den > 0`.
    pub sigma_num: u64,
    /// Positive denominator of `sigma`.
    pub sigma_den: u64,
    /// Proposed upper bound `dh_upper = dh_num / dh_den >= ||(A_rho^{-1})_{HH}||_2`.
    pub dh_num: u64,
    /// Positive denominator of `dh_upper`.
    pub dh_den: u64,
    /// Proposed upper bound `dl_upper = dl_num / dl_den >= ||(A_rho^{-1})_{LL}||_2`.
    pub dl_num: u64,
    /// Positive denominator of `dl_upper`.
    pub dl_den: u64,
}

/// Parameters for [`verify_weighted_skew_rescue_and_spread_barrier`](super::super::verify_weighted_skew_rescue_and_spread_barrier):
/// audits a two-mode strictly skew-signed coupling `B = diag(b1, b2)`, `C = -diag(c1, c2)`
/// (`b1, c1, b2, c2 > 0`) under accretivity floors `(a, alpha)` and coordinate scaling
/// `W_rho = diag(rho I_L, I_H)` (`rho > 0`, induced quadratic inner-product matrix
/// `W_rho^* W_rho = diag(rho^2 I_L, I_H)`, giving `B_rho = rho B`, `C_rho = rho^{-1} C`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightedSkewRescueParams {
    /// Positive low-block accretivity floor `a = a_num / a_den`.
    pub a_num: u64,
    /// Positive denominator of `a`.
    pub a_den: u64,
    /// Positive high-block accretivity floor `alpha = alpha_num / alpha_den`.
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Positive mode-1 coupling `b1 = b1_num / b1_den`.
    pub b1_num: u64,
    /// Positive denominator of `b1`.
    pub b1_den: u64,
    /// Positive mode-1 opposite coupling magnitude `c1 = c1_num / c1_den` (`C_{11} = -c1`).
    pub c1_num: u64,
    /// Positive denominator of `c1`.
    pub c1_den: u64,
    /// Positive mode-2 coupling `b2 = b2_num / b2_den`.
    pub b2_num: u64,
    /// Positive denominator of `b2`.
    pub b2_den: u64,
    /// Positive mode-2 opposite coupling magnitude `c2 = c2_num / c2_den` (`C_{22} = -c2`).
    pub c2_num: u64,
    /// Positive denominator of `c2`.
    pub c2_den: u64,
    /// Positive candidate coordinate scale `rho = rho_num / rho_den` (`W_rho = diag(rho I_L, I_H)`,
    /// induced inner-product matrix `diag(rho^2 I_L, I_H)`).
    pub rho_num: u64,
    /// Positive denominator of `rho`.
    pub rho_den: u64,
}

/// Audit summary returned by [`verify_weighted_skew_rescue_and_spread_barrier`](super::super::verify_weighted_skew_rescue_and_spread_barrier).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WeightedSkewRescueSummary {
    /// `true` iff Euclidean (`rho = 1`) defect satisfies `max(|b1 - c1|, |b2 - c2|)^2 < 4 a alpha`.
    pub euclidean_energy_passes: bool,
    /// `true` iff candidate `rho` exact defect satisfies `max(|rho b1 - c1/rho|, |rho b2 - c2/rho|)^2 < 4 a alpha`.
    pub candidate_rho_energy_passes: bool,
    /// `true` iff the triangle upper bound `|rho - 1/rho| max(b1, b2) + (1/rho) max(|b1 - c1|, |b2 - c2|)`
    /// satisfies the energy gate `< 2 sqrt(a alpha)`.
    pub triangle_bound_passes: bool,
    /// `true` iff the exact weighted defect is strictly smaller ththe triangle upper bound.
    pub exact_weighted_defect_beats_triangle: bool,
    /// `true` iff SOME scalar weight `rho > 0` can certify energy invertibility:
    /// `(b1 c2 - b2 c1)^2 < 4 a alpha (b1 + b2) (c1 + c2)` (exact minimax barrier).
    pub scalar_weight_rescue_exists: bool,
}

/// Parameters for [`verify_normal_gram_singular_floor`](super::super::verify_normal_gram_singular_floor):
/// verifies `ell_L > sigma^2`, `ell_H > sigma^2`, and `(ell_L - sigma^2) * (ell_H - sigma^2) > e^2`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NormalGramFloorParams {
    /// Positive lower bound `ell_L = ell_l_num / ell_l_den <= lambda_min(F^* F + C^* C)`.
    pub ell_l_num: u64,
    /// Positive denominator of `ell_L`.
    pub ell_l_den: u64,
    /// Positive lower bound `ell_H = ell_h_num / ell_h_den <= lambda_min(B^* B + D^* D)`.
    pub ell_h_num: u64,
    /// Positive denominator of `ell_H`.
    pub ell_h_den: u64,
    /// Nonnegative cross-Gram upper bound `e = e_num / e_den >= ||F^* B + C^* D||_2`.
    pub e_num: u64,
    /// Positive denominator of `e`.
    pub e_den: u64,
    /// Proposed strict lower singular bound `sigma = sigma_num / sigma_den > 0`.
    pub sigma_num: u64,
    /// Positive denominator of `sigma`.
    pub sigma_den: u64,
}

/// Exact audit returned by [`audit_rotation_normal_gram_collapse`](super::super::audit_rotation_normal_gram_collapse) on the 4D exact-skew
/// accretive rotation family `F = I_2`, `B = diag(b, 0)`, `C = -B^T`, `D = I_2 + tau J`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RotationGramCollapseAudit {
    /// Always `true`: exact skew accretivity certifies `sigma_min(A) >= 1` for every `(b, tau)`.
    pub energy_floor_certified: bool,
    /// `true` iff `ell_L * ell_H - e^2 = 1 - (b^2 - 1) * tau^2 <= 0`, collapsing the normal-Gram
    /// certificate to zero positive floor.
    pub normal_gram_collapses: bool,
}

/// Parameters for [`verify_high_block_residual_and_schur_transfer`](super::super::verify_high_block_residual_and_schur_transfer):
/// verifies CT high-block accretivity `alpha <= 1 + s * lambda_h - t * gamma_h`, validated
/// Schur transfer `eta_z + g_hat * (b * r_agg / alpha + e_asm) <= eps < 1`, and
/// `g_schur_upper >= g_hat / (1 - eps)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SchurTransferParams {
    /// Nonnegative resistivity parameter `s = s_num / s_den`.
    pub s_num: u64,
    /// Positive denominator of `s`.
    pub s_den: u64,
    /// Nonnegative high-block Laplacian floor `lambda_h = lambda_h_num / lambda_h_den`.
    pub lambda_h_num: u64,
    /// Positive denominator of `lambda_h`.
    pub lambda_h_den: u64,
    /// Nonnegative Hall coupling `t = t_num / t_den`.
    pub t_num: u64,
    /// Positive denominator of `t`.
    pub t_den: u64,
    /// Nonnegative Hermitian Hall defect `gamma_h = gamma_h_num / gamma_h_den`.
    pub gamma_h_num: u64,
    /// Positive denominator of `gamma_h`.
    pub gamma_h_den: u64,
    /// Claimed positive high-block accretivity floor `alpha = alpha_num / alpha_den`.
    pub alpha_num: u64,
    /// Positive denominator of `alpha`.
    pub alpha_den: u64,
    /// Nonnegative direct low-Schur inverse residual `eta_z = eta_z_num / eta_z_den >= ||I - Z S_hat||_2`.
    pub eta_z_num: u64,
    /// Positive denominator of `eta_z`.
    pub eta_z_den: u64,
    /// Positive candidate low-Schur inverse bound `g_hat = g_hat_num / g_hat_den >= ||Z||_2`.
    pub g_hat_num: u64,
    /// Positive denominator of `g_hat`.
    pub g_hat_den: u64,
    /// Nonnegative coupling bound `b = b_num / b_den >= ||B||_2`.
    pub b_num: u64,
    /// Positive denominator of `b`.
    pub b_den: u64,
    /// Nonnegative aggregate high-solve residual `r_agg = r_agg_num / r_agg_den >= (sum_j ||C e_j - D y_j||_2^2)^{1/2}`.
    pub r_agg_num: u64,
    /// Positive denominator of `r_agg`.
    pub r_agg_den: u64,
    /// Nonnegative outward assembly/rounding error `e_asm = e_asm_num / e_asm_den >= ||(F - B Y) - S_hat||_2`
    /// (`0 / 1` when `S_hat = F - B Y` is assembled exactly from the streamed columns `Y`).
    pub e_asm_num: u64,
    /// Positive denominator of `e_asm`.
    pub e_asm_den: u64,
    /// Target strict transfer contraction `0 < eps = eps_num / eps_den < 1`.
    pub eps_num: u64,
    /// Positive denominator of `eps`.
    pub eps_den: u64,
    /// Certified Schur inverse bound `g_schur_upper = g_schur_num / g_schur_den`.
    pub g_schur_num: u64,
    /// Positive denominator of `g_schur_upper`.
    pub g_schur_den: u64,
}

/// Candidate spatial high-block certification structure from the reference H2b's `< 4 GiB` allocation table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpatialCandidateKind {
    /// Single frozen-symbol Fourier block inverse (`288 * n^3` extra bytes).
    FrozenSymbol,
    /// Twenty-shift finite Fourier-symbol inverse (`5760 * n^3` extra bytes).
    Symbol20Shifts,
    /// Disjoint `2^3`-site physical block Jacobi inverse (`2304 * n^3` extra bytes; requires even
    /// `grid_n` so `2 x 2 x 2` blocks tile the periodic `n x n x n` grid cleanly).
    JacobiSide2,
    /// Matrix-free normal-equation polynomial (`0` extra inverse bytes).
    NormalEquation,
    /// Thirty-two-vector Ritz trial basis (`3072 * n^3` extra bytes).
    RitzRank32,
}

/// Parameters for [`verify_fourier_shift_contraction_and_spatial_budget`](super::super::verify_fourier_shift_contraction_and_spatial_budget):
/// verifies the global block row/column Schur contraction test `r_e * c_e <= q_h^2 < 1`,
/// optional exact step-count solution-error reduction `q_h^steps <= tol`, and the explicit
/// spatial allocation reserve.
///
/// The defect bounds `(r_e, c_e)` and reserved storage for `candidate` must describe the same
/// preconditioner implementation `R`, cubic periodic grid `grid_n`, and low/high split `low_dim`.
/// See [`crate::certs::kyp_stein::hall_weighted::verify_fourier_shift_contraction_and_spatial_budget`] for
/// full caller premises.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FourierShiftBudgetParams {
    /// Nonnegative outward upper bound `r_e = r_e_num / r_e_den >= max_k sum_l ||E_{kl}||_2`
    /// (`<= MAX_WEIGHTED_SCHUR_PARAM`) on the maximum block-row operator-norm sum across the entire
    /// defect operator `E = P_H - R D`.
    pub r_e_num: u64,
    /// Positive denominator of `r_e` (`1..=MAX_WEIGHTED_SCHUR_PARAM`).
    pub r_e_den: u64,
    /// Nonnegative outward upper bound `c_e = c_e_num / c_e_den >= max_l sum_k ||E_{kl}||_2`
    /// (`<= MAX_WEIGHTED_SCHUR_PARAM`) on the maximum block-column operator-norm sum across the
    /// entire defect operator `E = P_H - R D`.
    pub c_e_num: u64,
    /// Positive denominator of `c_e` (`1..=MAX_WEIGHTED_SCHUR_PARAM`).
    pub c_e_den: u64,
    /// Target strict contraction factor `0 < q_h = q_h_num / q_h_den < 1`
    /// (`1 <= q_h_num < q_h_den <= MAX_WEIGHTED_SCHUR_PARAM`).
    pub q_h_num: u64,
    /// Positive denominator of `q_h` (`2..=MAX_WEIGHTED_SCHUR_PARAM`).
    pub q_h_den: u64,
    /// Exact iteration count `steps <= MAX_CONTRACTION_STEPS` tested against `q_h^steps <= tol`.
    /// Pass `0` to skip the step-count tolerance check (certifying only `r_e * c_e <= q_h^2 < 1`,
    /// ignoring `tol_num` and `tol_den`).
    pub steps: u64,
    /// Positive target solution-error (or left-preconditioned residual `R r_k`) reduction tolerance
    /// numerator (`1..=MAX_CONTRACTION_TOL_PARAM` when `steps > 0`; ignored when `steps == 0`).
    /// Does NOT bound the unpreconditioned residual `f - D y_k`.
    pub tol_num: u64,
    /// Positive denominator of `tol` (`1..=MAX_CONTRACTION_TOL_PARAM` when `steps > 0`; ignored
    /// when `steps == 0`).
    pub tol_den: u64,
    /// Cubic periodic grid size `1 <= grid_n <= MAX_SPATIAL_GRID_N`.
    pub grid_n: u64,
    /// Low-subspace dimension `1 <= low_dim <= MAX_SPATIAL_LOW_DIM`.
    pub low_dim: u64,
    /// Selected spatial candidate structure.
    pub candidate: SpatialCandidateKind,
    /// Hard byte budget (e.g. `4 * 2^30` for `4 GiB`).
    pub budget_bytes: u64,
}

/// Exact allocation and contraction summary returned by
/// [`verify_fourier_shift_contraction_and_spatial_budget`](super::super::verify_fourier_shift_contraction_and_spatial_budget).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FourierShiftBudgetSummary {
    /// Base streamed complex-interval payload `3456 * n^3 + 256 * L^2 + 64 * L` bytes.
    pub base_payload_bytes: u64,
    /// Total reserved bytes including 8 extra vectors (`768 * n^3`), candidate structure, and `2^28` reserve.
    pub total_reserved_bytes: u64,
}

const fn valid_pos_wschur(num: u64, den: u64) -> bool {
    num >= 1 && den >= 1 && num <= MAX_WEIGHTED_SCHUR_PARAM && den <= MAX_WEIGHTED_SCHUR_PARAM
}

const fn valid_nonneg_wschur(num: u64, den: u64) -> bool {
    den >= 1 && num <= MAX_WEIGHTED_SCHUR_PARAM && den <= MAX_WEIGHTED_SCHUR_PARAM
}

const fn valid_pos_rescue(num: u64, den: u64) -> bool {
    num >= 1 && den >= 1 && num <= MAX_RESCUE_PARAM && den <= MAX_RESCUE_PARAM
}

/// Verify the all-angle perturbed skew-accretive energy certificate and opposite-Schur
/// diagonal-block inverse bounds.
pub fn verify_perturbed_skew_energy_floor(
    params: PerturbedSkewEnergyParams,
) -> Result<(), HallWeightedReject> {
    if !valid_pos_wschur(params.a_num, params.a_den)
        || !valid_pos_wschur(params.alpha_num, params.alpha_den)
        || !valid_nonneg_wschur(params.delta_num, params.delta_den)
        || !valid_pos_wschur(params.sigma_num, params.sigma_den)
        || !valid_pos_wschur(params.dh_num, params.dh_den)
        || !valid_pos_wschur(params.dl_num, params.dl_den)
    {
        return Err(HallWeightedReject::Domain);
    }

    let a_num = params.a_num as u128;
    let a_den = params.a_den as u128;
    let al_num = params.alpha_num as u128;
    let al_den = params.alpha_den as u128;
    let d_num = params.delta_num as u128;
    let d_den = params.delta_den as u128;
    let s_num = params.sigma_num as u128;
    let s_den = params.sigma_den as u128;

    // Require strict positivity of diagonal margins: a > sigma and alpha > sigma.
    let a_gap_lhs = a_num * s_den;
    let a_gap_rhs = s_num * a_den;
    let al_gap_lhs = al_num * s_den;
    let al_gap_rhs = s_num * al_den;
    if a_gap_lhs <= a_gap_rhs || al_gap_lhs <= al_gap_rhs {
        return Err(HallWeightedReject::MarginFailed);
    }
    let a_gap = a_gap_lhs - a_gap_rhs;
    let al_gap = al_gap_lhs - al_gap_rhs;

    // Energy gate: 4 * (a - sigma) * (alpha - sigma) > delta^2.
    let lhs_e = u256_mul_u128_exact(4_u128 * a_gap * al_gap, d_den * d_den);
    let rhs_e = u256_mul_u128_exact(d_num * d_num, a_den * al_den * s_den * s_den);
    if !u256_lt(rhs_e, lhs_e) {
        return Err(HallWeightedReject::MarginFailed);
    }

    // Opposite-Schur denominator: 4 * a * alpha - delta^2 > 0.
    let four_a_al = 4_u128 * a_num * al_num * d_den * d_den;
    let d_sq_scaled = d_num * d_num * a_den * al_den;
    if four_a_al <= d_sq_scaled {
        return Err(HallWeightedReject::MarginFailed);
    }
    let denom = four_a_al - d_sq_scaled;

    // Check dh_upper >= 4 * a / (4 * a * alpha - delta^2):
    // dh_num * denom >= 4 * a_num * al_den * d_den^2 * dh_den.
    let dh_lhs = u256_mul_u128_exact(params.dh_num as u128, denom);
    let dh_rhs = u256_mul_u128_exact(
        4_u128 * a_num * al_den,
        d_den * d_den * (params.dh_den as u128),
    );
    if !u256_le(dh_rhs, dh_lhs) {
        return Err(HallWeightedReject::MarginFailed);
    }

    // Check dl_upper >= 4 * alpha / (4 * a * alpha - delta^2):
    // dl_num * denom >= 4 * al_num * a_den * d_den^2 * dl_den.
    let dl_lhs = u256_mul_u128_exact(params.dl_num as u128, denom);
    let dl_rhs = u256_mul_u128_exact(
        4_u128 * al_num * a_den,
        d_den * d_den * (params.dl_den as u128),
    );
    if !u256_le(dl_rhs, dl_lhs) {
        return Err(HallWeightedReject::MarginFailed);
    }

    Ok(())
}

/// Exact absolute difference `|x - y|` on `u128`.
const fn abs_diff_u128(x: u128, y: u128) -> u128 {
    x.abs_diff(y)
}

/// Exact comparison `num1 / den1 < num2 / den2` for positive denominators in `u128`.
const fn rat_lt_u128(num1: u128, den1: u128, num2: u128, den2: u128) -> bool {
    u256_lt(
        u256_mul_u128_exact(num1, den2),
        u256_mul_u128_exact(num2, den1),
    )
}

/// Exact comparison `(num / den)^2 < 4 * a * alpha` using `U512`.
const fn rat_sq_lt_four_a_alpha(
    num: u128,
    den: u128,
    a_num: u128,
    a_den: u128,
    al_num: u128,
    al_den: u128,
) -> Option<bool> {
    let lhs_sq: U256 = u256_mul_u128_exact(num, num);
    let Some(lhs) = u512_mul_u128(u512_from_u256(lhs_sq), a_den * al_den) else {
        return None;
    };
    let rhs_den_sq: U256 = u256_mul_u128_exact(den, den);
    let Some(rhs) = u512_mul_u128(u512_from_u256(rhs_den_sq), 4_u128 * a_num * al_num) else {
        return None;
    };
    Some(u512_lt(lhs, rhs))
}

/// Audit the scalar-weight skew rescue and exact two-mode ratio-spread obstruction barrier.
pub fn verify_weighted_skew_rescue_and_spread_barrier(
    params: WeightedSkewRescueParams,
) -> Result<WeightedSkewRescueSummary, HallWeightedReject> {
    if !valid_pos_rescue(params.a_num, params.a_den)
        || !valid_pos_rescue(params.alpha_num, params.alpha_den)
        || !valid_pos_rescue(params.b1_num, params.b1_den)
        || !valid_pos_rescue(params.c1_num, params.c1_den)
        || !valid_pos_rescue(params.b2_num, params.b2_den)
        || !valid_pos_rescue(params.c2_num, params.c2_den)
        || !valid_pos_rescue(params.rho_num, params.rho_den)
    {
        return Err(HallWeightedReject::Domain);
    }

    let a_n = params.a_num as u128;
    let a_d = params.a_den as u128;
    let al_n = params.alpha_num as u128;
    let al_d = params.alpha_den as u128;
    let b1_n = params.b1_num as u128;
    let b1_d = params.b1_den as u128;
    let c1_n = params.c1_num as u128;
    let c1_d = params.c1_den as u128;
    let b2_n = params.b2_num as u128;
    let b2_d = params.b2_den as u128;
    let c2_n = params.c2_num as u128;
    let c2_d = params.c2_den as u128;
    let r_n = params.rho_num as u128;
    let r_d = params.rho_den as u128;

    // 1. Euclidean defect: delta_1 = max(|b1 - c1|, |b2 - c2|).
    let e1_n = abs_diff_u128(b1_n * c1_d, c1_n * b1_d);
    let e1_d = b1_d * c1_d;
    let e2_n = abs_diff_u128(b2_n * c2_d, c2_n * b2_d);
    let e2_d = b2_d * c2_d;
    let (euc_n, euc_d) = if rat_lt_u128(e1_n, e1_d, e2_n, e2_d) {
        (e2_n, e2_d)
    } else {
        (e1_n, e1_d)
    };
    let Some(euclidean_energy_passes) = rat_sq_lt_four_a_alpha(euc_n, euc_d, a_n, a_d, al_n, al_d)
    else {
        return Err(HallWeightedReject::Overflow);
    };

    // 2. Exact weighted defect at candidate rho:
    // |rho * b_i - c_i / rho| = |r_n^2 * b_i_n * c_i_d - r_d^2 * c_i_n * b_i_d| / (r_n * r_d * b_i_d * c_i_d).
    let r_n2 = r_n * r_n;
    let r_d2 = r_d * r_d;
    let r_nd = r_n * r_d;
    let w1_n = abs_diff_u128(r_n2 * b1_n * c1_d, r_d2 * c1_n * b1_d);
    let w1_d = r_nd * b1_d * c1_d;
    let w2_n = abs_diff_u128(r_n2 * b2_n * c2_d, r_d2 * c2_n * b2_d);
    let w2_d = r_nd * b2_d * c2_d;
    let (w_n, w_d) = if rat_lt_u128(w1_n, w1_d, w2_n, w2_d) {
        (w2_n, w2_d)
    } else {
        (w1_n, w1_d)
    };
    let Some(candidate_rho_energy_passes) = rat_sq_lt_four_a_alpha(w_n, w_d, a_n, a_d, al_n, al_d)
    else {
        return Err(HallWeightedReject::Overflow);
    };

    // 3. triangle bound: |rho - 1/rho| * max(b1, b2) + (1/rho) * delta_1.
    let (bmax_n, bmax_d) = if rat_lt_u128(b1_n, b1_d, b2_n, b2_d) {
        (b2_n, b2_d)
    } else {
        (b1_n, b1_d)
    };
    let rho_diff = abs_diff_u128(r_n2, r_d2);
    // |rho - 1/rho| * bmax = (rho_diff * bmax_n) / (r_nd * bmax_d),
    // (1/rho) * euc = (r_d * euc_n) / (r_n * euc_d) = (r_d2 * euc_n) / (r_nd * euc_d).
    let tri_n = rho_diff * bmax_n * euc_d + r_d2 * euc_n * bmax_d;
    let tri_d = r_nd * bmax_d * euc_d;
    let Some(triangle_bound_passes) = rat_sq_lt_four_a_alpha(tri_n, tri_d, a_n, a_d, al_n, al_d)
    else {
        return Err(HallWeightedReject::Overflow);
    };
    let exact_weighted_defect_beats_triangle = rat_lt_u128(w_n, w_d, tri_n, tri_d);

    // 4. exact global minimax barrier over all rho > 0:
    // (b1 * c2 - b2 * c1)^2 < 4 * a * alpha * (b1 + b2) * (c1 + c2).
    // Numerator of (b1 c2 - b2 c1) over (b1_d b2_d c1_d c2_d):
    //   diff_cross = |b1_n * c2_n * b2_d * c1_d - b2_n * c1_n * b1_d * c2_d|.
    // Numerator of (b1 + b2) over (b1_d b2_d): b_sum = b1_n * b2_d + b2_n * b1_d.
    // Numerator of (c1 + c2) over (c1_d c2_d): c_sum = c1_n * c2_d + c2_n * c1_d.
    // Clearing (b1_d b2_d c1_d c2_d)^2 * a_d * al_d:
    //   diff_cross^2 * a_d * al_d < 4 * a_n * al_n * b_sum * c_sum * b1_d * b2_d * c1_d * c2_d.
    let diff_cross = abs_diff_u128(b1_n * c2_n * b2_d * c1_d, b2_n * c1_n * b1_d * c2_d);
    let b_sum = b1_n * b2_d + b2_n * b1_d;
    let c_sum = c1_n * c2_d + c2_n * c1_d;
    let prod_den = b1_d * b2_d * c1_d * c2_d;

    let lhs_sq: U256 = u256_mul_u128_exact(diff_cross, diff_cross);
    let Some(lhs_bar) = u512_mul_u128(u512_from_u256(lhs_sq), a_d * al_d) else {
        return Err(HallWeightedReject::Overflow);
    };
    let rhs_part: U256 = u256_mul_u128_exact(4_u128 * a_n * al_n, b_sum * c_sum);
    let Some(rhs_bar) = u512_mul_u128(u512_from_u256(rhs_part), prod_den) else {
        return Err(HallWeightedReject::Overflow);
    };
    let scalar_weight_rescue_exists = u512_lt(lhs_bar, rhs_bar);

    Ok(WeightedSkewRescueSummary {
        euclidean_energy_passes,
        candidate_rho_energy_passes,
        triangle_bound_passes,
        exact_weighted_defect_beats_triangle,
        scalar_weight_rescue_exists,
    })
}

/// Verify the normal-Gram lower singular bound
/// `ell_L > sigma^2`, `ell_H > sigma^2`, `(ell_L - sigma^2) * (ell_H - sigma^2) > e^2`.
pub fn verify_normal_gram_singular_floor(
    params: NormalGramFloorParams,
) -> Result<(), HallWeightedReject> {
    if !valid_pos_wschur(params.ell_l_num, params.ell_l_den)
        || !valid_pos_wschur(params.ell_h_num, params.ell_h_den)
        || !valid_nonneg_wschur(params.e_num, params.e_den)
        || !valid_pos_wschur(params.sigma_num, params.sigma_den)
    {
        return Err(HallWeightedReject::Domain);
    }

    let ll_n = params.ell_l_num as u128;
    let ll_d = params.ell_l_den as u128;
    let lh_n = params.ell_h_num as u128;
    let lh_d = params.ell_h_den as u128;
    let e_n = params.e_num as u128;
    let e_d = params.e_den as u128;
    let s2_n = (params.sigma_num as u128) * (params.sigma_num as u128);
    let s2_d = (params.sigma_den as u128) * (params.sigma_den as u128);

    let gap_l_lhs = ll_n * s2_d;
    let gap_l_rhs = s2_n * ll_d;
    let gap_h_lhs = lh_n * s2_d;
    let gap_h_rhs = s2_n * lh_d;
    if gap_l_lhs <= gap_l_rhs || gap_h_lhs <= gap_h_rhs {
        return Err(HallWeightedReject::MarginFailed);
    }
    let gap_l = gap_l_lhs - gap_l_rhs;
    let gap_h = gap_h_lhs - gap_h_rhs;

    // Compare (gap_l / (ll_d * s2_d)) * (gap_h / (lh_d * s2_d)) > e_n^2 / e_d^2.
    let lhs_prod: U256 = u256_mul_u128_exact(gap_l, gap_h);
    let Some(lhs) = u512_mul_u128(u512_from_u256(lhs_prod), e_d * e_d) else {
        return Err(HallWeightedReject::Overflow);
    };
    let rhs_base: U256 = u256_mul_u128_exact(e_n * e_n, ll_d * lh_d);
    let Some(rhs) = u512_mul_u128(u512_from_u256(rhs_base), s2_d * s2_d) else {
        return Err(HallWeightedReject::Overflow);
    };
    if !u512_lt(rhs, lhs) {
        return Err(HallWeightedReject::MarginFailed);
    }
    Ok(())
}

/// Audit the exact 4D rotation normal-Gram collapse condition `1 - (b^2 - 1) * tau^2 <= 0`
/// on `F = I_2`, `B = diag(b, 0)`, `C = -B^T`, `D = I_2 + tau J`.
pub fn audit_rotation_normal_gram_collapse(
    b_num: u64,
    b_den: u64,
    tau_num: u64,
    tau_den: u64,
) -> Result<RotationGramCollapseAudit, HallWeightedReject> {
    if !valid_nonneg_wschur(b_num, b_den) || !valid_nonneg_wschur(tau_num, tau_den) {
        return Err(HallWeightedReject::Domain);
    }
    let b2_n = (b_num as u128) * (b_num as u128);
    let b2_d = (b_den as u128) * (b_den as u128);
    let t2_n = (tau_num as u128) * (tau_num as u128);
    let t2_d = (tau_den as u128) * (tau_den as u128);

    let normal_gram_collapses = if b2_n <= b2_d {
        false
    } else {
        let lhs = u256_mul_u128_exact(b2_n - b2_d, t2_n);
        let rhs = u256_mul_u128_exact(b2_d, t2_d);
        u256_le(rhs, lhs)
    };
    Ok(RotationGramCollapseAudit {
        energy_floor_certified: true,
        normal_gram_collapses,
    })
}

/// Verify the CT high-block accretivity obligation and validated low-Schur transfer gate
/// `eta_z + g_hat * (b * r_agg / alpha + e_asm) <= eps < 1`.
pub fn verify_high_block_residual_and_schur_transfer(
    params: SchurTransferParams,
) -> Result<(), HallWeightedReject> {
    if !valid_nonneg_wschur(params.s_num, params.s_den)
        || !valid_nonneg_wschur(params.lambda_h_num, params.lambda_h_den)
        || !valid_nonneg_wschur(params.t_num, params.t_den)
        || !valid_nonneg_wschur(params.gamma_h_num, params.gamma_h_den)
        || !valid_pos_wschur(params.alpha_num, params.alpha_den)
        || !valid_nonneg_wschur(params.eta_z_num, params.eta_z_den)
        || !valid_pos_wschur(params.g_hat_num, params.g_hat_den)
        || !valid_nonneg_wschur(params.b_num, params.b_den)
        || !valid_nonneg_wschur(params.r_agg_num, params.r_agg_den)
        || !valid_nonneg_wschur(params.e_asm_num, params.e_asm_den)
        || !valid_pos_wschur(params.eps_num, params.eps_den)
        || params.eps_num >= params.eps_den
        || !valid_pos_wschur(params.g_schur_num, params.g_schur_den)
    {
        return Err(HallWeightedReject::Domain);
    }

    // 1. High-block accretivity check: alpha + t * gamma_h <= 1 + s * lambda_h.
    let s_d = params.s_den as u128;
    let lh_d = params.lambda_h_den as u128;
    let t_d = params.t_den as u128;
    let gh_d = params.gamma_h_den as u128;
    let al_d = params.alpha_den as u128;

    let pos_num = (s_d * lh_d) + (params.s_num as u128) * (params.lambda_h_num as u128);
    let pos_den = s_d * lh_d;
    let neg_num = (params.alpha_num as u128) * (t_d * gh_d)
        + (params.t_num as u128) * (params.gamma_h_num as u128) * al_d;
    let neg_den = al_d * t_d * gh_d;
    if !u256_le(
        u256_mul_u128_exact(neg_num, pos_den),
        u256_mul_u128_exact(pos_num, neg_den),
    ) {
        return Err(HallWeightedReject::MarginFailed);
    }

    // 2. Transfer contraction check: eta_z + g_hat * (b * r_agg / alpha + e_asm) <= eps.
    // Common denominator across all terms:
    //   D_all = eta_z_d * g_hat_d * b_d * r_agg_d * alpha_n * e_asm_d (<= 10^36 < 2^120).
    let d_bra = (params.b_den as u128) * (params.r_agg_den as u128) * (params.alpha_num as u128);
    let d_rhs_base: U256 = u256_mul_u128_exact(
        (params.g_hat_den as u128) * (params.e_asm_den as u128),
        d_bra,
    );
    let Some(t1) = u512_mul_u128(
        u512_from_u256(d_rhs_base),
        (params.eta_z_num as u128) * (params.eps_den as u128),
    ) else {
        return Err(HallWeightedReject::Overflow);
    };
    let n_solve: U256 = u256_mul_u128_exact(
        (params.g_hat_num as u128) * (params.b_num as u128) * (params.r_agg_num as u128),
        (params.alpha_den as u128) * (params.e_asm_den as u128),
    );
    let Some(t2) = u512_mul_u128(
        u512_from_u256(n_solve),
        (params.eta_z_den as u128) * (params.eps_den as u128),
    ) else {
        return Err(HallWeightedReject::Overflow);
    };
    let n_asm: U256 = u256_mul_u128_exact(
        (params.g_hat_num as u128) * (params.e_asm_num as u128),
        d_bra,
    );
    let Some(t3) = u512_mul_u128(
        u512_from_u256(n_asm),
        (params.eta_z_den as u128) * (params.eps_den as u128),
    ) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(t12) = crate::exact_limbs::u512_add(t1, t2) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(lhs_tr) = crate::exact_limbs::u512_add(t12, t3) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(rhs_tr) = u512_mul_u128(
        u512_from_u256(d_rhs_base),
        (params.eta_z_den as u128) * (params.eps_num as u128),
    ) else {
        return Err(HallWeightedReject::Overflow);
    };
    if !u512_le(lhs_tr, rhs_tr) {
        return Err(HallWeightedReject::MarginFailed);
    }

    // 3. Schur inverse transfer bound: g_hat / (1 - eps) <= g_schur_upper.
    let eps_gap = (params.eps_den - params.eps_num) as u128;
    let inv_lhs =
        (params.g_hat_num as u128) * (params.eps_den as u128) * (params.g_schur_den as u128);
    let inv_rhs = (params.g_schur_num as u128) * (params.g_hat_den as u128) * eps_gap;
    if inv_lhs > inv_rhs {
        return Err(HallWeightedReject::MarginFailed);
    }
    Ok(())
}

/// Little-endian 1344-bit unsigned integer (`21 * u64`) sized for exact `q_h^64 * tol` comparison:
/// `(10^6)^64 * 10^9 < 2^(20 * 64 + 30) = 2^1310 < 2^1344`.
type U1344 = [u64; 21];

const fn u1344_from_u64(v: u64) -> U1344 {
    let mut out = [0_u64; 21];
    out[0] = v;
    out
}

const fn u1344_le(a: U1344, b: U1344) -> bool {
    let mut i = 21_usize;
    while i > 0 {
        i -= 1;
        if a[i] < b[i] {
            return true;
        }
        if a[i] > b[i] {
            return false;
        }
    }
    true
}

const fn u1344_mul_u64(a: U1344, b: u64) -> Option<U1344> {
    let mut out = [0_u64; 21];
    let mut carry = 0_u128;
    let mut i = 0_usize;
    while i < 21 {
        let prod = (a[i] as u128) * (b as u128) + carry;
        out[i] = prod as u64;
        carry = prod >> 64;
        i += 1;
    }
    if carry != 0 { None } else { Some(out) }
}

/// Verify the finite Fourier-shift contraction gate `r_e * c_e <= q_h^2 < 1`,
/// optional step-count solution-error / left-preconditioned-residual bound `q_h^steps <= tol`
/// (exact in 1344-bit integer arithmetic across the entire admitted parameter range), and
/// explicit spatial memory allocation budget (`total_reserved_bytes <= params.budget_bytes`
/// and strictly `< MAX_SPATIAL_BUDGET_BYTES = 4 GiB`).
pub fn verify_fourier_shift_contraction_and_spatial_budget(
    params: FourierShiftBudgetParams,
) -> Result<FourierShiftBudgetSummary, HallWeightedReject> {
    if !valid_nonneg_wschur(params.r_e_num, params.r_e_den)
        || !valid_nonneg_wschur(params.c_e_num, params.c_e_den)
        || !valid_pos_wschur(params.q_h_num, params.q_h_den)
        || params.q_h_num >= params.q_h_den
        || params.steps > MAX_CONTRACTION_STEPS
        || params.grid_n == 0
        || params.grid_n > MAX_SPATIAL_GRID_N
        || params.low_dim == 0
        || params.low_dim > MAX_SPATIAL_LOW_DIM
        || params.budget_bytes == 0
    {
        return Err(HallWeightedReject::Domain);
    }
    if matches!(params.candidate, SpatialCandidateKind::JacobiSide2) && ((params.grid_n & 1) != 0) {
        return Err(HallWeightedReject::Domain);
    }
    if params.steps > 0
        && (params.tol_num == 0
            || params.tol_den == 0
            || params.tol_num > MAX_CONTRACTION_TOL_PARAM
            || params.tol_den > MAX_CONTRACTION_TOL_PARAM)
    {
        return Err(HallWeightedReject::Domain);
    }

    // 1. Block Schur norm test: r_e * c_e <= q_h^2.
    let lhs_rc = u256_mul_u128_exact(
        (params.r_e_num as u128) * (params.c_e_num as u128),
        (params.q_h_den as u128) * (params.q_h_den as u128),
    );
    let rhs_rc = u256_mul_u128_exact(
        (params.q_h_num as u128) * (params.q_h_num as u128),
        (params.r_e_den as u128) * (params.c_e_den as u128),
    );
    if !u256_le(lhs_rc, rhs_rc) {
        return Err(HallWeightedReject::MarginFailed);
    }

    // 2. Optional exact contraction powering q_h^steps <= tol in U1344 (overflow-free across full caps).
    if params.steps > 0 {
        let mut num_pow: U1344 = u1344_from_u64(1);
        let mut den_pow: U1344 = u1344_from_u64(1);
        let mut i = 0_u64;
        while i < params.steps {
            let Some(next_n) = u1344_mul_u64(num_pow, params.q_h_num) else {
                return Err(HallWeightedReject::Overflow);
            };
            let Some(next_d) = u1344_mul_u64(den_pow, params.q_h_den) else {
                return Err(HallWeightedReject::Overflow);
            };
            num_pow = next_n;
            den_pow = next_d;
            i += 1;
        }
        let Some(lhs_tol) = u1344_mul_u64(num_pow, params.tol_den) else {
            return Err(HallWeightedReject::Overflow);
        };
        let Some(rhs_tol) = u1344_mul_u64(den_pow, params.tol_num) else {
            return Err(HallWeightedReject::Overflow);
        };
        if !u1344_le(lhs_tol, rhs_tol) {
            return Err(HallWeightedReject::MarginFailed);
        }
    }

    // 3. Explicit spatial payload reservation (Section 4.3).
    let Some(n2) = params.grid_n.checked_mul(params.grid_n) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(n3) = n2.checked_mul(params.grid_n) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(l_sq) = params.low_dim.checked_mul(params.low_dim) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(p1) = 3456_u64.checked_mul(n3) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(p2) = 256_u64.checked_mul(l_sq) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(p3) = 64_u64.checked_mul(params.low_dim) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(p12) = p1.checked_add(p2) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(base_payload_bytes) = p12.checked_add(p3) else {
        return Err(HallWeightedReject::Overflow);
    };

    let extra_mult: u64 = match params.candidate {
        SpatialCandidateKind::FrozenSymbol => 288,
        SpatialCandidateKind::Symbol20Shifts => 5760,
        SpatialCandidateKind::JacobiSide2 => 2304,
        SpatialCandidateKind::NormalEquation => 0,
        SpatialCandidateKind::RitzRank32 => 3072,
    };
    let Some(eight_vectors) = 768_u64.checked_mul(n3) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(extra_struct) = extra_mult.checked_mul(n3) else {
        return Err(HallWeightedReject::Overflow);
    };
    let misc_reserve: u64 = 1_u64 << 28; // 0.25 GiB
    let Some(t1) = base_payload_bytes.checked_add(eight_vectors) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(t2) = t1.checked_add(extra_struct) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(total_reserved_bytes) = t2.checked_add(misc_reserve) else {
        return Err(HallWeightedReject::Overflow);
    };

    if total_reserved_bytes > params.budget_bytes
        || total_reserved_bytes >= MAX_SPATIAL_BUDGET_BYTES
    {
        return Err(HallWeightedReject::MarginFailed);
    }

    Ok(FourierShiftBudgetSummary {
        base_payload_bytes,
        total_reserved_bytes,
    })
}

/// Check the strong-coupling Chebyshev coplanar separator crossover `n > 2 * R * (2 * k + 1)`
/// and return `(crossover_n_star, beats_full_plane_reference)` for stencil radius `1 <= radius_r <= 64`,
/// Chebyshev **residual-polynomial** degree `1 <= degree_k <= 1_000_000` (corresponding to the
/// degree-`(k - 1)` inverse polynomial `p_{k-1}(D^* D) D^*` and Schur **correction**
/// `B p_{k-1}(D^* D) D^* C` with each of `D, D^*, B, C` of stencil radius `<= radius_r`), and
/// grid size `2 <= grid_n <= 10_000_000`. The boolean compares the two-interface coplanar strip
/// bound `2 * p * R * (2 * k + 1) * n` against the full single-plane separator reference `p * n^2`
/// (strict compression below an equal half-plane patch cap `p * floor(n / 2) * n` requires
/// `floor(grid_n / 2) > crossover_n_star`). Extending the strip-rank bound from the Chebyshev correction to
/// the full approximate Schur block `F - B p_{k-1}(D^* D) D^* C` additionally requires the direct
/// block `F` to have stencil radius `<= (2 * k + 1) * radius_r`.
pub fn verify_strong_coupling_chebyshev_crossover(
    radius_r: u64,
    degree_k: u64,
    grid_n: u64,
) -> Result<(u64, bool), HallWeightedReject> {
    if radius_r == 0
        || radius_r > 64
        || degree_k == 0
        || degree_k > 1_000_000
        || grid_n < 2
        || grid_n > 10_000_000
    {
        return Err(HallWeightedReject::Domain);
    }
    let Some(two_k) = degree_k.checked_mul(2) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(two_k_plus_1) = two_k.checked_add(1) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(two_r) = radius_r.checked_mul(2) else {
        return Err(HallWeightedReject::Overflow);
    };
    let Some(n_star) = two_r.checked_mul(two_k_plus_1) else {
        return Err(HallWeightedReject::Overflow);
    };
    Ok((n_star, grid_n > n_star))
}
