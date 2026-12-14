//! Safe Tier-1 boundary API for these verification frontiers, and:
//! - Multi-mode Beltrami weak `H^{-2}` continuity constant, right-half-plane viscosity
//!   non-vanishing floor, finite uniform contour resolvent transfer, and hyperbolic
//!   stagnation-ray covector blowup checks.
//! - All-angle perturbed skew-accretive energy and opposite-Schur diagonal-block inverse
//!   bounds, scalar-weight skew rescue vs two-mode ratio-spread obstruction,
//!   normal-Gram singular floor and 4D rotation collapse incomparability audit,
//!   validated Schur transfer, Fourier-shift block-Schur contraction, strong-coupling
//!   Chebyshev separator crossover, and `< 4 GiB` spatial allocation reserves.
//! - Closed-form robust separate-channel KYP closure, signed-channel dual
//!   noncommutative completion dichotomy, three-regime orthogonal matrix minimax,
//!   periodic rank-amortization condition barrier and `< 1 GiB` temporal budgets, exact
//!   Haynsworth signed-inertia indefinite-base KYP verification, and chordal-path Sylvester minor
//!   collapse.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller-premise contracts.

use core::fmt;

pub mod kernel;

pub use kernel::{
    BeltramiContourGateParams, BeltramiContourSummary, BeltramiHMinus2Params,
    BeltramiViscosityParams, BeltramiViscositySummary, ChordalPathAudit, FourierShiftBudgetParams,
    FourierShiftBudgetSummary, HallWeightedReject, HaynsworthInertiaAudit,
    HaynsworthSignedInertiaParams, MAX_BELTRAMI_WEAK_KAPPA_SQ, MAX_CHANNEL_PARAM, MAX_CHORDAL_N,
    MAX_CHORDAL_PARAM, MAX_CONTRACTION_STEPS, MAX_CONTRACTION_TOL_PARAM, MAX_FOURIER_MODES,
    MAX_INERTIA_DIM, MAX_INERTIA_PARAM, MAX_PERIOD_M, MAX_RESCUE_PARAM, MAX_SIGNED_CHANNEL_PARAM,
    MAX_SPATIAL_BUDGET_BYTES, MAX_SPATIAL_GRID_N, MAX_SPATIAL_LOW_DIM, MAX_TEMPORAL_BUDGET_BYTES,
    MAX_TEMPORAL_DIM, MAX_WEAK_PARAM, MAX_WEIGHTED_SCHUR_PARAM, NormalGramFloorParams,
    OrthogonalChannelParams, OrthogonalChannelRegime, PeriodicAmortizationParams,
    PeriodicAmortizationSummary, PerturbedSkewEnergyParams, RobustChannelKypParams,
    RobustChannelKypSummary, RotationGramCollapseAudit, SchurTransferParams, SignedChannelParams,
    SignedChannelRegime, SpatialCandidateKind, WeightedSkewRescueParams, WeightedSkewRescueSummary,
};

/// Typed domain error returned by `hall_weighted_kyp_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HallWeightedCertError {
    /// Positivity, grid-size, denominator, dimension, or documented parameter cap failed.
    Domain,
    /// Certificate inequality or budget check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<HallWeightedReject> for HallWeightedCertError {
    fn from(reason: HallWeightedReject) -> Self {
        match reason {
            HallWeightedReject::Domain => Self::Domain,
            HallWeightedReject::MarginFailed => Self::MarginFailed,
            HallWeightedReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for HallWeightedCertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => {
                f.write_str("positivity, grid-size, dimension, or documented parameter cap failed")
            }
            Self::MarginFailed => f.write_str("certificate inequality or budget check failed"),
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for HallWeightedCertError {}

/// Verify the explicit weak `H^{-2}` continuity constant
/// `C_B = sum_k ||B_k|| * (1 + (||k|| + |kappa|) / 2) <= C_upper`.
///
/// Requires `1 <= mode_count <= MAX_FOURIER_MODES` (`32`), `1 <= scale <= MAX_WEAK_PARAM`
/// (`1_000_000`), `amp_nums[j], k_norm_nums[j] <= MAX_WEAK_PARAM` for `j < mode_count` (entries
/// at `j >= mode_count` are ignored), `kappa_abs_num <= MAX_WEAK_PARAM`,
/// `1 <= kappa_abs_den, c_upper_num, c_upper_den <= MAX_WEAK_PARAM`.
///
/// **Caller premises**: Concluding `||H_0 v||_{H^{-2}} <= C_upper ||v||_2` requires `0..mode_count`
/// to include an entry for every nonzero Fourier coefficient `B_k != 0` of the trigonometric
/// Beltrami field `curl B = kappa B`, explicitly including the zero-wavenumber (`k = 0`,
/// `k_norm_nums[j] = 0`) mean coefficient whenever `B` has a nonzero spatial mean (for instance,
/// a constant field `B = e_1` at `kappa = 0`), with `amp_nums[j] / scale` and
/// `k_norm_nums[j] / scale` being certified outward upper bounds on the Parseval Fourier
/// amplitudes `||B_k||_2` and wavenumbers `||k||_2`, and `kappa_abs` bounding `|kappa|`, under
/// the standard `(1 + ||m||^2)^{-1}` Sobolev weight on `T_{2 pi}^3`.
pub fn verify_beltrami_h_minus2_continuity_bound(
    params: BeltramiHMinus2Params,
) -> Result<(), HallWeightedCertError> {
    Ok(kernel::verify_beltrami_h_minus2_continuity_bound(params)?)
}

/// Verify the right-half-plane viscosity non-vanishing inequality
/// `<(Q - I) u_nu, u_nu> <= -1 + nu * Gamma_QL / a <= -eta_margin` and weak-limit squared-norm
/// lower bound `v_sq_floor <= eta_margin / k_norm`.
///
/// Requires `1 <= kappa_sq <= MAX_BELTRAMI_WEAK_KAPPA_SQ` (`64`), `0 < eta_margin <= 1`,
/// `k_norm >= |kappa|`, and all numerators/denominators in `1..=MAX_WEAK_PARAM` (`1_000_000`).
///
/// **Caller premises**: Applies specifically to mean-zero divergence-free fields on
/// `E_kappa^perp subset L^2_{sigma,0}(T_{2 pi}^3)` (the `2 pi`-periodic cubic torus, where every
/// nonzero curl eigenvalue satisfies `|mu| = |m| >= 1` for `m in Z^3 \ {0}`), with
/// `Q = I - kappa curl^{-1}`, `L = curl^2`, and integer-squared `kappa^2` taken from the exact
/// same Beltrami background `curl B = kappa B` generating `H_0 = P H_B P` (so `||Q - I||_2 = |kappa|`
/// on `E_kappa^perp`, `Gamma_QL = 0` when `kappa^2 = 1`, and `Gamma_QL <= kappa^2 / 4` generally).
/// Guarantees non-vanishing `||v||_2^2 >= v_sq_floor` of any weak `L^2` subsequential limit of
/// unit-norm smooth resistive eigenpairs `(H_0 - nu L) u_nu = lam_nu u_nu` remaining in a bounded
/// region with `Re lam_nu >= a` as `nu -> 0+`. Because `nu * Gamma_QL / a` increases
/// monotonically with `nu`, a passing check at a certified upper bound `nu_max` also covers every
/// smaller positive viscosity `0 < nu <= nu_max` sharing the same spectral and norm bounds
/// (handling sequences `nu_j -> 0+` beyond the denominator cap). Membership in a specific closed
/// realization of `H_0` requires an independent domain or resolvent-convergence proof.
pub fn verify_beltrami_viscosity_nonvanishing(
    params: BeltramiViscosityParams,
) -> Result<BeltramiViscositySummary, HallWeightedCertError> {
    Ok(kernel::verify_beltrami_viscosity_nonvanishing(params)?)
}

/// Verify the finite uniform contour perturbation bound
/// `g_0 * (eta_lh * r_q / a + e_round) <= eps < 1` and Schur resolvent transfer
/// `g_0 / (1 - eps) <= g_schur_upper`.
///
/// Requires positive `q_high, a, g0, g_schur_upper`, `0 < eps < 1`, and all numerators and
/// denominators `<= MAX_WEAK_PARAM` (`1_000_000`).
///
/// **Caller premises**: Concluding existence of an eigenvalue inside a simple closed contour
/// `Gamma subset {Re z >= a}` requires all of the following on the SAME fixed surrogate `S_hat(z)`:
/// 1. High-block resolvent validity: either work on finite-dimensional Fourier Galerkin
///    compressions `D_m(z) = z I - H_{HH,m} + nu L_{HH,m}` where `Q_H >= q_high I`, `H_{HH,m}` is
///    `Q_H`-skew-symmetric, and `nu L_{HH,m}` is `Q_H`-accretive (`Re <Q_H (nu L_{HH,m}) u, u> >= 0`,
///    which holds automatically for `nu >= 0` when the retained high-shell Fourier projection
///    commutes with `Q` and `curl^2` on the `Q_H > 0` subspace; finite dimensionality then
///    guarantees `D_m(z)` is invertible, `det D_m(z) != 0`, and `||D_m(z)^{-1}||_{Q_H -> Q_H} <= 1 / a`
///    on and inside `Gamma`), OR supply an independently proved holomorphic high-block resolvent
///    `D(z)^{-1}` on and inside `Gamma` obeying `||D(z)^{-1}||_{Q_H -> Q_H} <= 1 / a` on `Gamma`
///    with a domain compatible with reconstructing the full eigenfunction from the Schur kernel.
/// 2. Residual and assembly binding: whenever `nu != 0`, require that the low/high splitting
///    reduces `L = curl^2` (`L_HL = 0` and `L_LH = 0`, automatic for Fourier-shell or
///    curl-eigenspace splittings), or else define `B_HL = H_HL - nu L_HL` and
///    `B_LH = H_LH - nu L_LH` using the full resistive off-diagonal blocks (with `B_HL = H_HL`
///    and `B_LH = H_LH` whenever `nu = 0` or `L_HL = L_LH = 0`). For a finitely supported
///    analytic high-solve candidate `Y(z)` with residual
///    `R(z) = B_HL - (z I - H_HH + nu L_HH) Y(z)`, certify
///    `eta_lh >= ||B_LH Q_H^{-1/2}||_2`, `r_q >= sup_{z in Gamma} ||Q_H^{1/2} R(z)||_2`, and
///    outward assembly/rounding error
///    `e_round >= sup_{z in Gamma} ||(z I - H_LL + nu L_LL - B_LH Y(z)) - S_hat(z)||_2`
///    against that exact `S_hat(z)`.
/// 3. Surrogate winding and inverse: certify that `S_hat(z)` has no poles on or inside `Gamma`,
///    has a certified nonzero winding count of `det S_hat(z)` around `Gamma`, and obeys
///    `g_0 >= sup_{z in Gamma} ||S_hat(z)^{-1}||_2`.
/// 4. Finite-dimensional vs full-operator conclusion:
///    - For any single compression `m` satisfying (1)-(3), matrix homotopy guarantees an eigenvalue
///      of that finite compression inside `Gamma` with uniform Schur resolvent bound
///      `sup_{z in Gamma} ||S_m(z)^{-1}||_2 <= g_schur_upper`.
///    - Passing to a nonzero maximal-domain ideal `L^2` eigenfunction of the full operator `H_0`
///      inside `Gamma` additionally requires an **exhausting** sequence of Fourier Galerkin cutoffs
///      (so every fixed smooth Fourier polynomial eventually belongs to the Galerkin space) for
///      which (1)-(3) hold uniformly for every sufficiently large cutoff against the same fixed
///      `S_hat(z)`, combined with compact neutrality of `Q = I + K` at `nu = 0` (or at `nu > 0`, a
///      certified sequence `nu_j -> 0+` together with the viscosity non-vanishing inequality).
pub fn verify_beltrami_uniform_contour_gate(
    params: BeltramiContourGateParams,
) -> Result<BeltramiContourSummary, HallWeightedCertError> {
    Ok(kernel::verify_beltrami_uniform_contour_gate(params)?)
}

/// Verify the exact hyperbolic stagnation-ray covector blowup bound
/// `1 / (gamma * r0) <= t_upper` for `r'(t) = gamma * r(t)^2` (`r(0) = r0 > 0`).
///
/// Requires positive numerators and denominators `<= MAX_WEAK_PARAM` (`1_000_000`).
///
/// **Caller premises**: Certifies classical characteristic-ray incompleteness only; it does not by
/// itself determine the operator deficiency indices `n_+ = n_-`.
pub fn verify_stagnation_ray_blowup_time(
    gamma_num: u64,
    gamma_den: u64,
    r0_num: u64,
    r0_den: u64,
    t_upper_num: u64,
    t_upper_den: u64,
) -> Result<(), HallWeightedCertError> {
    Ok(kernel::verify_stagnation_ray_blowup_time(
        gamma_num,
        gamma_den,
        r0_num,
        r0_den,
        t_upper_num,
        t_upper_den,
    )?)
}

/// Verify the all-angle perturbed skew-accretive energy floor
/// `4 * (a - sigma) * (alpha - sigma) > delta^2` (`a > sigma`, `alpha > sigma`) and opposite-Schur
/// diagonal-block inverse bounds `dh_upper >= 4 a / (4 a alpha - delta^2)` and
/// `dl_upper >= 4 alpha / (4 a alpha - delta^2)`.
///
/// Requires all numerators and denominators `<= MAX_WEIGHTED_SCHUR_PARAM` (`1_000_000`).
///
/// **Caller premises**: Applies to finite-dimensional matrices or bounded everywhere-defined
/// operators on an orthogonal Hilbert-space decomposition `V = V_L (+) V_H` in coordinates
/// `z = W_rho u` scaled by `W_rho = diag(rho I_L, I_H)` (`rho > 0`, inducing the Hilbert norm
/// `||u||_rho = ||W_rho u||_2` and quadratic inner-product matrix
/// `W_rho^* W_rho = diag(rho^2 I_L, I_H)`), under which `A_rho = W_rho A W_rho^{-1}` has blocks
/// `F`, `B_rho = rho B`, `C_rho = rho^{-1} C`, and `D`. Requires `Re F >= a I`, `Re D >= alpha I`,
/// and `||C_rho + B_rho^*||_2 <= delta` certified in those same `z`-coordinates, with no
/// restriction on `||Im D||_2` or sector angle. For bounded everywhere-defined operators (including
/// all finite matrices), uniform coercivity guarantees bijectivity of `F`, `D`, `A_rho`, and both
/// Schur complements; if applied to unbounded closed operators, an independent surjectivity
/// (m-accretivity) premise is required for each inverted block before concluding the existence of
/// `D^{-1}`, `F^{-1}`, or the Schur inverses.
pub fn verify_perturbed_skew_energy_floor(
    params: PerturbedSkewEnergyParams,
) -> Result<(), HallWeightedCertError> {
    Ok(kernel::verify_perturbed_skew_energy_floor(params)?)
}

/// Audit the scalar-weight skew rescue and exact two-mode ratio-spread obstruction barrier
/// `(b1 c2 - b2 c1)^2 < 4 a alpha (b1 + b2) (c1 + c2)` for `B = diag(b1, b2)`, `C = -diag(c1, c2)`.
///
/// Uses the same coordinate scaling `W_rho = diag(rho I_L, I_H)` (`rho > 0`, induced quadratic
/// inner-product matrix `W_rho^* W_rho = diag(rho^2 I_L, I_H)`) as
/// [`verify_perturbed_skew_energy_floor`], so `B_rho = rho B`, `C_rho = rho^{-1} C`, and
/// `Delta_rho = C_rho + B_rho^* = diag(rho b1 - c1 / rho, rho b2 - c2 / rho)`.
///
/// Requires positive numerators and denominators `<= MAX_RESCUE_PARAM` (`10_000`).
pub fn verify_weighted_skew_rescue_and_spread_barrier(
    params: WeightedSkewRescueParams,
) -> Result<WeightedSkewRescueSummary, HallWeightedCertError> {
    Ok(kernel::verify_weighted_skew_rescue_and_spread_barrier(
        params,
    )?)
}

/// Verify the normal-Gram lower singular bound
/// `ell_L > sigma^2`, `ell_H > sigma^2`, `(ell_L - sigma^2) * (ell_H - sigma^2) > e^2`.
///
/// Requires all numerators and denominators `<= MAX_WEIGHTED_SCHUR_PARAM` (`1_000_000`).
///
/// **Caller premises**: Requires an **orthogonal** decomposition `V = V_L (+) V_H` in the chosen
/// Hilbert certificate metric (i.e. `<x_L, y_H> = 0` for all `x_L in V_L, y_H in V_H`), with the
/// block representation `A = [[F, B], [C, D]]`, all block adjoints `F^*, B^*, C^*, D^*`, and the
/// independently certified bounds `F^* F + C^* C >= ell_L I`, `B^* B + D^* D >= ell_H I`, and
/// `||F^* B + C^* D||_2 <= e` computed in that exact same Hilbert metric (no accretivity or
/// normality of `F` or `D` is required). This certifies the lower singular bound
/// `||A u|| >= sigma ||u||` (injectivity). Concluding closed range additionally requires `A` to
/// be a closed operator (automatic for bounded everywhere-defined operators and finite matrices),
/// and concluding two-sided invertibility `||A^{-1}|| <= 1 / sigma` additionally requires finite
/// dimensionality (or independent surjectivity of `A`).
pub fn verify_normal_gram_singular_floor(
    params: NormalGramFloorParams,
) -> Result<(), HallWeightedCertError> {
    Ok(kernel::verify_normal_gram_singular_floor(params)?)
}

/// Audit the exact normal-Gram collapse condition `1 - (b^2 - 1) * tau^2 <= 0` on the 4D
/// exact-skew accretive rotation family `F = I_2`, `B = diag(b, 0)`, `C = -B^T`, `D = I_2 + tau J`.
///
/// Requires nonnegative numerators and positive denominators `<= MAX_WEIGHTED_SCHUR_PARAM`.
pub fn audit_rotation_normal_gram_collapse(
    b_num: u64,
    b_den: u64,
    tau_num: u64,
    tau_den: u64,
) -> Result<RotationGramCollapseAudit, HallWeightedCertError> {
    Ok(kernel::audit_rotation_normal_gram_collapse(
        b_num, b_den, tau_num, tau_den,
    )?)
}

/// Verify the CT high-block accretivity obligation `alpha <= 1 + s * lambda_h - t * gamma_h`,
/// validated Schur transfer `eta_z + g_hat * (b * r_agg / alpha + e_asm) <= eps < 1`, and Schur
/// inverse transfer `g_hat / (1 - eps) <= g_schur_upper`.
///
/// Requires all numerators and denominators `<= MAX_WEIGHTED_SCHUR_PARAM` (`1_000_000`) and
/// `0 < eps < 1`.
///
/// **Caller premises**: Applies to a finite-dimensional operator `A = [[F, B], [C, D]]` (or a
/// bounded everywhere-defined operator with finite-dimensional `V_L` and surjective / m-accretive
/// `D`) on an orthogonal splitting `V = V_L (+) V_H`. Concluding `||S^{-1}||_2 <= g_schur_upper`
/// for the exact low-frequency Schur complement `S = F - B D^{-1} C` requires:
/// 1. High-block structure `D = I + s L_HH + t H_HH` with certified bounds `L_HH >= lambda_h I`
///    and `Re H_HH >= -gamma_h I` (implying `Re D >= alpha I`).
/// 2. Streamed high-solve columns `y_j` targeting the exact cross-block columns `f_j = C e_j`
///    (`j = 1..L`, forming `Y = [y_1 ... y_L]`) with outward aggregate residual
///    `r_agg >= (sum_j ||C e_j - D y_j||_2^2)^{1/2}` and coupling bound `||B||_2 <= b`.
/// 3. Surrogate low Schur matrix `S_hat` assembled from those exact same streamed columns `Y` with
///    certified outward assembly/rounding error `e_asm >= ||(F - B Y) - S_hat||_2` (`0` for exact
///    assembly), ensuring `||S - S_hat||_2 <= b * r_agg / alpha + e_asm`.
/// 4. Certified surrogate inverse bounds `||I - Z S_hat||_2 <= eta_z` and `||Z||_2 <= g_hat` on
///    that same `S_hat`.
pub fn verify_high_block_residual_and_schur_transfer(
    params: SchurTransferParams,
) -> Result<(), HallWeightedCertError> {
    Ok(kernel::verify_high_block_residual_and_schur_transfer(
        params,
    )?)
}

/// Verify the block-Schur Fourier-shift contraction gate `r_e * c_e <= q_h^2 < 1`,
/// optional step-count bound `q_h^steps <= tol`, and `< 4 GiB` spatial reservation formula.
///
/// Requires:
/// - `r_e_num, c_e_num <= MAX_WEIGHTED_SCHUR_PARAM` (`1_000_000`),
///   `1 <= r_e_den, c_e_den <= MAX_WEIGHTED_SCHUR_PARAM`;
/// - `1 <= q_h_num < q_h_den <= MAX_WEIGHTED_SCHUR_PARAM`;
/// - `steps <= MAX_CONTRACTION_STEPS` (`64`);
/// - when `steps > 0`: `1 <= tol_num, tol_den <= MAX_CONTRACTION_TOL_PARAM` (`1_000_000_000`);
///   when `steps == 0`, `tol_num` and `tol_den` are ignored;
/// - `1 <= grid_n <= MAX_SPATIAL_GRID_N` (`256`; must also be even when `candidate == JacobiSide2`
///   so disjoint `2 x 2 x 2` blocks tile the periodic grid cleanly),
///   `1 <= low_dim <= MAX_SPATIAL_LOW_DIM` (`8_192`), and `budget_bytes > 0`.
///
/// Enforces BOTH `total_reserved_bytes <= budget_bytes` AND the strict workstation cap
/// `total_reserved_bytes < MAX_SPATIAL_BUDGET_BYTES` (`4 GiB`).
///
/// **Caller premises**: The defect bounds `(r_e, c_e)` and the reserved storage selected by
/// `candidate` must describe the **same** preconditioner implementation `R`, cubic periodic grid
/// `grid_n`, and low/high subspace splitting (`low_dim`). The byte formula bounds only the
/// declared fixed-size complex-interval arrays plus 8 extra vectors and a `0.25 GiB` reserve;
/// arbitrary-precision limb growth and process RSS outside these buffers must be bounded
/// separately. The contraction `E = P_H - R D` (`R = P_H R P_H`) must act on the active
/// solenoidal high space with all mask boundaries, aliases, and staggered phases included
/// outward, and `r_e >= max_k sum_l ||E_{kl}||_2` and `c_e >= max_l sum_k ||E_{kl}||_2` must be
/// independently certified outward upper bounds on the **maximum** block-row and **maximum**
/// block-column operator-norm sums across the **entire** defect operator `E` on an orthogonal
/// block partition of the active space. When `steps > 0`, `q_h^steps <= tol` bounds the relative
/// reduction of **solution error** `||y_k - y_*||_2 <= q_h^k ||y_0 - y_*||_2` (and of the
/// left-preconditioned residual `||R r_k||_2 <= q_h^k ||R r_0||_2`) under left-preconditioned
/// iteration `y_{k+1} = y_k + R (f - D y_k)`, NOT the unpreconditioned residual `||f - D y_k||_2`
/// (which propagates by `P_H - D R`). Feeding candidate solves into
/// [`verify_high_block_residual_and_schur_transfer`] still requires an independent outward
/// evaluation of the unpreconditioned residuals `||C e_j - D y_j||_2`.
pub fn verify_fourier_shift_contraction_and_spatial_budget(
    params: FourierShiftBudgetParams,
) -> Result<FourierShiftBudgetSummary, HallWeightedCertError> {
    Ok(kernel::verify_fourier_shift_contraction_and_spatial_budget(
        params,
    )?)
}

/// Check the strong-coupling Chebyshev coplanar separator crossover `n > 2 * R * (2 * k + 1)`
/// and return `(crossover_n_star, beats_full_plane_reference)`.
///
/// Here `degree_k` is the degree of the Chebyshev **residual polynomial** `r_k(z)` (`r_k(0) = 1`),
/// so the approximate high-block inverse is `R_{k-1} = p_{k-1}(D^* D) D^*` with degree-`(k - 1)`
/// polynomial `p_{k-1}(z) = (1 - r_k(z)) / z` (graph radius `(2 k - 1) R`) and the approximate
/// Schur correction is `B p_{k-1}(D^* D) D^* C` (graph radius `(2 k + 1) R`).
///
/// The returned boolean `beats_full_plane_reference` (`grid_n > 2 * R * (2 * k + 1)`) compares the
/// two-interface coplanar strip bound `2 * p * R * (2 * k + 1) * n` against the **full single-plane
/// separator reference `p * n^2`** (matching `hall_spectral_kyp_cert::verify_ideal_separator_neumann_contract`).
/// When comparing against the dense rank cap of two equal half-plane patches `p * floor(n / 2) * n`,
/// strict compression requires `floor(grid_n / 2) > crossover_n_star` (equivalently
/// `grid_n >= 2 * crossover_n_star + 2`, avoiding odd-grid ties such as `grid_n = 13, crossover = 6`).
///
/// Requires `1 <= radius_r <= 64`, `1 <= degree_k <= 1_000_000`, and `2 <= grid_n <= 10_000_000`.
///
/// **Caller premises**: Applies only to a local physical-space operator `A = [[F, B], [C, D]]`
/// where each of `D, D^*, B, C` has stencil graph radius `<= radius_r`, with residual degree
/// `degree_k` independently certified to satisfy `2 b c r^k / alpha <= eps`, evaluated on two
/// disjoint coplanar periodic half-planes of an `n x n` separator plane (not to globally
/// Leray-projected matrices without rechecking locality). Because `F` is not constrained by
/// `radius_r` alone, the strip-rank crossover `n > 2 * (2 * k + 1) * R` applies unconditionally
/// only to the Chebyshev Schur **correction** `B p_{k-1}(D^* D) D^* C`; applying it to the full
/// approximate Schur block `F - B p_{k-1}(D^* D) D^* C` additionally requires the direct block
/// `F` to have stencil graph radius `<= (2 * k + 1) * radius_r` (e.g. `<= radius_r`).
pub fn verify_strong_coupling_chebyshev_crossover(
    radius_r: u64,
    degree_k: u64,
    grid_n: u64,
) -> Result<(u64, bool), HallWeightedCertError> {
    Ok(kernel::verify_strong_coupling_chebyshev_crossover(
        radius_r, degree_k, grid_n,
    )?)
}

/// Verify the closed-form separate-channel optimum `c_* = (2 alpha kappa^2 p + d) / (p + 2 alpha d)`
/// (`mu_L * (4 alpha^2 kappa^2 - 1) > (p + 2 alpha d)^2`) and audit a caller-supplied rational
/// weight `c` against `Delta(c) = kappa^2 (4 alpha c - 1) - c^2 > 0` and
/// `mu_L * Delta(c) > kappa^2 p^2 + 2 c p d + (4 alpha c - 1) d^2`.
///
/// Requires `4 * alpha^2 * kappa^2 > 1`, `(p, d) != (0, 0)`, and all numerators/denominators
/// `<= MAX_CHANNEL_PARAM` (`100_000`).
///
/// **Caller premises**: Applies to finite-dimensional or bounded coupled KYP blocks with
/// high-block Schur penalty `N_E(c) = kappa^2 E_p^* E_p + c (E_p^* E_d + E_d^* E_p) + (4 alpha c - 1) E_d^* E_d`,
/// low-block Gram floor `R_L >= mu_L I`, and rectangular norm uncertainty `||E_p||_2 <= p`,
/// `||E_d||_2 <= d` mapping into the same high-channel Hilbert space.
pub fn verify_robust_channel_kyp_closure(
    params: RobustChannelKypParams,
) -> Result<RobustChannelKypSummary, HallWeightedCertError> {
    Ok(kernel::verify_robust_channel_kyp_closure(params)?)
}

/// Classify the exact two-regime signed-channel KYP dichotomy governed by
/// `Q_sign = kappa^2 e_p^2 + 4 alpha kappa^2 e_p e_d + e_d^2` and dual noncommutative completions.
///
/// Requires `4 * alpha^2 * kappa^2 > 1`, `(e_p, e_d) != (0, 0)`, and all magnitudes/denominators
/// `<= MAX_SIGNED_CHANNEL_PARAM` (`10_000`).
///
/// **Caller premises**: Applies to finite-dimensional or bounded aligned channel couplings
/// `E_p = e_p U`, `E_d = e_d U` (`||U||_2 = 1`) with low-block Gram floor `R_L >= mu_L I` under
/// the KYP Schur penalty `N_E(c) = (kappa^2 e_p^2 + 2 c e_p e_d + (4 alpha c - 1) e_d^2) U^* U`
/// and high-block determinant `Delta(c) = kappa^2 (4 alpha c - 1) - c^2 > 0`.
pub fn classify_signed_channel_kyp_optimum(
    params: SignedChannelParams,
) -> Result<SignedChannelRegime, HallWeightedCertError> {
    Ok(kernel::classify_signed_channel_kyp_optimum(params)?)
}

/// Classify the exact three-regime minimax `min_{Delta(c) > 0} lambda_max(M(c))` over the
/// positive-definite interval `Delta(c) = kappa^2 (4 alpha c - 1) - c^2 > 0` for orthogonal
/// channels `E_p = diag(p, 0)`, `E_d = diag(0, d)` (`p > 0, d > 0`).
///
/// Requires `4 * alpha^2 * kappa^2 > 1` and all numerators/denominators
/// `<= MAX_SIGNED_CHANNEL_PARAM` (`10_000`).
///
/// **Caller premises**: Applies specifically to orthogonal two-channel couplings
/// `E_p = diag(p, 0)`, `E_d = diag(0, d)` (so `E_p^* E_d = 0`) with low-block Gram floor
/// `R_L >= mu_L I`, restricted to admissible storage weights `c` satisfying
/// `Delta(c) = kappa^2 (4 alpha c - 1) - c^2 > 0` where `M(c) = N_E(c) / Delta(c)`.
pub fn classify_orthogonal_two_channel_minimax(
    params: OrthogonalChannelParams,
) -> Result<OrthogonalChannelRegime, HallWeightedCertError> {
    Ok(kernel::classify_orthogonal_two_channel_minimax(params)?)
}

/// Verify the exact minimax periodic rank-amortization condition barrier
/// `P_max / eps >= 1 + ceil(M / s)`, compute the worst-case static nilpotent rank
/// `d_low - ceil(d_low / r)`, and audit the `< 1 GiB` temporal allocation formula
/// (`temporal_allocation_bytes <= budget_bytes` and strictly `< MAX_TEMPORAL_BUDGET_BYTES = 1 GiB`).
///
/// Requires `1 <= active_phases_s <= period_m <= MAX_PERIOD_M` (`10_000`),
/// `2 <= d_low <= MAX_TEMPORAL_DIM` (`16_384`), `1 <= nilpotent_index_r <= d_low`,
/// `1 <= rank_r <= d_low` (so the `active_phases_s` non-diagonal phases are representable),
/// `budget_bytes > 0`, and `p_max, eps` numerators/denominators `<= MAX_CHANNEL_PARAM`
/// (`100_000`).
///
/// **Caller premises**:
/// 1. The condition barrier `P_max / eps >= 1 + ceil(M / s)` is the exact attainable minimax
///    obstruction over all placements of `s` active phases on the 2D orthogonal-shift periodic
///    family `T_unit` (every placement has a longest cyclic gap `g_max >= ceil(M / s)` between
///    consecutive active phases, forcing `P_max / eps >= 1 + g_max`; for a fixed placement with
///    uneven gaps `g_max > ceil(M / s)`, the sharper placement-specific floor `1 + g_max` applies).
///    This is a worst-case barrier on `T_unit`, not an unconditional floor for arbitrary
///    contractive dynamics lacking a `T_unit` mode.
/// 2. `worst_case_static_nilpotent_rank` gives the minimax rank for complex index-`r` nilpotents
///    of dimension `d_low`.
/// 3. The byte formula `B_LR` and `(period_m, active_phases_s, d_low, rank_r)` must describe the
///    same periodic storage schedule using fixed 64-byte real enclosures, diagonal rational cores
///    absorbed into `U`, and a `128 MiB` base-fill reserve; arbitrary-precision limb growth and
///    process RSS outside these buffers must be bounded separately.
pub fn verify_periodic_amortization_and_temporal_budget(
    params: PeriodicAmortizationParams,
) -> Result<PeriodicAmortizationSummary, HallWeightedCertError> {
    Ok(kernel::verify_periodic_amortization_and_temporal_budget(
        params,
    )?)
}

/// Compute and the exact Haynsworth signed-inertia update for an invertible diagonal
/// base `K_0 = diag(k_num[i] / scale)` plus signed rank-`r` (`r in {1, 2}`) update `Y H Y^T`
/// where `H = diag(h_num[j] / scale)` and `Y_{i, j} = y_num[i][j] / scale`.
///
/// Requires `1 <= dim <= MAX_INERTIA_DIM` (`8`), `rank in {1, 2}`,
/// `1 <= scale <= MAX_INERTIA_PARAM` (`100`), all `k_num[i] != 0` (`i < dim`), all
/// `h_num[j] != 0` (`j < rank`), and all active magnitudes `<= MAX_INERTIA_PARAM`. Trailing
/// array slots (`dim..MAX_INERTIA_DIM` and `rank..2`) are ignored.
///
/// **Caller premises**: Returns the exact inertia of `K = K_0 + Y H Y^T` via integer congruence
/// on `S = -H - H Y^T K_0^{-1} Y H`. Callers MUST check `full_is_spd` (never `small_is_spd` alone)
/// before concluding `K > 0`, as an indefinite base `K_0` can satisfy `S > 0` while `K` remains
/// indefinite.
pub fn verify_haynsworth_signed_inertia_kyp(
    params: HaynsworthSignedInertiaParams,
) -> Result<HaynsworthInertiaAudit, HallWeightedCertError> {
    Ok(kernel::verify_haynsworth_signed_inertia_kyp(params)?)
}

/// Audit the exact chordal-path Sylvester minors for strict positive definiteness (SPD) of
/// the `N x N` tridiagonal path matrix `K_N(a)` with unit diagonal and uniform off-diagonal
/// `|a| = a_num / a_den`.
///
/// Requires `1 <= chain_len_n <= MAX_CHORDAL_N` (`32`), `1 <= a_den <= MAX_CHORDAL_PARAM` (`100`),
/// and `a_num <= MAX_CHORDAL_PARAM` (`100`).
///
/// **Caller premises**: Certifies exact strict positive definiteness (SPD) and first failing
/// leading principal minor (`<= 0`) of the uniform-weight chordal path matrix `K_N(a)` (whose
/// eigenvalues are `1 + 2 |a| cos(k pi / (N + 1))`); does not distinguish singular positive
/// semidefinite cases (such as `N = 2, |a| = 1`) from indefinite cases (`|a| > 1`). Passing
/// `all_two_cliques_spd` alone (`|a| < 1`) does NOT imply `full_matrix_spd` when `N >= 3` and
/// `|a| > 1 / 2`.
pub fn verify_chordal_path_spd(
    a_num: u64,
    a_den: u64,
    chain_len_n: usize,
) -> Result<ChordalPathAudit, HallWeightedCertError> {
    Ok(kernel::verify_chordal_path_spd(a_num, a_den, chain_len_n)?)
}

#[cfg(test)]
mod tests;
