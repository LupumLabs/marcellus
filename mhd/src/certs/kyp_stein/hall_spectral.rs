//! Safe Tier-1 boundary API for Hall spectral KYP, Schur memory, and Beltrami radii verification:
//! - Streamed coarse/fine Schur singular-value Sylvester certification, complex-interval payload
//!   memory accounting, diagonal subspace rescaling no-free-lunch obstruction,
//!   skew-accretive Schur cancellation, and Neumann ideal-separator rank crossover.
//! - High-block KYP tri-optimum certificate (`c_d < c_iso < c_p` with exact rational isotropic
//!   peak `q_*`), coordinate-consistent cross-block Schur margin, exact all-period `M >= 1`
//!   nilpotent diagonal-Lyapunov dichotomy (`|s| < 1/2`), structured parameter counting,
//!   and `2 x 2` finite-horizon Riccati `LDL^T` pivot certification.
//! - Exact-rational all-tail shear radii-polynomial closure and conditional discrete `O(n^{-2})`
//!   collapse envelope, fundamental Beltrami `sin(pi/8)` unconditional invertibility
//!   floor, and exact 3D integer lattice Pontryagin negative-index enumeration.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller-premise contracts.

use core::fmt;

pub mod kernel;

pub use kernel::{
    BeltramiShellAudit, CoupledKypMarginParams, DiscreteCollapseParams, HallSpectralReject,
    HighKypTriOptParams, HighKypTriOptSummary, IdealSeparatorNeumannParams, IdealSeparatorSummary,
    MAX_BELTRAMI_KAPPA_SQ, MAX_COLLAPSE_PARAM, MAX_ENRICHMENT_RANK_R, MAX_KYP_PARAM,
    MAX_NEUMANN_ORDER, MAX_NILPOTENT_PARAM, MAX_RADII_PARAM, MAX_RESCALE_PARAM,
    MAX_RICCATI_ENTRY_ABS, MAX_RICCATI_SCALE, MAX_SCHUR_PARAM, MAX_SHEAR_CUTOFF_M,
    MAX_SHEAR_TAIL_PARAM, MAX_STREAMED_GRID_N, MAX_STREAMED_LOW_DIM, MAX_STRUCTURED_STEPS_M,
    NilpotentDiagonalVerdict, RadiiClosureParams, Riccati2x2StepParams, SchurDiagonalRescaleParams,
    SchurDiagonalRescaleSummary, SchurEnvelopeParams, SeparatorPatchGeometry, ShearAllTailParams,
    SkewAccretiveSchurParams, StreamedMemoryBudgetParams, StreamedMemorySummary,
    StructuredKypBasisSpec,
};

/// Typed domain error returned by `hall_spectral_kyp_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HallSpectralCertError {
    /// Positivity, grid-size, symmetry/PSD, denominator, or documented parameter cap check failed.
    Domain,
    /// Sylvester minor, contraction, Schur margin, memory budget, or Riccati pivot failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<HallSpectralReject> for HallSpectralCertError {
    fn from(reason: HallSpectralReject) -> Self {
        match reason {
            HallSpectralReject::Domain => Self::Domain,
            HallSpectralReject::MarginFailed => Self::MarginFailed,
            HallSpectralReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for HallSpectralCertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, grid-size, PSD, or parameter cap failed"),
            Self::MarginFailed => f.write_str(
                "Sylvester minor, contraction, Schur margin, Riccati pivot, or RAM budget failed",
            ),
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for HallSpectralCertError {}

/// Verify the streamed coarse/fine Schur singular-value certificate via exact rational
/// `2 x 2` Sylvester positivity of `I - sigma^2 * T^T * T > 0`.
///
/// Requires all numerators and denominators `<= MAX_SCHUR_PARAM` (`1_000_000`), positive
/// denominators, positive `alpha`, `w`, `sigma`, and `delta < 1`.
///
/// **Caller premises**: Certifies the algebraic block-inverse envelope only. Concluding
/// `sigma_min(A) >= sigma` requires an exact orthogonal decomposition `V = V_L (+) V_H` and
/// independently certified operator-norm bounds `alpha <= sigma_min(D)`, `e >= ||B||_2`,
/// `f >= ||C||_2`, `w >= ||R_L||_2`, `delta >= ||I - R_L S_hat||_2`, and
/// `e * rho / alpha >= ||S - S_hat||_2`.
pub fn verify_streamed_schur_floor(
    params: SchurEnvelopeParams,
) -> Result<(), HallSpectralCertError> {
    Ok(kernel::verify_streamed_schur_floor(params)?)
}

/// Audit the diagonal subspace rescaling contract for `A_s = L A R^{-1}`: checks whether
/// `L == R` (true spectrum-preserving similarity), checks weighted-metric similarity balancing
/// `(r_L / r_H)^2 * b == c`, compares `||T_{L, R}||_F^2` against `||T||_F^2`, and verifies whether
/// Euclidean condition-number recovery `(||R^{-1}||_2 * ||L||_2)^2 * ||T_{L, R}||_F^2` strictly
/// worsens `||T||_F^2`.
///
/// Requires all numerators and denominators `<= MAX_RESCALE_PARAM` (`10_000`), positive
/// `g, d, l_low, l_high, r_low, r_high`, and nonnegative `b, c`.
pub fn verify_schur_diagonal_rescaling_contract(
    params: SchurDiagonalRescaleParams,
) -> Result<SchurDiagonalRescaleSummary, HallSpectralCertError> {
    Ok(kernel::verify_schur_diagonal_rescaling_contract(params)?)
}

/// Verify the tightened skew-accretive Schur singular-value floor for `A = [[A_LL, B], [-B^*, D]]`
/// (`A_LL = A_LL^* > 0`, `D = D^* >= alpha I`, `||B||_2 <= b`, `S = A_LL + B D^{-1} B^* >= s_lower I`),
/// exploiting exact skew cancellation `0 < D^{-1} - D^{-1} B^* S^{-1} B D^{-1} <= D^{-1}` to
/// eliminate the `d^2 b^2 g` triangle-inequality blowup.
///
/// Requires all numerators and denominators `<= MAX_SCHUR_PARAM` (`1_000_000`).
///
/// **Caller premises**: Applies only when `A_LL` and `D` are Hermitian positive definite with
/// certified lower bounds `s_lower <= lambda_min(S)` and `alpha <= lambda_min(D)`, and the cross
/// blocks are strictly skew-adjoint (`C = -B^*`) on an orthogonal decomposition `V = V_L (+) V_H`.
pub fn verify_skew_accretive_schur_floor(
    params: SkewAccretiveSchurParams,
) -> Result<(), HallSpectralCertError> {
    Ok(kernel::verify_skew_accretive_schur_floor(params)?)
}

/// Verify the streamed complex-interval payload budget
/// `M_payload = 3456 * n^3 + 256 * L^2 + 64 * L <= budget_bytes` (`1 <= n <= MAX_STREAMED_GRID_N`,
/// `1 <= L <= MAX_STREAMED_LOW_DIM`), and report whether retaining rectangular `L`-column ambient
/// high-solve storage (`96 * n^3 * L` bytes) would violate `budget_bytes`.
///
/// **Caller premises**: Bounds the explicit fixed-array complex-interval reserve only; allocator
/// metadata, thread pools, and FFT scratch must be accounted for separately in process peak RSS.
pub fn verify_streamed_memory_budget(
    params: StreamedMemoryBudgetParams,
) -> Result<StreamedMemorySummary, HallSpectralCertError> {
    Ok(kernel::verify_streamed_memory_budget(params)?)
}

/// Verify the Neumann ideal-Hall separator error bound `q^(m + 3) / (1 - q) <= tol` and
/// compute the exact finite-size crossover `n_* = 2 * R * (m + 2)` and truncated order-`m`
/// Neumann patch rank bound.
///
/// Requires `0 < q < 1` (`q_den <= MAX_SCHUR_PARAM`), `0 <= m <= MAX_NEUMANN_ORDER`,
/// `1 <= R, p <= 64`, `2 <= n <= 4096`, and positive `tol_num, tol_den`.
///
/// **Caller premises**: Applies to a local physical-space operator `A = I + E` with stencil graph
/// radius `R` and certified spectral norm `||E||_2 <= q < 1`; `tol` bounds the operator-norm
/// distance between the truncated order-`m` Neumann Schur block and the exact Schur block.
/// The linear strip rank bound `min(p * n^2, 2 * p * R * (m + 2) * n)` and `beats_dense_cap`
/// apply ONLY when `patch_geometry == SeparatorPatchGeometry::CoplanarPeriodicHalfPlanes` (two
/// disjoint coplanar half-planes partitioning a single periodic `n x n` separator plane along two
/// interface lines of length `n`). For `SeparatorPatchGeometry::GeneralPatchPair { patch_a_dofs,
/// patch_b_dofs }`, `truncated_neumann_patch_rank_bound` returns `min(patch_a_dofs, patch_b_dofs)`
/// and `beats_dense_cap` is always `false`.
pub fn verify_ideal_separator_neumann_contract(
    params: IdealSeparatorNeumannParams,
) -> Result<IdealSeparatorSummary, HallSpectralCertError> {
    Ok(kernel::verify_ideal_separator_neumann_contract(params)?)
}

/// Verify the high-block KYP tri-optimum relations (`c_d < c_iso < c_p`, exact rational
/// isotropic peak `q_* = (4 alpha^2 kappa^2 - 1) / (1 + 4 alpha^2)`) and evaluate a caller's
/// storage weight `c` against both isotropic `(p, d)` positivity `R_H(c) - q I > 0` and pure
/// `d`-channel Schur coupling `beta_d^2 * (R_H(c)^{-1})_{dd} < mu_L`.
///
/// Requires all numerators and denominators `<= MAX_KYP_PARAM` (`1_000_000`) and
/// `4 * alpha^2 * kappa^2 > 1`.
pub fn verify_high_kyp_tri_optimum_contract(
    params: HighKypTriOptParams,
) -> Result<HighKypTriOptSummary, HallSpectralCertError> {
    Ok(kernel::verify_high_kyp_tri_optimum_contract(params)?)
}

/// Verify the exact coupled low/high KYP cross-block Schur inequalities `q < min(mu_L, mu_H)`
/// and `(mu_L - q) * (mu_H - q) > beta^2`.
///
/// Requires all numerators and denominators `<= MAX_KYP_PARAM` (`1_000_000`).
///
/// **Caller premises**: `mu_L`, `mu_H`, and `beta >= ||E||_2` must be measured in the *same*
/// coordinate system (e.g., applying `T_H^{-1}` to `E` when using the reduced `p`-coordinate
/// margin `29/196`, or using the full `(p, d)` isotropic margin `<= q_*` directly).
pub fn verify_coupled_kyp_cross_margin(
    params: CoupledKypMarginParams,
) -> Result<(), HallSpectralCertError> {
    Ok(kernel::verify_coupled_kyp_cross_margin(params)?)
}

/// Classify the exact all-period `M >= 1` diagonal-Lyapunov dichotomy for any `2 x 2`
/// nilpotent transition `T = [[s, r], [-s^2 / r, -s]]` (`r != 0`): static positive diagonal
/// storage exists iff `|s| < 1/2`; for `|s| >= 1/2`, no static and no `M`-periodic (`M >= 1`)
/// positive diagonal Lyapunov sequence exists.
///
/// Requires `|s_num|, s_den, |r_num|, r_den <= MAX_NILPOTENT_PARAM` (`100_000`) and
/// `s_den > 0, r_den > 0, r_num != 0`.
pub fn verify_nilpotent_diagonal_lyapunov_dichotomy(
    s_num: i64,
    s_den: u64,
    r_num: i64,
    r_den: u64,
) -> Result<NilpotentDiagonalVerdict, HallSpectralCertError> {
    Ok(kernel::verify_nilpotent_diagonal_lyapunov_dichotomy(
        s_num, s_den, r_num, r_den,
    )?)
}

/// Verify the exact `LDL^T` positive definiteness of the `2 x 2` finite-horizon Riccati
/// curvature matrix `R = gamma^2 I - B^T P_next B > 0` in cleared integer arithmetic.
///
/// Requires `1 <= scale <= MAX_RICCATI_SCALE` (`1_000`), entry magnitudes `<= MAX_RICCATI_ENTRY_ABS`
/// (`10_000`), symmetric PSD `P_next`, and `1 <= gamma_num, gamma_den <= MAX_KYP_PARAM`.
pub fn verify_riccati_2x2_step_ldl(
    params: Riccati2x2StepParams,
) -> Result<(), HallSpectralCertError> {
    Ok(kernel::verify_riccati_2x2_step_ldl(params)?)
}

/// Compute the exact structured low-block KYP parameter count
/// `(M + 1) * (q + b + r * (r + 1) / 2)`.
///
/// Requires `1 <= spec.steps_m <= MAX_STRUCTURED_STEPS_M` (`10_000`) and
/// `spec.enrichment_rank_r <= MAX_ENRICHMENT_RANK_R` (`10_000`).
pub fn compute_structured_kyp_param_count(
    spec: StructuredKypBasisSpec,
) -> Result<u64, HallSpectralCertError> {
    Ok(kernel::compute_structured_kyp_param_count(spec)?)
}

/// Verify the exact infinite-dimensional radii-polynomial self-map, Banach contraction, and
/// nonzero-eigenvalue inequalities (`Y_0 + (Z - 1) r + C_R r^2 < 0`, `Z + 2 C_R r < 1`, `|lam| > r`).
///
/// Requires `y0_den, r_den, lam_abs_num, lam_den <= MAX_RADII_PARAM` (`10^24`),
/// `y0_num, z_den, cr_num, cr_den, r_num <= 10^12`, and `0 <= Z < 1`.
///
/// **Caller premises**: Certifies the scalar self-map, Banach contraction, and nonzero-eigenvalue
/// inequalities given independently enclosed `Y_0`, `Z` (including finite, boundary, and all-tail
/// `Z_far` columns), bilinear remainder norm `C_R`, and injectivity of the full preconditioner `A`
/// (finite block `R` via `||I - R J_L|| < 1` together with its invertible tail action on all
/// omitted modes, so that a fixed point of `T(x) = x - A F(x)` satisfies `F(x) = 0`). Concluding
/// `|lam - lam_center| <= r` (and hence `lam != 0` from `|lam_center| > r`) requires the
/// validation Banach norm `||.||_X` to dominate the eigenvalue coordinate (`|delta_lam| <= ||delta_x||_X`,
/// as in `||(delta_lam, delta_v)||_X = |delta_lam| + ||delta_v||_{1,nu}`).
pub fn verify_radii_polynomial_closure(
    params: RadiiClosureParams,
) -> Result<(), HallSpectralCertError> {
    Ok(kernel::verify_radii_polynomial_closure(params)?)
}

/// Verify the exact analytical all-tail bound `Z_far(B_0, k, M, nu; L = 1) <= z_bound`
/// covering all omitted Fourier columns `|l| >= k * (M + 2)`.
///
/// Requires `1 <= b0_num, b0_den, nu_den < nu_num <= MAX_SHEAR_TAIL_PARAM` (`1_000`),
/// `1 <= k <= 16`, `2 <= M <= MAX_SHEAR_CUTOFF_M` (`64`), and `0 < z_bound < 1`
/// (`z_bound_den <= MAX_COLLAPSE_PARAM`).
///
/// **Caller premises**: Applies specifically to the gauged real 1D Bloch recurrence of
/// `B = (B_0, sin(k x), 0)` on `T_{2 pi}^3` in transverse sector `(a, b) = (1, +/- 1)` with
/// `|lam_bar| <= 1`, normalized Fourier-Bloch coordinates `(U_ell, V_ell)` (`m = k * ell`,
/// `s_m = sqrt(m^2 + 2)`, physical mode `w_{k ell, 1, b} = i^ell (U_ell, (-m U_ell - b s_m V_ell)/2,
/// (-b m U_ell + s_m V_ell)/2)`), weighted product norm
/// `||(delta_lam, delta_v)||_X = |delta_lam| + sum_ell nu^{|ell|} (|U_ell| + |V_ell|)` (which
/// dominates `|delta_lam|`), and the exact unscaled modewise tail preconditioner
/// `A_tail = diag((D_m - lam_bar I)^{-1})_{|ell| > M}` (canceling the diagonal tail blocks of
/// `I - A J` identically). Callers carrying `z_bound` into [`verify_radii_polynomial_closure`]
/// must compute `Y_0`, the finite/boundary `Z` columns, and `C_R` under these exact definitions.
pub fn verify_shear_all_tail_bound(
    params: ShearAllTailParams,
) -> Result<(), HallSpectralCertError> {
    Ok(kernel::verify_shear_all_tail_bound(params)?)
}

/// Verify the conditional discrete trial-vector collapse upper envelope for an enclosed
/// continuum eigenvalue `lam_0 in [lam_center - lam_radius, lam_center + lam_radius]`:
/// `|1 - tau_hat * lam_center| + tau_hat * lam_radius + tau_hat * C_cons * h^2 / c_w + tau_hat * delta_h <= sigma_upper`.
///
/// Requires `tau_num`, `tau_den`, `lam_num`, `lam_den`, `lam_radius_den <= MAX_RADII_PARAM`
/// (`10^24`), `lam_radius_num <= 10^12` (matching [`RadiiClosureParams`] for direct handoff), and
/// all grid/perturbation/bound parameters `<= MAX_COLLAPSE_PARAM` (`1_000_000`).
///
/// **Caller premises**: Concluding `sigma_min(I + tau_hat (H_n^{phys} + Delta H_h)) <= sigma_upper`
/// at grid spacing `h` requires: a certified negative real continuum eigenpair `H_B w = -lam_0 w`
/// with `|lam_0 - lam_center| <= lam_radius` (carrying `lam_radius >= r` from
/// [`verify_radii_polynomial_closure`] requires its validation norm to dominate `|delta_lam|`),
/// commuting face-flux interpolation `D_h I_h w = 0`, physical scaling `t_n = tau_hat / h^2`,
/// stencil consistency `||H_n^{phys} I_h w - I_h H_B w||_h <= C_cons h^2`, sample lower bound
/// `||I_h w||_h >= c_w`, and operator perturbation bound `||Delta H_h||_{h->h} <= delta_h` in that
/// same physical scaling and discrete induced norm `||.||_h`. Inferring an `O(n^{-2})` decay rate
/// across a mesh family additionally requires the mismatch, enclosure, and perturbation terms to
/// decay as `O(h^2)`.
pub fn verify_discrete_collapse_envelope(
    params: DiscreteCollapseParams,
) -> Result<(), HallSpectralCertError> {
    Ok(kernel::verify_discrete_collapse_envelope(params)?)
}

/// Verify the fundamental Beltrami (`|kappa| = 1`) unconditional all-`t` Euclidean
/// invertibility floor `0 < beta < sqrt((1 - 1 / sqrt(2)) / 2) = sin(pi / 8)`.
///
/// Requires `1 <= beta_num, beta_den <= MAX_COLLAPSE_PARAM` (`1_000_000`).
///
/// **Caller premises**: On the mean-zero divergence-free space `L^2_{sigma,0}(T^3_{2 pi})`,
/// guarantees `||(I + t T) u||_2 >= beta ||u||_2` for all `t in R` on `E_1^perp` (the orthogonal
/// complement of the `+1` curl eigenspace, which retains the `-1` curl eigenspace where `Q = 2`
/// and all modes with `|mu| >= sqrt(2)` where `Q >= 1 - 1 / sqrt(2)`) when `T` is `Q`-skew-symmetric
/// with respect to a positive metric `Q` obeying `(1 - 1 / sqrt(2)) ||u||_2^2 <= <Q u, u> <= 2 ||u||_2^2`.
/// For finite-grid applications, callers must separately certify BOTH discrete metric bounds
/// `q_min ||u||_2^2 <= <Q_h u, u> <= q_max ||u||_2^2` with `q_min / q_max >= (1 - 1 / sqrt(2)) / 2`
/// AND exact discrete skew-symmetry `T_h^* Q_h + Q_h T_h = 0` on the discrete subspace where the
/// floor is applied (surjectivity additionally requires maximal `Q`-skew-adjointness or finite
/// dimensionality).
pub fn verify_fundamental_beltrami_floor(
    beta_num: u64,
    beta_den: u64,
) -> Result<(), HallSpectralCertError> {
    Ok(kernel::verify_fundamental_beltrami_floor(
        beta_num, beta_den,
    )?)
}

/// Compute the exact 3D integer lattice Pontryagin negative index `N_-(kappa)` and
/// resonant curl-shell nullity `dim E_kappa` for `1 <= kappa_sq <= MAX_BELTRAMI_KAPPA_SQ` (`64`).
///
/// **Caller premises**: `N_-(kappa)` bounds the total algebraic multiplicity of right-half-plane
/// root vectors (`Re lambda > 0`) for any realization on `E_kappa^perp` preserving the exact
/// `Q`-skew form identity; excluding off-axis essential spectrum additionally requires maximal
/// `Q`-skew-adjointness.
pub fn audit_beltrami_pontryagin_shell(
    kappa_sq: u64,
) -> Result<BeltramiShellAudit, HallSpectralCertError> {
    Ok(kernel::audit_beltrami_pontryagin_shell(kappa_sq)?)
}

#[cfg(test)]
mod tests;
