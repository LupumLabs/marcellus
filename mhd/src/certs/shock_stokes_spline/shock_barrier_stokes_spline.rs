//! Safe Tier-1 boundary API for these verification frontiers:
//! - Subcritical 2T shock Bernstein upper/lower graph-normal barriers extended to the semi-infinite
//!   exchange ray `A >= 3081 / 6314`, exact low-`A` midpoint violation counterexample (`A < 1135 / 2424`),
//!   endpoint saddle-to-sink spectral signs, fast normal spectrum `rho^2 = 1 / a`, and
//!   all-transonic-`s` (`s > 19 / 15`) pointwise escape `kappa u' < 0`.
//! - Scalar condensed-energy Schur comparison and rank-update test, the 5-node coupled
//!   non-diagonal PSD stabilization consistency & stretched unit-cube Rayleigh collapse, and the
//!   universal residual and cubic-mode energy identities valid for every symmetric
//!   linear-exact 5-node stabilization `K = J^T M J` (yielding the conditional `|p^T K p| = O(e^2 h^5)`
//!   energy bound and `O((e/h)^2)` Rayleigh collapse whenever fine-layer quadratic/cubic
//!   consistency holds with uniform `(C_2, C_3)` as `e / h -> 0`).
//! - Width-4 spline finite-point universal dual obstructions (`7/2` literal and `6` glued-jet caps)
//!   with exact `b_5^{(4)}(1/2) / 1920 = 693 / 128` budget ratio, nonzero cubic perturbation
//!   `243 / 134217728`, `j = 2` repair polynomial `||r^{(4)}||_inf = 120`, explicit `W^{4,inf}`
//!   compactness & spatial sampling remainder `(S22)-(S24)`, and zero-heap 300-face / 125-cell
//!   conducting-box primal-dual optimality verifier `(S14)`.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller premises.

use core::fmt;

pub mod kernel;

pub use kernel::{
    BernsteinRayVerdict, CELL_COUNT_5X5X5, CirculationDualAudit, CirculationDualParams,
    CompactnessAudit, CompactnessParams, CondensedEnrichmentAudit, CondensedEnrichmentParams,
    CubicRepairAudit, CubicRepairParams, FACE_COUNT_5X5X5, FiniteSampleObstructionAudit,
    FiniteSampleObstructionParams, FiveNodeStokesAudit, FiveNodeStokesParams, MAX_SHOCK_PARAM,
    MAX_SPLINE_PARAM, MAX_STOKES_PARAM, ShockBarrierStokesSplineReject, ShockFastSpectrumAudit,
    ShockFastSpectrumParams, SubcriticalShockRayAudit, SubcriticalShockRayParams,
    TransonicEscapeAudit, TransonicEscapeParams, UniversalLinearExactAudit,
    UniversalLinearExactParams,
};

/// Typed domain error returned by `shock_barrier_stokes_spline_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShockBarrierStokesSplineError {
    /// Positivity, ordering, symmetry, SPD, or documented parameter cap failed.
    Domain,
    /// Certificate inequality, identity, divergence, or Bernstein positivity check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<ShockBarrierStokesSplineReject> for ShockBarrierStokesSplineError {
    fn from(reason: ShockBarrierStokesSplineReject) -> Self {
        match reason {
            ShockBarrierStokesSplineReject::Domain => Self::Domain,
            ShockBarrierStokesSplineReject::MarginFailed => Self::MarginFailed,
            ShockBarrierStokesSplineReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for ShockBarrierStokesSplineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, ordering, symmetry, SPD, or cap check failed"),
            Self::MarginFailed => f.write_str(
                "certificate inequality, identity, divergence, or Bernstein check failed",
            ),
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for ShockBarrierStokesSplineError {}

/// Verify Track 1 subcritical shock Bernstein upper/lower graph-normal barrier signs extended
/// to the semi-infinite exchange ray `A >= 3081 / 6314`, physical margins, saddle/sink spectra,
/// and low-`A` violation witness.
///
/// **Caller premises**: `Ok(audit)` reports that the inputs are valid and the algebraic audit
/// completed. `audit.verdict == BernsteinRayVerdict::CertifiedOnSemiInfiniteRay` is a sufficient
/// certificate for the two curved graph-normal barrier signs (`-Z_upper > 0` on `T = B_upper(s, u)`
/// and `Z_lower > 0` on `T = B_lower(s, u)` across `u in (u_+(s), 1)`); `BelowBernsteinThreshold`
/// (`1135 / 2424 <= A < 3081 / 6314`) leaves the physical graph-normal signs undecided because
/// unsubdivided Bernstein nonnegativity is sufficient rather than necessary, while
/// `ViolatedAtMidpointWitness` (`A < 1135 / 2424`) refutes family-wide lower-graph inward-normal
/// positivity at `(t, v) = (1/2, 1)` (all three verdicts return `Ok`). This kernel directly
/// verifies the signs, affine `A`-monotonicity slopes, and `(t, v) = (1/2, 1)` evaluation of the
/// four embedded Bernstein coefficient tables (`UPPER_C0/C1`, `LOWER_C0/C1`) together with the
/// physical margins and upstream-saddle / downstream-sink spectral inequalities at `s`. Both
/// physical verdicts (`CertifiedOnSemiInfiniteRay` and `ViolatedAtMidpointWitness`) are explicitly
/// scoped to the two curved graph-normal signs and are conditional on:
/// 1. the reduced 2T shock normalization (`J(s) = (5 s + 3) / (5 s)`, `u_+(s) = (s + 3) / (4 s)`,
///    `T_+(s) = u_+ (J - u_+) / 2`, `q(s, u) = 2 (u - 1)(u - u_+(s))`,
///    `D(s, u, T) = (8 u^2 - 5 J u + 2 T) / 3`,
///    `N(s, A, u, T) = q(s, u) + (2/3) (A T / u^2)(u (J - u) - 2 T)`,
///    `B_upper(s, u) = T_+ - J (u - u_+) / 8 + v J (u - u_+)(1 - u) / (8 (1 - u_+))`,
///    `B_lower(s, u) = T_+ - J (u - u_+)`, and inward-normal numerators
///    `Z_upper = -D(B_upper) q - B_upper' u N(B_upper)` and
///    `Z_lower = -D(B_lower) q + J u N(B_lower)` in coordinates `v = (15 / 4)(s - 1)` and
///    `t = (u - u_+) / (1 - u_+)`),
/// 2. the polynomial correspondence identifying `(-Z_upper) / ((u - u_+)(1 - u))` and
///    `Z_lower / (u - u_+)` with positive rational multiples of the `(3, 6)` and `(4, 4)` tensor
///    Bernstein polynomials `P_upper(t, v, A)` and `P_lower(t, v, A)` built from `UPPER_C0/C1` and
///    `LOWER_C0/C1` (distinct from the temperature graphs `B_upper, B_lower`; an independent
///    algebraic premise not re-derived inside this Rust kernel), and
/// 3. closing a full 2D forward-invariant trapping region additionally requires controlling the
///    remaining vertical/right boundary (the strip `B_lower < T < B_upper` at `u = 1` has
///    `u' > 0` for `T < T_-(s)`, so invariance requires the upstream-saddle separatrix /
///    `T >= T_-` or `N <= 0` right-hand closure), plus qualitative small-`lambda` Fenichel
///    persistence (Szmolyan 1991); no explicit numerical upper bound `lambda_0` is output.
pub fn verify_subcritical_shock_bernstein_ray(
    params: SubcriticalShockRayParams,
) -> Result<SubcriticalShockRayAudit, ShockBarrierStokesSplineError> {
    Ok(kernel::verify_subcritical_shock_bernstein_ray(params)?)
}

/// Verify pointwise escape into `u < u_+` across the entire transonic regime `s > 19 / 15`
/// (`a in (0, 1)`, `Q < 0`) at the positive state `(u_+, T_+, I = T_+, Q)`.
///
/// **Caller premises**: Refutes pointwise halfspace invariance of `u >= u_+`; does not construct
/// a whole-line transonic heteroclinic orbit.
pub fn verify_transonic_halfspace_escape(
    params: TransonicEscapeParams,
) -> Result<TransonicEscapeAudit, ShockBarrierStokesSplineError> {
    Ok(kernel::verify_transonic_halfspace_escape(params)?)
}

/// Audit whether a candidate squared fast normal eigenvalue satisfies `rho^2 == 1 / a` on the
/// small-`lambda` critical manifold `M_0 = {Q = q(u), Y = 0}`.
/// `Ok(audit)` reports audit completion; the fast normal eigenvalue match holds iff
/// `audit.matches_fast_normal_eigenvalue_sq` is `true`.
pub fn verify_shock_fast_normal_spectrum(
    params: ShockFastSpectrumParams,
) -> Result<ShockFastSpectrumAudit, ShockBarrierStokesSplineError> {
    Ok(kernel::verify_shock_fast_normal_spectrum(params)?)
}

/// Audit Section T2.1 scalar condensed-energy Schur comparison (`A_eff = A_00 - C^2 / A_zz >=
/// theta A_D`) and rank-update dimension test (`r < m`).
///
/// **Caller premises**: `Ok(audit)` reports audit completion; callers inspect
/// `enriched_energy_spd`, `corner_ceiling_preserved`, and `rank_insufficient_for_weak_subspace`.
/// `corner_ceiling_preserved` checks only the scalar Schur inequality; transferring the MAC corner
/// ceiling additionally requires establishing Loewner domination `A_eff >= theta A_D` across the
/// full velocity space used by the corner test.
pub fn verify_condensed_enrichment_obstruction(
    params: CondensedEnrichmentParams,
) -> Result<CondensedEnrichmentAudit, ShockBarrierStokesSplineError> {
    Ok(kernel::verify_condensed_enrichment_obstruction(params)?)
}

/// Verify Sections T2.3 and T2.5 5-node coupled non-diagonal PSD stabilization
/// `K = (kappa h / 2) z z^T + h e^2 J^T J` consistency and stretched unit-cube Rayleigh collapse.
///
/// **Basis and stencil normalizations**: `J` is the `3 x 5` unnormalized right-slope-minus-left-slope
/// operator defined on [`UniversalLinearExactParams`] in physical widths `h = h_num / grid_den`
/// and `e = e_num / grid_den`, and `z` is the unique cubic-annihilating stencil
/// (`z^T (1, x, x^2, x^3) = 0`) normalized by `z_0 = 1`.
///
/// When `h + 3 e = 1` and `0 < e < 1/4`, `unit_cube_rayleigh_quadratic_bound_verified` certifies
/// `q_p^T K_3 q_p / (q_p^T W_3 q_p) = 2 E_p N / (N^2 - m^4) <= 16 (e / h)^2` on the tensor grid
/// `[0, 1]^3` with quadrature `W_3 = W (x) W (x) W`, lifted stabilization
/// `K_3 = K (x) W (x) W + W (x) K (x) W + W (x) W (x) K`, and mean-zero pressure witness
/// `q_p(x, y, z) = p(x) p(y) - m^2` built from `p(s) = (s - h)(s - h - e)(s - h - 2 e)`.
pub fn verify_five_node_coupled_stokes_escape(
    params: FiveNodeStokesParams,
) -> Result<FiveNodeStokesAudit, ShockBarrierStokesSplineError> {
    Ok(kernel::verify_five_node_coupled_stokes_escape(params)?)
}

/// Verify the universal cubic-mode energy identity and quadratic `O(e^2 h^5)` energy ceiling
/// for ANY symmetric linear-exact `5 x 5` stabilization `K = J^T M J` on nodes
/// `x = (0, h, h + e, h + 2 e, h + 3 e)` with trapezoidal quadrature weights
/// `W = diag(h / 2, (h + e) / 2, e, e, e / 2)` and cubic test mode
/// `p(x) = (x - h)(x - h - e)(x - h - 2 e)`.
///
/// Here `J` is the `3 x 5` unnormalized right-slope-minus-left-slope operator ordered by interior
/// node `1, 2, 3` using the physical widths `h = h_num / grid_den` and `e = e_num / grid_den`:
/// `(J u)_0 = (u_2 - u_1) / e - (u_1 - u_0) / h`,
/// `(J u)_1 = (u_3 - u_2) / e - (u_2 - u_1) / e`,
/// `(J u)_2 = (u_4 - u_3) / e - (u_3 - u_2) / e`.
/// Callers must express the symmetric `3 x 3` coefficient matrix `M` in this exact slope-jump basis
/// (not in a second-divided-difference basis).
///
/// **Caller premises**: `Ok(audit)` certifies the exact universal residual and cubic-mode energy
/// identities on the supplied grid; fine-layer consistency (`|q_j| <= C_2 h^2`, `|r_j| <= C_3 h^3`)
/// and the implied energy ceiling `|p^T K p| <= e^2 (3 (h + e) C_2 h^2 + C_3 h^3)
/// ((9/2)(h + e)(h + 2 e) + 3 e^2)` are reported via `audit.fine_layer_consistency_holds` and
/// `audit.universal_quadratic_energy_bound_verified`. Because the first node alone gives
/// `p^T W p >= (h / 2) (h (h + e)(h + 2 e))^2 >= h^7 / 2` on every admitted grid `0 < e <= h`,
/// this bound yields normalized Rayleigh collapse `|p^T K p| / (p^T W p) = O((e / h)^2) -> 0` for
/// every family with uniform consistency constants `(C_2, C_3)` and aspect ratio `e / h -> 0`.
pub fn verify_universal_linear_exact_collapse(
    params: UniversalLinearExactParams,
) -> Result<UniversalLinearExactAudit, ShockBarrierStokesSplineError> {
    Ok(kernel::verify_universal_linear_exact_collapse(params)?)
}

/// Verify (`7/2` literal and `6` glued-jet finite-point dual obstructions) and
/// exact fourth-derivative budget sharpness ratio `10395 / 1920 = 693 / 128`.
///
/// **Caller premises**: Certifies the algebraic sample-point and endpoint-positivity inequalities
/// (`1 + t (1 - t) <= 5/4`, `1 - 3 ell / 28 > 0`, `b_5^{(4)}(1/2) = 10395`, `10395/1920 = 693/128`).
/// The exact identity `||phi(t)||_1 = 1 + t (1 - t)` applies to the `(S1)` width-4 nodal basis
/// `phi_{-1}(t) = (F(t) - 2 t + t^2) / 4`, `phi_0(t) = (4 - t^2 - 3 F(t)) / 4`,
/// `phi_1(t) = (2 t - t^2 + 3 F(t)) / 4`, `phi_2(t) = (t^2 - F(t)) / 4` whenever the cumulative
/// profile mass `F(t) = int_0^t w(s) ds` obeys `t^2 <= F(t) <= 2 t - t^2` (where `phi_{-1}, phi_2
/// <= 0` and `phi_0, phi_1 >= 0`, so `F(t)` cancels identically from `||phi(t)||_1`; guaranteed by
/// `F(t) = t` at every sample knot of the piecewise-`b_5` construction, including the
/// glued-jet first piece). The global `||b_5^{(4)}||_inf = b_5^{(4)}(1/2)` and `7/2` / `6`
/// finite-point dual-cap derivations are external analytical premises.
pub fn verify_finite_sample_obstruction(
    params: FiniteSampleObstructionParams,
) -> Result<FiniteSampleObstructionAudit, ShockBarrierStokesSplineError> {
    Ok(kernel::verify_finite_sample_obstruction(params)?)
}

/// Verify the exact cubic perturbation `243 / 134217728 != 0`, `j = 2` repair polynomial
/// `||r^{(4)}||_inf = 120`, and `(S20)` fourth-derivative recovery bound.
///
/// **Caller premises**: The `9 / 8` (`72 / 64`) prefactor in `(9 / 8) v(1/4) v(3/4)^2 = 243 /
/// 134217728` is the linear-in-`lambda` tensor contraction `[+1/4, -3/4, +3/4, -1/4] (x)
/// [-1/4, +1/2, -1/4] (y) [-1/4, +1/2, -1/4] (z)` evaluated on the fixed `5 x 5 x 5` `+++`
/// conducting-box circulation (Record 7, `246` nonzero faces; zero for the zero circulation).
/// That stencil contraction is an external premise not re-evaluated inside this routine.
pub fn verify_cubic_perturbation_and_repair(
    params: CubicRepairParams,
) -> Result<CubicRepairAudit, ShockBarrierStokesSplineError> {
    Ok(kernel::verify_cubic_perturbation_and_repair(params)?)
}

/// Compute exact rational `(S22)-(S24)` `W^{4,inf}` compactness ceilings and spatial sampling
/// remainder `L_M * delta`.
///
/// **Caller premises**: Applies only to profiles `w in W^{4,inf}[0, 1]` satisfying all four
/// `(S22)` class premises: zero endpoint values `w(0) = w(1) = 0`, midpoint symmetry
/// `w(1 - t) = w(t)`, unit integral `int_0^1 w(t) dt = 1`, and fourth-derivative budget
/// `||w^{(4)}||_inf <= M` (asymmetric profiles such as `w(t) = 12 t^2 (1 - t)` are outside this
/// class and can exceed `B_1` and `E_2`). The Lipschitz sampling remainder `L_M * delta` assumes
/// unit face-flux normalization `|f_e| <= 1` on the conducting-box circulation (a field with face
/// flux bounded by `F` scales the remainder by `F`), and applies strictly to a finite sample net
/// of `ell_inf` covering radius `delta in (0, 1]` within each unit reference cell `[0, 1]^3` in
/// reference-cell coordinates; physical-coordinate derivatives require grid scaling, and any
/// cross-cell application across cell seams requires matching Jacobian traces across the seam (an
/// unglued mask such as `w(t) = 6 t (1 - t)` has a discontinuous basis derivative across cell
/// boundaries).
pub fn verify_w4inf_compactness_bounds(
    params: CompactnessParams,
) -> Result<CompactnessAudit, ShockBarrierStokesSplineError> {
    Ok(kernel::verify_w4inf_compactness_bounds(params)?)
}

/// Verify `(S13)-(S14)` exact primal-dual optimality for a `5 x 5 x 5`
/// conducting-box circulation (`125` cells, `300` interior faces).
///
/// **Caller premises**: Certifies exact optimality for the supplied face cost vector at a fixed
/// mask and evaluation point; a global spatial upper bound additionally requires piecewise
/// box-wise dual majorants `(S15)` across all boxes, rows, and signs.
pub fn verify_conducting_box_circulation_duality(
    params: CirculationDualParams<'_>,
) -> Result<CirculationDualAudit, ShockBarrierStokesSplineError> {
    Ok(kernel::verify_conducting_box_circulation_duality(params)?)
}

#[cfg(test)]
mod tests;
