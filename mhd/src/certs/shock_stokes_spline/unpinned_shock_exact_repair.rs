//! Safe Tier-1 boundary API for these verification frontiers:
//! - Consistent equilibrium reservoirs (`T_- = I_- = 3 / (10 s)`), exact polynomial entropy
//!   excess factorization, unpinned singular fast-plus-exchange sonic clearance `D_+ > 0` on
//!   `(1, 19/15)`, conditional transonic exclusion (SH3) on `(19/15, 9/5]`, and `C(J / 2) < 0`
//!   necessity counterexample flag.
//! - Exact MAC tangential wall-weight corner ceiling and Robin slip length, exact 3D collocated
//!   centered no-slip gradient nullity (`dim ker(G) = dim coker(G^T) = 4(n_x + n_y + n_z) + 4`),
//!   and universal 3-point slope-jump cubic cliff lower bound with sharp `p = 5/2` exponent flag.
//! - Full 16-digit `U512` exact isolating bracket for the endpoint-repair sextic
//!   `9 C^6 - 54 C^5 - 63 C^4 + 36 C^3 - 9 C^2 - 6 C - 1 = 0`, exact 300-face 125-cell
//!   conducting-box circulation audit defeating the quartic two-pattern witness
//!   (`1_431_896_709 / 134_217_728 > 10`), and exact 5-cell bulk/wall `F_3` extraction.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller premises.

use core::fmt;

pub mod kernel;

pub use kernel::{
    CANONICAL_300FACE_PLANES, ConditionalTransonicAudit, ConditionalTransonicParams,
    ConductingBoxCirculationAudit, F3ExtractionAudit, MAX_COKERNEL_CELLS, MAX_PRESSURE_PARAM,
    MAX_SEXTIC_DEN, MAX_SEXTIC_NUM, MAX_UNPINNED_SHOCK_PARAM, MacWallWeightAudit,
    MacWallWeightParams, QUARTIC_EVAL_SCALE_2_30, SexticRepairBracketAudit,
    SexticRepairBracketParams, ThreePointCubicCliffAudit, ThreePointCubicCliffParams,
    UnpinnedShockCoreAudit, UnpinnedShockCoreParams, UnpinnedShockMaterial, UnpinnedShockRegime,
    UnpinnedShockRepairReject,
};

/// Typed domain error returned by `unpinned_shock_exact_repair_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnpinnedShockRepairError {
    /// Positivity, interval ordering, cell count, cap, or grid bound failed.
    Domain,
    /// Certificate inequality, sign change, or margin check failed.
    MarginFailed,
    /// Exact divergence, polynomial factorization, or extraction identity failed.
    IdentityFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<UnpinnedShockRepairReject> for UnpinnedShockRepairError {
    fn from(reason: UnpinnedShockRepairReject) -> Self {
        match reason {
            UnpinnedShockRepairReject::Domain => Self::Domain,
            UnpinnedShockRepairReject::MarginFailed => Self::MarginFailed,
            UnpinnedShockRepairReject::IdentityFailed => Self::IdentityFailed,
            UnpinnedShockRepairReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for UnpinnedShockRepairError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => {
                f.write_str("positivity, interval ordering, cell count, cap, or grid bound failed")
            }
            Self::MarginFailed => {
                f.write_str("certificate inequality, sign change, or margin check failed")
            }
            Self::IdentityFailed => {
                f.write_str("exact divergence, factorization, or extraction identity failed")
            }
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for UnpinnedShockRepairError {}

/// Audit the consistent equilibrium reservoirs (`T_- = I_- = 3 / (10 s)`), exact
/// polynomial downstream entropy excess factorization, and exact unpinned singular-core sonic
/// clearance `D_+ = (s + 3)(19 - 15 s) / (80 s^2)` for the dimensionless two-temperature Spitzer
/// shock system (`Q - lambda^2 Q'' = -c T^(5/2) T'`, blended flux `q = -a c T^(5/2) T' + (1 - a) Q`,
/// Spitzer exchange `nu (T - I)` with `nu = A / (c u^2 T^(3/2))` so `kappa * nu = A T / u^2`).
///
/// Requires `1 < s = s_num / s_den` with `s_num, s_den <= MAX_UNPINNED_SHOCK_PARAM` (`10_000`).
///
/// **Caller premises**: Certifies algebraic equilibrium consistency and the singular fast-plus-exchange
/// concatenation margin on `(1, 19/15)` under the dimensionless Rankine-Hugoniot normalization
/// (`u_- = 1, J = (5 s + 3) / (5 s), T_- = I_-`) and Spitzer conductivity/exchange normalization
/// `kappa(T) = c T^(5/2)`, `nu(u, T) = A / (c u^2 T^(3/2))` (`kappa * nu = A T / u^2`); it does
/// not certify full 4D nonlocal heteroclinic persistence or tail matching.
pub fn audit_unpinned_singular_shock_core(
    params: UnpinnedShockCoreParams,
) -> Result<UnpinnedShockCoreAudit, UnpinnedShockRepairError> {
    Ok(kernel::audit_unpinned_singular_shock_core(params)?)
}

/// Classify a transonic shock `(s, a, lambda)` (`19/15 < s <= 9/5`, `0 < a < 1`, `a * A <= 3/28`)
/// under Proposition SH3 and the `C(J / 2) < 0` test.
///
/// **Caller premises**: Exclusion applies only to smooth positive whole-line traveling-wave
/// profiles under the dimensionless Rankine-Hugoniot normalization `u_- = 1`,
/// `J = (5 s + 3) / (5 s)`, `T_- = I_- = 3 / (10 s)` (with `lambda = lam_num / lam_den` expressed
/// in the corresponding normalized spatial coordinate `x`), obeying the blended Helmholtz
/// two-temperature Spitzer closure `Q - lambda^2 Q'' = -c T^(5/2) T'` (blended heat flux
/// `q = -a c T^(5/2) T' + (1 - a) Q` and Spitzer electron-ion exchange `nu (T - I)` with
/// `nu = A / (c u^2 T^(3/2))`, so `A` is the dimensionless normalization constant in
/// `kappa * nu = A T / u^2`, with `(c, A) = (1, 1)` for `Canonical` and
/// `(c, A) = ((10/3)^(5/2), 5/2)` for `WeakSpitzer`) that satisfy vanishing reservoir flux limits
/// `Q(+-infinity) = 0, Q'(+-infinity) = 0` (justifying the second Green identity) AND the lower
/// velocity premise `u(x) >= u_+` at a forced sonic crossing. Because this kernel accepts only
/// scalar parameters, it cannot establish those PDE, normalization, smoothness, or reservoir-limit
/// conditions. When `left_slab_edge_c_negative` is true, `C(J / 2) < 0`, so a positive uniform
/// lower bound on `C(u)` fails on the expanded sonic interval `[J / 2, m]` and the SH3 concavity
/// proof cannot drop `u >= u_+` down to `J / 2`. Non-exclusion returns `Ok` with
/// `excluded_under_u_ge_uplus: false` rather than `Err(UnpinnedShockRepairError::MarginFailed)`.
pub fn classify_conditional_transonic_sh3(
    params: ConditionalTransonicParams,
) -> Result<ConditionalTransonicAudit, UnpinnedShockRepairError> {
    Ok(kernel::classify_conditional_transonic_sh3(params)?)
}

/// Audit the exact MAC tangential wall-weight corner ceiling
/// `beta_tau^2 <= 3 / (tau * (eps + H) * (1 - eps^3))`, strong-wall shear consistency
/// `tau == 2 / eps`, and weak-wall Robin slip candidate `tau == 2 / (eps + H)`.
///
/// **Caller premises**: Applies specifically to a staggered MAC discretization on the unit cube
/// `[0, 1]^3` with matching stretched 1D axis widths `(eps, H, ...)` (`0 < eps < 1`,
/// `eps + H <= 1`) on all three axes, zero normal velocity at the walls, unit viscosity `mu = 1`,
/// and tangential wall-penalty energy `sum_wall tau * face_area * u_tan^2`. The flag
/// `corner_collapses_below_floor` is determined solely by the strict ceiling inequality
/// `3 / (tau * (eps + H) * (1 - eps^3)) < beta_sq_floor`, independently of
/// `matches_half_h_robin_slip`; missing collapse returns `Ok` with
/// `corner_collapses_below_floor: false` and does not prove full-spectrum stability or Dirichlet
/// wall convergence.
pub fn audit_mac_wall_weight_and_slip(
    params: MacWallWeightParams,
) -> Result<MacWallWeightAudit, UnpinnedShockRepairError> {
    Ok(kernel::audit_mac_wall_weight_and_slip(params)?)
}

/// Audit the exact 3D collocated centered tensor-product no-slip gradient nullity
/// `dim ker(G) = dim coker(G^T) = 4 * (nx + ny + nz) + 4` and the universal 3-point slope-jump
/// cubic-cliff lower bound `-r_2 >= (kappa / 2) * h^3 * (h^2 - eps^2) / eps^2 - 9 * C * (h^3 + h^2 * eps)`.
///
/// Validates structurally that the supplied first four 1D cell widths match `(h, eps, eps, eps)`
/// with `0 < eps < h < 1`, rejecting unequal fine widths (e.g. `(h, eps, h, h)`) with
/// `Err(UnpinnedShockRepairError::Domain)`.
///
/// **Caller premises**:
/// - `gradient_nullity` (`dim ker(G) = dim coker(G^T)`) and `gradient_rank` apply specifically to
///   the 3-point centered interior tensor-product SBP pressure-to-velocity gradient `G`
///   mapping `(nx + 1)(ny + 1)(nz + 1)` nodal pressures to `3(nx - 1)(ny - 1)(nz - 1)` strong
///   no-slip interior velocity components (other discrete gradient stencils such as one-sided
///   forward differences have different nullities and ranks).
/// - The cubic-cliff bound applies to arbitrary positive diagonal 3-point slope-jump weights
///   (including global, nonsymmetric, mesh-dependent weights) on a 1D mesh starting at boundary
///   origin `x_0` with four cell widths `(h, eps, eps, eps)` under **trapezoidal nodal masses**
///   (`W_{00} = h / 2`, `W_{11} = (h + eps) / 2`, `W_{22} = eps`), boundary coercivity
///   `K_{00} / W_{00} >= kappa`, and scaled pointwise quadratic residuals
///   `|q_0|, |q_1|, |q_2| <= C h^2`, where `q_i = (W^{-1} K (x - x_0)^2)_i` and
///   `r_i = (W^{-1} K (x - x_0)^3)_i` are defined with respect to the **boundary-local monomials**
///   `(x - x_0)^2` and `(x - x_0)^3` (translating to global `x^3` shifts `r_2` by `3 x_0 q_2`).
///   Failing to exceed `target` returns `Ok` with `exceeds_cliff_target: false` rather than
///   `Err(UnpinnedShockRepairError::MarginFailed)`.
pub fn audit_collocated_noslip_cokernel_and_cubic_cliff(
    params: ThreePointCubicCliffParams,
) -> Result<ThreePointCubicCliffAudit, UnpinnedShockRepairError> {
    Ok(kernel::audit_collocated_noslip_cokernel_and_cubic_cliff(
        params,
    )?)
}

/// Verify an exact rational isolating bracket `[lo, hi]` (`6 <= lo < hi`) for the unique positive
/// root `C_*` of `9 C^6 - 54 C^5 - 63 C^4 + 36 C^3 - 9 C^2 - 6 C - 1 = 0` in exact `U512`
/// arithmetic.
///
/// **Caller premises**: Uniqueness and global sign behavior (`P < 0` on `[0, 6]` and strict
/// monotonicity on `[6, +infinity)`) are proved separately in Lean 4; this kernel checks the
/// exact sign change `P(lo) < 0 < P(hi)` and bracket width.
pub fn verify_sextic_endpoint_repair_bracket(
    params: SexticRepairBracketParams,
) -> Result<SexticRepairBracketAudit, UnpinnedShockRepairError> {
    Ok(kernel::verify_sextic_endpoint_repair_bracket(params)?)
}

/// Verify any 5-cell conducting-box interior face array (`300` entries in `{-1, 0, 1}`, exterior
/// normal faces `0`) for exact zero divergence in all `125` cells and evaluate the quartic
/// relaxed witness at local coordinates `(1/4, 3/4, 3/4)` inside the central cell `(2, 2, 2)`
/// (using its `4 x 3 x 3` interior x-face stencil `planes[0..4][1..4][1..4]`) over `2^30`
///.
///
/// **Caller premises**: Exceeding `10` rules out the quartic profile under the full discrete
/// divergence-free conducting-box circulation constraint set (whereas the earlier two-pattern
/// relaxation admitted `< 10`); it does not by itself prove `Lambda_* > 10` over all admissible
/// `C^2` width-4 spline masks. Exterior normal faces are fixed to `0` by array representation, and a
/// divergence-free box whose evaluation does not exceed `10` returns `Ok` with
/// `exceeds_ten_at_dyadic_point: false`.
pub fn verify_5cell_conducting_box_circulation(
    planes: &[[[i8; 5]; 5]; 12],
) -> Result<ConductingBoxCirculationAudit, UnpinnedShockRepairError> {
    Ok(kernel::verify_5cell_conducting_box_circulation(planes)?)
}

/// Replay the complete embedded 300-face conducting-box circulation (`CANONICAL_300FACE_PLANES`)
/// and verify both 5-cell divergence-free `F_3` extraction stencils:
/// - bulk cell `(2, 2, 2)` on its full `4 x 3 x 3` interior stencil (`x_plane in 1..=4,
///   y in 1..=3, z in 1..=3`), and
/// - boundary wall cell `(2, 0, 0)` adjacent to `y = 0` and `z = 0` on its full one-sided
///   `4 x 3 x 3` tangential stencil (`x_plane in 1..=4, y in 0..=2, z in 0..=2`).
///
/// **Caller premises**: Under any tensor-product width-4 normal / width-3 tangential spline
/// reconstruction `B_x(x, y, z) = sum_{i,j,k} f_{i,j,k} phi_i(x) psi_j(y) psi_k(z)` with
/// partition of unity `sum_i phi_i = 1` and `sum_k psi_k = 1`, the verified `(1, -1, 1)`
/// tangential stencil extracts `B_x(x, y, z) = 1 - 2 * psi_1(y)`:
/// - for the symmetric bulk basis `psi_1^{bulk}(y) = (1 + w(y)) / 2`, this yields `-w(y)`
///   (e.g. `0` at `y = 0` for the quartic bulk weight);
/// - for the one-sided width-4 `C^2` wall basis `psi_1^{wall}(y)` (with `psi_w(0) = (5/4 + p_0,
///   -2 p_0, -1/4 + p_0)`), this yields `1 - 2 * psi_1^{wall}(y)` (e.g. `1 + 4 p_0`, which is `1`
///   at `y = 0` when `p_0 = 0`).
///
/// This function checks the discrete divergence-free circulation and `(1, -1, 1)` face stencils;
/// it does not evaluate or constrain a specific choice of `w` or `psi_1^{wall}`.
pub fn verify_300face_circulation_and_f3_extraction()
-> Result<F3ExtractionAudit, UnpinnedShockRepairError> {
    Ok(kernel::verify_300face_circulation_and_f3_extraction()?)
}

#[cfg(test)]
mod tests;
