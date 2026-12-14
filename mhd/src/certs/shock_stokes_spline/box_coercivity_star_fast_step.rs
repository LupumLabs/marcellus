//! Safe Tier-1 boundary API for:
//! - Conducting-box coercivity floors (`R >= 585/64` unconditional FTC floor and `R > 9617/1000`
//!   quarter-circle Cauchy-Schwarz floor), 4-sign majority cubic peak cap
//!   `(7/4) M^3 + (1/2) M^2 + (1/4) M - 1/2 <= r` versus `2 M^3 <= r`, and tightened `(M, L)`
//!   sublevel pruning (`12548/10000 < M < 17306/10000`, `L < 6694/1000` at `r = 10499/1000`).
//! - Balanced-octree Fortin budget certification
//!   `r + sqrt(536 a^2 + 67 (1 + r)^2) <= B` (and canonical `140` / `150` margins).
//! - Exact-base radii-polynomial contraction certification
//!   `B C_Y lam + (B C_N lam - 1) r + B M_2 r^2 / 2 < 0` and `B C_N lam + B M_2 r < 1`.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller-premise contracts. Companion real-analytic theorems reside in
//! `proofs/Mhd/Frontiers/BoxCoercivityStarContractionFastStep.lean`.

use core::fmt;

pub mod kernel;

pub use kernel::{
    BOX_FTC_FLOOR_DEN, BOX_FTC_FLOOR_NUM, BOX_QUARTER_CIRCLE_FLOOR_DEN,
    BOX_QUARTER_CIRCLE_FLOOR_NUM, BoxCoercivityPruningAudit, BoxCoercivityPruningParams,
    BoxCoercivityStarFastStepReject, ExactBaseRadiiAudit, ExactBaseRadiiParams,
    MAX_BOX_PRUNING_PARAM, MAX_OCTREE_FORTIN_PARAM, MAX_RADII_PARAM, MAX_RADII_SCALE_PARAM,
    OCTREE_FORTIN_CANONICAL_CAP, OCTREE_FORTIN_TIGHTENED_CAP, OctreeFortinBudgetAudit,
    OctreeFortinBudgetParams,
};

/// Typed domain error returned by `box_coercivity_star_fast_step` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BoxCoercivityStarFastStepError {
    /// Positivity, ordering, or documented parameter cap failed.
    Domain,
    /// Checked fixed-width limb arithmetic overflowed.
    Overflow,
}

impl From<BoxCoercivityStarFastStepReject> for BoxCoercivityStarFastStepError {
    fn from(reason: BoxCoercivityStarFastStepReject) -> Self {
        match reason {
            BoxCoercivityStarFastStepReject::Domain => Self::Domain,
            BoxCoercivityStarFastStepReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for BoxCoercivityStarFastStepError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, ordering, or parameter cap failed"),
            Self::Overflow => f.write_str("checked fixed-width limb arithmetic overflowed"),
        }
    }
}

impl std::error::Error for BoxCoercivityStarFastStepError {}

/// Audit conducting-box coercivity floors and tightened sublevel `(M, L)` pruning bounds for any
/// admissible unit-integral Lipschitz mask (`w(0) = w(1) = 0`, `w >= 0`, `int_0^1 w = 1`,
/// `R(w) <= r`).
///
/// **Caller premises**:
/// - `sublevel_empty_below_585_64` (`r < 585/64`) and `m_lo_certified_ftc65` (`M > m_lo`) require
///   the unconditional bilinear FTC lower bound `(65/48) M^3 / (M - 1) <= R(w)` established by
///   `conducting_box_bilinear_ftc_floor_585_64` (in
///   `proofs/Mhd/Frontiers/BoxCoercivityStarContractionFastStep.lean`). Because
///   `f(M) = 65 M^3 - 48 r (M - 1)` is strictly convex with minimum at `M_* = sqrt(16 r / 65)`,
///   `m_lo_certified_ftc65` requires either `r < 585/64` (empty sublevel) or BOTH `65 m_lo^2 <= 16 r`
///   and `65 m_lo^3 > 48 r (m_lo - 1)`, which is necessary and sufficient for `f > 0` on `[1, m_lo]`.
/// - `sublevel_empty_below_9617_1000` (`r <= 9617/1000`) additionally requires the quarter-circle
///   slope-profile integral premises of `conducting_box_quarter_circle_implies_R_bound`: a
///   strictly positive slope profile `S(x) > 0` on `(0, 1)` obeying `S(x) y + x S(y) <= 1` on
///   `(0, 1) x (0, 1)`, interval integrability on `[0, pi/2]` of the symmetrized ramp integrand
///   `(1 - sin theta) cos theta / S(sin theta) + (1 - cos theta) sin theta / S(cos theta)`, and
///   the integral bound `<= 4 R (M - 1) / (5 M^3)` for `M > 1`, which yields strict `9617/1000 < R`.
/// - `m_hi_certified_majority` (`M < m_hi`) requires the 36-entry 4-sign majority cubic bound
///   `(7/4) M^3 + (1/2) M^2 + (1/4) M - 1/2 <= R(w)` of
///   `conducting_box_four_sign_majority_cubic_bound`; `m_hi_certified_2m3` requires its own scalar
///   premise `2 M^3 <= R(w)` (weaker than the 4-sign majority cubic on `1 < M < 2` and stronger
///   for `M > 2`, with equality at `M = 2`).
/// - `l_hi_certified` (`L < l_hi`) requires the bilinear slope bound `(5/4) L M <= R(w)` together
///   with `m_lo_certified_ftc65`.
pub fn verify_box_coercivity_pruning(
    params: BoxCoercivityPruningParams,
) -> Result<BoxCoercivityPruningAudit, BoxCoercivityStarFastStepError> {
    Ok(kernel::verify_box_coercivity_pruning(params)?)
}

/// Audit the balanced-octree Fortin budget inequality `r + sqrt(536 a^2 + 67 (1 + r)^2) <= B`
/// (and strict `<`) in exact division-free `U256` arithmetic, alongside canonical `150` and
/// tightened `140` caps.
///
/// **Caller premises**: Applies to a 1-irregular balanced octree Stokes Fortin construction whose
/// cell-mean / edge-bubble stability constants `(r, a)` (`r >= 0`, `a >= 0`) satisfy the macro
/// bound `C_Fortin <= r + sqrt(536 a^2 + 67 (1 + r)^2)`. Matches the exact algebraic equivalence
/// `octree_fortin_budget_140_and_150_margins` (in
/// `proofs/Mhd/Frontiers/BoxCoercivityStarContractionFastStep.lean`).
pub fn verify_octree_fortin_budget(
    params: OctreeFortinBudgetParams,
) -> Result<OctreeFortinBudgetAudit, BoxCoercivityStarFastStepError> {
    Ok(kernel::verify_octree_fortin_budget(params)?)
}

/// Audit the exact-base radii-polynomial contraction inequalities
/// `B C_Y lam + (B C_N lam - 1) r + B M_2 r^2 / 2 < 0` and `B C_N lam + B M_2 r < 1` (with
/// `r <= r_max`) together with the constructive recipe bounds of
/// `two_temp_exact_base_radii_contraction`. The coefficient bounds use exact
/// rational words up to [`MAX_RADII_PARAM`]. The radii and `lambda` use wider
/// words up to [`MAX_RADII_SCALE_PARAM`] so small positive thresholds remain representable.
///
/// **Caller premises**: Applies to a `C^2` map `F_lam` between Banach spaces (so every closed
/// ball `B(x_0, r)` is complete) around an exact `lam = 0` base state `x_0` (`F_0(x_0) = 0`) on
/// the closed ball `B(x_0, r_max)` for which the caller supplies:
/// (i) a bounded inverse `||D F_0(x_0)^{-1}|| <= B`,
/// (ii) `||F_lam(x_0)|| <= C_Y lam`,
/// (iii) `||D F_lam(x) - D F_0(x)|| <= C_N lam` on `B(x_0, r_max)`, and
/// (iv) `||D^2 F_0(x)|| <= M_2` on `B(x_0, r_max)`.
/// When `audit.contraction_certified` is `true`, the Newton-like map
/// `T(x) = x - D F_0(x_0)^{-1} F_lam(x)` maps the complete closed ball `B(x_0, r)` into itself as
/// a strict contraction, so Banach's fixed-point theorem yields a unique zero of `F_lam` in
/// `B(x_0, r)`.
pub fn verify_exact_base_radii_contraction(
    params: ExactBaseRadiiParams,
) -> Result<ExactBaseRadiiAudit, BoxCoercivityStarFastStepError> {
    Ok(kernel::verify_exact_base_radii_contraction(params)?)
}

#[cfg(test)]
mod tests;
