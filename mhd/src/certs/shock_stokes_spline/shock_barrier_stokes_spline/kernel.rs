//! Core-only, Charon/Aeneas-ready verification kernels for these verification frontiers:
//! - [`verify_subcritical_shock_bernstein_ray`] / [`verify_transonic_halfspace_escape`] /
//!   [`verify_shock_fast_normal_spectrum`]: exact integer tensor Bernstein barrier verification
//!   for extended to the semi-infinite exchange ray `A >= 3081 / 6314`, exact
//!   low-`A` barrier violation counterexample at `(t, v) = (1/2, 1)` (`A < 1135 / 2424`),
//!   subcritical physical margin & saddle-to-sink spectral verification, and all-transonic-`s`
//!   (`s > 19 / 15`) pointwise escape `kappa u' < 0`.
//! - [`verify_condensed_enrichment_obstruction`] / [`verify_five_node_coupled_stokes_escape`] /
//!   [`verify_universal_linear_exact_collapse`]: condensed-energy Schur ceiling and rank-update
//!   dimension test, the 5-node coupled non-diagonal PSD stabilization consistency and
//!   stretched unit-cube Rayleigh collapse, and the universal residual and cubic-mode
//!   energy identities (`v_0 = (2 e^2 / h^2) (v_2 + 2 v_3 + (3/2) v_4)` and the exact fine-layer
//!   energy formula) valid for EVERY symmetric linear-exact 5-node stabilization `K = J^T M J`
//!   (yielding the conditional `|p^T K p| = O(e^2 h^5)` energy ceiling and `O((e/h)^2)` Rayleigh
//!   collapse whenever fine-layer quadratic/cubic consistency holds with uniform `(C_2, C_3)` as
//!   `e / h -> 0`).
//! - [`verify_finite_sample_obstruction`] / [`verify_cubic_perturbation_and_repair`] /
//!   [`verify_w4inf_compactness_bounds`] / [`verify_conducting_box_circulation_duality`]:
//!   `7/2` literal and `6` glued-jet finite-point dual obstructions with exact `b_5` fourth-
//!   derivative budget ratio `10395 / 1920 = 693 / 128`, nonzero cubic circulation perturbation
//!   `243 / 134217728`, `j = 2` repair polynomial `||r^{(4)}||_inf = 120` Bernstein check,
//!   explicit `W^{4,inf}` compactness & spatial sampling remainder `(S22)-(S24)`, and exact
//!   zero-heap 300-face / 125-cell conducting-box primal-dual optimality verifier `(S14)`.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(
    clippy::manual_range_contains,
    clippy::question_mark,
    clippy::too_many_arguments
)]

mod shock_barriers;
mod spline_obstructions;
mod stokes_stabilization;

pub use shock_barriers::{
    BernsteinRayVerdict, MAX_SHOCK_PARAM, ShockFastSpectrumAudit, ShockFastSpectrumParams,
    SubcriticalShockRayAudit, SubcriticalShockRayParams, TransonicEscapeAudit,
    TransonicEscapeParams, verify_shock_fast_normal_spectrum,
    verify_subcritical_shock_bernstein_ray, verify_transonic_halfspace_escape,
};
#[cfg(test)]
pub(in crate::certs::shock_stokes_spline::shock_barrier_stokes_spline) use shock_barriers::{
    LOWER_C0, LOWER_C1, UPPER_C0, UPPER_C1,
};
pub use spline_obstructions::{
    CELL_COUNT_5X5X5, CirculationDualAudit, CirculationDualParams, CompactnessAudit,
    CompactnessParams, CubicRepairAudit, CubicRepairParams, FACE_COUNT_5X5X5,
    FiniteSampleObstructionAudit, FiniteSampleObstructionParams, MAX_SPLINE_PARAM,
    verify_conducting_box_circulation_duality, verify_cubic_perturbation_and_repair,
    verify_finite_sample_obstruction, verify_w4inf_compactness_bounds,
};
pub use stokes_stabilization::{
    CondensedEnrichmentAudit, CondensedEnrichmentParams, FiveNodeStokesAudit, FiveNodeStokesParams,
    MAX_STOKES_PARAM, UniversalLinearExactAudit, UniversalLinearExactParams,
    verify_condensed_enrichment_obstruction, verify_five_node_coupled_stokes_escape,
    verify_universal_linear_exact_collapse,
};

/// Rejection codes returned by `shock_barrier_stokes_spline_cert::kernel` routines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShockBarrierStokesSplineReject {
    /// Positivity, ordering, symmetry, SPD, or documented parameter cap failed.
    Domain,
    /// Certificate inequality, identity, divergence, or Bernstein positivity check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}
