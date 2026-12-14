//! `core`-only, Charon/Aeneas-ready exact integer certification kernels for and
//! the frontier verifiers.
//!
//! Designed for live Charon/Aeneas extraction to Lean 4: zero heap allocations, zero floats, zero
//! closures, zero `?`, zero integer division or modulo, zero `i64::MIN`/`i128::MIN` negation, and
//! explicit bounded `while` loops without early `return` inside loops.

#![allow(clippy::question_mark)]

pub mod asymmetric_kyp_psd;
pub mod descriptor_stokes_nonconvex;
pub mod periodic_stein_tw2;

pub use asymmetric_kyp_psd::{
    AsymmetricKypBandAudit, AsymmetricKypBandParams, CrossingImpossibilityAudit,
    CrossingImpossibilityParams, MAX_CROSSING_W_PARAM, MAX_KYP_BAND_ENTRY,
    verify_asymmetric_kyp_band_and_impossibility, verify_finite_w_crossing_impossibility_dual,
};
pub use descriptor_stokes_nonconvex::{
    MAX_DESCRIPTOR_PARAM, MAX_STOKES_THIN_PARAM, ShockDescriptorAudit, ShockDescriptorParams,
    SplineNonconvexityAudit, SplineNonconvexityParams, StokesThinLayerAudit, StokesThinLayerParams,
    verify_shock_descriptor_and_sonic, verify_spline_nonconvexity_and_repair,
    verify_stokes_thin_layer_dichotomy,
};
pub use periodic_stein_tw2::{
    MAX_STEIN_A_ENTRY, MAX_STEIN_N_ENTRY, MAX_STEIN_SMALL_ENTRY, MAX_TW2_K_PARAM,
    PeriodicTransientSteinAudit, PeriodicTransientSteinParams, Treewidth2CollapseAudit,
    Treewidth2CollapseParams, verify_periodic_transient_stein, verify_treewidth2_total_collapse_d4,
};

/// Rejection reason returned by `periodic_stein_kyp_tw2_cert` kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PeriodicSteinKypTw2Reject {
    /// Positivity, symmetry, ordering, or documented parameter cap failed.
    Domain,
    /// Certificate inequality, minor, identity, or dual-witness check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

/// Safe `i64` magnitude conversion avoiding `i64::MIN` negation.
///
/// Callers must enforce `x != i64::MIN` (or a tighter symmetric cap) beforehand.
pub(crate) const fn abs_i64_to_u64(x: i64) -> u64 {
    if x < 0 { (-x) as u64 } else { x as u64 }
}

/// Exact `|x| <= cap` check on `i64` without negating `i64::MIN`.
pub(crate) const fn in_sym_cap_i64(x: i64, cap: i64) -> bool {
    x >= -cap && x <= cap
}
