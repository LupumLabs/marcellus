//! Core-only, Charon/Aeneas-ready verification kernels for conducting-box spline infimum,
//! sharpened Stokes Fortin, and transonic/subcritical shock bounds:
//! - [`verify_conducting_box_circulation`]: exact fixed-storage 125-cell / 300-face conducting-box
//!   zero-divergence unit-capacity circulation verifier certifying `flow2`, `flow2*00`, `flow2*22`,
//!   and `flow2**+` with exact width-4 basis contractions.
//! - [`verify_spline_cubic_interval_exclusion`]: exact division-free `U256` rational verifier for
//!   the cubic exclusion inequality `W - 2 * lb * W^3 < 1` across `W in [w_lo, w_hi]`
//!   supporting both the interval-box criterion (`w_hi - 2 * lb * w_lo^3 < 1`) and the exact
//!   calculus extremum criterion (universal `inf_{C^1} R(w) > 10`).
//! - [`verify_stokes_fortin_sharpened`]: exact rational Sylvester-minor verifier for
//!   `M_b - gamma * W > 0` (certifying both `1/20` and sharp `1/16`), exact `P_4` inverse
//!   eigenvalue ceiling (`381` vs. `600`), `27,777x` Fortin `b_0` tightening under Duran's
//!   `C_B <= 981`, `5.71x` sharpened `H^1_0` Stokes Schur margin, and exact `20 / H` `P_3` wall-shear
//!   trace ceiling.
//! - [`verify_shock_dulac_and_hopf_exclusion`]: exact rational verifier for `s = 6/5`
//!   overshooting pentagon / Dulac divergence ceiling / quadratic upper barrier `H_U` and
//!   all-`lambda` Hopf exclusion on both transonic (`Re p(i omega) != 0`) and subcritical
//!   `1 < s < 9/5` (`Im p(i omega) != 0`) branches.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(
    clippy::manual_range_contains,
    clippy::question_mark,
    clippy::too_many_arguments
)]

mod conducting_box_spline_infimum;
mod stokes_fortin_sharpened;
mod transonic_subcritical_shock;

pub use conducting_box_spline_infimum::{
    ConductingBoxFlowAudit, ConductingBoxFlowParams, MAX_SPLINE_INTERVAL_PARAM,
    SplineIntervalExclusionAudit, SplineIntervalExclusionParams, verify_conducting_box_circulation,
    verify_spline_cubic_interval_exclusion,
};
pub use stokes_fortin_sharpened::{
    MAX_FORTIN_PARAM, StokesFortinAudit, StokesFortinParams, verify_stokes_fortin_sharpened,
};
pub use transonic_subcritical_shock::{
    MAX_SHOCK_PARAM, ShockHopfAudit, ShockHopfParams, verify_shock_dulac_and_hopf_exclusion,
};

/// Rejection codes returned by `stokes_fortin_spline_cert::kernel` routines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StokesFortinSplineReject {
    /// Positivity, ordering, capacity, or documented parameter cap failed.
    Domain,
    /// Certificate inequality, zero-divergence, minor, or exclusion check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

/// Exact magnitude of an `i64` as `u64` without invoking opaque `core::num` intrinsics
/// so Charon/Aeneas extraction emits zero external axioms.
pub(super) fn abs_u64(x: i64) -> u64 {
    if x == -9_223_372_036_854_775_807_i64 - 1 {
        9_223_372_036_854_775_808_u64
    } else if x < 0 {
        (-x) as u64
    } else {
        x as u64
    }
}
