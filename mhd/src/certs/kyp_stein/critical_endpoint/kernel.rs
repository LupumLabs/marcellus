//! Core-only, Charon/Aeneas-ready verification kernels for critical-endpoint KYP, Riccati,
//! and periodic Stein bounds:
//! - [`verify_branched_kyp_dual_penalty`]: exact two-branch KYP dual residual verifier pairing an
//!   explicit `-G >= 0` Sylvester zero-penalty fast branch (closing the `G = [[-1,1],[1,-1]]`
//!   counterexample) with the sharp positive-part / half-off-diagonal fallback penalty, plus
//!   the `d = 3, r = 2` KYP ray equality / strict rational gain check (`t_hi(q)`).
//! - [`verify_critical_endpoint_riccati_and_hall`]: exact all-`m` critical-endpoint Jordan Riccati
//!   verifier enforcing the tight `4 * m <= d_dim` guard (fixing `track2_endpoint.cpp:50`), exact
//!   `kappa(P)` condition-number bound (`8/3`, `2 kappa(P) = 16/3`), treewidth-1 conditioning
//!   obstruction `(K^2 + 1) / 16 <= L / mu`, and tangential `B = e_1` `3 x 3` Hall inverse
//!   identity + `c <-> -c` block-diagonal parity cancellation.
//! - [`verify_clique_stein_and_rapid_damping`]: parametric `3 x 3` non-DD SPD Stein verifier
//!   (fixing all four `fixed_verify.cpp` defects), exact division-free weighted Cauchy-Schwarz
//!   clique inequality `(S8)-(S9)`, and fixed-exponential `R_n = 4^{3 n}` 2-step map
//!   contraction + even/odd period-2 gap certification.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(
    clippy::manual_range_contains,
    clippy::question_mark,
    clippy::too_many_arguments
)]

mod branched_kyp_dual;
mod clique_stein_and_rapid_damping;
mod critical_endpoint_riccati_hall;

pub use branched_kyp_dual::{
    BranchedKypDualAudit, BranchedKypDualParams, KypResidualBranch, MAX_KYP_DUAL_PARAM,
    verify_branched_kyp_dual_penalty,
};
pub use clique_stein_and_rapid_damping::{
    CliqueSteinDampingAudit, CliqueSteinDampingParams, MAX_CLIQUE_STEIN_PARAM,
    verify_clique_stein_and_rapid_damping,
};
pub use critical_endpoint_riccati_hall::{
    CriticalEndpointHallAudit, CriticalEndpointHallParams, MAX_ENDPOINT_HALL_PARAM,
    verify_critical_endpoint_riccati_and_hall,
};

/// Rejection codes returned by `critical_endpoint_kyp_stein_cert::kernel` routines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CriticalEndpointKypSteinReject {
    /// Positivity, symmetry, dimension (`4 * m <= d_dim`), or documented parameter cap failed.
    Domain,
    /// Certificate inequality, minor, identity, or branch witness check failed.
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
