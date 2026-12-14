//! Core-only, Charon/Aeneas-ready verification kernels for hybrid MAC/SBP, 2T shock trapping, and extremal splines:
//! - [`verify_sbp_42_factorization_contract`] / [`verify_stretched_hybrid_transfer_contract`]:
//!   SBP 4/2 factorization and equal-interval cube strong no-slip cokernel count,
//!   pressure-stabilization sign/spectral and all-ratio MAC inf-sup gates, and
//!   stretched-grid hybrid MAC/SBP shear distortion and nonnegative transfer impossibility.
//! - [`verify_two_slab_entropy_trap`] / [`classify_subcritical_two_slab_regime`]: all-blend,
//!   all-range two-slab + ion-entropy 2T shock trapping extended from `s <= 6/5` to `s <= 5/4`,
//!   sharp subcritical breakdown classification across `63/50` and the
//!   polynomial flat-ceiling threshold `s_0` (sampled at `631/500` and `101/80`),
//!   collapse-zone high-Mach cutoffs, and transonic escape-face gating.
//! - [`eval_1d_extremal_spline_exact`] / [`verify_single_piece_c2_flux_deg10_floor`]: exact-integer
//!   width-4 minimax-wall and sub-11 solenoidal splines (`B9DyadicMinimax5`, `B9TunedMinimax5`,
//!   `B11Minimax5`, `B15Minimax5`, `C2FluxDeg13`), universal wall-jet minimax optimality,
//!   single-piece `C^2`-flux nodal degree-`<= 10` (flux degree `<= 9`) obstruction `> 342/25`,
//!   and elementary degree-free bulk floor `>= 585/64`.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

mod extremal_splines;
mod hybrid_mac_sbp;
mod two_temp_trapping;

pub use extremal_splines::{
    ElementaryBulkFloorSummary, ExtremalSplineEval1D, ExtremalSplineKind, MAX_C2_FLOOR_DEN,
    MAX_C2_FLOOR_NUM_ABS, MAX_EXTREMAL_SPLINE_DEN, MAX_WALL_JET_DEN, MAX_WALL_JET_NUM_ABS,
    SinglePieceC2FloorWitness, SinglePieceC2WitnessPoint, WallJetMinimaxSummary,
    eval_1d_extremal_spline_exact, verify_degree_free_elementary_bulk_floor,
    verify_single_piece_c2_flux_deg10_floor, verify_wall_jet_minimax_contract,
};
pub use hybrid_mac_sbp::{
    ContinuitySign, MAX_SBP_FACTOR_INTERVALS, MAX_STRETCHED_CELLS, MAX_STRETCHED_WIDTH,
    PressureStabilizationParams, Sbp42FactorSummary, StiffnessDiffOrder, StretchedTransferAudit,
    verify_pressure_stabilization_and_mac_contract, verify_sbp_42_factorization_contract,
    verify_stretched_hybrid_transfer_contract,
};
pub use two_temp_trapping::{
    CollapseHighMachParams, CollapseHighMachVerdict, MAX_SHOCK_RATIO_DEN, SubcriticalTrapRegime,
    TransonicEscapeExitParams, TwoSlabTrapParams, TwoSlabTrapSummary,
    classify_subcritical_two_slab_regime, verify_collapse_high_mach_exclusion,
    verify_transonic_escape_exit, verify_two_slab_entropy_trap,
};

/// Rejection codes returned by `hybrid_sbp_spline_cert::kernel` routines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HybridCertReject {
    /// Positivity, grid-size, denominator, or parameter range precondition failed.
    Domain,
    /// Required operator sign or stiffness difference ordering would inject spurious energy.
    SignViolation,
    /// Exact identity, dominance, partition-of-unity, or trapping margin failed.
    MarginFailed,
    /// Histopolation divergence identity or exact matrix factorization mismatch failed.
    IdentityFailed,
    /// Fixed-width checked integer arithmetic overflowed.
    Overflow,
}
