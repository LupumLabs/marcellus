//! Core-only, Charon/Aeneas-ready verification kernels for weighted Hall Schur and KYP verification:
//! - [`verify_beltrami_h_minus2_continuity_bound`] / [`verify_beltrami_viscosity_nonvanishing`] /
//!   [`verify_beltrami_uniform_contour_gate`] / [`verify_stagnation_ray_blowup_time`]: multi-mode
//!   Beltrami weak `H^{-2}` continuity, right-half-plane viscosity non-vanishing, finite uniform
//!   contour resolvent transfer, and stagnation-ray covector blowup checks.
//! - [`verify_perturbed_skew_energy_floor`] / [`verify_weighted_skew_rescue_and_spread_barrier`] /
//!   [`verify_normal_gram_singular_floor`] / [`audit_rotation_normal_gram_collapse`] /
//!   [`verify_high_block_residual_and_schur_transfer`] /
//!   [`verify_fourier_shift_contraction_and_spatial_budget`] /
//!   [`verify_strong_coupling_chebyshev_crossover`]: all-angle perturbed skew-accretive energy
//!   and opposite-Schur bounds, scalar-weight rescue vs two-mode ratio-spread obstruction,
//!   normal-Gram singular floor and 4D rotation collapse audit, validated Schur transfer,
//!   block-Schur contraction, Chebyshev separator crossover, and `< 4 GiB` spatial budgets.
//! - [`verify_robust_channel_kyp_closure`] / [`classify_signed_channel_kyp_optimum`] /
//!   [`classify_orthogonal_two_channel_minimax`] /
//!   [`verify_periodic_amortization_and_temporal_budget`] /
//!   [`verify_haynsworth_signed_inertia_kyp`] / [`verify_chordal_path_spd`]: closed-form robust
//!   separate-channel KYP closure, signed-channel dual completion dichotomy,
//!   three-regime orthogonal matrix minimax, periodic rank-amortization condition barrier
//!   and `< 1 GiB` temporal allocation, exact Haynsworth signed-inertia indefinite-base
//!   KYP verification, and chordal-path Sylvester minor collapse.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

mod beltrami_weak;
mod channel_storage;
mod weighted_schur;

pub use beltrami_weak::{
    BeltramiContourGateParams, BeltramiContourSummary, BeltramiHMinus2Params,
    BeltramiViscosityParams, BeltramiViscositySummary, MAX_BELTRAMI_WEAK_KAPPA_SQ,
    MAX_FOURIER_MODES, MAX_WEAK_PARAM, verify_beltrami_h_minus2_continuity_bound,
    verify_beltrami_uniform_contour_gate, verify_beltrami_viscosity_nonvanishing,
    verify_stagnation_ray_blowup_time,
};
pub use channel_storage::{
    ChordalPathAudit, HaynsworthInertiaAudit, HaynsworthSignedInertiaParams, MAX_CHANNEL_PARAM,
    MAX_CHORDAL_N, MAX_CHORDAL_PARAM, MAX_INERTIA_DIM, MAX_INERTIA_PARAM, MAX_PERIOD_M,
    MAX_SIGNED_CHANNEL_PARAM, MAX_TEMPORAL_BUDGET_BYTES, MAX_TEMPORAL_DIM, OrthogonalChannelParams,
    OrthogonalChannelRegime, PeriodicAmortizationParams, PeriodicAmortizationSummary,
    RobustChannelKypParams, RobustChannelKypSummary, SignedChannelParams, SignedChannelRegime,
    classify_orthogonal_two_channel_minimax, classify_signed_channel_kyp_optimum,
    verify_chordal_path_spd, verify_haynsworth_signed_inertia_kyp,
    verify_periodic_amortization_and_temporal_budget, verify_robust_channel_kyp_closure,
};
pub use weighted_schur::{
    FourierShiftBudgetParams, FourierShiftBudgetSummary, MAX_CONTRACTION_STEPS,
    MAX_CONTRACTION_TOL_PARAM, MAX_RESCUE_PARAM, MAX_SPATIAL_BUDGET_BYTES, MAX_SPATIAL_GRID_N,
    MAX_SPATIAL_LOW_DIM, MAX_WEIGHTED_SCHUR_PARAM, NormalGramFloorParams,
    PerturbedSkewEnergyParams, RotationGramCollapseAudit, SchurTransferParams,
    SpatialCandidateKind, WeightedSkewRescueParams, WeightedSkewRescueSummary,
    audit_rotation_normal_gram_collapse, verify_fourier_shift_contraction_and_spatial_budget,
    verify_high_block_residual_and_schur_transfer, verify_normal_gram_singular_floor,
    verify_perturbed_skew_energy_floor, verify_strong_coupling_chebyshev_crossover,
    verify_weighted_skew_rescue_and_spread_barrier,
};

/// Rejection codes returned by `hall_weighted_kyp_cert::kernel` routines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HallWeightedReject {
    /// Positivity, grid-size, denominator, dimension, or documented parameter cap check failed.
    Domain,
    /// Certificate inequality or budget check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}
