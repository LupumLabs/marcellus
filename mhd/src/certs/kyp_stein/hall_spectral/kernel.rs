//! Core-only, Charon/Aeneas-ready verification kernels for in-house frontiers
//! - [`verify_streamed_schur_floor`] / [`verify_schur_diagonal_rescaling_contract`] /
//!   [`verify_skew_accretive_schur_floor`] / [`verify_streamed_memory_budget`] /
//!   [`verify_ideal_separator_neumann_contract`]: streamed coarse/fine Schur singular-value
//!   Sylvester checks, diagonal rescaling no-free-lunch obstruction, skew-accretive
//!   cancellation, complex-interval payload RAM limits, and Neumann
//!   ideal-separator rank crossover.
//! - [`verify_high_kyp_tri_optimum_contract`] / [`verify_coupled_kyp_cross_margin`] /
//!   [`verify_nilpotent_diagonal_lyapunov_dichotomy`] / [`verify_riccati_2x2_step_ldl`] /
//!   [`compute_structured_kyp_param_count`]: high-block KYP tri-optimum certificate,
//!   coordinate-consistent cross-block Schur margin, exact all-period nilpotent diagonal-Lyapunov
//!   dichotomy, and finite-horizon `2 x 2` Riccati `LDL^T` step certification.
//! - [`verify_radii_polynomial_closure`] / [`verify_shear_all_tail_bound`] /
//!   [`verify_discrete_collapse_envelope`] / [`verify_fundamental_beltrami_floor`] /
//!   [`audit_beltrami_pontryagin_shell`]: exact-rational all-tail shear radii-polynomial closure
//!   and discrete collapse envelope, fundamental Beltrami `sin(pi/8)` invertibility
//!   floor, and exact 3D lattice Pontryagin negative-index enumeration.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

mod beltrami_radii;
mod kyp_riccati;
mod schur_memory;

pub use beltrami_radii::{
    BeltramiShellAudit, DiscreteCollapseParams, MAX_BELTRAMI_KAPPA_SQ, MAX_COLLAPSE_PARAM,
    MAX_RADII_PARAM, MAX_SHEAR_CUTOFF_M, MAX_SHEAR_TAIL_PARAM, RadiiClosureParams,
    ShearAllTailParams, audit_beltrami_pontryagin_shell, verify_discrete_collapse_envelope,
    verify_fundamental_beltrami_floor, verify_radii_polynomial_closure,
    verify_shear_all_tail_bound,
};
pub use kyp_riccati::{
    CoupledKypMarginParams, HighKypTriOptParams, HighKypTriOptSummary, MAX_ENRICHMENT_RANK_R,
    MAX_KYP_PARAM, MAX_NILPOTENT_PARAM, MAX_RICCATI_ENTRY_ABS, MAX_RICCATI_SCALE,
    MAX_STRUCTURED_STEPS_M, NilpotentDiagonalVerdict, Riccati2x2StepParams, StructuredKypBasisSpec,
    compute_structured_kyp_param_count, verify_coupled_kyp_cross_margin,
    verify_high_kyp_tri_optimum_contract, verify_nilpotent_diagonal_lyapunov_dichotomy,
    verify_riccati_2x2_step_ldl,
};
pub use schur_memory::{
    IdealSeparatorNeumannParams, IdealSeparatorSummary, MAX_NEUMANN_ORDER, MAX_RESCALE_PARAM,
    MAX_SCHUR_PARAM, MAX_STREAMED_GRID_N, MAX_STREAMED_LOW_DIM, SchurDiagonalRescaleParams,
    SchurDiagonalRescaleSummary, SchurEnvelopeParams, SeparatorPatchGeometry,
    SkewAccretiveSchurParams, StreamedMemoryBudgetParams, StreamedMemorySummary,
    verify_ideal_separator_neumann_contract, verify_schur_diagonal_rescaling_contract,
    verify_skew_accretive_schur_floor, verify_streamed_memory_budget, verify_streamed_schur_floor,
};

/// Rejection codes returned by `hall_spectral_kyp_cert::kernel` routines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HallSpectralReject {
    /// Positivity, grid-size, symmetry/PSD, denominator, or documented parameter cap failed.
    Domain,
    /// Sylvester minor, contraction, Schur margin, memory budget, or Riccati pivot failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}
