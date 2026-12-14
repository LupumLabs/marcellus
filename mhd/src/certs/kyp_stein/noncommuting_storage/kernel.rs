//! Core-only, Charon/Aeneas-ready verification kernels for noncommuting KYP storage and Pontryagin metrics:
//! - [`verify_pontryagin_raw_kernel_band`] / [`count_negative_helicity_lattice_modes`]: Pontryagin
//!   vs. Hilbert adjoint reduction, non-real eigenvalue band contraction for `Q = diag(1, -1)`
//!   self-adjoint `2 x 2` operators (`d_+ = d_- = 0`), and `2*pi`-periodic cubic torus
//!   negative-index lattice counts (`kappa_- = 26` at `|kappa| = 2`, `0` at `|kappa| = 1`).
//! - [`classify_parabolic_block_spd_threshold`] / [`audit_rotated_spd_diagonal_iff`] /
//!   [`verify_bipartite_diagonal_cancellation_cycle`]: root-free parabolic threshold
//!   `y^2 < 4 a alpha (a alpha - x)` equivalent to `|z| + Re z < 2 a alpha`, Hurwitz-`BC`
//!   obstruction flag, exact `c^2 < 4 a alpha d` diagonal-metric iff with universal rational
//!   rank-2 Farkas dual, and bipartite cycle consistency.
//! - [`verify_noncommuting_kyp_rank1_bracket`] / [`classify_operator_weight_kyp_commutator`]:
//!   exact rational rank-1 dual lower bound `(K9)-(K10)`, `2 x 2` PSD upper residual `(K11)`, and
//!   exact operator-weighted KYP skew-commutator breakdown threshold
//!   `4 kappa^4 (c_1 - c_2)^2 omega^2 < Delta(c_1) Delta(c_2)`.
//! - [`verify_periodic_stein_two_phase`] / [`classify_sparse_graph_correlation_floor`] /
//!   [`audit_periodic_storage_memory_budget`]: exact 2-phase periodic Stein residual & SPD check,
//!   generalized shared-storage (`P - T_r^T P T_r > 0`) off-diagonal correlation lower bound
//!   `rho > (r^2 - 1) / (r^2 + 1)` for embedded nilpotents `T_r = r p q^*`, and exact 32-byte
//!   complex-interval memory budgets `(PS9)-(PS11)`.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

mod kyp_storage;
mod pontryagin_metrics;

pub use kyp_storage::{
    MAX_KYP_PARAM, MAX_MEMORY_DIM, MAX_PERIOD_PHASES, MAX_STORAGE_PARAM, NoncommutingKypAudit,
    NoncommutingKypParams, OperatorWeightKypParams, OperatorWeightKypVerdict,
    PeriodicMemoryBudgetAudit, PeriodicMemoryBudgetParams, PeriodicMemoryScheme,
    PeriodicSteinAudit, PeriodicSteinParams, SparseGraphCorrelationParams,
    SparseGraphCorrelationVerdict, audit_periodic_storage_memory_budget,
    classify_operator_weight_kyp_commutator, classify_sparse_graph_correlation_floor,
    verify_noncommuting_kyp_rank1_bracket, verify_periodic_stein_two_phase,
};
pub use pontryagin_metrics::{
    BipartiteCycleAudit, BipartiteCycleParams, MAX_KAPPA_SQ_MAX, MAX_METRIC_PARAM,
    MAX_PONTRYAGIN_PARAM, ParabolicMetricParams, ParabolicMetricVerdict, PontryaginBandVerdict,
    PontryaginRawKernelParams, RotatedSpdDiagonalParams, RotatedSpdDiagonalVerdict,
    audit_rotated_spd_diagonal_iff, classify_parabolic_block_spd_threshold,
    count_negative_helicity_lattice_modes, verify_bipartite_diagonal_cancellation_cycle,
    verify_pontryagin_raw_kernel_band,
};

/// Rejection codes returned by `noncommuting_kyp_storage_cert::kernel` routines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoncommutingKypStorageReject {
    /// Positivity, interval ordering, SPD, or documented parameter cap failed.
    Domain,
    /// Certificate inequality or PSD residual check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}
