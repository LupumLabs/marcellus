//! Core-only, Charon/Aeneas-ready verification kernels for in-house frontiers
//! - [`verify_jacobi_pontryagin_pollution`] / [`classify_commuting_damping_stability`]: parametric
//!   Jacobi Pontryagin operator (`a_n = r^n`, `r > 1`) coercivity phase transition at
//!   `b^2 = 1 - 1 / r^2`, permanent `N = 3` odd-section nonreal spectral pollution, and the exact
//!   commuting positive-damping destabilization window
//!   `nu^2 r_1 r_2 (r_1 + r_2)^2 < b^2 (r_1 + r_2)^2 - (a - d)^2 r_1 r_2`.
//! - [`verify_chordal_sum_of_cliques_3x3`] / [`verify_generalized_jordan_accretivity`] /
//!   [`verify_sparse_cancellation_2x2`] / [`verify_two_plane_hall_schur_witness`]: chordal
//!   sum-of-cliques PSD assembly rejecting zero-fill clique-only shortcuts (`det = -31/50`),
//!   generalized unequal-dissipation Jordan threshold `gamma <= a alpha` vs. `gamma > a alpha`
//!   with exact `2 m` leading principal minors `D_k = k + 1` (the resolvent lower bound proving
//!   sharpness of the exponential rate is an external analytical premise), scalar factor-rescaling
//!   obstruction, exact sparse `M = diag(G, I)` cancellation, and the 2-plane retained-polarization
//!   Hall Fourier Schur grid/envelope verifier.
//! - [`verify_commutator_kyp_gain`] / [`verify_anticommuting_kyp_no_gain`] /
//!   [`verify_periodic_cycle_product_law`] / [`audit_periodic_streaming_memory`]: exact `6 x 6`
//!   Sylvester leading-minor KYP epigraph verification across closed skew intervals `[-omega, omega]`,
//!   rank-2 scalar dual lower bound, rank-1 operator dual lower bound (for fixed-scale epigraphs
//!   `scale <= 1000`, e.g. `t = 7/5` on `|omega| <= 1/10` with exact cutoff `omega^2 < 1331/112000`;
//!   the analytical `t = 576/407` cutoff `91260000 omega^2 < 1318481` is outside this `scale <= 1000`
//!   verifier), anticommuting no-gain intertwining check, exact `M`-phase real/complex transformed-correlation cycle product law with negative-correlation compensation
//!   and imaginary-correlation penalty, and overflow-checked 32-byte complex-interval streaming
//!   memory budgets against 1 GiB.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

mod kyp_cycle;
mod metrics_hall_schur;
mod pollution_damping;

pub use kyp_cycle::{
    AnticommutingNoGainAudit, AnticommutingNoGainParams, CommutatorKypGainAudit,
    CommutatorKypGainParams, MAX_CYCLE_PHASES, MAX_CYCLE_RAT, MAX_KYP_ENTRY, MAX_STREAM_DIM,
    MAX_STREAM_PHASES, PeriodicCycleAudit, PeriodicCycleParams, PeriodicPhaseSpec,
    StreamingMemoryAudit, StreamingMemoryParams, StreamingRepresentation,
    audit_periodic_streaming_memory, verify_anticommuting_kyp_no_gain, verify_commutator_kyp_gain,
    verify_periodic_cycle_product_law,
};
pub use metrics_hall_schur::{
    Chordal3x3Audit, Chordal3x3Params, FactorRescalingAudit, FactorRescalingParams,
    JordanAccretivityAudit, JordanAccretivityParams, JordanRegime, MAX_CHORDAL_PARAM,
    MAX_HALL_GRID_N, MAX_JORDAN_M, MAX_JORDAN_PARAM, SparseCancellation2x2Audit,
    SparseCancellation2x2Params, TwoPlaneHallAudit, TwoPlaneHallParams,
    verify_chordal_sum_of_cliques_3x3, verify_factor_rescaling_conditioning,
    verify_generalized_jordan_accretivity, verify_sparse_cancellation_2x2,
    verify_two_plane_hall_schur_witness,
};
pub use pollution_damping::{
    CommutingDampingParams, CommutingDampingVerdict, JacobiInfiniteRegime, JacobiPollutionAudit,
    JacobiPollutionParams, JacobiRealization, MAX_DAMPING_PARAM, MAX_JACOBI_PARAM,
    classify_commuting_damping_stability, verify_jacobi_pontryagin_pollution,
};

/// Rejection codes returned by `hall_pollution_kyp_cycle_cert::kernel` routines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HallPollutionKypCycleReject {
    /// Positivity, ordering, symmetry, SPD, or documented parameter cap failed.
    Domain,
    /// Certificate inequality, identity, or PSD/Sylvester residual check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}
