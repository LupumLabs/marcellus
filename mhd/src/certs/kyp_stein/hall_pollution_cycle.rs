//! Safe Tier-1 boundary API for these verification frontiers and:
//! - Parametric Jacobi Pontryagin coercivity transition (`b^2 = 1 - 1 / r^2`) with permanent
//!   `N = 3` odd-section nonreal spectral pollution, plus the exact `2 x 2` commuting positive
//!   damping stability window.
//! - Chordal `3 x 3` sum-of-cliques PSD assembly rejecting zero-fill clique-only shortcuts
//!   (`det = -31/50`), scalar factor-rescaling conditioning trap, sparse `M = diag(G, I)`
//!   cancellation, generalized unequal-dissipation Jordan threshold `gamma_c = a alpha`, and
//!   the 2-plane retained-polarization Hall Fourier Schur area-rank witness.
//! - Exact `6 x 6` Sylvester leading-minor commutator-consistent KYP gain verifier across closed
//!   skew intervals `[-omega, omega]`, anticommuting no-gain intertwining check, exact `M`-phase
//!   real/complex transformed-correlation cycle product law, and 32-byte complex-interval
//!   streaming memory budgets against 1 GiB.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller premises.

use core::fmt;

pub mod kernel;

pub use kernel::{
    AnticommutingNoGainAudit, AnticommutingNoGainParams, Chordal3x3Audit, Chordal3x3Params,
    CommutatorKypGainAudit, CommutatorKypGainParams, CommutingDampingParams,
    CommutingDampingVerdict, FactorRescalingAudit, FactorRescalingParams,
    HallPollutionKypCycleReject, JacobiInfiniteRegime, JacobiPollutionAudit, JacobiPollutionParams,
    JacobiRealization, JordanAccretivityAudit, JordanAccretivityParams, JordanRegime,
    MAX_CHORDAL_PARAM, MAX_CYCLE_PHASES, MAX_CYCLE_RAT, MAX_DAMPING_PARAM, MAX_HALL_GRID_N,
    MAX_JACOBI_PARAM, MAX_JORDAN_M, MAX_JORDAN_PARAM, MAX_KYP_ENTRY, MAX_STREAM_DIM,
    MAX_STREAM_PHASES, PeriodicCycleAudit, PeriodicCycleParams, PeriodicPhaseSpec,
    SparseCancellation2x2Audit, SparseCancellation2x2Params, StreamingMemoryAudit,
    StreamingMemoryParams, StreamingRepresentation, TwoPlaneHallAudit, TwoPlaneHallParams,
};

/// Typed domain error returned by `hall_pollution_kyp_cycle_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HallPollutionKypCycleError {
    /// Positivity, ordering, symmetry, SPD, or documented parameter cap failed.
    Domain,
    /// Certificate inequality, identity, or PSD/Sylvester residual check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<HallPollutionKypCycleReject> for HallPollutionKypCycleError {
    fn from(reason: HallPollutionKypCycleReject) -> Self {
        match reason {
            HallPollutionKypCycleReject::Domain => Self::Domain,
            HallPollutionKypCycleReject::MarginFailed => Self::MarginFailed,
            HallPollutionKypCycleReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for HallPollutionKypCycleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, ordering, symmetry, SPD, or cap check failed"),
            Self::MarginFailed => {
                f.write_str("certificate inequality, identity, or PSD/Sylvester check failed")
            }
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for HallPollutionKypCycleError {}

/// Verify the realization-dependent infinite Jacobi Pontryagin (`a_n = r^n`, `r > 1`)
/// classification together with the realization-independent finite `N = 3` odd-section nonreal
/// root bracket.
///
/// **Caller premises**: Because `J_e` (`a_n = r^n, r > 1`) is in the Weyl limit-circle case
/// (deficiency indices `(1, 1)`), the caller must specify `params.realization` explicitly:
/// - [`JacobiRealization::ZeroFreeOddSolutionDomain`] selects the self-adjoint extension admitting
///   the odd `ell^2` solution of `J_e u = e_0` (purely real infinite spectrum for `b^2 <= 1 - 1/r^2`,
///   with strict `w^{perp_Q}` coercivity `c_Q(r, b) > 0` iff `b^2 < 1 - 1/r^2`), in which case the
///   `N = 3` nonreal bracket is spurious Galerkin spectral pollution across the entire closed range
///   `b^2 <= 1 - 1/r^2` (including equality at the neutral transition);
/// - [`JacobiRealization::ZeroModeDomain`] selects the competing parity-preserving extension
///   carrying the `ell^2` zero mode `v = (1, 0, -1/r, 0, 1/r^2, ...)`, on which `J_e^{-1} e_0` is
///   undefined and `S` has a nonreal eigenvalue for every `b > 0`.
///
/// Does not assert essential self-adjointness or Galerkin failure for an unrelated Hall operator
/// whose trial spaces form a graph core.
pub fn verify_jacobi_pontryagin_pollution(
    params: JacobiPollutionParams,
) -> Result<JacobiPollutionAudit, HallPollutionKypCycleError> {
    Ok(kernel::verify_jacobi_pontryagin_pollution(params)?)
}

/// Classify `2 x 2` commuting positive-damping stability of `H_nu = nu R + i S` for
/// `Q = diag(1, -1)`-self-adjoint `S = [[a, b], [-b, d]]` (`(a - d)^2 > 4 b^2`) and
/// `R = diag(r1, r2) > 0`.
///
/// **Caller premises**: Applies to the finite `2 x 2` indefinite-metric model; continuum resistive
/// spectral selection additionally requires a uniform contour-resolvent norm convergence bound.
pub fn classify_commuting_damping_stability(
    params: CommutingDampingParams,
) -> Result<CommutingDampingVerdict, HallPollutionKypCycleError> {
    Ok(kernel::classify_commuting_damping_stability(params)?)
}

/// Audit a symmetric `3 x 3` path-graph matrix `X` against naive clique-only minors, true
/// zero-fill Sylvester determinant, and optional sum-of-cliques PSD assembly `X = sum E_c^T Z_c E_c`
/// (Section 2.3).
///
/// **Caller premises**: `Ok(audit)` reports that the inputs are valid and the audit completed;
/// sum-of-cliques PSD certification holds iff `audit.sum_of_cliques_certified` is `true`
/// (sufficiency requires no chordality check; chordality is needed only for completeness).
pub fn verify_chordal_sum_of_cliques_3x3(
    params: Chordal3x3Params,
) -> Result<Chordal3x3Audit, HallPollutionKypCycleError> {
    Ok(kernel::verify_chordal_sum_of_cliques_3x3(params)?)
}

/// Verify Section 2.1 scalar factor-rescaling admissibility `(t^2 - r)^2 < 4 r t^2` for
/// `a = alpha = 1, B = t, C = -1 / t, M = diag(p, q)` with `r = q / p`.
/// `Ok(audit)` reports audit completion; admissibility holds iff `audit.metric_admissible` is `true`.
pub fn verify_factor_rescaling_conditioning(
    params: FactorRescalingParams,
) -> Result<FactorRescalingAudit, HallPollutionKypCycleError> {
    Ok(kernel::verify_factor_rescaling_conditioning(params)?)
}

/// Verify Prop. 2.1 sparse cancellation `M = diag(G, I_2)` (`B = I_2, C = -G`, `G > 0`) and
/// spectral enclosure `g_lo I_2 <= G <= g_hi I_2`.
pub fn verify_sparse_cancellation_2x2(
    params: SparseCancellation2x2Params,
) -> Result<SparseCancellation2x2Audit, HallPollutionKypCycleError> {
    Ok(kernel::verify_sparse_cancellation_2x2(params)?)
}

/// Classify generalized unequal-dissipation Jordan-block accretivity
/// `A_m = [[a I_m, I_m], [gamma N_m, alpha I_m]]` across `gamma_c = a alpha` and verify the `2 m`
/// positive leading principal minors `D_k = k + 1` of `2 I_{2 m} + N_{2 m} + N_{2 m}^T`
/// (Prop. 2.2).
pub fn verify_generalized_jordan_accretivity(
    params: JordanAccretivityParams,
) -> Result<JordanAccretivityAudit, HallPollutionKypCycleError> {
    Ok(kernel::verify_generalized_jordan_accretivity(params)?)
}

/// Verify the grid-level parameter, normal-mode damping (`1 <= d_m <= 2`), high-mode count
/// (`>= n^2 / 2`), and Schur-envelope bounds of Prop. 2.3 on `2 pi`-periodic grids
/// (`4 | n`, `24 <= n <= MAX_HALL_GRID_N`, `0 <= nu n^2 <= 1`).
///
/// **Caller premises**: Checks the finite-grid hypotheses and envelope inequalities of Prop. 2.3
/// (the symbolic Fourier-sum derivation of `s_even`, `s_odd`, and `b_q` from these grid premises
/// is an external analytical premise); applies specifically to the retained horizontal-transverse
/// polarization Schur complement between `z = 0` and `z = pi` at constant `B = e_3, tau = 1`, and
/// does not transfer automatically to an unreduced Cartesian separator without a Schur-transfer
/// bound.
pub fn verify_two_plane_hall_schur_witness(
    params: TwoPlaneHallParams,
) -> Result<TwoPlaneHallAudit, HallPollutionKypCycleError> {
    Ok(kernel::verify_two_plane_hall_schur_witness(params)?)
}

/// Verify commutator-consistent operator-weighted KYP strict gain across `[-omega, +omega]`
/// via exact `6 x 6` Sylvester leading minors at both endpoints, rank-2 scalar dual lower bound,
/// and optional rank-1 operator dual lower bound at `+omega`.
///
/// **Caller premises**: Certifies the algebraic KYP dissipation epigraph `L(C, t) >= 0`; the
/// continuous or discrete dynamics-to-supply-rate reduction remains an explicit caller premise.
pub fn verify_commutator_kyp_gain(
    params: CommutatorKypGainParams,
) -> Result<CommutatorKypGainAudit, HallPollutionKypCycleError> {
    Ok(kernel::verify_commutator_kyp_gain(params)?)
}

/// Audit anticommuting no-gain symmetry (`J E_p = -E_p J`, `J E_d = -E_d J`, and
/// `E_p E_d != E_d E_p`).
///
/// `Ok(audit)` reports that the algebraic audit completed; the no-gain equality
/// `t_operator(omega) == t_scalar` for all real `omega` is certified iff
/// `audit.j_intertwining_holds` is `true`.
pub fn verify_anticommuting_kyp_no_gain(
    params: AnticommutingNoGainParams,
) -> Result<AnticommutingNoGainAudit, HallPollutionKypCycleError> {
    Ok(kernel::verify_anticommuting_kyp_no_gain(params)?)
}

/// Verify the exact `M`-phase equal-diagonal transformed-correlation cycle product law
/// `prod (1 - x_j^2 - y_j^2) / (1 - x_j)^2 > prod r_j^2` (Prop. T3.3).
///
/// **Caller premises**: Applies to a fixed embedded nilpotent pair `T_j = r_j p q^*` on the
/// reducing plane spanned by `p = (e_1 - e_2)/sqrt(2), q = (e_1 + e_2)/sqrt(2)` with
/// equal-diagonal Hermitian storage blocks `P_j = u_j [[1, rho_j], [conj(rho_j), 1]]`
/// (`rho_j = x_j + i y_j`, `|rho_j| < 1`). `Ok(audit)` means the phase inputs are valid and the
/// audit completed; only `audit.cycle_law_satisfied == true` certifies the existence of strictly
/// positive phase scales `u_j > 0` satisfying `P_j - T_j^* P_{j+1} T_j > 0` across the cycle
/// (`cycle_law_satisfied == false` is returned as `Ok` when the strict inequality fails, including
/// exact product equality). Does not certify concrete residuals for an arbitrary unequal-diagonal
/// storage matrix (`prod r_j^2 (p^* P_j p)(q^* P_j^{-1} q) < 1`) or moving supports
/// (`prod r_j^2 (p_{j-1}^* P_j p_{j-1})(q_j^* P_j^{-1} q_j) < 1`).
pub fn verify_periodic_cycle_product_law(
    params: PeriodicCycleParams,
) -> Result<PeriodicCycleAudit, HallPollutionKypCycleError> {
    Ok(kernel::verify_periodic_cycle_product_law(params)?)
}

/// Audit exact 32-byte complex-interval verifier memory against the baseline 1 GiB cap.
/// `Ok(audit)` reports exact byte accounting; budget compliance holds iff `audit.fits_under_one_gib`
/// is `true` (`total_bytes_with_reserve < 1_073_741_824`).
pub fn audit_periodic_streaming_memory(
    params: StreamingMemoryParams,
) -> Result<StreamingMemoryAudit, HallPollutionKypCycleError> {
    Ok(kernel::audit_periodic_streaming_memory(params)?)
}

#[cfg(test)]
mod tests;
