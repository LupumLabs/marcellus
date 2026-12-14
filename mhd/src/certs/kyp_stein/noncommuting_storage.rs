//! Safe Tier-1 boundary API for these verification frontiers and:
//! - Pontryagin-to-Hilbert raw-kernel band contraction (`Q = diag(1, -1)` self-adjoint `2 x 2`
//!   operators with zero ordinary deficiency indices) and exact negative-index lattice counts
//!   (`kappa_- = 26` at `|kappa| = 2`, `0` at `|kappa| = 1`).
//! - Root-free parabolic block-SPD threshold `y^2 < 4 a alpha (a alpha - x)` equivalent to
//!   `|z| + Re z < 2 a alpha`, Hurwitz-`BC` obstruction flag, exact `c^2 < 4 a alpha d`
//!   diagonal-metric iff with universal rational rank-2 Farkas dual, and bipartite diagonal
//!   cancellation cycle checks.
//! - Exact rational rank-1 dual lower bound `(K9)-(K10)` and `2 x 2` PSD upper residual `(K11)`
//!   for noncommuting matrix-channel KYP minimax, plus exact operator-weight skew-commutator
//!   breakdown threshold `4 kappa^4 (c_1 - c_2)^2 omega^2 < Delta(c_1) Delta(c_2)`.
//! - Exact 2-phase periodic Stein storage verifier, generalized embedded-nilpotent off-diagonal
//!   correlation floor `rho > (r^2 - 1)/(r^2 + 1)`, and exact 32-byte complex-interval verifier
//!   memory budgets `(PS9)-(PS11)`.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller premises.

use core::fmt;

pub mod kernel;

pub use kernel::{
    BipartiteCycleAudit, BipartiteCycleParams, MAX_KAPPA_SQ_MAX, MAX_KYP_PARAM, MAX_MEMORY_DIM,
    MAX_METRIC_PARAM, MAX_PERIOD_PHASES, MAX_PONTRYAGIN_PARAM, MAX_STORAGE_PARAM,
    NoncommutingKypAudit, NoncommutingKypParams, NoncommutingKypStorageReject,
    OperatorWeightKypParams, OperatorWeightKypVerdict, ParabolicMetricParams,
    ParabolicMetricVerdict, PeriodicMemoryBudgetAudit, PeriodicMemoryBudgetParams,
    PeriodicMemoryScheme, PeriodicSteinAudit, PeriodicSteinParams, PontryaginBandVerdict,
    PontryaginRawKernelParams, RotatedSpdDiagonalParams, RotatedSpdDiagonalVerdict,
    SparseGraphCorrelationParams, SparseGraphCorrelationVerdict,
};

/// Typed domain error returned by `noncommuting_kyp_storage_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NoncommutingKypStorageError {
    /// Positivity, interval ordering, SPD, or documented parameter cap failed.
    Domain,
    /// Certificate inequality or PSD residual check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<NoncommutingKypStorageReject> for NoncommutingKypStorageError {
    fn from(reason: NoncommutingKypStorageReject) -> Self {
        match reason {
            NoncommutingKypStorageReject::Domain => Self::Domain,
            NoncommutingKypStorageReject::MarginFailed => Self::MarginFailed,
            NoncommutingKypStorageReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for NoncommutingKypStorageError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, interval ordering, SPD, or cap check failed"),
            Self::MarginFailed => {
                f.write_str("certificate inequality or PSD residual check failed")
            }
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for NoncommutingKypStorageError {}

/// Classify the spectrum of `Q = diag(1, -1)`-self-adjoint `A = [[a, b], [-b, d]]` (`Q A`
/// Hermitian with ordinary deficiency indices `(0, 0)`) under and.
///
/// Requires `|a_num|, |d_num|, |b_num| <= MAX_PONTRYAGIN_PARAM` and
/// `1 <= a_den, d_den, b_den <= MAX_PONTRYAGIN_PARAM`.
///
/// **Caller premises**: Certifies the finite `2 x 2` raw Pontryagin-kernel trap and exact
/// `|Im lambda| <= |b|` band contraction; does not decide global infinite-dimensional Beltrami
/// Hall deficiency indices.
pub fn verify_pontryagin_raw_kernel_band(
    params: PontryaginRawKernelParams,
) -> Result<PontryaginBandVerdict, NoncommutingKypStorageError> {
    Ok(kernel::verify_pontryagin_raw_kernel_band(params)?)
}

/// Count nonzero lattice modes `k in Z^3 \ {0}` with `|k|^2 < kappa_sq_max` (`1 <= kappa_sq_max
/// <= MAX_KAPPA_SQ_MAX`).
///
/// On the `2*pi`-periodic cubic torus `T^3 = (R / 2*pi*Z)^3` where curl eigenvalue magnitudes are
/// `|k|`, passing `kappa_sq_max = kappa^2` gives the exact negative-index dimension `kappa_-` of
/// `Q = I - kappa C^{-1}` on the same-helicity subspace (`0` for `|kappa| = 1`, `26` for
/// `|kappa| = 2`). Callers using any other torus period or curl normalization must derive and
/// supply the corresponding integer lattice cutoff `|k|^2 < cutoff`.
///
/// **Caller premises**: Under the `Q`-skew form identity and matching curl normalization,
/// `kappa_-` bounds the geometric dimension of a `Q`-neutral right-half-plane eigenspace on the
/// nondegenerate complement `E_kappa^perp` of the resonant curl shell (`|k| = |kappa|`, where `Q`
/// vanishes); it does not bound eigenspaces inside the degenerate resonant shell, and it is a
/// metric index rather than a von Neumann deficiency index.
pub fn count_negative_helicity_lattice_modes(
    kappa_sq_max: u64,
) -> Result<u64, NoncommutingKypStorageError> {
    Ok(kernel::count_negative_helicity_lattice_modes(kappa_sq_max)?)
}

/// Classify a single complex eigenvalue `z = x + i y in spec(B C)` against Theorem 1
/// `(M1)` (`|z| + Re z < 2 a alpha`, algebraically equivalent to `y^2 < 4 a alpha (a alpha - x)`),
/// flagging the Hurwitz-`BC` obstruction when `Re(z) < 0` lies outside the parabola.
///
/// Requires positive `a, alpha` and all numerators/denominators within `MAX_METRIC_PARAM`.
///
/// **Caller premises**: Applies to scalar diagonal blocks `F = a I`, `D = alpha I` (`a, alpha > 0`)
/// for one eigenvalue `z` of `B C`. Global existence of an unrestricted block-SPD metric
/// `M = diag(P, Q) > 0` requires every eigenvalue `z in spec(B C)` to return
/// [`ParabolicMetricVerdict::InsideParabola`]; any single eigenvalue returning
/// [`ParabolicMetricVerdict::OnParabolaBoundary`] or
/// [`ParabolicMetricVerdict::InfeasibleOutsideParabola`] rules out global feasibility. This check
/// does not bound metric conditioning or sparsity.
pub fn classify_parabolic_block_spd_threshold(
    params: ParabolicMetricParams,
) -> Result<ParabolicMetricVerdict, NoncommutingKypStorageError> {
    Ok(kernel::classify_parabolic_block_spd_threshold(params)?)
}

/// Exact iff audit for positive diagonal accretivity metrics on symmetric rotated SPD couplings
/// `F = a I_2`, `D = alpha I_2`, `B = I_2`, `C = -[[d, c], [c, d]]` (`d > |c| >= 0`) (H2a
/// `(M2)` and).
///
/// **Caller premises**: Because `G = [[d, c], [c, d]] > 0`, the dense block-SPD metric
/// `P = I_2, Q = G^{-1}` always satisfies `A^T M + M A = diag(2 a I_2, 2 alpha G^{-1}) > 0`.
/// Positive diagonal feasibility holds iff `c^2 < 4 a alpha d`.
pub fn audit_rotated_spd_diagonal_iff(
    params: RotatedSpdDiagonalParams,
) -> Result<RotatedSpdDiagonalVerdict, NoncommutingKypStorageError> {
    Ok(kernel::audit_rotated_spd_diagonal_iff(params)?)
}

/// Verify bipartite diagonal-cancellation cycle consistency `r11 * r22 == r12 * r21` on a `2 x 2`
/// positive coupling block and report the exact maximum edge-ratio spread `max_k max(r_k, 1 / r_k)`
/// (a lower bound on `kappa(M)` whenever `cycle_consistent` holds; §1.1).
pub fn verify_bipartite_diagonal_cancellation_cycle(
    params: BipartiteCycleParams,
) -> Result<BipartiteCycleAudit, NoncommutingKypStorageError> {
    Ok(kernel::verify_bipartite_diagonal_cancellation_cycle(
        params,
    )?)
}

/// Verify an exact rational rank-1 dual lower bound `(K9)-(K10)` and `2 x 2` PSD upper residual
/// `(K11)` for the noncommuting matrix-channel minimax problem.
///
/// Requires `4 alpha^2 kappa^2 > 1`, `Delta(c_rat) > 0`, `0 <= t_lo <= t_hi`, nonzero `z`, and
/// all parameters within `MAX_KYP_PARAM` / `MAX_STORAGE_PARAM`.
///
/// **Caller premises**: Certifies `t_lo <= inf_{c in (c_-, c_+)} lambda_max(N_E(c) / Delta(c)) <= t_hi`
/// for the supplied `2 x 2` rational channel matrices without trusting any numerical SDP solver.
pub fn verify_noncommuting_kyp_rank1_bracket(
    params: NoncommutingKypParams,
) -> Result<NoncommutingKypAudit, NoncommutingKypStorageError> {
    Ok(kernel::verify_noncommuting_kyp_rank1_bracket(params)?)
}

/// Classify the weighted high-block dissipation Schur complement `K_D(C)` for diagonal weight
/// `C = diag(c_1, c_2)` and skew-coupled `D = alpha I_2 + omega [[0, -1], [1, 0]]` against
/// the exact breakdown threshold `4 kappa^4 (c_1 - c_2)^2 omega^2 < Delta(c_1) Delta(c_2)`
/// (`(K15)-(K16)`).
pub fn classify_operator_weight_kyp_commutator(
    params: OperatorWeightKypParams,
) -> Result<OperatorWeightKypVerdict, NoncommutingKypStorageError> {
    Ok(kernel::classify_operator_weight_kyp_commutator(params)?)
}

/// Verify an exact 2-phase (or constant-phase) `2 x 2` periodic Stein certificate
/// `P_0, P_1 > 0`, `P_j - T_j^T P_{j+1} T_j - eps I_2 >= 0`.
pub fn verify_periodic_stein_two_phase(
    params: PeriodicSteinParams,
) -> Result<PeriodicSteinAudit, NoncommutingKypStorageError> {
    Ok(kernel::verify_periodic_stein_two_phase(params)?)
}

/// Classify a `2 x 2` SPD principal submatrix `P_I = [[a, c], [c, b]]` against the
/// embedded-nilpotent Stein obstruction `T_r = r p q^*` and universal off-diagonal correlation
/// floor `rho > (r^2 - 1)/(r^2 + 1)` (generalizing `(PS5)`).
///
/// **Caller premises**: This obstruction applies to the single-storage (phase-invariant) Stein
/// inequality `P - T_r^T P T_r > 0` with the same storage matrix `P` on both sides. In a
/// genuinely phase-varying periodic cycle `P_j - T_j^T P_{j+1} T_j >= eps I`, an individual phase
/// `P_j` may be diagonal (failing this single-storage floor) while the coupled cycle still passes
/// via off-diagonal correlation in `P_{j+1}`.
pub fn classify_sparse_graph_correlation_floor(
    params: SparseGraphCorrelationParams,
) -> Result<SparseGraphCorrelationVerdict, NoncommutingKypStorageError> {
    Ok(kernel::classify_sparse_graph_correlation_floor(params)?)
}

/// Audit exact integer complex-interval byte counts (`32` bytes per scalar) for H3b's
/// periodic storage verifier models `(PS9)-(PS11)`: `Band`, `Hybrid`, and `Hss` include workspace
/// plus the fixed `64 MiB` verifier reserve in `modeled_peak_bytes`, whereas `DensePacked` models
/// only `all_phase_payload_bytes` (without workspace or the `64 MiB` reserve) as a dense lower
/// bound.
///
/// Missing the strict byte ceiling (`modeled_peak_bytes >= cap_bytes`) returns `Ok` with
/// `fits_strictly_below_cap: false` rather than `Err(NoncommutingKypStorageError::MarginFailed)`.
///
/// **Caller premises**: Reports explicit array allocation models for complex rectangular binary64
/// interval scalars, not measured production RSS or variable-length rational bit growth.
pub fn audit_periodic_storage_memory_budget(
    params: PeriodicMemoryBudgetParams,
) -> Result<PeriodicMemoryBudgetAudit, NoncommutingKypStorageError> {
    Ok(kernel::audit_periodic_storage_memory_budget(params)?)
}

#[cfg(test)]
mod tests;
