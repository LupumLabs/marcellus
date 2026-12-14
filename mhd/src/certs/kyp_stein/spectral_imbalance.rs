//! Safe Tier-1 boundary API for spectral-imbalance two-point KYP phase transitions, division-free
//! rescaled-Schur `4 x 4` SPD checks, general period-4 SDD cyclic Stein certificates, and sparse
//! nonnormal diagonal-metric / Bloch inverse verifiers.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller-premise contracts. All four entry points are loop-free and overflow-free under
//! their documented parameter caps, with companion real-analytic theorems in
//! `Mhd.Frontiers.NonintertwinedKypImbalanceAndIrreducibleSteinFrontiers`.

use core::fmt;

pub mod kernel;

pub use kernel::{
    GeneralPeriod4SddSteinAudit, GeneralPeriod4SddSteinParams, MAX_DIAG_METRIC_ENTRY,
    MAX_KYP_IMBALANCE_PARAM, MAX_SCHUR_ENTRY, MAX_SCHUR_SCALE, MAX_STEIN_A_ENTRY, MAX_STEIN_DEN,
    MAX_STEIN_N_ENTRY, Mat2, Mat3, Mat4, RescaledSchurSpd4Audit, RescaledSchurSpd4Params,
    SparseNonnormalDiagMetricAudit, SparseNonnormalDiagMetricParams, SpectralImbalanceKypAudit,
    SpectralImbalanceKypParams, SpectralImbalanceKypSteinReject,
};

/// Typed domain error returned by `spectral_imbalance_kyp_stein_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SpectralImbalanceKypSteinError {
    /// Positivity, sign, symmetry, or documented parameter cap failed.
    Domain,
    /// Algebraic identity, strict diagonal dominance, or skew-symmetry check failed.
    CertificateFailed,
}

impl From<SpectralImbalanceKypSteinReject> for SpectralImbalanceKypSteinError {
    fn from(reason: SpectralImbalanceKypSteinReject) -> Self {
        match reason {
            SpectralImbalanceKypSteinReject::Domain => Self::Domain,
            SpectralImbalanceKypSteinReject::CertificateFailed => Self::CertificateFailed,
        }
    }
}

impl fmt::Display for SpectralImbalanceKypSteinError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => {
                f.write_str("positivity, sign, symmetry, or parameter cap check failed")
            }
            Self::CertificateFailed => f.write_str(
                "rescaled Schur identity, strict diagonal dominance, or P-skew-symmetry failed",
            ),
        }
    }
}

impl std::error::Error for SpectralImbalanceKypSteinError {}

/// Verify the sharp spectral-imbalance two-point KYP phase transition (`p_+ >= 7 / 12`,
/// equivalently `35 * (a - b * det(Q))^2 >= 4 * sigma^2`) and the canonical single-frequency onset
/// inequality `128 * W^2 > 147`.
///
/// **Caller premises**: `Ok(audit)` certifies exact rational comparisons on the caller-supplied
/// canonical block-skew parameters `(a, b, det(Q), sigma)` (`sigma > 0`), KYP target `t > 0`, and
/// single-frequency probe `W > 0`. When `audit.all_omega_kyp_refuted == true`, the companion Lean
/// theorem `spectral_imbalance_phase_transition_all_omega` unconditionally guarantees that for
/// every `omega in R` and every real symmetric `4 x 4` matrix `C`, the lifted KYP quadratic form
/// cannot be positive semidefinite at `(t, omega)`. When `audit.imbalance_meets_seven_twelfths`
/// is `false`, feasibility is not automatically implied and requires an explicit primal witness.
pub fn verify_spectral_imbalance_kyp_refutation(
    params: SpectralImbalanceKypParams,
) -> Result<SpectralImbalanceKypAudit, SpectralImbalanceKypSteinError> {
    Ok(kernel::verify_spectral_imbalance_kyp_refutation(params)?)
}

/// Verify strict positive definiteness of a symmetric `4 x 4` integer matrix via three
/// division-free rescaled Schur complement identities `s_k * B_{next} = p_k * B_{tail} - c c^T`.
///
/// **Caller premises**: `Ok(audit)` unconditionally certifies symmetry of `(m, b3, b2)`, strict
/// positivity of all four pivots `(m[0][0], b3[0][0], b2[0][0], b1)` and all three scaling factors
/// `(s1, s2, s3)`, and all three exact integer Schur identities. By three applications of
/// `rescaled_schur_spd_step` in Lean, `m` is unconditionally strictly positive definite.
pub fn verify_rescaled_schur_spd4(
    params: RescaledSchurSpd4Params,
) -> Result<RescaledSchurSpd4Audit, SpectralImbalanceKypSteinError> {
    Ok(kernel::verify_rescaled_schur_spd4(params)?)
}

/// Verify a general period-4, `4 x 4` cyclic Stein certificate with arbitrary per-phase
/// denominators `d_0..d_3`, certifying strict SPD of all four metrics `N_j` via division-free
/// rescaled Schur complements and strict diagonal dominance of all four exact cyclic residuals
/// `R_j = d_j^2 * N_j - A_j^T N_{(j+1)%4} A_j`.
///
/// **Caller premises**: `Ok(audit)` unconditionally certifies symmetry and strict positive
/// definiteness of all four metrics `N_0..N_3` (via [`verify_rescaled_schur_spd4`]) and strict
/// diagonal dominance (hence strict SPD) of all four cyclic residuals `R_0..R_3`, implying strict
/// cyclic Lyapunov contraction for `T_j = (1 / d_j) * A_j` via
/// `weighted_gram_periodic_stein_contraction` in Lean. Relating `T_0..T_3` to a physical
/// time-stepping propagator and establishing irreducibility remain external caller premises
/// (though `monodromy_trace`, `monodromy_offdiag_l1`, `any_phase_nonnormal`, and
/// `monodromy_nonnormal` are reported exactly).
pub fn verify_general_period4_sdd_stein(
    params: GeneralPeriod4SddSteinParams,
) -> Result<GeneralPeriod4SddSteinAudit, SpectralImbalanceKypSteinError> {
    Ok(kernel::verify_general_period4_sdd_stein(params)?)
}

/// Verify exact `P`-skew-symmetry `S_hat^T P + P S_hat = 0` for a positive diagonal (treewidth-0)
/// metric `P = diag(p_diag)` and a `4 x 4` generator `S_hat`, alongside exact 3D invertibility
/// (`a != 0`, hence `a^2 + s^2 > 0`) of the Bloch operator `(a I + s [u]_x)`.
///
/// **Caller premises**: `Ok(audit)` unconditionally certifies `p_diag[i] > 0` for all `i`,
/// `S_hat^T P + P S_hat = 0`, exact non-normality detection `S_hat^T S_hat != S_hat S_hat^T`, and
/// strict invertibility of `a I + s [u]_x` on `R^3` (`a != 0` rejects the singular pure-skew case
/// `(a I + s [u]_x) u = 0`). Applying the explicit Bloch inversion formula additionally requires
/// the caller's axis vector `u in R^3` to satisfy `||u||_2 = 1`.
pub fn verify_sparse_nonnormal_diagonal_metric(
    params: SparseNonnormalDiagMetricParams,
) -> Result<SparseNonnormalDiagMetricAudit, SpectralImbalanceKypSteinError> {
    Ok(kernel::verify_sparse_nonnormal_diagonal_metric(params)?)
}

#[cfg(test)]
mod tests;
