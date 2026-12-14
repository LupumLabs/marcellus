//! Safe Tier-1 boundary API for critical-endpoint KYP, Riccati, and periodic Stein bounds:
//! - Branched two-path KYP dual residual penalty verifier pairing an explicit `-G >= 0` Sylvester
//!   zero-penalty fast branch (resolving the `G = [[-1,1],[1,-1]]` counterexample) with the
//!   sharp positive-part / half-off-diagonal fallback penalty, enforcing `z_scalar <= D`,
//!   and computing the exact `d = 3, r = 2` KYP ray value `t_hi(|omega|)`.
//! - All-`m` critical-endpoint Jordan Riccati verifier enforcing the tight `4 * m <= d_dim` guard
//!   (fixing `track2_endpoint.cpp:50`), exact `kappa(P)` conditioning (`8/3`, `2 kappa(P) = 16/3`),
//!   the treewidth-1 obstruction `(K^2 + 1) / 16 <= L / mu`, and the tangential `B = e_1`
//!   `3 x 3` Hall inverse + `c <-> -c` block-diagonal parity cancellation.
//! - Parametric `3 x 3` non-DD SPD Stein residual verifier (fixing all four `fixed_verify.cpp`
//!   defects), exact division-free weighted Cauchy-Schwarz clique inequality `(S8)-(S9)`, and
//!   fixed-exponential `R_n = 4^{3 n}` 2-step continued-fraction contraction + period-2 gap.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller premises.

use core::fmt;

pub mod kernel;

pub use kernel::{
    BranchedKypDualAudit, BranchedKypDualParams, CliqueSteinDampingAudit, CliqueSteinDampingParams,
    CriticalEndpointHallAudit, CriticalEndpointHallParams, CriticalEndpointKypSteinReject,
    KypResidualBranch, MAX_CLIQUE_STEIN_PARAM, MAX_ENDPOINT_HALL_PARAM, MAX_KYP_DUAL_PARAM,
};

/// Typed domain error returned by `critical_endpoint_kyp_stein_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CriticalEndpointKypSteinError {
    /// Positivity, symmetry, dimension (`4 * m <= d_dim`), or documented parameter cap failed.
    Domain,
    /// Certificate inequality, minor, identity, or branch witness check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<CriticalEndpointKypSteinReject> for CriticalEndpointKypSteinError {
    fn from(reason: CriticalEndpointKypSteinReject) -> Self {
        match reason {
            CriticalEndpointKypSteinReject::Domain => Self::Domain,
            CriticalEndpointKypSteinReject::MarginFailed => Self::MarginFailed,
            CriticalEndpointKypSteinReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for CriticalEndpointKypSteinError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, symmetry, dimension, or cap check failed"),
            Self::MarginFailed => {
                f.write_str("certificate inequality, minor, identity, or witness check failed")
            }
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for CriticalEndpointKypSteinError {}

/// Verify a `2 x 2` symmetric KYP dual residual under `0 <= C <= R I_2` using either the explicit
/// `-G >= 0` Sylvester zero-penalty witness branch or the sharp positive-part /
/// half-off-diagonal fallback branch, enforce `z_scalar <= trace_cap`, and compute the exact
/// `d = 3, r = 2` KYP ray value `t_hi(|omega|)`.
///
/// **Caller premises**: The spectral bound `0 <= C <= R I_2` and the KYP-to-residual reduction are
/// external caller premises (the sharp penalty bound and `G = [[-1,1],[1,-1]]` counterexample are
/// mechanized in `BeltramiHallJordanKypSteinFrontiers.lean` and `CriticalEndpointKypStokesBoxFrontiers.lean`). The
/// reported `ray_t_hi_num / ray_t_hi_den` evaluates the canonical `d = 3, r = 2` benchmark ray
/// formula at `q = |omega|` independently of `G` and `R`.
pub fn verify_branched_kyp_dual_penalty(
    params: BranchedKypDualParams,
) -> Result<BranchedKypDualAudit, CriticalEndpointKypSteinError> {
    Ok(kernel::verify_branched_kyp_dual_penalty(params)?)
}

/// Verify all-`m` critical-endpoint Jordan Riccati SPD + `kappa(P)` conditioning (enforcing the
/// tight `4 * m <= d_dim` guard), audit the treewidth-1 conditioning obstruction, and verify
/// the exact `3 x 3` tangential `B = e_1` Hall inverse and `c <-> -c` parity cancellation.
///
/// **Caller premises**: Verifying that `P` solves the specific critical-endpoint Riccati equation
/// for a caller's `(a, alpha, z, gamma)` tuple and applying the uniform Kronecker lift
/// `kappa(M_m) < 2 kappa(P)` via `M_m = P otimes D_m^2` are external caller premises (the
/// parametric Riccati identity and `P = [[7/2, 1], [1, 2]]` / `P_double = [[40, 4], [4, 4]]`
/// witnesses are mechanized in `CriticalEndpointKypStokesBoxFrontiers.lean`). Callers inspect
/// `audit.respects_treewidth1_obstruction` to flag treewidth-1 conditioning claims below
/// `(K^2 + 1) / 16`.
pub fn verify_critical_endpoint_riccati_and_hall(
    params: CriticalEndpointHallParams,
) -> Result<CriticalEndpointHallAudit, CriticalEndpointKypSteinError> {
    Ok(kernel::verify_critical_endpoint_riccati_and_hall(params)?)
}

/// Verify a parametric `3 x 3` symmetric Stein residual via exact Sylvester minors and complete
/// row-0 Gershgorin margin (enforcing `nu_0 |k_min|^2 h >= 1`), verify the exact `n = 4` weighted
/// Cauchy-Schwarz clique inequality `(S8)-(S9)`, and verify the 2-step continued-fraction
/// contraction and period-2 separation.
///
/// **Caller premises**: Callers inspect `audit.non_dd_spd_witness` and
/// `audit.period2_separation_verified` for witness classification. Here `m_even` and `m_odd` are
/// caller-supplied rational resolvent values audited against the `71/100` / `74/100` threshold;
/// the all-`N >= 6` continued-fraction bounds for `R_n = 4^{3 n}` are mechanized in
/// `CriticalEndpointKypStokesBoxFrontiers.lean`.
pub fn verify_clique_stein_and_rapid_damping(
    params: CliqueSteinDampingParams,
) -> Result<CliqueSteinDampingAudit, CriticalEndpointKypSteinError> {
    Ok(kernel::verify_clique_stein_and_rapid_damping(params)?)
}

#[cfg(test)]
mod tests;
