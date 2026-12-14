//! Safe Tier-1 boundary API for conducting-box spline infimum, sharpened Stokes Fortin, and transonic/subcritical shock bounds:
//! - Exact fixed-storage 125-cell / 300-face conducting-box zero-divergence unit-capacity
//!   circulation verification (`flow2`, `flow2*00`, `flow2*22`, `flow2**+`) and exact width-4 basis
//!   contractions.
//! - Exact division-free `U256` cubic interval exclusion `W - 2 * lb * W^3 < 1` over `[w_lo, w_hi]`
//!   supporting universal `inf_{C^1} R(w) > 10` certification.
//! - Exact rational Sylvester minors of `M_b - gamma * W > 0` (`1/20` and sharp `1/16`), exact
//!   `P_4` inverse eigenvalue ceiling (`381` vs. `600`), `27,777x` Fortin `b_0` tightening
//!   under identical Duran `C_B <= 981`, `5.71x` sharpened `H^1_0` Stokes Schur margin, and exact
//!   `20 / H` `P_3` wall-shear trace ceiling.
//! - Exact rational `s = 6/5` shock onset/pentagon/Dulac verification and all-`lambda` Hopf
//!   exclusion across both transonic (`Re p(i omega) != 0`) and subcritical `1 < s < 9/5`
//!   (`Im p(i omega) != 0`) branches.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller premises.

use core::fmt;

pub mod kernel;

pub use kernel::{
    ConductingBoxFlowAudit, ConductingBoxFlowParams, MAX_FORTIN_PARAM, MAX_SHOCK_PARAM,
    MAX_SPLINE_INTERVAL_PARAM, ShockHopfAudit, ShockHopfParams, SplineIntervalExclusionAudit,
    SplineIntervalExclusionParams, StokesFortinAudit, StokesFortinParams, StokesFortinSplineReject,
};

/// Typed domain error returned by `stokes_fortin_spline_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StokesFortinSplineError {
    /// Positivity, ordering, capacity, or documented parameter cap failed.
    Domain,
    /// Certificate inequality, zero-divergence, minor, or exclusion check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<StokesFortinSplineReject> for StokesFortinSplineError {
    fn from(reason: StokesFortinSplineReject) -> Self {
        match reason {
            StokesFortinSplineReject::Domain => Self::Domain,
            StokesFortinSplineReject::MarginFailed => Self::MarginFailed,
            StokesFortinSplineReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for StokesFortinSplineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, ordering, capacity, or cap check failed"),
            Self::MarginFailed => {
                f.write_str("certificate inequality, divergence, minor, or exclusion check failed")
            }
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for StokesFortinSplineError {}

/// Verify an exact 125-cell / 300-face zero-divergence unit-capacity conducting-box circulation
/// and compute its exact width-4 `(4 * phi, 4 * psi)` basis contractions.
///
/// **Caller premises**: `Ok(audit)` certifies unit capacity `|f_k| <= 1`, exact discrete
/// zero-divergence across all 125 cells, exact interior `x`-face match `a[c0] * M[c1 - 1][c2 - 1]`,
/// and exact basis contraction matrices; the continuum solenoidal reconstruction on `[0, 1]^3`
/// from width-4 spline masks is mechanized in `StokesBubbleSplineInfimumFrontiers.lean` and
/// `CriticalEndpointKypStokesBoxFrontiers.lean`.
pub fn verify_conducting_box_circulation(
    params: &ConductingBoxFlowParams,
) -> Result<ConductingBoxFlowAudit, StokesFortinSplineError> {
    Ok(kernel::verify_conducting_box_circulation(params)?)
}

/// Verify the cubic exclusion inequality `W - 2 * lb * W^3 < 1` uniformly over every
/// peak height `W in [w_lo, w_hi]` (`1 < w_lo <= w_hi <= 10`) using division-free `U256` arithmetic.
///
/// **Caller premises**: Callers supply a certified lower bound `lb` on the normalized boundary-layer
/// area functional `(1 / n) sum (t_i + s_i) / (2 W^2)` valid for all `C^1` profiles with peak
/// `W in [w_lo, w_hi]` (derived from `flow2` / `flow2*00` / `flow2**+` dual witnesses). `Ok(audit)`
/// guarantees that no `W in [w_lo, w_hi]` can satisfy `1 <= W - 2 * lb * W^3`.
pub fn verify_spline_cubic_interval_exclusion(
    params: SplineIntervalExclusionParams,
) -> Result<SplineIntervalExclusionAudit, StokesFortinSplineError> {
    Ok(kernel::verify_spline_cubic_interval_exclusion(params)?)
}

/// Verify Stokes Fortin Sylvester minors (`M_b - gamma * W > 0`), exact
/// `P_4` inverse eigenvalue ceiling, sharpened `b_0` bound, `H^1_0` Schur margin, and `20 / H`
/// wall-shear trace ceiling.
///
/// **Caller premises**: Duran's polynomial Bogovskii constant `C_B <= duran_cb` and the explicit
/// 3-stage Fortin norm bound `C_F <= fortin_c` are external caller-supplied premises (this kernel
/// does not derive `fortin_c` from `(gamma, p4_ceiling)`; the explicit `6_113_752` formula at
/// `gamma = 1/16, p4 = 381` and the 1-line divergence-free curl-enrichment invariance are
/// mechanized in `CriticalEndpointKypStokesBoxFrontiers.lean`). Callers inspect `audit.b0_gain_claim_verified` for
/// their `min_b0_gain` threshold.
pub fn verify_stokes_fortin_sharpened(
    params: StokesFortinParams,
) -> Result<StokesFortinAudit, StokesFortinSplineError> {
    Ok(kernel::verify_stokes_fortin_sharpened(params)?)
}

/// Verify `s = 6/5` shock onset/pentagon/Dulac algebraic margins and all-`lambda` Hopf
/// exclusion across transonic (`Re p(i omega) != 0`) and subcritical (`Im p(i omega) != 0`)
/// linearized branches.
///
/// **Caller premises**: The ODE linearization reduction `det(M(r)) = -a^2 u p(r)` is mechanized in
/// `CriticalEndpointKypStokesBoxFrontiers.lean`; positive physical parameters (`kappa, u_e, a, lambda > 0`), the
/// sign of `e_+` from `1 < s < 9/5` at downstream equilibria, and the mapping from a specific
/// shock equilibrium to `(d_num, j_num, e_num, t_num)` remain explicit caller premises. The
/// `in_s6_5_onset_bracket` and `subcritical_s_below_nine_fifths` fields are reported as audit
/// booleans.
pub fn verify_shock_dulac_and_hopf_exclusion(
    params: ShockHopfParams,
) -> Result<ShockHopfAudit, StokesFortinSplineError> {
    Ok(kernel::verify_shock_dulac_and_hopf_exclusion(params)?)
}

#[cfg(test)]
mod tests;
