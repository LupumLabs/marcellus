//! Safe Tier-1 boundary API for:
//! - Two-temperature plasma downstream sonic threshold `D_+(s) = (s + 3)(19 - 15 s) / (80 s^2)`,
//!   exact `A = 0` non-connection positivity, and exact `4:1` downstream eigenvalue resonance
//!   discriminant `C(s, A)`.
//! - Compressive electron-isothermal subshock sonic straddling (`D(u_R, T_j) < 0 < D(u_L, T_j)`),
//!   ion temperature positivity, and elementary rational logarithm-bracket jump consistency.
//! - Two-sided 3D corner Stokes inf-sup envelope
//!   `(1/139) min(1, b/sqrt(a), c/sqrt(b)) <= beta_3(a, b, c) <= (20/3) min(...)` and exact
//!   power-law uniform stability cone (`p_2 >= 2 p_1`, `p_3 >= 2 p_2`) with collapse exponent
//!   `Gamma = max(0, p_1 - p_2/2, p_2 - p_3/2)`.
//! - Analytical conducting-box coercivity floor `R >= 135/16` and tightened sublevel `(M, L)`
//!   pruning certificates (`1.211 < M < 2.1`, `L < 6.951` at `r = 10521/1000`).
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller-premise contracts. Companion real-analytic theorems reside in
//! `proofs/Mhd/Frontiers/SharpKypBandwidthIrrationalSteinCornerCone.lean`.

use core::fmt;

pub mod kernel;

pub use kernel::{
    CONDUCTING_BOX_FLOOR_DEN, CONDUCTING_BOX_FLOOR_NUM, CORNER_3D_LOWER_DEN_SQ,
    CORNER_3D_UPPER_DEN_SQ, CORNER_3D_UPPER_NUM_SQ, CollapseExponentBranch,
    ConductingBoxSublevelAudit, ConductingBoxSublevelParams, Corner3dEnvelopeAudit,
    Corner3dEnvelopeBranch, Corner3dEnvelopeParams, Corner3dPowerLawConeAudit,
    Corner3dPowerLawConeParams, CornerConeSubshockBoxReject, DownstreamSonicRegime,
    IsothermalSubshockAudit, IsothermalSubshockParams, MAX_BOX_SUBLEVEL_PARAM, MAX_CORNER_3D_PARAM,
    MAX_SUBSHOCK_PARAM, MAX_TWO_TEMP_PARAM, ResonanceSign, TwoTempSonicResonanceAudit,
    TwoTempSonicResonanceParams,
};

/// Typed domain error returned by `corner_cone_subshock_box` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum CornerConeSubshockBoxError {
    /// Positivity, ordering, or documented parameter cap failed.
    Domain,
    /// Checked fixed-width limb arithmetic overflowed.
    Overflow,
}

impl From<CornerConeSubshockBoxReject> for CornerConeSubshockBoxError {
    fn from(reason: CornerConeSubshockBoxReject) -> Self {
        match reason {
            CornerConeSubshockBoxReject::Domain => Self::Domain,
            CornerConeSubshockBoxReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for CornerConeSubshockBoxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, ordering, or parameter cap failed"),
            Self::Overflow => f.write_str("checked fixed-width limb arithmetic overflowed"),
        }
    }
}

impl std::error::Error for CornerConeSubshockBoxError {}

/// Audit the 2T plasma downstream sonic regime (`D_+(s) = (s + 3)(19 - 15 s) / (80 s^2)`),
/// `A = 0` non-connection positivity (`(s + 3)^5 (5 s - 1)^3 > 65536 s^5`), and exact `4:1`
/// downstream eigenvalue resonance discriminant sign `C(s, A)`.
///
/// **Fixed 2T model**: Applies exclusively to the dimensionless Rankine-Hugoniot normalization
/// `u_- = 1`, `J = (5 s + 3) / (5 s)`, `T_- = I_- = 3 / (10 s)`, `u_+ = (s + 3) / (4 s)`,
/// `T_+ = 3 (s + 3)(5 s - 1) / (160 s^2)` with Spitzer exchange normalization `kappa * nu = A T / u^2`.
/// Interpreting `resonance_4to1_sign` as a `4:1` downstream eigenvalue resonance additionally
/// requires the reduced two-state Fourier-Spitzer ODE linearization in `(u, T)` (without nonlocal
/// Helmholtz heat-flux relaxation); outside that reduced-ODE premise, `resonance_4to1_sign`
/// reports only the exact sign of the scalar polynomial `C(s, A)`.
///
/// **Caller premises**: `Ok(audit)` certifies exact algebraic signs on `(s, A)` in division-free
/// `U256` arithmetic (matching `two_temp_exact_downstream_sonic_threshold`,
/// `two_temp_zero_equilibration_nonconnection`, and
/// `two_temp_downstream_4to1_resonance_sign_change`). It does not certify existence of a full
/// whole-line heteroclinic connecting orbit or a `4:1` resonance of the full 3-state Helmholtz
/// linearization.
pub fn verify_two_temp_sonic_and_resonance(
    params: TwoTempSonicResonanceParams,
) -> Result<TwoTempSonicResonanceAudit, CornerConeSubshockBoxError> {
    Ok(kernel::verify_two_temp_sonic_and_resonance(params)?)
}

/// Audit necessary rational conditions for a candidate compressive electron-isothermal subshock
/// velocity pair `(u_R, u_L)` (`0 < u_R < u_L`) at electron temperature `T_j > 0` and shock
/// parameter `s > 1`.
///
/// **Caller premises**: This check tests necessary conditions only; all four audit flags can be
/// `true` even when the exact transcendental jump equality
/// `q(u_L) + T_j ln u_L = q(u_R) + T_j ln u_R` fails. When `audit.straddles_upper_sonic_root` is
/// `true`, strict convexity of `D(u, T_j) = (8 u^2 - 5 J u + 2 T_j) / 3` implies
/// `u_{s,-}(T_j) < u_R < u_{s,+}(T_j) < u_L`, `D(u, T_j) < 0` on `[u_R, u_{s,+})`, and
/// `D(u, T_j) > 0` on `(u_{s,+}, u_L]`. If the caller additionally establishes exact transcendental
/// jump matching `q(u_L) + T_j ln u_L = q(u_R) + T_j ln u_R`,
/// `isothermal_subshock_strict_ion_entropy_increase_ftc` guarantees strict ion-entropy increase
/// `I(u_R, T_j) u_R^(2/3) > I(u_L, T_j) u_L^(2/3)`.
pub fn audit_isothermal_subshock_necessary_conditions(
    params: IsothermalSubshockParams,
) -> Result<IsothermalSubshockAudit, CornerConeSubshockBoxError> {
    Ok(kernel::audit_isothermal_subshock_necessary_conditions(
        params,
    )?)
}

/// Audit the exact two-sided 3D corner Stokes inf-sup envelope
/// `(1/139) min(1, b/sqrt(a), c/sqrt(b)) <= beta_3(a, b, c) <= (20/3) min(1, b/sqrt(a), c/sqrt(b))`
/// on `0 < a <= b <= c <= 1/2` against a target inf-sup threshold `beta_target`.
///
/// **Caller premises**: Applies to a 3D anisotropic corner inf-sup constant `beta_3(a, b, c)`
/// satisfying all three hypotheses of `corner_3d_two_sided_envelope_and_uniform_cone`:
/// (i) the global normalization bound `beta_3(a, b, c) <= 1`,
/// (ii) the 4-stage bubble-elimination lower bound `beta_3 >= (1/139) min(1, b/sqrt(a), c/sqrt(b))`,
/// and (iii) both `(a, b)` and `(b, c)` strip upper bounds `beta_3 <= (20/3) (b/sqrt(a))` and
/// `beta_3 <= (20/3) (c/sqrt(b))`. Under those premises, `guaranteed_above_target` certifies
/// `beta_3 >= beta_target`, `refuted_below_target` refutes `beta_3 >= beta_target`, and returning
/// `false` for both flags means `beta_target` lies strictly above the geometry-scaled lower bound
/// `(1/139) min(1, b/sqrt(a), c/sqrt(b))` and at or below the geometry-scaled upper bound
/// `(20/3) min(1, b/sqrt(a), c/sqrt(b))`.
pub fn verify_corner_3d_inf_sup_envelope(
    params: Corner3dEnvelopeParams,
) -> Result<Corner3dEnvelopeAudit, CornerConeSubshockBoxError> {
    Ok(kernel::verify_corner_3d_inf_sup_envelope(params)?)
}

/// Classify 3D corner power-law uniform stability cone membership (`p_2 >= 2 p_1` and
/// `p_3 >= 2 p_2`) and compute the exact rational collapse exponent
/// `Gamma = max(0, p_1 - p_2 / 2, p_2 - p_3 / 2)` for `(a, b, c) = (t^{p_3}, t^{p_2}, t^{p_1})`.
///
/// **Caller premises**: Applies to `0 < p_1 <= p_2 <= p_3` under the two-sided algebraic envelope
/// of `corner_3d_two_sided_envelope_and_uniform_cone`, proving `beta_3(t) = Theta(t^Gamma)` as
/// `t -> 0^+` (without multiplicative compounding across adjacent pairs).
pub fn verify_corner_3d_power_law_cone(
    params: Corner3dPowerLawConeParams,
) -> Result<Corner3dPowerLawConeAudit, CornerConeSubshockBoxError> {
    Ok(kernel::verify_corner_3d_power_law_cone(params)?)
}

/// Audit the analytical conducting-box coercivity floor `R(w) >= 135/16` and candidate sublevel
/// `(M, L)` pruning bounds for the actual norms `M = ||w||_inf` and `L = ||w'||_inf` of any
/// admissible unit-integral Lipschitz mask (`w(0) = w(1) = 0`, `w >= 0`, `int_0^1 w = 1`,
/// `R(w) <= r`).
///
/// **Caller premises**: Applies to any conducting-box objective `R(w)` for which the caller
/// establishes the scalar coercivity premise `(5/4) L M <= R(w)` (for example, the 36-entry
/// conducting-box tensor row-sum objective
/// `R(w) = max_{(x,y,z) in [0,1]^3, s_y, s_z in {-1,1}} ||Phi'(x) (x) Psi(y) (x) Psi(z) + s_y Phi(x) (x) Psi'(y) (x) Psi(z) + s_z Phi(x) (x) Psi(y) (x) Psi'(z)||_1`,
/// where `conducting_box_midpoint_phi_l1_universal` and `conducting_box_psi_l1_ge_max_one_w` yield
/// `(5/4) L M <= R(w)`). Combined with `conducting_box_lipschitz_trapezoid_bound`
/// (`1 <= M (1 - M / L)`), `conducting_box_analytic_floor_and_tightened_slope_box` (in
/// `proofs/Mhd/Frontiers/SharpKypBandwidthIrrationalSteinCornerCone.lean`) yields
/// `5 M^3 <= 4 R(w) (M - 1)` and `R(w) >= 135/16`. Each candidate pruning verdict is usable only
/// when its corresponding audit flag is `true`:
/// - `audit.sublevel_empty_below_135_16`: certifies `{w : R(w) <= r}` is empty (`r < 135/16`).
/// - `audit.m_lo_certified`: certifies `||w||_inf > m_lo` for every mask with `R(w) <= r`.
/// - `audit.m_hi_certified`: certifies `||w||_inf < m_hi` for every mask with `R(w) <= r`.
/// - `audit.l_hi_certified`: certifies `||w'||_inf < l_hi` for every mask with `R(w) <= r`.
pub fn verify_conducting_box_sublevel_pruning(
    params: ConductingBoxSublevelParams,
) -> Result<ConductingBoxSublevelAudit, CornerConeSubshockBoxError> {
    Ok(kernel::verify_conducting_box_sublevel_pruning(params)?)
}

#[cfg(test)]
mod tests;
