//! Safe Tier-1 boundary API for periodic Stein, finite-band KYP, treewidth-2, Stokes thin-layer, and conducting-box spline verification (
//! ):
//! - Period-2 nonnormal transient-growth cyclic Stein verifier with rank-2 PSD constant-metric
//!   infeasibility dual surplus and negative row-0 Gershgorin margin.
//! - Unimodular `4 x 4` relabeling-invariant treewidth-2 total-feasibility-collapse verifier
//!   (`|K| >= 4 * max_j ||w_j||_2^2`, which is `24` for the canonical `W_4`, forces total
//!   infeasibility of every treewidth-`<= 2` metric for `A_K = -I_4 + K S_4`; callers inspect
//!   `audit.collapse_threshold` and `audit.total_tw2_infeasibility_certified`).
//! - Division-free `U256` all-principal-minor PSD verifier for `6 x 6` asymmetric-band KYP
//!   endpoints (`126` minors, handling singular boundaries cleanly) paired with the
//!   universal all-finite-`W > 0` SOS impossibility dual checker at `rho_* = 7/5`.
//! - Physical `4 x 4` shock descriptor no-Hopf, subcritical `(1, 3)` four-bracket, and `s = 19/15`
//!   sonic cubic verifier.
//! - Two-stage `(T2-G2)` `(C_0 <= 150, C_b <= 16/3) -> beta_h^2 > 10^{-6}` Fortin contract
//!   verifier and uniform `gamma = 0` (`beta_h >= 1/18`) `Q_4 / Q_2^{disc}` 2-cell
//!   thin-layer verifier.
//! - exact rational `5/64` conducting-box `flow2` non-convexity verifier plus conditional
//!   arithmetic bracket check `10 < L_0 <= 10583/1000 < 1323/125 <= U` for caller-supplied
//!   conducting-box bounds.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller premises.

use core::fmt;

pub mod kernel;

pub use kernel::{
    AsymmetricKypBandAudit, AsymmetricKypBandParams, CrossingImpossibilityAudit,
    CrossingImpossibilityParams, MAX_CROSSING_W_PARAM, MAX_DESCRIPTOR_PARAM, MAX_KYP_BAND_ENTRY,
    MAX_STEIN_A_ENTRY, MAX_STEIN_N_ENTRY, MAX_STEIN_SMALL_ENTRY, MAX_STOKES_THIN_PARAM,
    MAX_TW2_K_PARAM, PeriodicSteinKypTw2Reject, PeriodicTransientSteinAudit,
    PeriodicTransientSteinParams, ShockDescriptorAudit, ShockDescriptorParams,
    SplineNonconvexityAudit, SplineNonconvexityParams, StokesThinLayerAudit, StokesThinLayerParams,
    Treewidth2CollapseAudit, Treewidth2CollapseParams,
};

/// Typed domain error returned by `periodic_stein_kyp_tw2_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PeriodicSteinKypTw2Error {
    /// Positivity, symmetry, ordering, or documented parameter cap failed.
    Domain,
    /// Certificate inequality, minor, identity, or dual-witness check failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<PeriodicSteinKypTw2Reject> for PeriodicSteinKypTw2Error {
    fn from(reason: PeriodicSteinKypTw2Reject) -> Self {
        match reason {
            PeriodicSteinKypTw2Reject::Domain => Self::Domain,
            PeriodicSteinKypTw2Reject::MarginFailed => Self::MarginFailed,
            PeriodicSteinKypTw2Reject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for PeriodicSteinKypTw2Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, symmetry, ordering, or cap check failed"),
            Self::MarginFailed => {
                f.write_str("certificate inequality, minor, identity, or dual-witness check failed")
            }
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for PeriodicSteinKypTw2Error {}

/// Verify a period-2, 3D nonnormal transient-growth cyclic Stein certificate and its rank-2 PSD
/// constant-metric infeasibility dual surplus in bounded signed 64-bit integer arithmetic.
///
/// **Caller premises**: `Ok(audit)` certifies strict SPD of `N_0, N_1`, spectral enclosure
/// `lo_shift * I < N_j < hi_shift * I`, distinct metrics `N_0 != N_1`, nonnormality of `A_0, A_1`,
/// transient growth `||A_0 e_1||^2 > d_t^2` and `||A_1 e_0||^2 > d_t^2`, exact cyclic Stein
/// residuals `R = U^T U` with negative row-0 Gershgorin margin, and exact rank-2 PSD dual surplus
/// excluding every single constant SPD metric `P` that satisfies BOTH simultaneous one-step Stein
/// inequalities `P - T_0^T P T_0 > 0` and `P - T_1^T P T_1 > 0` (the periodic witness `P_0` itself
/// remains a valid constant metric for the two-step monodromy `T_1 T_0`). Connection to a physical
/// time-stepping propagator is an external caller premise.
pub fn verify_periodic_transient_stein(
    params: PeriodicTransientSteinParams,
) -> Result<PeriodicTransientSteinAudit, PeriodicSteinKypTw2Error> {
    Ok(kernel::verify_periodic_transient_stein(params)?)
}

/// Verify the unimodular `4 x 4` relabeling-invariant treewidth-2 total-feasibility-collapse
/// witness (`W_4 * W_4^{-1} = I_4`, `S_4^T M_4 + M_4 S_4 = 0`, `U^T U >= 1`, `V^T V >= 1`) for
/// the unit-damped skew-drift system `A_K = -I_4 + K * S_4`, and audit whether the dimensionless
/// drift-to-damping ratio `|K| = k_num / k_den >= 4 * max_j ||w_j||_2^2` (`24` for the canonical
/// `W_4`).
///
/// **Caller premises**: `Ok(audit)` certifies the exact unimodular similarity, uniform `K_4`
/// (treewidth-3) skew cancellation `-(A_K^T M_4 + M_4 A_K) = 2 M_4`, and entrywise positivity
/// `U^T U >= 1`, `V^T V >= 1`. `audit.total_tw2_infeasibility_certified` applies specifically to
/// the continuous-time Lyapunov inequality `A_K^T P + P A_K <= 0` (`P > 0` SPD) for the normalized
/// drift `A_K = -I_4 + K * S_4`; when applying this certificate to a generally damped drift
/// `A = -alpha * I_4 + beta * S_4` (`alpha > 0`), callers MUST pass the normalized ratio
/// `|K| = |beta| / alpha = k_num / k_den`. Callers inspect `audit.collapse_threshold`
/// (`4 * max_j ||w_j||_2^2`, equal to `24` for the canonical `W_4`), which is a sufficient
/// certification cutoff, and `audit.total_tw2_infeasibility_certified` (when `false`, treewidth-2
/// feasibility is left unresolved). In `Mhd.Frontiers.PeriodicSteinKypTw2AndBoxSplineFrontiers`, the mechanized Lean
/// proof (`spd_missing_edge_lyapunov_infeasibility`) specializes the Frobenius-orthogonality
/// and commutator-coercivity theorem to the canonical `W_4` (`collapse_threshold = 24`); this Rust
/// kernel generalizes the same unimodular similarity, `U^T U >= 1`, `V^T V >= 1`, and
/// `|K| >= 4 * max_j ||w_j||_2^2` check to arbitrary caller-supplied unimodular `W_4` matrices.
pub fn verify_treewidth2_total_collapse_d4(
    params: Treewidth2CollapseParams,
) -> Result<Treewidth2CollapseAudit, PeriodicSteinKypTw2Error> {
    Ok(kernel::verify_treewidth2_total_collapse_d4(params)?)
}

/// Verify both `6 x 6` full KYP epigraph endpoints over an asymmetric positive frequency band
/// `[omega_1, omega_2]` via division-free `U256` exact all-principal-minor PSD verification
/// (`126` minors total, K5).
///
/// **Caller premises**: Affinity of `L(C, t, omega)` in `omega` and convexity of the PSD cone
/// extend endpoint PSD with uniform margin `margin_shift / scale` to every real frequency in
/// `[omega_1, omega_2]`. Callers inspect `audit.both_endpoints_psd`,
/// `audit.strictly_beats_four_thirds`, and `audit.strictly_below_seven_fifths_crossing`.
pub fn verify_asymmetric_kyp_band_and_impossibility(
    params: AsymmetricKypBandParams,
) -> Result<AsymmetricKypBandAudit, PeriodicSteinKypTw2Error> {
    Ok(kernel::verify_asymmetric_kyp_band_and_impossibility(
        params,
    )?)
}

/// Verify the exact division-free SOS residual inequality proving `v_W(7/5) > 4/3` at any
/// positive rational frequency `W = w_num / w_den` (`1 <= w_num, w_den <= 10_000`).
///
/// **Caller premises**: The global 3-square SOS algebraic identities on `W in (0, 1]` and
/// `W >= 1/2` connecting the strictly negative residual verified here to universal infeasibility
/// of `L(C, 4/3, W) >= 0` and `L(C, 4/3, (7/5) W) >= 0` are mechanized in
/// `Mhd.Frontiers.PeriodicSteinKypTw2AndBoxSplineFrontiers`.
pub fn verify_finite_w_crossing_impossibility_dual(
    params: CrossingImpossibilityParams,
) -> Result<CrossingImpossibilityAudit, PeriodicSteinKypTw2Error> {
    Ok(kernel::verify_finite_w_crossing_impossibility_dual(params)?)
}

/// Verify the physical `4 x 4` shock descriptor no-Hopf classification, subcritical `(1, 3)`
/// four-bracket witness, and fixed `s = 19/15` sonic cubic coefficient signs.
///
/// **Caller premises**: Mapping a physical equilibrium `(s, A, a, lambda)` to the signed parameters
/// `(d_val, j_val, e_val, t_val)` is a caller premise; the symbolic `4 x 4` determinant identity
/// `det(M(r)) = d(r)` and no-Hopf theorems are mechanized in `Mhd.Frontiers.PeriodicSteinKypTw2AndBoxSplineFrontiers`. Note that
/// `audit.sonic_cubic_signs_verified` evaluates the fixed `s = 19/15` cubic polynomial at the
/// supplied material parameters `(k_pos, a_pos, l_pos, big_a_pos)` and does NOT classify the
/// submitted equilibrium as sonic.
pub fn verify_shock_descriptor_and_sonic(
    params: ShockDescriptorParams,
) -> Result<ShockDescriptorAudit, PeriodicSteinKypTw2Error> {
    Ok(kernel::verify_shock_descriptor_and_sonic(params)?)
}

/// Verify the `(T2-G2)` two-stage global Fortin implication and the exact `gamma = 0`
/// `Q_4 / Q_2^{disc}` 2-cell thin-layer Sylvester and uniform `beta_h >= 1/18` inequalities.
///
/// **Caller premises**: Certifying that `c0_num / c0_den` bounds the actual global piecewise-constant
/// pressure lift `C_0` and `cb_num / cb_den` bounds the actual local cell-bubble lift `C_b` for a
/// target mesh family remains a caller premise. When `target_glob <= 1000`, `audit.twostage_target_met`
/// implies `C_glob < 1000` (`b_0 > 10^{-6}`); the conditional implication
/// `C_0 <= 150, C_b <= 16/3 -> beta_h^2 >= 1/904401 > 10^{-6}` and the exact 1D matrix
/// identities are mechanized in `Mhd.Frontiers.PeriodicSteinKypTw2AndBoxSplineFrontiers`.
pub fn verify_stokes_thin_layer_dichotomy(
    params: StokesThinLayerParams,
) -> Result<StokesThinLayerAudit, PeriodicSteinKypTw2Error> {
    Ok(kernel::verify_stokes_thin_layer_dichotomy(params)?)
}

/// Verify the certified rational `flow2` non-convexity lower-bound gap against the canonical
/// `(625/64, 805/64, 720/64)` witnesses and perform a conditional arithmetic check of the
/// `10 < L_0 <= 10583/1000 < 1323/125 <= U` conducting-box spline bracket.
///
/// **Caller premises**: The continuous all-box upper bounds `M_2(w_+) <= 625/64`,
/// `M_2(w_-) <= 805/64`, and midpoint attainment `M_2((w_+ + w_-)/2) >= 720/64` for
/// `w_+(t) = 5 z + 5 z^2` and `w_-(t) = 7 z - 5 z^2`, where `z = t * (1 - t)` for `t in [0, 1]`,
/// are mechanized in `Mhd.Frontiers.PeriodicSteinKypTw2AndBoxSplineFrontiers`.
/// Returning `Ok(audit)` certifies that `audit.double_gap_num / (2 * d_nc)` is a strict positive
/// lower bound on the midpoint non-convexity gap `M_2((w_+ + w_-)/2) - (M_2(w_+) + M_2(w_-))/2`
/// (`cap_p / d_nc >= 625/64`, `cap_m / d_nc >= 805/64`, `mid_val / d_nc <= 720/64`, and
/// `2 * mid_val > cap_p + cap_m`).
/// `audit.bracket_above_ten_strict` is a conditional arithmetic check ONLY: it verifies
/// `10 < lo_num / lo_den <= 10583/1000` and `1323/125 <= hi_num / hi_den`, and does NOT inspect
/// or verify a Bernstein subdivision tree or 240-face circulation witness. Treating
/// `audit.bracket_above_ten_strict == true` as a conducting-box bracket requires the caller to
/// have independently certified `lo_num / lo_den <= R(w)` and `R(w) <= hi_num / hi_den` for the
/// same canonical spline candidate `w`.
pub fn verify_spline_nonconvexity_and_repair(
    params: SplineNonconvexityParams,
) -> Result<SplineNonconvexityAudit, PeriodicSteinKypTw2Error> {
    Ok(kernel::verify_spline_nonconvexity_and_repair(params)?)
}

#[cfg(test)]
mod tests;
