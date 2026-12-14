//! Safe Tier-1 boundary API for finite-band gyroscopic KYP dual barriers, anisotropic corner
//! Stokes bounds, period-4 Gram-anchored cyclic Stein witnesses, and conducting-box Peano /
//! two-temperature shock radii-polynomial extractors.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller-premise contracts. All four entry points are loop-free and structured for
//! Lean 4 extraction, with companion real-analytic theorems in
//! `Mhd.Frontiers.FiniteBandKypCornerStokesBoxFrontiers`.

use core::fmt;

pub mod kernel;

pub use kernel::{
    ConductingBoxPeanoRadiiAudit, ConductingBoxPeanoRadiiParams, FiniteBandKypAudit,
    FiniteBandKypParams, FiniteBandKypStokesBoxReject, MAX_BOX_CAP_PARAM, MAX_CORNER_DEN,
    MAX_KYP_BAND_PARAM, MAX_MASK_COEFF_DEN, MAX_MASK_COEFF_NUM_ABS, MAX_PEANO_RADII_PARAM,
    MAX_STEIN4_ANCHOR_SCALE, MAX_STEIN4_GRAM_ENTRY, MAX_STEIN4_METRIC_ENTRY,
    MAX_STEIN4_RESIDUAL_SCALE, MAX_STEIN4_SMALL_ENTRY, MAX_STOKES_PARAM, Mat4,
    Period4GramSteinAudit, Period4GramSteinParams, StokesLayerCornerAudit, StokesLayerCornerParams,
};

/// Typed domain error returned by `finite_band_kyp_stokes_box_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FiniteBandKypStokesBoxError {
    /// Positivity, ordering, triangularity, or documented parameter cap failed.
    Domain,
    /// Matrix identity, Gram anchor, or cyclic Stein residual verification failed.
    MarginFailed,
}

impl From<FiniteBandKypStokesBoxReject> for FiniteBandKypStokesBoxError {
    fn from(reason: FiniteBandKypStokesBoxReject) -> Self {
        match reason {
            FiniteBandKypStokesBoxReject::Domain => Self::Domain,
            FiniteBandKypStokesBoxReject::MarginFailed => Self::MarginFailed,
        }
    }
}

impl fmt::Display for FiniteBandKypStokesBoxError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => {
                f.write_str("positivity, ordering, triangularity, or parameter cap check failed")
            }
            Self::MarginFailed => {
                f.write_str("matrix identity, Gram anchor, or cyclic Stein residual check failed")
            }
        }
    }
}

impl std::error::Error for FiniteBandKypStokesBoxError {}

/// Verify the exact finite-band gyroscopic KYP dual-barrier inequality
/// `64 * W^2 * rho * (7 - 5 * rho)` vs. `147`, onset condition `W^2 > 147 / 128`, and lifted
/// `6 x 6` linear dual parameterization along `27 * h^2 < 2`.
///
/// **Caller premises**: `Ok(audit)` certifies the exact rational dual-barrier comparison for
/// `(W, rho)` (`1 < rho < 7/5`) and the exact positive lifted-dual curve endpoints
/// `(W(h), V(h), lambda(h), gamma(h))` satisfying `64 W(h)^2 rho(h) (7 - 5 rho(h)) = 147`.
/// When `audit.objective_refuted_by_lifted_dual == true` (`t < 4/3`), simultaneous endpoint PSD
/// of `gyroKypBlock6` at `(W(h), V(h))` is unconditionally impossible for every `(c1, c2, g)`.
/// When `audit.strictly_beats_dual_barrier == true`, callers must still supply a separate primal
/// KYP witness (such as `finite_band_kyp_strict_primal_witness_w4` in Lean) to certify feasibility.
pub fn verify_finite_band_kyp_barrier_and_dual(
    params: FiniteBandKypParams,
) -> Result<FiniteBandKypAudit, FiniteBandKypStokesBoxError> {
    Ok(kernel::verify_finite_band_kyp_barrier_and_dual(params)?)
}

/// Verify the `Q_4` moment-map mass/stiffness Gram PSD inequalities, two-stage Fortin pairing
/// bound (`3/118`), 5-cell hanging-face Hadamard eigenvalue cap (`268`), and independent-width
/// anisotropic corner scaling `cornerUpper4(ex, ey)`.
///
/// **Caller premises**: `audit.two_stage_fortin_bound_met == true` certifies only the arithmetic
/// assembly inequality `C_b + C_1 * (1 + C_b) <= 1 / min_beta` on the supplied constants;
/// obtaining a global Stokes inf-sup lower bound `beta_h >= min_beta` additionally requires
/// caller-verified lifts `(v_b, v_1)` for every nonzero pressure `q` satisfying the exact pairing
/// `b(v_tot, q) = ||q||^2` (with `v_tot = v_b + v_1`), bubble norm `||v_b|| <= C_b ||q||`,
/// residual bound `||r|| <= ||q|| + ||v_b||`, and layer lift bound `||v_1|| <= C_1 ||r||`.
/// Likewise, `audit.corner_within_cap == true` and `audit.corner_exceeds_parabolic_floor == true`
/// test the scalar inequalities `cornerUpper4(ex, ey) <= corner_cap` and
/// `cornerUpper4(ex, ey) > 25 / 3` (which holds along the parabolic curve `ex = eps^2, ey = eps`
/// and also for large isotropic widths like `1/2`) without proving a lower bound on `beta_h`.
pub fn verify_stokes_layer_hanging_and_corner(
    params: StokesLayerCornerParams,
) -> Result<StokesLayerCornerAudit, FiniteBandKypStokesBoxError> {
    Ok(kernel::verify_stokes_layer_hanging_and_corner(params)?)
}

/// Verify a period-4, `4 x 4` Gram-anchored cyclic Stein certificate and optional rank-2 dual
/// constant-metric refutation in exact signed integer arithmetic.
///
/// **Caller premises**: `Ok(audit)` unconditionally certifies `A_0 * A_0^{-1} = I_4` (hence
/// 4-phase monodromy `T_3 T_2 T_1 T_0 = (1/16) I_4` for `T_j = (1/2) A_j`), strict SPD of
/// `R = U^T U` (via invertible upper-triangular `U`), strict SPD and symmetry of all four cyclic
/// metrics `N_0..3` (via their 4-block Gram decompositions anchored by `anchor_scale * U`), and
/// all four exact cyclic Stein identities `4 * N_j - A_j^T N_{(j+1)%4} A_j = residual_scale * R`.
/// Normal propagators (such as `A_0 = I_4`) are accepted as valid cyclic Stein certificates; only
/// when `audit.constant_metric_refuted_by_rank2_dual == true` does the audit additionally certify
/// that no single constant symmetric SPD metric `P` satisfies both one-step Stein inequalities for
/// `(T_0, T_1)`. Linking `(T_0..T_3)` to a physical time-stepping propagator remains an external
/// caller premise.
pub fn verify_period4_gram_anchored_stein(
    params: Period4GramSteinParams,
) -> Result<Period4GramSteinAudit, FiniteBandKypStokesBoxError> {
    Ok(kernel::verify_period4_gram_anchored_stein(params)?)
}

/// Verify the degree-10 conducting-box mask unit-integral identity, relaxed single-cell observable
/// cap bracket (`10 < pt <= cap <= 1318/125`), Peano curvature-distance inequality
/// (`b^3 <= 36 * N * e_max^2`), and two-temperature shock radii-polynomial threshold extractor.
///
/// **Caller premises**: `audit.relaxed_cap_below_1318_125 == true` is an arithmetic check ONLY on
/// caller-supplied bounds for the relaxed single-cell 36-coefficient row-sum observable: certifying
/// an all-cube `[0, 1/2]^3` upper bound requires an external Bernstein subdivision certificate,
/// and applying any such mask to a conducting-box spline infimum additionally requires pointwise
/// mask nonnegativity `w(s) >= 0` on `[0, 1]`, a globally divergence-free flux circulation, and
/// the `w'(0) = 2` seam condition. For the Peano curvature-distance check, let `g = v' - w'` be
/// the derivative difference between the candidate profile `v` and the reference profile `w`:
/// callers must establish `g in C^3([0, 1])` (a fourth-derivative budget on `v - w`),
/// `b <= |g'(0)|`, `|g(x)| <= e_max` uniformly on `[0, 1]`, and `|g'''(x)| <= N` uniformly on
/// `[0, 1]`. For the shock radii check, `audit.shock_radii_contraction_certified == true`
/// establishes only scalar negativity of the radii polynomial at `lam` (`p(r, lam) < 0` via
/// `m > 0`, `d > 0`, `lam <= L`, and `4 * d * lam <= m`); deducing Banach contraction of a target
/// Newton-like operator `T` requires the caller to verify that `Y_0 + Y_1 * lam + Y_2 * lam^2`
/// bounds the center defect `||T(x_bar) - x_bar||` and that `Z_0 + Z_1 * lam + Z_2 * r` bounds
/// the Lipschitz constant of `T` uniformly on the entire closed ball of radius `r` around `x_bar`.
pub fn verify_conducting_box_peano_and_shock_radii(
    params: ConductingBoxPeanoRadiiParams,
) -> Result<ConductingBoxPeanoRadiiAudit, FiniteBandKypStokesBoxError> {
    Ok(kernel::verify_conducting_box_peano_and_shock_radii(params)?)
}

#[cfg(test)]
mod tests;
