//! Safe Tier-1 boundary API for these verification frontiers, and:
//! - Individual capped curved-roof 2T shock graph obstruction witnesses strictly above the
//!   mathematical limiting threshold `s_0`, and exact `s = 9/5` all-sonic second-Green-identity
//!   long-range exclusion dichotomy.
//! - Signed stretched block-transfer norm certificates (`<= 5`-cell stencil under deterministic
//!   pairing, `<= 6`-cell stencil under unrestricted `{2, 3}`-block DP), strong no-slip MAC corner
//!   obstruction, universal symmetric local-weight Pareto impossibility, and global smooth-envelope
//!   rescue.
//! - Unconditional `< 10` quartic primal ceiling on the two-pattern spline relaxation,
//!   certified `W^{4, infinity}` compact `C^3` endpoint-repair dual lower bound `864000/124789`
//!   and 4-piece reference witness cap `317/45`, and single-piece `C^2`-flux third-jet and
//!   wall-compatibility checks.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller premises.

use core::fmt;

pub mod kernel;

pub use kernel::{
    CurvedRoofObstructionParams, CurvedRoofObstructionSummary, EndpointRepairQuarticParams,
    EndpointRepairRegularityAudit, ExactRatioU128, MAX_BLOCK_TRANSFER_CELLS,
    MAX_BLOCK_TRANSFER_WIDTH, MAX_BULK_ETA_COEFFS, MAX_DYADIC_EXP, MAX_JET_PARAM, MAX_NOSLIP_PARAM,
    MAX_PRIMAL_PANELS, MAX_PRIMAL_TARGET_PARAM, MAX_REPAIR_KNOT_DEN, MAX_REPAIR_SLOPE_DEN,
    MAX_REPAIR_SLOPE_NUM_ABS, MAX_SHOCK_PARAM, MAX_SONIC_PARAM, MAX_TRANSFER_TARGET_PARAM,
    NoslipCornerParetoParams, NoslipCornerParetoSummary, ShockMaterialNorm, SinglePieceC2JetParams,
    SonicSecondGreenParams, SonicSecondGreenVerdict, StretchedBlockTransferAudit,
    StretchedShockSplineReject, TwoPatternPrimalCeilingSummary,
};

/// Typed domain error returned by `stretched_shock_spline_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StretchedShockSplineError {
    /// Positivity, interval ordering, grid size, or documented parameter cap failed.
    Domain,
    /// Required certificate inequality or margin check failed.
    MarginFailed,
    /// Exact moment, third-jet, or wall-endpoint polynomial identity failed.
    IdentityFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<StretchedShockSplineReject> for StretchedShockSplineError {
    fn from(reason: StretchedShockSplineReject) -> Self {
        match reason {
            StretchedShockSplineReject::Domain => Self::Domain,
            StretchedShockSplineReject::MarginFailed => Self::MarginFailed,
            StretchedShockSplineReject::IdentityFailed => Self::IdentityFailed,
            StretchedShockSplineReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for StretchedShockSplineError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => {
                f.write_str("positivity, interval ordering, grid size, or parameter cap failed")
            }
            Self::MarginFailed => f.write_str("certificate inequality or margin check failed"),
            Self::IdentityFailed => {
                f.write_str("exact moment, third-jet, or wall-endpoint identity failed")
            }
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for StretchedShockSplineError {}

/// Verify an individual capped / finite cubed-rational curved-roof obstruction
/// witness at `(s, z, a, lambda)` strictly above the mathematical limiting threshold `s_0`, ruling
/// out every `C^1` inward-pointing roof `e(u) <= W(u) <= e(m)` on `[z, m]` in both canonical
/// (`c = 1, A = 1`) and weak Spitzer (`c = (10/3)^(5/2), A = 5/2`) normalizations.
///
/// Requires `5/4 < s < 19/15`, `4/5 < u_+ < z < m < 1`, `m - z < 1/10`, `w_hi < e_lo`,
/// `1 <= a_neg_exp, lam_pos_exp <= MAX_DYADIC_EXP` (`60`), and rational parameters
/// `<= MAX_SHOCK_PARAM` (`1_000_000`). Because these fixed parameter caps bound `q_inv` and the
/// rational resolution of `z`, accepted witnesses cover an open region strictly above `s_0` rather
/// than extending arbitrarily close to the mathematical limiting threshold `s_0`.
///
/// **Caller premises**: Refutes the pinned-cap inward-pointing graph class `e(u) <= W(u) <= e(m)`
/// for any admissible physical group bound `|Q_b(u)| <= 8 / lambda` at the verified `(s, a, lambda)`;
/// it does not by itself refute physical smooth-shock existence (which can enter `u = m` with
/// entropy strictly below `e(m)`).
pub fn verify_curved_roof_obstruction(
    params: CurvedRoofObstructionParams,
) -> Result<CurvedRoofObstructionSummary, StretchedShockSplineError> {
    Ok(kernel::verify_curved_roof_obstruction(params)?)
}

/// Classify a supercritical shock `(s, a, lambda)` (`s > 19/15`, collapse zone
/// `a * (27 + 16 * A) <= 3`) under and the sharp `s = 9/5` all-sonic
/// second-Green-identity dichotomy.
///
/// Requires `19/15 < s`, `0 < a < 1`, `a * (27 + 16 * A) <= 3`, `lambda > 0`, and all numerators
/// and denominators `<= MAX_SONIC_PARAM` (`10_000`).
///
/// **Caller premises**: Applies to positive smooth whole-line connections of the single-group
/// blended Helmholtz 2T shock closure under the selected [`ShockMaterialNorm`] (`Canonical`:
/// `kappa = T^(5/2), nu = 1/(u^2 T^(3/2))`; `WeakSpitzer`: `kappa = (10 T / 3)^(5/2),
/// nu = 3/(4 u^2 (10 T / 3)^(3/2))`) with vanishing reservoir flux limits `Q, Q' -> 0` so the
/// bounded-line second Green identity `|Q| <= osc Phi(T) / (2 lambda) <= c (J/2)^7 / (7 lambda)`
/// holds. `BelowSecondGreenCutoff` and `SubNineFifthsSonicFailure` indicate non-applicability of
/// this exclusion criterion, not proof of shock existence.
pub fn classify_all_sonic_second_green_cutoff(
    params: SonicSecondGreenParams,
) -> Result<SonicSecondGreenVerdict, StretchedShockSplineError> {
    Ok(kernel::classify_all_sonic_second_green_cutoff(params)?)
}

/// Audit a 1D positive integer cell-width array (`2 <= widths.len() <= MAX_BLOCK_TRANSFER_CELLS`,
/// `1 <= widths[k] <= MAX_BLOCK_TRANSFER_WIDTH`) for the deterministic pair/terminal-triple
/// signed transfer norm bound, the exact optimal `{2, 3}`-block DP norm bound, the global
/// adjacent-ratio ceiling `rho + 1 / rho`, and the all-vertex dense lower bound
/// `(L^3 + 2 Q) / (L^3 - Q)`, comparing against `target_c_sq = target_num / target_den`.
///
/// Requires `1 <= target_num, target_den <= MAX_TRANSFER_TARGET_PARAM` (`100_000`).
///
/// **Caller premises**: Every `{2, 3}`-block partition produces a signed rational transfer
/// satisfying `I 1 = 1`, `I c = x`, `I^T d = h`, and `D I c = 1` with squared operator norm
/// `||I||_{H -> W}^2 <= max_B C_B^2` in the canonical midpoint cell mass `H = diag(h_k)` and
/// trapezoidal vertex mass `W = diag(d_i)`. Deterministic pairing uses at most one terminal triple
/// and therefore has row stencil width `<= 5` cells (`2 + 3`), whereas the unrestricted
/// `{2, 3}`-block DP can place two 3-cell blocks adjacently and therefore has row stencil width
/// `<= 6` cells (`3 + 3`) at a shared triple-triple vertex. Because all bounds are scale-invariant
/// in `widths`, positive integer tuples also cover any positive rational mesh whose primitive
/// integer widths satisfy `2 <= widths.len() <= MAX_BLOCK_TRANSFER_CELLS` (`32`) and
/// `1 <= widths[k] <= MAX_BLOCK_TRANSFER_WIDTH` (`1_024`) after clearing denominators.
pub fn audit_stretched_block_transfer(
    widths: &[u64],
    target_num: u64,
    target_den: u64,
) -> Result<StretchedBlockTransferAudit, StretchedShockSplineError> {
    Ok(kernel::audit_stretched_block_transfer(
        widths, target_num, target_den,
    )?)
}

/// Verify the strong-no-slip MAC corner obstruction `3 eps / (2 (eps + H)(1 - eps^3)) <= mac_beta_sq_upper`
/// and the universal symmetric local-weight Pareto impossibility vs global smooth-envelope
/// rescue on a two-scale unit-cube boundary pair `(H, eps)` (`0 < eps <= H < 1`, `eps + H <= 1`).
///
/// Requires all numerators and denominators in `1..=MAX_NOSLIP_PARAM` (`10_000`).
///
/// **Caller premises**:
/// 1. `mac_corner_upper_certified` bounds `beta_h^2` from above for the standard strong-no-slip
///    3D unit-cube MAC viscous closure on any positive axis mesh starting with `(eps, H, ...)`
///    summing to `1` per axis.
/// 2. `symmetric_local_weight_refuted` proves that no symmetric positive local slope-jump weight
///    `sigma(h_{i-1}, h_i) = sigma(h_i, h_{i-1})` in `K_a = J_a^T diag(sigma_i) J_a` can
///    simultaneously achieve coarse-first corner Rayleigh quotient `R_corner(H, eps) >= r_min`
///    and fine-first endpoint quadratic strong residual `(W^{-1} K_a (x^2))_0 <= res_max`.
/// 3. `smooth_envelope_rescues_both_orientations` certifies the coarse-first corner lower bound
///    `3 alpha (1 - H)^2 >= r_min` and fine-first endpoint quadratic residual
///    `2 alpha H^2 (1 - eps)^2 <= res_max` for the global smooth envelope
///    `M_i = alpha H^2 x_i^2 (1 - x_i)^2` (`sigma_i = M_i / (h_{i-1} + h_i)`) on unit-cube axes
///    with maximum cell width `h_max = H`; full-spectrum Schur coercivity and `C^3` strong
///    consistency on extreme `eps << H^(5/2)` grading remain separate obligations.
pub fn verify_noslip_corner_and_envelope_pareto(
    params: NoslipCornerParetoParams,
) -> Result<NoslipCornerParetoSummary, StretchedShockSplineError> {
    Ok(kernel::verify_noslip_corner_and_envelope_pareto(params)?)
}

/// Verify the unconditional primal ceiling `max(R_bulk(w), R_wall(w)) <= r_target_num / r_target_den`
/// for the normalized quartic profile `w(y) = 5 y (1 - y) (1 + y (1 - y))` across ALL `a, b in [0, 1]`
/// and `t in [0, 1/2]` via an exact `panels_n`-panel concave-tangent 4-corner cover.
///
/// Requires `1 <= panels_n <= MAX_PRIMAL_PANELS` (`16`) and
/// `1 <= r_target_num, r_target_den <= MAX_PRIMAL_TARGET_PARAM` (`100_000`).
///
/// **Caller premises**: Certifies a hard upper ceiling on every unit-total-weight convex
/// combination (and unit-mass continuum probability measure) of the paired-bulk and
/// affine-wall circulation inequalities at any level-grid resolution (equivalently, any
/// unnormalized nonnegative combination with total weight `S` is bounded above by `S * r_target`,
/// yielding a normalized lower bound `<= r_target` on `Lambda_*`). Passing with `r_target < 10`
/// (for example `panels_n = 6, r_target = 199/20` or `panels_n = 8, r_target = 99/10`) proves the
/// two-pattern relaxation alone can never certify `Lambda_* >= 10`; it does not by itself
/// construct a feasible 3D width-4 spline mask attaining `R < 10`.
pub fn verify_two_pattern_primal_ceiling_below_target(
    panels_n: u64,
    r_target_num: u64,
    r_target_den: u64,
) -> Result<TwoPatternPrimalCeilingSummary, StretchedShockSplineError> {
    Ok(kernel::verify_two_pattern_primal_ceiling_below_target(
        panels_n,
        r_target_num,
        r_target_den,
    )?)
}

/// Verify the exact 4-piece `C^3` quartic endpoint-repair moment identities on `[0, 1]` and
/// audit `||h'||_inf` against the certified universal `W^{4, infinity}` cubic dual lower bound
/// `864000 / 124789`, the `beta(u) = u^3 (1 - u)^4` constant `16`, and the 4-piece
/// reference witness cap `317 / 45` (neither `864000 / 124789` nor `317 / 45` is claimed to be
/// the exact extremal infimum; tighter witnesses such as `max |m_j| = 7` exist within the caps).
///
/// Requires `4 <= knot_den <= MAX_REPAIR_KNOT_DEN` (`100`),
/// `0 < knot_nums[0] < knot_nums[1] < knot_nums[2] < knot_den`,
/// `|slope_nums[j]| <= MAX_REPAIR_SLOPE_NUM_ABS` (`100_000`), and
/// `1 <= slope_dens[j] <= MAX_REPAIR_SLOPE_DEN` (`10_000`).
///
/// **Caller premises**: Certifies the scaled reference profile `h'(u)` on `[0, 1]` satisfying
/// `int_0^1 u^k h'(u) du = (-1, 0, 0, 0)` for `k = 0..3`, which integrates uniquely to a one-sided
/// `C^3([0, delta])` endpoint repair `g_delta(t) = J_3 * delta^3 * G(t / delta)` with one-sided
/// seam jets `g_delta^{(0..2)}(0^+) = 0`, `g_delta'''(0^+) = J_3`, vanishing outer jets
/// `g_delta^{(0..3)}(delta^-) = 0` (so extending by zero for `t >= delta` stays `C^3` across
/// `t = delta` while inserting the desired jump `J_3` at the seam `t = 0`), and
/// `||g_delta^{(4)}||_inf = (max_slope_num / max_slope_den) * |J_3| / delta`.
pub fn verify_endpoint_c3_repair_regularity_bracket(
    params: EndpointRepairQuarticParams,
) -> Result<EndpointRepairRegularityAudit, StretchedShockSplineError> {
    Ok(kernel::verify_endpoint_c3_repair_regularity_bracket(
        params,
    )?)
}

/// Verify the exact single-piece `C^2`-flux third-jet cancellation `sum eta_{2r+1} == -3 / 2`
/// and degree-`<= 3` wall-correction endpoint jets `P(0) = 0`, `P'(0) = 1 / 4`, `P(1) = 1`.
///
/// Requires `1 <= coeff_count <= MAX_BULK_ETA_COEFFS` (`8`), `1 <= eta_den, wall_den <= MAX_JET_PARAM`
/// (`10_000`), and `|eta_nums[r]|, |wall_nums[j]| <= MAX_JET_PARAM`.
///
/// **Caller premises**: Certifies only the exact bulk and wall `C^2`-flux seam-jet conditions on
/// the unit cardinal reference grid; global row norms `R` and field third-partial bounds `F_3`
/// require separate continuum Bernstein certification over all eight tensor cell types.
pub fn verify_c2_flux_single_piece_jet_and_wall(
    params: SinglePieceC2JetParams,
) -> Result<(), StretchedShockSplineError> {
    Ok(kernel::verify_c2_flux_single_piece_jet_and_wall(params)?)
}

#[cfg(test)]
mod tests;
