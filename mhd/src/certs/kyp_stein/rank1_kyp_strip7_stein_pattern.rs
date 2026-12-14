//! Safe Tier-1 boundary API for:
//! - Four-dimensional rank-1 KYP universal lower bounds (`J > 1323/8`, `J > 2499/16`), reference
//!   witness bracket comparison (`35866978249191 / 156250000000`), spectral-gap criterion
//!   `35 (a^2 - b^2)^2 < 2 a^2 + 2 b^2 + 1`, and singular-corner rate floors (`2025/1024` and
//!   `442225/126144`).
//! - Near-scalar non-diagonal expander damping floor (`h/c`-free SOS floor
//!   `h_0 q^2 / (8 kappa^2 D)` versus the Sylvester floor `h_0 q^2 / (8 (1 + h/c) kappa^2 D)`).
//! - Canonical stabilized Yee Hall strip-12 (`607/784` coercivity, logical prefactor `< 2`),
//!   sharpened strip-7 (`1318231/1960000` on `tau <= 1/2`, `2131/2401` on `1/2 <= tau <= 1`,
//!   logical prefactor `< 2`), and sufficient scalar breakdown condition `D < sqrt(5)/2`.
//! - `O(p)` / `O(1)`-memory streaming symbolic-exponent periodic Stein cycle verifiers over
//!   `{E, E^{-1}, rho J_0}` (`E = [[2, 1], [1, 1]]`, `J_0 = [[0, 1], [-1, 0]]`) and total exact
//!   sign ordering in `Q(sqrt(5)) = Q(phi)`.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit fixed-model and caller-premise contracts. Companion real-analytic theorems reside in
//! `proofs/Mhd/Frontiers/Rank1KypSosDampingStripStein.lean`.

use core::fmt;

pub mod kernel;

pub use kernel::{
    CanonicalSteinCycleAudit, CanonicalSteinCycleVerifier, CanonicalSteinOp,
    ExpanderSosDampingAudit, ExpanderSosDampingParams, GeneralizedSteinWordAudit,
    MAX_EXPANDER_DAMPING_PARAM, MAX_EXPANDER_ETA_PARAM, MAX_RANK1_KYP_PARAM,
    MAX_STEIN_SCALAR_PARAM, MAX_STEIN_WORD_LEN, MAX_YEE_STRIP_PARAM, QuadFieldSign,
    RANK1_KYP_COARSE_FLOOR_DEN, RANK1_KYP_COARSE_FLOOR_NUM, RANK1_KYP_CORNER_COARSE_DEN,
    RANK1_KYP_CORNER_COARSE_NUM, RANK1_KYP_CORNER_SHARP_DEN, RANK1_KYP_CORNER_SHARP_NUM,
    RANK1_KYP_SHARP_FLOOR_DEN, RANK1_KYP_SHARP_FLOOR_NUM, RANK1_KYP_WITNESS_UPPER_DEN,
    RANK1_KYP_WITNESS_UPPER_NUM, Rank1KypBracketCornerAudit, Rank1KypBracketCornerParams,
    Rank1KypStrip7SteinReject, SteinSymbolicStep, SteinWordOp, YEE_STRIP7_HI_COERCIVITY_DEN,
    YEE_STRIP7_HI_COERCIVITY_NUM, YEE_STRIP7_LO_COERCIVITY_DEN, YEE_STRIP7_LO_COERCIVITY_NUM,
    YEE_STRIP12_COERCIVITY_DEN, YEE_STRIP12_COERCIVITY_NUM, YeeStrip7Audit, YeeStrip7Params,
    quad_field_phi_sign_ab, quad_field_sqrt5_sign,
};

/// Typed domain error returned by `rank1_kyp_strip7_stein_pattern` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Rank1KypStrip7SteinError {
    /// Positivity, ordering, or documented parameter cap failed.
    Domain,
    /// Strict periodic Stein contraction, canonical phase ordering, or holonomy closure failed.
    CertificateFailed,
    /// Checked fixed-width limb or exponent arithmetic overflowed.
    Overflow,
}

impl From<Rank1KypStrip7SteinReject> for Rank1KypStrip7SteinError {
    fn from(reason: Rank1KypStrip7SteinReject) -> Self {
        match reason {
            Rank1KypStrip7SteinReject::Domain => Self::Domain,
            Rank1KypStrip7SteinReject::CertificateFailed => Self::CertificateFailed,
            Rank1KypStrip7SteinReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for Rank1KypStrip7SteinError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, ordering, or parameter cap failed"),
            Self::CertificateFailed => {
                f.write_str("periodic Stein contraction, phase order, or holonomy closure failed")
            }
            Self::Overflow => f.write_str("checked fixed-width limb or exponent overflowed"),
        }
    }
}

impl std::error::Error for Rank1KypStrip7SteinError {}

/// Audit the 4D rank-1 KYP universal lower bounds (`J > 1323/8`, `J > 2499/16`), reference
/// witness upper-bracket constant (`35866978249191 / 156250000000`), spectral-gap criterion
/// `35 (a^2 - b^2)^2 < 2 a^2 + 2 b^2 + 1`, and singular-corner scaling floors (`2025/1024`,
/// `442225/126144`) in exact division-free `U256` arithmetic.
///
/// **Fixed 4D rank-1 KYP model**: Applies exclusively to the normalized 4D rank-1 gyroscopic KYP
/// block reduction (`J = 32 q^2 rho (7 - 5 rho)`, `1 < rho < 7/5`) matching
/// `rank1_kyp_spectral_gap_diff_bound`, `rank1_kyp_universal_lower_bound_1323_8`, and
/// `rank1_kyp_singular_corner_polynomial_bounds` (in
/// `proofs/Mhd/Frontiers/Rank1KypSosDampingStripStein.lean`).
///
/// **Caller premises**:
/// - `j_refuted_by_1323_8` (`j <= 1323/8`) and `j_refuted_by_2499_16` (`j <= 2499/16`) rule out
///   normalized 4D rank-1 KYP feasibility with `J <= j` under the conditional scalar hypotheses of
///   `rank1_kyp_universal_lower_bound_1323_8`.
/// - `j_at_or_above_witness_upper` reports only the exact scalar comparison
///   `j >= 35866978249191 / 156250000000`; it does not independently check PSD feasibility of a
///   4 x 4 witness Gram matrix.
/// - `spectral_gap_satisfied` certifies `||a| - |b|| < 1 / sqrt(5)` by
///   `rank1_kyp_spectral_gap_diff_bound`.
/// - `corner_rate_below_coarse_2025_1024` and `corner_rate_below_sharp_442225_126144` report exact
///   scalar comparisons against the rational constants `2025/1024` and `442225/126144` associated
///   with the `[0, 8]` and `[0, 6]` polynomial inequalities in
///   `rank1_kyp_singular_corner_polynomial_bounds`; interpreting them as refutations of an
///   asymptotic singular-corner rate `liminf (delta * J)` additionally requires the caller to
///   supply the fixed 4D rank-1 singular-corner reduction to those polynomials.
pub fn verify_rank1_kyp_bracket_and_corner(
    params: Rank1KypBracketCornerParams,
) -> Result<Rank1KypBracketCornerAudit, Rank1KypStrip7SteinError> {
    Ok(kernel::verify_rank1_kyp_bracket_and_corner(params)?)
}

/// Audit the near-scalar non-diagonal expander damping floor for arbitrary off-diagonal coupling `K`
/// under the `h/c`-free eigenbasis SOS bound `eta >= h_0 q^2 / (8 kappa^2 D)` and compare it
/// against the coarser Sylvester floor `eta >= h_0 q^2 / (8 (1 + h/c) kappa^2 D)`.
///
/// **Fixed wave-generator model**: Applies to the second-order wave generator
/// `S_H = [[0, I], [-H, 0]]` with graph Hamiltonian `H = c I + L_G` (`c > 0`, `h = c + 2 d`) on a
/// finite `d`-regular graph `G` of `n` vertices and edge-expansion constant `h_0 > 0`, paired with
/// a symmetric SPD block metric `P = [[X, K], [K^T, Y]]` satisfying `I <= P <= kappa I` and
/// `tw(G(P)) <= treewidth_k`. This verifier fixes the exact constants
/// `q = (kappa + 1 - (c + d) (kappa - 1)) / 2` and `D = 8 + 4 h (1 + h) (1 + 1 / c)` (where
/// `h = c + 2 d`).
///
/// **Caller premises**: Connecting `eta_refuted_by_sos_floor` to infeasibility of
/// `2 eta P - (S_H^T P + P S_H) >= 0` requires the caller to supply the four scalar premises of
/// the conditional theorem `expander_nondiagonal_damping_floor_sharpened` (in
/// `proofs/Mhd/Frontiers/Rank1KypSosDampingStripStein.lean`) using the exact `q` and `D` defined
/// above, where `R_0 = X - H^{1/2} Y H^{1/2}` is the symmetrized square-root commutator residual
/// and `M` is the number of edges of `G` absent from the support graph `G(P)`:
/// `||X - H Y||_F^2 <= kappa^2 n D eta`, `||R_0||_F^2 <= 2 ||X - H Y||_F^2` (from
/// `eigenbasis_sqrt_commutator_frobenius_bound`), `||R_0||_F^2 >= 2 M q^2`, and `M >= h_0 n / 8`
/// (implied by `n h_0 >= 8 d (treewidth_k + 1)`). When `eta_refuted_by_sos_floor` is `true`
/// (`eta < h_0 q^2 / (8 kappa^2 D)`), such a damping rate `eta` is ruled out under those premises;
/// interpreting `eta_refuted_by_sylvester_floor` (`eta < h_0 q^2 / (8 (1 + h/c) kappa^2 D)`) as a
/// Lyapunov infeasibility result requires the same caller-supplied commutator, residual, and
/// separator premises (with the coarser Sylvester bound `||R_0||_F^2 <= 2 (1 + h/c) ||X - H Y||_F^2`).
pub fn verify_near_scalar_expander_damping_floor(
    params: ExpanderSosDampingParams,
) -> Result<ExpanderSosDampingAudit, Rank1KypStrip7SteinError> {
    Ok(kernel::verify_near_scalar_expander_damping_floor(params)?)
}

/// Audit the canonical stabilized Yee Hall strip-12 (`12 (1 + b) tau <= h r`), sharpened strip-7
/// (`7 (1 + b) tau <= h r`), and breakdown denominator condition `D < sqrt(5)/2` (`4 D^2 < 5`)
/// in exact division-free `U256` arithmetic.
///
/// **Caller premises**: `Ok(audit)` certifies exact scalar rational inequalities matching
/// `yee_strip12_and_sharpened_strip7_coercivity_prefactor_two` and
/// `yee_strip_breakdown_below_sqrt5_div_2` (in
/// `proofs/Mhd/Frontiers/Rank1KypSosDampingStripStein.lean`). Connecting `within_strip_12` or
/// `within_strip_7` to a weighted stabilized Yee Hall slab operator `A_{+,tau}` requires the
/// caller to supply:
/// (i) the unweighted coercivity scale `a_0 > 0` with `sqrt(Q) <= r` and
/// `sqrt(Q) <= 2 sqrt(2) / h`,
/// (ii) exponential normal-layer weights `W_{sigma tau}` (`sigma in {+1, -1}`, `0 <= tau <= 1`)
/// with inter-layer ratio `exp(sigma tau (j - k))`, and
/// (iii) the weighted perturbation bound
/// `loss <= (1 + b^2 cosh(tau/2)^2) u^2 + 2 b cosh(tau/2) u (sqrt(Q)/r)` with
/// `u = 2 sinh(tau/2) / (h r)`, and
/// (iv) the weighted operator coercivity lower bound `Re(A_{+,tau}) >= (1 - loss) a_0 I`
/// connecting the scalar `loss` to `A_{+,tau}`.
/// Under (i)-(iv), `within_strip_12` certifies `Re(A_{+,tau}) >= (607/784) a_0 I` and logical
/// prefactor `exp(tau/2) / (1 - loss) < 2`; `within_strip_7` certifies
/// `Re(A_{+,tau}) >= (1318231/1960000) a_0 I` on `tau <= 1/2`,
/// `Re(A_{+,tau}) >= (2131/2401) a_0 I` on `1/2 <= tau <= 1`, and logical prefactor `< 2` across
/// all `tau in [0, 1]`. When `d_below_breakdown_sqrt5_div_2` is `true`,
/// `yee_strip_breakdown_below_sqrt5_div_2` produces `b > 0` with `tau = 2 / (D (1 + b)) <= 1`
/// driving the scalar expression `4 - e_tau^2 - b e_tau sqrt(1 + 4 cosh(tau/2)^2)` strictly
/// negative; identifying that scalar expression with `lambda_min(Re A_{+,tau})` at the lattice
/// mode `(theta_x = pi, theta_y = theta_z = 0, B_0 = (1, 0, 0), h = 1, eta = 1, alpha = 0)` is an
/// external caller premise.
pub fn verify_yee_strip7_and_strip12_margin(
    params: YeeStrip7Params,
) -> Result<YeeStrip7Audit, Rank1KypStrip7SteinError> {
    Ok(kernel::verify_yee_strip7_and_strip12_margin(params)?)
}

/// Verify a holonomy-closed periodic Stein word over `{E, E^{-1}, rho J_0}` (`E = [[2, 1], [1, 1]]`,
/// `J_0 = [[0, 1], [-1, 0]]`) in `O(p)` time and `O(1)` extra stack space without expanding matrix
/// powers `E^{-2 q_j}`.
///
/// **Caller premises**: `Ok(audit)` unconditionally certifies that:
/// 1. Every step `j` satisfies `a_j > 0` and the exact strict scalar contraction condition of
///    `periodic_stein_generalized_holonomy_step_sound` (`a_j > a_{j+1}` for `ForwardE` / `InverseE`,
///    `a_j > rho^2 a_{j+1}` for `SwapJ0 { rho }`), where indices wrap modulo `p = steps.len()`.
/// 2. The signed integer exponent sequence `q_j` updated by `q -> q + 1`, `q -> q - 1`, `q -> -q`
///    returns identically to `q0` after all `p` steps (holonomy closure `N_p = N_0`).
///
/// Combined with `periodic_stein_word_cycle_sound` (in
/// `proofs/Mhd/Frontiers/Rank1KypSosDampingStripStein.lean`), this certifies a complete `p`-step
/// strictly SPD periodic Stein Lyapunov certificate `N_j = a_j E^{-2 q_j}` with strictly SPD
/// step residuals `N_j - A_j^T N_{j+1} A_j > 0`.
pub fn verify_generalized_stein_holonomy_word(
    q0: i64,
    steps: &[SteinSymbolicStep],
) -> Result<GeneralizedSteinWordAudit, Rank1KypStrip7SteinError> {
    Ok(kernel::verify_generalized_stein_holonomy_word(q0, steps)?)
}

/// Verify a canonical `(2k + 1)`-phase periodic Stein cycle `E^k E^{-k} (J_0 / 2)` from an explicit
/// slice of operations using [`CanonicalSteinCycleVerifier`] (`1 <= k <= u64::MAX / 4`, zero heap
/// allocations, zero matrix expansion).
///
/// **Caller premises**: `Ok(audit)` certifies exact length `2k + 1`, exact phase order
/// (`k` copies of `ForwardE`, `k` copies of `InverseE`, `1` copy of `HalfSwapJ0`), overflow-free
/// scalar coefficients `a_j = 4k - j`, and holonomy closure `q_0 = q_{2k+1} = 0`, matching
/// `canonical_stein_cycle_strict_positivity` (in
/// `proofs/Mhd/Frontiers/Rank1KypSosDampingStripStein.lean`). For astronomically large `k` up to
/// `u64::MAX / 4`, stream run-length compressed blocks directly via [`CanonicalSteinCycleVerifier`].
pub fn verify_canonical_stein_cycle_slice(
    k: u64,
    ops: &[CanonicalSteinOp],
) -> Result<CanonicalSteinCycleAudit, Rank1KypStrip7SteinError> {
    Ok(kernel::verify_canonical_stein_cycle_slice(k, ops)?)
}

#[cfg(test)]
mod tests;
