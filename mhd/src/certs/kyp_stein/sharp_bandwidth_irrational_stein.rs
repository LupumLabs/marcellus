//! Safe Tier-1 boundary API for:
//! - Sharp `m`-tightened two-frequency gyroscopic KYP bandwidth ceiling and `m`-independent
//!   `delta >= 1/24` endpoint floor (`rho -> (7/5)^-`).
//! - `kappa`-free positive-diagonal damping refutation (`4 eta^4 + 4 (c + d) eta^2 <= d`).
//! - Commutant-aware edge survival (`r^2 (c + d_i)(c + d_j) < 1`) versus Frobenius survival.
//! - Constant-rational-frame `2 x 2` periodic Stein contraction steps and exact Lucas-recurrence
//!   unconditional cubic height refutation (`320 H^6 < lambda^(4k)`).
//! - Finite-slab Combes-Thomas grad-div Yee Hall coercivity strip (`41/160` perturbation ceiling,
//!   `119/160` coercivity floor).
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! explicit caller-premise contracts. Companion real-analytic theorems reside in
//! `proofs/Mhd/Frontiers/SharpKypBandwidthIrrationalSteinCornerCone.lean`.

use core::fmt;

pub mod kernel;

pub use kernel::{
    CombesThomasYeeSlabAudit, CombesThomasYeeSlabParams, CommutantEdgeSurvivalAudit,
    CommutantEdgeSurvivalParams, ConstantFrameSteinStepAudit, ConstantFrameSteinStepParams,
    IrrationalSteinCubicHeightAudit, IrrationalSteinCubicHeightParams,
    KappaFreeDiagonalDampingAudit, KappaFreeDiagonalDampingParams, MAX_COMMUTANT_PARAM,
    MAX_DAMPING_PARAM, MAX_FRAME_ENTRY, MAX_FRAME_SCALE, MAX_IRRATIONAL_STEIN_HALF_PERIOD,
    MAX_SHARP_KYP_BLOCK_DIM, MAX_SHARP_KYP_FREQ, MAX_YEE_SLAB_PARAM, Mat2,
    SharpBandwidthIrrationalSteinReject, SharpKypBandwidthAudit, SharpKypBandwidthParams,
    YEE_COERCIVITY_FLOOR_DEN, YEE_COERCIVITY_FLOOR_NUM, YEE_PERTURBATION_CEILING_DEN,
    YEE_PERTURBATION_CEILING_NUM,
};

/// Typed domain error returned by `sharp_bandwidth_irrational_stein` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SharpBandwidthIrrationalSteinError {
    /// Positivity, ordering, invertibility, or documented parameter cap failed.
    Domain,
    /// Strict contraction or algebraic certificate check failed.
    CertificateFailed,
    /// Checked fixed-width limb arithmetic overflowed.
    Overflow,
}

impl From<SharpBandwidthIrrationalSteinReject> for SharpBandwidthIrrationalSteinError {
    fn from(reason: SharpBandwidthIrrationalSteinReject) -> Self {
        match reason {
            SharpBandwidthIrrationalSteinReject::Domain => Self::Domain,
            SharpBandwidthIrrationalSteinReject::CertificateFailed => Self::CertificateFailed,
            SharpBandwidthIrrationalSteinReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for SharpBandwidthIrrationalSteinError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => {
                f.write_str("positivity, ordering, invertibility, or parameter cap failed")
            }
            Self::CertificateFailed => {
                f.write_str("strict periodic Stein contraction or certificate check failed")
            }
            Self::Overflow => f.write_str("checked fixed-width limb arithmetic overflowed"),
        }
    }
}

impl std::error::Error for SharpBandwidthIrrationalSteinError {}

/// Verify the sharp `m`-tightened joint `(rho, delta)` two-frequency gyroscopic KYP bandwidth
/// ceiling `(35 + 24 delta)(V - W)^2 <= 24 delta (V + W)[(7 W - 5 V)(m - 1) + (V + W)]` and
/// compare it against the coarser linear-`m` bound `24 m delta (V + W)^2`.
///
/// **Fixed KYP model**: Matches the fixed-coefficient lifted KYP model documented in
/// [`crate::certs::kyp_stein::universal_rms_corner`]: refutation flags apply exclusively to the
/// `6m x 6m` lifted quadratic form (or equivalently its `2m x 2m` Schur complement `F_t(C, S, w)`
/// with `J = -P_1 + (7/5) P_2`, `B = diag(2 I_m, (1/2) I_m)`, `D = diag(0_m, -I_m)`,
/// `t in (1, 4/3)`), real symmetric storage `C`, skew-symmetric `S in so(2m)`, and caller-supplied
/// margin `delta = 7/12 - gamma(S) in [0, 7/12]`, where `gamma(S) = ||P_1 u||^2 / ||u||^2` is the
/// upper-block squared norm fraction of a nonzero complex eigenvector `u` of `S`.
///
/// **Caller premises**: `Ok(audit)` certifies exact division-free `U256` comparisons on the
/// caller-supplied `(m, W, V, delta)`. For `W < V` and `5 * V <= 7 * W`, when
/// `audit.sharp_ceiling_refuted` is `true`, `kyp_sharp_bandwidth_ceiling_exact` (in
/// `proofs/Mhd/Frontiers/SharpKypBandwidthIrrationalSteinCornerCone.lean`) rules out simultaneous
/// KYP feasibility at frequencies `W` and `V` for every `(C, S)` whose eigenvector witness
/// satisfies the theorem's scalar Rayleigh-quotient and `||(rho - 1) J v||` triangle-inequality
/// premises with margin `<= delta`. For `5 * V > 7 * W` (and `5 * V == 7 * W`), finite-frequency
/// KYP feasibility is ruled out separately by the ratio-cap theorem
/// `kyp_all_dim_universal_rms_two_frequency_barrier` (in
/// `proofs/Mhd/Frontiers/UniversalRmsKypCornerPowerLawAndDyadicSteinFrontiers.lean`), which
/// derives `5 * V < 7 * W` from joint feasibility. Returning `false` does not by itself certify
/// feasibility.
pub fn verify_sharp_kyp_bandwidth_ceiling(
    params: SharpKypBandwidthParams,
) -> Result<SharpKypBandwidthAudit, SharpBandwidthIrrationalSteinError> {
    Ok(kernel::verify_sharp_kyp_bandwidth_ceiling(params)?)
}

/// Verify the `kappa`-free positive-diagonal damping refutation condition
/// `4 eta^4 + 4 (c + min_deg) eta^2 <= min_deg`.
///
/// **Caller premises**: Applies to the second-order wave generator `S_H = [[0, I], [-H, 0]]` built
/// from the graph Hamiltonian `H = c I + L_G` (`c >= 0`) on a finite nonempty simple undirected
/// graph `G` (no self-loops) whose vertices all have degree `deg(i) >= min_deg`. When
/// `audit.diagonal_damping_refuted_for_all_kappa` is `true` (which requires `min_deg >= 1` and
/// automatically implies `4 eta^2 < 1`),
/// `diagonal_damping_matrix_lyapunov_implies_kappa_free_floor` (in
/// `proofs/Mhd/Frontiers/SharpKypBandwidthIrrationalSteinCornerCone.lean`) rules out
/// `2 eta P - (S_H^T P + P S_H) > 0` for every positive diagonal metric `P = diag(X, Y) > 0`
/// regardless of condition number `kappa(P)`. Non-diagonal sparse metrics and other generators
/// (such as skew-symmetric `[[0, H], [-H, 0]]`) are not ruled out.
pub fn verify_kappa_free_diagonal_damping(
    params: KappaFreeDiagonalDampingParams,
) -> Result<KappaFreeDiagonalDampingAudit, SharpBandwidthIrrationalSteinError> {
    Ok(kernel::verify_kappa_free_diagonal_damping(params)?)
}

/// Verify commutant-aware edge survival `r^2 (c + deg_i)(c + deg_j) < 1` against the coarser
/// Frobenius criterion `r^2 ((c + deg_max)^2 + deg_max) < 1` for an edge `i ~ j` of
/// `H = c I + L_G = S^2`.
///
/// **Caller premises**: Applies to a simple undirected graph `G` (no self-loops) when `S^T = S`,
/// `S^2 = H`, `H_{ii} = c + deg_i`, `H_{jj} = c + deg_j`, `H_{ij} = -1`, and `Z = a I + E`
/// (`a > 0`) satisfies the commutativity hypothesis `S E = E S` and operator-norm bound
/// `||E||_2 <= a r`. When `audit.commutant_edge_survives` is `true`,
/// `commutant_edge_survival_matrix` guarantees `(H Z)_{ij} < 0`. When `false` (for example on
/// `H = [[3, -1], [-1, 3]], Z = H^{-1}` where `r^2 (c + d_i)(c + d_j) = 1`), edge survival is not
/// certified.
pub fn verify_commutant_edge_survival(
    params: CommutantEdgeSurvivalParams,
) -> Result<CommutantEdgeSurvivalAudit, SharpBandwidthIrrationalSteinError> {
    Ok(kernel::verify_commutant_edge_survival(params)?)
}

/// Verify one strict contraction step `T^T N_next T < N_cur` of a constant-rational-frame `2 x 2`
/// periodic Stein certificate (`N_j = (q_j / s_j) R diag(w_j) R^T`, `T = A_hat / prop_den`).
///
/// **Caller premises**: `Ok(audit)` unconditionally certifies `det(R) != 0` (hence `N_cur, N_next`
/// are strictly SPD) and strict positive definiteness of the cleared residual
/// `prop_den^2 s_next N_cur_hat - s_cur A_hat^T N_next_hat A_hat`, which is algebraically
/// equivalent to `T^T N_next T < N_cur`. Closing a full `p`-step periodic cycle requires using the
/// same rational frame `R = frame_hat / frame_den` on every step and matching the full rational
/// matrix `N_next` of step `j` identically to `N_cur` of step `(j + 1) mod p` (including both
/// diagonal weights `w` and scalar factors `q / s`, as well as the wraparound transition
/// `(p - 1) -> 0`).
pub fn verify_constant_frame_periodic_stein_step(
    params: ConstantFrameSteinStepParams,
) -> Result<ConstantFrameSteinStepAudit, SharpBandwidthIrrationalSteinError> {
    Ok(kernel::verify_constant_frame_periodic_stein_step(params)?)
}

/// Decide the unconditional cubic-exponent rational-frame height refutation
/// `320 * H^6 < lambda^(4k)` (`lambda = (3 + sqrt(5)) / 2`) for the `(2k + 1)`-phase Fibonacci
/// hyperbolic-swap periodic Stein system (`E = [[2, 1], [1, 1]]`).
///
/// **Fixed periodic Stein model**: Applies exclusively to the `(2k + 1)`-phase periodic system
/// with `k` steps of `E = [[2, 1], [1, 1]]`, `k` steps of `E^{-1} = [[1, -1], [-1, 2]]`, and one
/// quarter-turn contraction `F = [[0, 1/2], [-1/2, 0]]`.
///
/// **Caller premises**: Uses the exact Lucas-number bracket `L_{8k} - 1 < lambda^(4k) < L_{8k}`
/// (`k >= 1`), making `320 * H^6 < L_{8k}` algebraically equivalent to the refutation inequality
/// `320 * H^6 < lambda^(4k)` (negating the necessary floor `320 * H^6 > lambda^(4k)`). When
/// `audit.height_unconditionally_refuted` is `true`,
/// `irrational_hyperbolic_swap_stein_cubic_height_floor_unconditional` rules out every
/// factorization `N_k = (1/s) Q D M D Q^T` (integer `Q, M` of entry height `<= H`, `det(M) >= 1`,
/// arbitrary positive real diagonal `D`) specifically for the midpoint matrix `N_k` of an SPD
/// sequence `N_0..N_{2k}` satisfying all `2k + 1` strict periodic Stein contraction steps of the
/// `(E^k, E^{-k}, F)` cycle, including the wraparound step `F^T N_0 F < N_{2k}`.
pub fn verify_irrational_stein_cubic_height_floor(
    params: IrrationalSteinCubicHeightParams,
) -> Result<IrrationalSteinCubicHeightAudit, SharpBandwidthIrrationalSteinError> {
    Ok(kernel::verify_irrational_stein_cubic_height_floor(params)?)
}

/// Verify the finite-slab Combes-Thomas grad-div Yee Hall strip condition
/// `tau <= min(1, eta * h * r / (40 * K))` and exact rational perturbation ceiling
/// `10 (u + u^2) <= 41/160` (`u = K tau / (eta h r)`).
///
/// **Caller premises**: `Ok(audit)` certifies exact division-free `U256` scalar inequalities on
/// the caller-supplied `(eta, h, r, K, tau)`. Connecting `(eta, h, r, K)` to a concrete grad-div
/// stabilized Yee Hall operator `A_+ = A_h - eta grad_h div_h` requires the caller to supply:
/// (i) the positive unweighted coercivity scale `a_0 = alpha + eta Q > 0` with
/// `Re(A_{+,II}) >= a_0 I`,
/// (ii) for a chosen sign `sigma in {+1, -1}`, the diagonal exponential layer-weight operator
/// `W_{sigma tau}` with exact inter-layer ratio
/// `W_{sigma tau}(j) W_{sigma tau}(k)^{-1} = exp(sigma tau (j - k))` across interior normal layers
/// `1 <= j, k <= l - 1`, and
/// (iii) the Combes-Thomas weighted perturbation estimate
/// `||W_{sigma tau} A_{+,II} W_{sigma tau}^{-1} - A_{+,II}||_2 <= 10 (u + u^2) a_0` for
/// `tau <= 1` and `u = K tau / (eta h r)`.
///
/// Under (i)-(iii), `audit.within_canonical_strip_1_40` (or `audit.perturbation_within_41_160`)
/// implies `Re(W_{sigma tau} A_{+,II} W_{sigma tau}^{-1}) >= (119/160) a_0 I` and hence the
/// directional inverse-block bound
/// `||(A_{+,II}^{-1})_{j, k}||_2 <= (160 / (119 a_0)) exp(-sigma tau (j - k))`. In particular,
/// `sigma = +1` (increasing weight) certifies `||(A_{+,II}^{-1})_{l-1, 1}||_2 <= (160 / (119 a_0)) exp(-(l - 2) tau)`,
/// `sigma = -1` (decreasing weight) certifies `||(A_{+,II}^{-1})_{1, l-1}||_2 <= (160 / (119 a_0)) exp(-(l - 2) tau)`,
/// and supplying (iii) for both signs certifies `||(A_{+,II}^{-1})_{j, k}||_2 <= (160 / (119 a_0)) exp(-|j - k| tau)`
/// for all `1 <= j, k <= l - 1`.
pub fn verify_combes_thomas_yee_slab_margin(
    params: CombesThomasYeeSlabParams,
) -> Result<CombesThomasYeeSlabAudit, SharpBandwidthIrrationalSteinError> {
    Ok(kernel::verify_combes_thomas_yee_slab_margin(params)?)
}

#[cfg(test)]
mod tests;
