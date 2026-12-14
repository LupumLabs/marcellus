//! Safe Tier-1 boundary API for mesh-uniform `H^2` Hall-CT mixed-inverse bounds,
//! tightened `336/625` `L^2` nonlinear discriminants, Neumann right-preconditioner
//! bounds, short-rational `X_2` radii polynomials, staged Q64 two-block space-time Schur
//! certificates, and neutral-mode drift budgets.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain
//! errors and sealed receipts borrowing their verified inputs.

use core::fmt;

pub mod builders;
pub mod kernel;

pub use builders::{
    CertifiedQ2Bound, FourierShiftContractSummary, FourierShiftOperator,
    MAX_FOURIER_SHIFT_BLOCK_PRODUCTS, MAX_Q2_BUILDER_GRID_N, ScaledMat3, ShadowBuilderError,
    compute_certified_q2_sinusoidal_upper, compute_certified_q2_upper,
    verify_fourier_shift_contract, verify_ideal_hall_negative_energy_n8_boxed,
};
pub use kernel::{
    AmplificationEnvelope, AugmentedInertiaSummary, AugmentedInertiaTransferParams,
    BlockSchurMajorantParams, ChebyshevNormalResidualParams, DecoupledHighKypParams,
    DecoupledHighKypSummary, DriftHighModeParams, FractionalThetaGateParams, H2MixedInverseParams,
    HallSharpDiscriminantParams, HssRightResidualParams, IDEAL_WITNESS_CELLS, IDEAL_WITNESS_LEN,
    IDEAL_WITNESS_N, IdealNegativeEnergyScratch, IdealNegativeEnergySummary, MAX_COMPARISON_DIM,
    MAX_QUANT_BUDGET_GRID_N, MAX_QUANT_FRACTION_BITS, MAX_RESIDUAL_POWER_STEPS,
    MAX_SHARP_HALL_GRID_N, MidpointEnergyGainParams, NeutralBoundaryMode,
    PreconditionedX2RadiiParams, QuantizationBudgetParams, QuantizationBudgetRegime,
    RadiiQ64Inputs, ShadowCertReject, StagedSchurQ64Inputs, U256, WeightedCommutatorParams,
    WeightedGramRadiiParams, X2RadiiShortParams,
};

/// Typed domain error returned by `hall_h2_shadow_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ShadowCertError {
    /// Positivity, grid-size (`n >= 3`), strict ordering (`delta < 1`, `q_hi < 2^64`), or domain failed.
    Domain,
    /// Fixed-width Q64 encoded-integer bit cap exceeded (see [`RadiiQ64Inputs`] and
    /// [`StagedSchurQ64Inputs`] for per-field limits).
    CapExceeded,
    /// Margin, radii-polynomial self-map, contraction, Schur small-gain, or drift budget failed.
    MarginFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<ShadowCertReject> for ShadowCertError {
    fn from(reason: ShadowCertReject) -> Self {
        match reason {
            ShadowCertReject::Domain => Self::Domain,
            ShadowCertReject::CapExceeded => Self::CapExceeded,
            ShadowCertReject::MarginFailed => Self::MarginFailed,
            ShadowCertReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for ShadowCertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => {
                f.write_str("positivity, grid-size, strict ordering, or domain check failed")
            }
            Self::CapExceeded => f.write_str("fixed-width Q64 input bit cap exceeded"),
            Self::MarginFailed => {
                f.write_str("margin, radii-polynomial, Schur small-gain, or drift budget failed")
            }
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for ShadowCertError {}

/// Sealed receipt binding verified Q64 radii inputs (scalar inequalities only; does not
/// authenticate external matrix/operator premises).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RadiiQ64Receipt<'a> {
    inputs: &'a RadiiQ64Inputs,
}

impl<'a> RadiiQ64Receipt<'a> {
    /// Borrowed verified Q64 radii inputs.
    pub const fn inputs(&self) -> &'a RadiiQ64Inputs {
        self.inputs
    }
}

/// Sealed receipt binding verified staged Q64 two-block space-time Schur inputs and their
/// declared neutral boundary condition mode (scalar inequalities only; does not authenticate
/// external block-frame, coupling, or residual-norm premises).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StagedSchurQ64Receipt<'a> {
    inputs: &'a StagedSchurQ64Inputs,
    neutral_mode: NeutralBoundaryMode,
}

impl<'a> StagedSchurQ64Receipt<'a> {
    /// Borrowed verified staged Q64 Schur inputs.
    pub const fn inputs(&self) -> &'a StagedSchurQ64Inputs {
        self.inputs
    }

    /// Declared neutral-mode boundary condition tag.
    pub const fn neutral_mode(&self) -> NeutralBoundaryMode {
        self.neutral_mode
    }
}

/// Verify the tightened division-free exact `U640` Hall-CT `L^2` discriminant
/// `336 * n^7 * (tau * ||k||_inf * Y)^2 < 625 * gamma^4` (`3 <= n <= MAX_SHARP_HALL_GRID_N`).
///
/// **Normalization and caller premises**: For the periodic unit-torus (`[0, 1]^3`, `h = 1 / n`)
/// face-flux implicit-midpoint equation
/// `F(m) = m - B^- + (tau / 2) * (eta * Delta_h m + Q(m, m)) = 0` on `V = ker(D_2)` equipped
/// with the discrete Hodge / energy norm `||u||_W = sqrt(n) * ||u||_2`, this check certifies
/// `2 * tau * C_Q * Y = tau * M_new * Y < gamma^2` where
/// `M_new = 2 * C_Q = (4 * sqrt(21) / 25) * ||k||_inf * n^(7/2)`
/// (`M_new^2 = (336 / 625) * ||k||_inf^2 * n^7`) is the symmetric Hessian constant for
/// the staggered Hall-CT stencil `K = C^-`, `U = T_+ K / 4`, `W_n = T_+ T_- F_+ / 32`
/// (`||Q(w, w)||_W <= C_Q ||w||_W^2` and
/// `||Q(u, u) - Q(v, v)||_W <= C_Q (||u||_W + ||v||_W) ||u - v||_W` on `V`, giving midpoint radii
/// polynomial `Y + (tau * M_new / 4) r^2 <= gamma r`). Concluding a unique root in a contraction
/// ball in `V` requires independently verifying `m in V`, `F(V) subseteq V`, that `params.n`
/// matches the actual periodic unit-torus mesh side length, that `params.tau_k_num / params.tau_k_den`
/// is an exact or upward-rounded upper bound on `tau * ||k||_inf` for that same model and timestep,
/// `gamma <= sigma_{min, W}(DF(m)|_V)`, `||F(m)||_W <= Y` in `||.||_W`, and (for any stencil
/// other than that periodic staggered Hall-CT discretization) that `Q: V x V -> V` is bilinear (or that the
/// centered Newton remainder `R_m(w) = F(m + w) - F(m) - DF(m) w` at that same `m` satisfies
/// `||R_m(w)||_W <= (tau * M_new / 4) ||w||_W^2` and
/// `||R_m(u) - R_m(v)||_W <= (tau * M_new / 4) (||u||_W + ||v||_W) ||u - v||_W` on `V`) with
/// `C_Q <= M_new / 2` in `||.||_W`.
pub fn verify_hall_discriminant_336_625(
    params: HallSharpDiscriminantParams,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_hall_discriminant_336_625(params)?)
}

/// Verify the mesh-uniform mixed-norm inverse bound
/// `2 + (1 + 2 * t * D + t^2 * C^2 / s) / gamma <= S_2` in exact `U512`.
///
/// **Caller premises**: Conditionally certifies `||(I + s Delta_h) (A|_V)^{-1}||_{2 -> 2} <= S_2`
/// for `A = I + s Delta_h + t (J_b + L_v)` mapping `V = ker(D_2)` into itself (`A(V) subseteq V`)
/// with `Delta_h >= 0` symmetric positive semidefinite satisfying `||nabla_h w||_2^2 <= <w, Delta_h w>`
/// for every `w in V`, `s = tau * eta / 2 > 0`, `t = tau / 2 >= 0`, externally verified Euclidean
/// singular margin `gamma <= sigma_{min, 2}(A|_V)` (which coincides with the Hodge singular margin
/// `sigma_{min, W}(A|_V)` whenever `||.||_W` is a scalar multiple of `||.||_2`, such as isotropic
/// periodic grids), and discrete `Delta_h`-tested commutator bounds `C, D` satisfying
/// `|<Delta_h w, (J_b + L_v) w>| <= C ||nabla_h w||_2 ||Delta_h w||_2 + D ||w||_2 ||Delta_h w||_2`
/// for every `w in V`.
pub fn verify_h2_mixed_inverse_envelope(
    params: H2MixedInverseParams,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_h2_mixed_inverse_envelope(params)?)
}

/// Verify the Neumann right-preconditioner bound `delta < 1` and
/// `beta <= S_2 * (1 - delta)` in exact `U512`.
///
/// **Caller premises**: Conditionally certifies two-sided invertibility of `A` and
/// `||P A^{-1}|| <= S_2` given that `A` and `M` are linear endomorphisms on the same
/// finite-dimensional space (or bounded linear operators on a Banach space with `A` independently
/// certified injective), together with externally verified `||P M|| <= beta` and
/// `||I - A M|| <= delta < 1` in a consistent submultiplicative operator norm.
pub fn verify_neumann_right_preconditioner(
    beta_num: u64,
    beta_den: u64,
    delta_num: u64,
    delta_den: u64,
    s2_num: u64,
    s2_den: u64,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_neumann_right_preconditioner(
        beta_num, beta_den, delta_num, delta_den, s2_num, s2_den,
    )?)
}

/// Verify the short-rational `X_2` radii discriminant
/// `4 * t * q_2 * S_2^2 * Y < 1` in exact `U512` (`y_den: u128`, resolving `Y ~ 10^-24` without
/// Q64 underflow).
///
/// **Caller premises**: Conditionally certifies a unique root in an `X_2` contraction ball for
/// `F(m) = m - B^- + t * (eta Delta_h m + Q(m, m)) = 0` on `V = ker(D_2)` (`t = tau / 2 > 0`,
/// `||w||_{X_2} = ||(I + s Delta_h) w||_2`) where `Q: V x V -> V` is **bilinear** (so the centered
/// Newton remainder `F(m + w) - F(m) - DF(m) w` equals `t * Q(w, w)` identically) and the caller
/// independently verifies:
/// - `||(I + s Delta_h) (A|_V)^{-1}||_{2 -> 2} <= S_2` for **`A = DF(m)|_V` at the same midpoint
///   `m`** used to evaluate `||F(m)||_2 <= Y` (eliminating any `I - A^{-1} DF(m)` defect term),
/// - `||Q(w, w)||_2 <= q_2 ||w||_{X_2}^2` and
///   `||Q(u, u) - Q(v, v)||_2 <= q_2 (||u||_{X_2} + ||v||_{X_2}) ||u - v||_{X_2}` for increments
///   `u, v, w in V` in the same norm scaling, and
/// - `V`-invariance of `F` and `m in V`.
pub fn verify_x2_radii_short_rational(params: X2RadiiShortParams) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_x2_radii_short_rational(params)?)
}

/// Verify the division-free Q64 (`D = 2^64`) radii self-map and contraction
/// inequalities in `U256` (`241`-bit cap), returning a sealed [`RadiiQ64Receipt`].
///
/// **Q64 decoding and caller premises**: Each little-endian `U256` integer field decodes to a
/// real value divided by `2^64`: `B = b / 2^64`, `E = e / 2^64`, `C = c / 2^64`, `R = r / 2^64`.
/// This function checks only the cleared integer inequalities equivalent to
/// `B * E + B * C * R^2 <= R` and `2 * B * C * R < 1`. Concluding a unique root `u_0 + w` with
/// `||w|| <= R` in a complete space requires independently verifying, in one consistent norm,
/// `B >= ||DF(u_0)^{-1}||`, `E >= ||F(u_0)||`, and for the centered increment remainder
/// `Q(w) = F(u_0 + w) - F(u_0) - DF(u_0) w`, both `||Q(w)|| <= C ||w||^2` and
/// `||Q(u) - Q(v)|| <= C (||u|| + ||v||) ||u - v||` for all increments `||u||, ||v|| <= R` (a
/// diagonal-only bound is insufficient in general block max norms).
pub fn verify_radii_q64(inputs: &RadiiQ64Inputs) -> Result<RadiiQ64Receipt<'_>, ShadowCertError> {
    kernel::verify_radii_q64(inputs)?;
    Ok(RadiiQ64Receipt { inputs })
}

/// Verify the staged Q64 two-block space-time Schur certificate in exact
/// `U512` (enforcing strict positivity `b_r > 0, b_h > 0, b_total > 0`), returning a sealed
/// [`StagedSchurQ64Receipt`].
///
/// **Q64 decoding and caller premises**: Each little-endian `U256` integer field decodes to a
/// real value divided by `2^64`: `B_r = b_r / 2^64`, `B_h = b_h / 2^64`, `C_12 = c_12 / 2^64`,
/// `C_21 = c_21 / 2^64`, `q = q_hi / 2^64`, and `B_total = b_total / 2^64`. This function checks
/// only the cleared integer inequalities equivalent to `q < 1`, `B_r * B_h * C_12 * C_21 <= q`,
/// and `max((B_r + B_r C_12 B_h) / (1 - q), (B_h + B_h C_21 B_r) / (1 - q)) <= B_total`.
/// Concluding invertibility of a `2 x 2` bounded block operator
/// `L = [[L_11, L_12], [L_21, L_22]]` on Banach block spaces `X_1 x X_2` (for example,
/// finite-dimensional blocks) and `||L^{-1}||_{max -> max} <= B_total` in the product max norm
/// `max(||x_1||_1, ||x_2||_2)` requires independently verifying boundedly invertible diagonal
/// blocks `B_r >= ||L_11^{-1}||_{1 -> 1}`, `B_h >= ||L_22^{-1}||_{2 -> 2}`, and **original
/// (unpreconditioned)** off-diagonal operator bounds `C_12 >= ||L_12||_{2 -> 1}` and
/// `C_21 >= ||L_21||_{1 -> 2}` in those same block norms, plus consistent frames and boundary
/// conditions. The `neutral_mode` field is recorded on the receipt as caller-declared metadata
/// and is not inferred from `b_r`.
pub fn verify_staged_schur_q64(
    inputs: &StagedSchurQ64Inputs,
    neutral_mode: NeutralBoundaryMode,
) -> Result<StagedSchurQ64Receipt<'_>, ShadowCertError> {
    kernel::verify_staged_schur_q64(inputs)?;
    Ok(StagedSchurQ64Receipt {
        inputs,
        neutral_mode,
    })
}

/// Verify the neutral-mode space-time drift budget (`steps * eps <= 2 * R_0` under
/// [`NeutralBoundaryMode::CenteredPhase`], or `steps * eps <= R_0` under
/// [`NeutralBoundaryMode::FixedInitial`]) in exact `U512`.
///
/// **Caller premises**: For a 1D neutral difference chain `z_{j+1} - z_j = f_j` (`0 <= j < steps`)
/// with externally verified per-step defect `|f_j| <= defect_num / defect_den`, `CenteredPhase`
/// (`z_0 + z_M = 0`) certifies `max_j |z_j| <= (M / 2) * eps <= budget` and `FixedInitial`
/// (`z_0 = 0`) certifies `max_j |z_j| <= M * eps <= budget`.
pub fn verify_neutral_drift_budget(
    steps: u64,
    defect_num: u64,
    defect_den: u64,
    budget_num: u64,
    budget_den: u64,
    mode: NeutralBoundaryMode,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_neutral_drift_budget(
        steps, defect_num, defect_den, budget_num, budget_den, mode,
    )?)
}

/// Verify the block-Schur radii scalar inequality `4 * t * q * beta^2 * Y < (1 - delta)^2`
/// (`0 <= delta < 1`) division-free in exact `U640`.
///
/// **Caller premises**: Verifies only the scalar inequality. Concluding a unique root in a
/// contraction ball in `V` requires independently verifying `m in V`, `F(V) subseteq V`,
/// `A = DF(m)|_V` at that same midpoint `m`, `A(V) subseteq V`, `M(V) subseteq V`,
/// a self-adjoint positive-definite endomorphism `P = P^* > 0` on `V`,
/// `beta >= ||P M|_V||_2`, `delta >= ||I_V - A M|_V||_2`, centered remainder bounds
/// `||R_m(w)|| <= t q ||P w||^2` and `||R_m(u) - R_m(v)|| <= t q (||P u|| + ||P v||) ||P(u - v)||`,
/// and `Y >= ||F(m)||`, all measured in the **same base norm** on `V`: either the discrete Hodge
/// norm `||u_flux||_W = sqrt(n) * ||u_flux||_2` on face-integrated flux entries, or equivalently
/// the volume-weighted `L^2` norm `||u_field||_{2,h} = n^(-3/2) * ||u_field||_2` after dividing
/// face-integrated entries by face area `h^2 = n^(-2)` (`u_field = n^2 u_flux`), with `||P w||`
/// induced by that same base norm.
pub fn verify_preconditioned_x2_radii_gate(
    params: PreconditionedX2RadiiParams,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_preconditioned_x2_radii_gate(params)?)
}

/// Verify the weighted-commutator scalar inequality `(1 + ell * S_2)^2 <= S_2^2 * (1 - eps)`
/// (`0 <= eps < 1`) division-free in exact `U512`.
///
/// **Caller premises**: Verifies only the scalar inequality; concluding `||P A^-1|_V||_2 <= S_2`
/// requires independently verifying `A = P + t (J + L)` on invariant `V`, SPD `P = P^* > 0`,
/// skew-adjoint `J = -J^*` on `V`, `|t <w, [P, J] w>| <= eps ||P w||^2`, and `||t L w|| <= ell ||P w||`.
pub fn verify_weighted_commutator_mixed_inverse(
    params: WeightedCommutatorParams,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_weighted_commutator_mixed_inverse(params)?)
}

/// Verify the weighted-commutator radii scalar inequality `4 * t * q * Y < sigma_B^2` division-free in `U512`.
///
/// **Caller premises**: Verifies only the scalar inequality. Concluding a unique root in a
/// contraction ball in `V` requires independently verifying `m in V`, `F(V) subseteq V`,
/// `A = DF(m)|_V` at that same midpoint `m`, `A(V) subseteq V`, an invertible (e.g. SPD
/// `P = P^* > 0`) endomorphism `P` on `V` satisfying the actual Gram bound
/// `(A P^-1)^* (A P^-1)|_V >= sigma_B^2 I_V` (equivalently `P^-1 A^* A P^-1|_V >= sigma_B^2 I_V`
/// when `P = P^* > 0`), centered remainder bounds
/// `||R_m(w)|| <= t q ||P w||^2` and `||R_m(u) - R_m(v)|| <= t q (||P u|| + ||P v||) ||P(u - v)||`,
/// and `Y >= ||F(m)||`, all measured in the **same base norm** on `V`: either the discrete Hodge
/// norm `||u_flux||_W = sqrt(n) * ||u_flux||_2` on face-integrated flux entries, or equivalently
/// the volume-weighted `L^2` norm `||u_field||_{2,h} = n^(-3/2) * ||u_field||_2` after dividing
/// face-integrated entries by face area `h^2 = n^(-2)` (`u_field = n^2 u_flux`), with `||P w||`
/// induced by that same base norm.
pub fn verify_weighted_gram_radii_gate(
    params: WeightedGramRadiiParams,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_weighted_gram_radii_gate(params)?)
}

/// Verify the `2 x 2` block-Schur mixed-inverse majorant scalar inequality
/// `||M||_2 <= S_2` division-free in exact `U512`.
///
/// **Caller premises**: Verifies only the scalar `2 x 2` Sylvester inequality; concluding
/// `||B^-1||_2 <= S_2` requires independently verifying an orthogonal block split `V = V_L +_perp V_H`,
/// invertibility of `B_HH` (`H = B_HH^-1`) and the Schur complement `T = B_LL - B_LH H B_HL`,
/// and the four operator-norm bounds `a, b_0, c_0, h_0` (see [`BlockSchurMajorantParams`]).
pub fn verify_block_schur_mixed_inverse_majorant(
    params: BlockSchurMajorantParams,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_block_schur_mixed_inverse_majorant(params)?)
}

/// Verify the triangular M-matrix comparison witness certifying the **induced infinity norm**
/// `||T^-1||_inf <= D * max(x) / rhs_scale` division-free in exact `U256` (not spectral norm
/// `||T^-1||_2`), where `D > 0` is the caller's common denominator for `t_abs_row_major`.
///
/// **Scaling premise**: When encoding a rational matrix `T` with common denominator `D > 0`,
/// callers must supply diagonal lower bounds `t_abs[i, i] <= D * |T_ii|` and off-diagonal upper
/// bounds `t_abs[i, j] >= D * |T_ij|` (`i != j`); the returned `max(x)` then certifies
/// `||T^-1||_inf <= D * max(x) / rhs_scale` (with `D = 1` for unscaled integer entries).
/// To obtain a spectral-norm bound for [`verify_block_schur_mixed_inverse_majorant`], certify both
/// `||T^-1||_inf` (on `T`) and `||T^-1||_1` (on `T^T`) and combine via
/// `||T^-1||_2 <= sqrt(||T^-1||_1 * ||T^-1||_inf)`.
pub fn verify_triangular_m_matrix_comparison(
    dim: usize,
    t_abs_row_major: &[u64],
    x: &[u64],
    rhs_scale: u128,
) -> Result<u64, ShadowCertError> {
    Ok(kernel::verify_triangular_m_matrix_comparison(
        dim,
        t_abs_row_major,
        x,
        rhs_scale,
    )?)
}

/// Verify the two-weight block-Schur spectral contraction `R * C <= delta^2 < 1`
/// division-free in exact `U256`.
#[allow(clippy::too_many_arguments)]
pub fn verify_two_weight_block_schur(
    dim: usize,
    r_mat_row_major: &[u64],
    u: &[u64],
    v: &[u64],
    row_bound: u64,
    col_bound: u64,
    scale: u64,
    delta_num: u64,
    delta_den: u64,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_two_weight_block_schur(
        dim,
        r_mat_row_major,
        u,
        v,
        row_bound,
        col_bound,
        scale,
        delta_num,
        delta_den,
    )?)
}

/// Verify the fractional `theta = 7/4` upper-bound envelope comparison
/// `q_{7/4}^4 * S_2^* < q_2^4 * S_2` division-free in exact `U640` (compares the chosen radii
/// upper-bound envelopes, not sharp operator norms).
pub fn verify_fractional_theta_7_over_4_gate(
    params: FractionalThetaGateParams,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_fractional_theta_7_over_4_gate(params)?)
}

/// Verify the skew-independent midpoint/endpoint space-time energy gains in `U512`
/// for the forced recurrence `(e_j - e_{j-1}) + Z_j (e_j + e_{j-1}) / 2 = d_j` with `e_0 = 0`,
/// `Sym(G Z_j) >= p_0 G`, and `g_min I <= G <= g_max I`.
pub fn verify_midpoint_energy_gain(
    params: MidpointEnergyGainParams,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_midpoint_energy_gain(params)?)
}

/// Verify the exact HSS right-residual bound `((alpha + L)/(alpha + mu)) * q_alpha^steps <= delta`.
///
/// **Caller premises**: Applies as an absolute bound `||I - A M_k||_2 <= delta` for exact HSS
/// iterations started from the zero approximate inverse (`M_0 = 0`, where `||I - A M_0||_2 = 1`).
/// For a warm start `M_0 != 0`, multiply the certified contraction factor by `||I - A M_0||_2`.
pub fn verify_hss_right_residual_bound(
    params: HssRightResidualParams,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_hss_right_residual_bound(params)?)
}

/// Verify the exact Chebyshev normal-equation bound `2 * ((L_A - gamma)/(L_A + gamma))^steps <= delta`.
///
/// **Caller premises**: Applies as an absolute bound `||I - A M_k||_2 <= delta` for exact
/// Chebyshev normal-equation iterations configured with the squared spectral interval
/// `[gamma^2, L_A^2]` (at the same scale as `A_V A_V^*`) and started from the zero approximate
/// inverse (`M_0 = 0`, where `||I - A M_0||_2 = 1`). When `L_A == gamma`, this requires the
/// corresponding exact scalar inverse step `M_1 = gamma^{-2} A_V^*`. For a warm start `M_0 != 0`,
/// multiply the certified contraction factor by `||I - A M_0||_2`.
pub fn verify_chebyshev_normal_residual_bound(
    params: ChebyshevNormalResidualParams,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_chebyshev_normal_residual_bound(params)?)
}

/// Verify the factored augmented-inertia amplified residual transfer in exact
/// division-free `U512`: certifies `epsilon = amp(beta) * rho < min(sigma, 1)` and
/// `1 / (sigma - epsilon) < s2_cap` using either the triangle `(1 + beta)^2` envelope or the sharp
/// sharp universal rational congruence bound `beta^2 + 2`.
///
/// **Caller premises**: Certifies only the scalar amplified Weyl perturbation inequalities.
/// Concluding `sigma_min(A P^-1) > sigma - epsilon` and `||P A_V^-1||_2 < s2_cap` additionally
/// requires an independently certified `4d x 4d` factored lift `F` with exact inertia `(2d, 2d, 0)`,
/// ordinary residual norm `||K_sigma - F||_2 <= rho`, and off-diagonal congruence bound `beta = max(a r, c u)`.
pub fn verify_factored_augmented_inertia_transfer(
    params: AugmentedInertiaTransferParams,
) -> Result<AugmentedInertiaSummary, ShadowCertError> {
    Ok(kernel::verify_factored_augmented_inertia_transfer(params)?)
}

/// Verify the exact staggered-drift first-gradient high-mode absorption (`8 s lam > 93 t G`)
/// and full-operator coercivity (`s - t B / sqrt_lam_lo - (93/8) t G / lam >= a_min`) in `U512`.
///
/// **Caller premises**: Certifies the scalar absorption inequalities on `sqrt_lam_lo <= sqrt(lam)`.
/// Concluding projected high-mode coercivity requires the periodic staggered Hall-CT
/// operator on `V = ker(D_2)` with independently verified first-gradient drift bound `G` and
/// magnetic field bound `B`.
pub fn verify_staggered_drift_high_mode_absorption(
    params: DriftHighModeParams,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_staggered_drift_high_mode_absorption(params)?)
}

/// Verify the decoupled high-block KYP strict completed-square margin
/// `4 alpha c - c^2 / kappa^2 - 1 >= mu_min` in exact division-free `U512`, reporting whether
/// `c == 2 alpha kappa^2` (exact optimal decoupled storage).
///
/// **Caller premises**: Certifies the scalar KYP completed-square margin for the projected high
/// block given externally verified coercivity `alpha` (`Re<P a, (P + H) a> >= 2 alpha ||P a||^2`).
/// Does not certify low-mode storage or low/high cross-coupling bounds.
pub fn verify_decoupled_high_kyp_margin(
    params: DecoupledHighKypParams,
) -> Result<DecoupledHighKypSummary, ShadowCertError> {
    Ok(kernel::verify_decoupled_high_kyp_margin(params)?)
}

/// Verify the safe coefficient-quantization bit budget (`48 n 2^(-b) <= eps_q` for
/// resistive `s = 1/64`, or `3 * 2^(-b - 1) n^(7/2) <= eps_q` for ideal `s = 0`) in `U512`.
pub fn verify_quantization_envelope_budget(
    params: QuantizationBudgetParams,
) -> Result<(), ShadowCertError> {
    Ok(kernel::verify_quantization_envelope_budget(params)?)
}

#[cfg(test)]
mod tests;
