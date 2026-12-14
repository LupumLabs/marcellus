//! Safe Tier-1 boundary API for these verification frontiers, and:
//! - Collocated SBP 4/2 factorization, strong no-slip cokernel dimension, pressure stabilization
//!   sign/spectral checks, all-ratio MAC inf-sup bounds, and stretched-grid hybrid transfer
//!   distortion and universal nonnegative impossibility audits.
//! - All-blend, all-range 2T shock two-slab + ion-entropy trapping extended to `s <= 5/4`, sharp
//!   subcritical breakdown classification across `63/50` and the polynomial flat-ceiling threshold
//!   `s_0` (sampled at `631/500` and `101/80`), collapse-zone high-Mach cutoffs, and transonic
//!   escape-face verification.
//! - Exact-integer width-4 minimax-wall and sub-11 solenoidal splines, universal wall-jet minimax
//!   optimality, single-piece `C^2`-flux nodal degree-`<= 10` (flux degree `<= 9`) obstruction
//!   `> 342/25`, and elementary degree-free bulk floor `>= 585/64`.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain errors and
//! sealed receipts borrowing verified slices where applicable.

use core::fmt;

pub mod kernel;

pub use kernel::{
    CollapseHighMachParams, CollapseHighMachVerdict, ContinuitySign, ElementaryBulkFloorSummary,
    ExtremalSplineEval1D, ExtremalSplineKind, HybridCertReject, MAX_C2_FLOOR_DEN,
    MAX_C2_FLOOR_NUM_ABS, MAX_EXTREMAL_SPLINE_DEN, MAX_SBP_FACTOR_INTERVALS, MAX_SHOCK_RATIO_DEN,
    MAX_STRETCHED_CELLS, MAX_STRETCHED_WIDTH, MAX_WALL_JET_DEN, MAX_WALL_JET_NUM_ABS,
    PressureStabilizationParams, Sbp42FactorSummary, SinglePieceC2FloorWitness,
    SinglePieceC2WitnessPoint, StiffnessDiffOrder, StretchedTransferAudit, SubcriticalTrapRegime,
    TransonicEscapeExitParams, TwoSlabTrapParams, TwoSlabTrapSummary, WallJetMinimaxSummary,
};

/// Typed domain error returned by `hybrid_sbp_spline_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum HybridCertError {
    /// Positivity, grid-size, denominator, or parameter range precondition failed.
    Domain,
    /// Required operator sign or stiffness difference ordering would inject spurious energy.
    SignViolation,
    /// Exact dominance, partition-of-unity, spectral, or trapping margin failed.
    MarginFailed,
    /// Exact histopolation divergence, universal wall-jet, or matrix factorization identity failed.
    IdentityFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<HybridCertReject> for HybridCertError {
    fn from(reason: HybridCertReject) -> Self {
        match reason {
            HybridCertReject::Domain => Self::Domain,
            HybridCertReject::SignViolation => Self::SignViolation,
            HybridCertReject::MarginFailed => Self::MarginFailed,
            HybridCertReject::IdentityFailed => Self::IdentityFailed,
            HybridCertReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for HybridCertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, grid-size, or parameter range check failed"),
            Self::SignViolation => f.write_str(
                "pressure-stabilization sign or stiffness ordering violates dissipation",
            ),
            Self::MarginFailed => {
                f.write_str("dominance, spectral, trapping, or spline margin check failed")
            }
            Self::IdentityFailed => f.write_str(
                "exact factorization, quadrature, wall-jet, or histopolation check failed",
            ),
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for HybridCertError {}

/// Sealed receipt binding a verified 1D stretched cell-width array to its exact /
/// transfer audit.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StretchedTransferReceipt<'a> {
    widths: &'a [u64],
    audit: StretchedTransferAudit,
}

impl<'a> StretchedTransferReceipt<'a> {
    /// Verified positive integer cell widths bound to this receipt.
    pub const fn widths(&self) -> &'a [u64] {
        self.widths
    }

    /// Exact stretched-grid quadrature, shear-distortion, and impossibility audit summary.
    pub const fn audit(&self) -> StretchedTransferAudit {
        self.audit
    }
}

/// Verify the 1D SBP 4/2 factorization `F v = A (T v)` on `v_0 = v_n = 0` (`8 <= n <= 64`)
/// with exact row (`>= 3/4`) and column (`>= 1/5`) diagonal dominance.
///
/// **3D cokernel premises**: The 1D factorization check is unconditional for `8 <= n <= 64`. In
/// the returned summary, `slip_cokernel_dim` (`8`) applies to any 3D tensor-product box with at
/// least `8` intervals per axis, whereas `strong_noslip_cube_cokernel_dim` (`12*n + 4`) assumes an
/// equal-interval `n x n x n` cube (`n_x = n_y = n_z = n`; unequal `n_x x n_y x n_z` boxes have
/// strong no-slip cokernel dimension `4*(n_x + n_y + n_z) + 4`).
pub fn verify_sbp_42_factorization_contract(
    n: usize,
) -> Result<Sbp42FactorSummary, HybridCertError> {
    Ok(kernel::verify_sbp_42_factorization_contract(n)?)
}

/// Verify the pressure-stabilization dissipation sign (`B u + W_p^{-1} K p = 0` with
/// `K = sum_j tau * h_j^2 * (W_trans_j (x) R_{N, j}) >= 0` built from the narrow-minus-wide
/// boundary-completed 2/1 remainder `R_{N, j} = A_{n, j} - G_j^T W_{int, j} G_j >= 0`), the
/// uniform 2/1 stabilized Schur spectral bracket `[min(tau, 2 / (L_max^2 + 4)), 1 + 12 * tau]`
/// on the mean-zero pressure subspace (`<p, 1>_{W_p} = 0`), and that a caller-claimed certified
/// lower bound `beta_lo = mac_beta_lower_num / mac_beta_lower_den` on mean-zero pressures is
/// guaranteed by the all-ratio MAC free-slip inf-sup theorem `beta_MAC >= (1 + L_max^2)^{-1/2}`
/// (`beta_lo <= (1 + L_max^2)^{-1/2} <= beta_MAC`) in exact `U512`.
///
/// **Caller premises**: Certifies the algebraic sign constraints and scalar spectral inequalities.
/// Both spectral bounds apply strictly on the mean-zero pressure subspace (`<p, 1>_{W_p} = 0`;
/// constant pressures lie in the nullspace with eigenvalue `0`). Applying the stabilized 2/1 Schur
/// bracket requires directionwise uniform rectangular boxes with axis spacings `h_j`, free-slip
/// nearest-neighbor velocity norm, and the directionwise `tau * h_j^2`-scaled tensor penalty `K`
/// above (an unscaled remainder `R_N` omits the `tau * h_j^2` factor and has eigenvalues growing
/// as `O(h^{-2})`). Applying the all-ratio MAC lower bound requires impermeable free-slip
/// boundaries and the native staggered full norm (the actual MAC inf-sup constant `beta_MAC` can
/// be strictly larger than `(1 + L_max^2)^{-1/2}`, e.g. `sqrt(8/9) > sqrt(1/2)` on a `2 x 2 x 2`
/// unit box).
pub fn verify_pressure_stabilization_and_mac_contract(
    params: PressureStabilizationParams,
) -> Result<(), HybridCertError> {
    Ok(kernel::verify_pressure_stabilization_and_mac_contract(
        params,
    )?)
}

/// Audit a 1D stretched cell-width array (`3 <= len <= 64`, positive widths `<= 2^24`) for
/// H2b's 2/1 stretched SBP dual-width quadrature and per-cell volume-weighted adjoint conservation,
/// the exact interior shear-derivative range
/// `D(I_vol x)_i = (h_{i-2} + h_{i-1} + h_i + h_{i+1}) / (2 * (h_{i-1} + h_i))`, and the
/// nonnegative-transfer impossibility criteria (each requiring constant reproduction `I(1) = 1`
/// and interior affine exactness `(I c)_i = x_i` for `1 <= i <= n - 1`).
pub fn verify_stretched_hybrid_transfer_contract<'a>(
    widths: &'a [u64],
) -> Result<StretchedTransferReceipt<'a>, HybridCertError> {
    let audit = kernel::verify_stretched_hybrid_transfer_contract(widths)?;
    Ok(StretchedTransferReceipt { widths, audit })
}

/// Verify all five uniform cubed-rational inequalities of the all-blend, all-range 2T shock
/// two-slab + ion-entropy trapping theorem across `1 < s <= s_max`, `0 < a <= 1`, `lambda > 0`,
/// and `0 < A <= a_mat` (certifying both the `s <= 6/5` and the extension `s <= 5/4`).
///
/// **Caller premises**: Certifies the exact algebraic trapping-box state and face-sign margins.
/// Concluding whole-line existence of a positive smooth 2T profile additionally invokes the
/// Schauder-Tychonoff fixed-point and translated-limit reservoir-selection theorem for the
/// single-group Helmholtz closure with smooth positive coefficients satisfying `kappa nu = A T / u^2`.
pub fn verify_two_slab_entropy_trap(
    params: TwoSlabTrapParams,
) -> Result<TwoSlabTrapSummary, HybridCertError> {
    Ok(kernel::verify_two_slab_entropy_trap(params)?)
}

/// Classify a rational shock strength `s = s_num / s_den > 1` and positive transport-product
/// coupling `A = a_mat_num / a_mat_den` (`kappa * nu = A * T / u^2`, e.g. `5/2` weak Spitzer or
/// `1` canonical) under the subcritical two-slab + ion-entropy barrier dichotomy:
/// - `1 < s <= 5/4` with `A <= 5/2`: uniformly trapped (`CertifiedAllBlendAllRangeTrapped`),
/// - `63/50 <= s < s_0` with `A >= 1` (covering both canonical `A = 1` and weak Spitzer `A = 5/2`):
///   exchange-vs-sonic disjoint (`ExchangeVsSonicDisjointCertified`),
/// - `s_0 <= s < 19/15` (material-independent, where `s_0` solves
///   `2048 (s + 3)^5 (9 - 5 s)^3 = (5 s + 3)^8` near `1.261221`, e.g. `631/500` and `101/80`):
///   flat-ceiling sonic collapse at `u_+` (`FlatEntropyCeilingSonicCollapse`),
/// - `s >= 19/15` (material-independent): `DownstreamSonicOrSupercritical` (`s == 19/15` has a
///   sonic downstream reservoir `D(u_+, I_+) == 0`; strict `s > 19/15` forces a finite interior
///   sonic crossing),
/// - otherwise: `UnclassifiedByFixedThresholds` (a caller-supplied box passed to
///   [`verify_two_slab_entropy_trap`] may still certify trapping).
///
/// Requires `1 <= s_den < s_num <= MAX_SHOCK_RATIO_DEN` and
/// `1 <= a_mat_num, a_mat_den <= MAX_SHOCK_RATIO_DEN`.
pub fn classify_subcritical_two_slab_regime(
    s_num: u64,
    s_den: u64,
    a_mat_num: u64,
    a_mat_den: u64,
) -> Result<SubcriticalTrapRegime, HybridCertError> {
    Ok(kernel::classify_subcritical_two_slab_regime(
        s_num, s_den, a_mat_num, a_mat_den,
    )?)
}

/// Evaluate the long-range (`s >= 6`, `lambda >= 1/3`, weak collapse zone `67 * a <= 3`)
/// and short-range (`s >= 6`, `lambda <= a^{5/2} / 2^50`) high-Mach exclusion cutoffs in `U512`.
///
/// **Caller premises**: Certifies exact membership in the exclusion parameter domains;
/// nonexistence of positive smooth profiles applies to the single-group Helmholtz 2T shock model
/// under weak (`A = 5/2`) or canonical (`A = 1`, short-range) material normalizations.
pub fn verify_collapse_high_mach_exclusion(
    params: CollapseHighMachParams,
) -> Result<CollapseHighMachVerdict, HybridCertError> {
    Ok(kernel::verify_collapse_high_mach_exclusion(params)?)
}

/// Verify the downstream escape-face trapping inequalities at `u = 3/4` (`s = 3/2`):
/// `T_exit < 39/160`, `Q_exit < 0`, and `Q_exit + P_exit < 0`.
///
/// **Caller premises**: Certifies only the exit-face scalar inequalities at `u = 3/4`. Excluding
/// downstream reservoir matching of a transonic germ additionally requires certifying enclosure
/// of the trajectory from the sonic point to `u = 3/4` (e.g., vithe 512 rational slope boxes)
/// and `0 < sqrt(a) * lambda <= 1`.
pub fn verify_transonic_escape_exit(
    params: TransonicEscapeExitParams,
) -> Result<(), HybridCertError> {
    Ok(kernel::verify_transonic_escape_exit(params)?)
}

/// Evaluate an exact-integer width-4 cardinal solenoidal spline (`B9DyadicMinimax5`,
/// `B9DyadicMinimax7`, `B9TunedMinimax5`, `B11Minimax5`, `B15Minimax5`, or `C2FluxDeg13`) at
/// rational `t = t_num / t_den in [0, 1]` (`1 <= t_den <= 32`) on `cell` of an `n_cells`-cell axis
/// (`n_cells >= 3`).
///
/// **Uniform-spacing premise**: Derivatives are with respect to reference cell coordinate `t`;
/// physical `C^2` nodal (or `C^2` flux for `C2FluxDeg13`) seam continuity holds on uniform axes.
pub fn eval_1d_extremal_spline_exact(
    kind: ExtremalSplineKind,
    cell: usize,
    n_cells: usize,
    t_num: u64,
    t_den: u64,
) -> Result<ExtremalSplineEval1D, HybridCertError> {
    Ok(kernel::eval_1d_extremal_spline_exact(
        kind, cell, n_cells, t_num, t_den,
    )?)
}

/// Verify the exact wall-jet minimax bounds at `t = 0` for any width-4 `C^2` quadratic wall
/// mask parameterized by bounded rational jets `p_0 = P(0) = p0_num / p0_den` and
/// `p_1 = P'(0) = p1_num / p1_den`, identifying `(p_0, p_1) = (0, 1/4)` (the quintic wall
/// `P(t) = t/4`) as the unique simultaneous minimax optimum.
///
/// Requires `|p0_num|, |p1_num| <= MAX_WALL_JET_NUM_ABS` (`1_000_000`) and
/// `1 <= p0_den, p1_den <= MAX_WALL_JET_DEN` (`1_000_000`); inputs outside these inclusive bounds
/// fail closed with [`HybridCertError::Domain`].
pub fn verify_wall_jet_minimax_contract(
    p0_num: i64,
    p0_den: u64,
    p1_num: i64,
    p1_den: u64,
) -> Result<WallJetMinimaxSummary, HybridCertError> {
    Ok(kernel::verify_wall_jet_minimax_contract(
        p0_num, p0_den, p1_num, p1_den,
    )?)
}

/// Verify the exact unconditional lower bound `R > 342/25 = 13.68` at a bounded rational
/// `eta_1 = e1_num / e1_den` in the reflection-symmetric single-piece genuine `C^2`-flux bulk
/// family of nodal polynomial degree `<= 10` (flux polynomial `phi'(t)` degree `<= 9`,
/// `eta_3 = -3/2 - eta_1`).
///
/// Requires `|e1_num| <= MAX_C2_FLOOR_NUM_ABS` (`1_000_000_000`) and
/// `1 <= e1_den <= MAX_C2_FLOOR_DEN` (`1_000_000`); inputs outside these inclusive bounds fail
/// closed with [`HybridCertError::Domain`].
pub fn verify_single_piece_c2_flux_deg10_floor(
    e1_num: i64,
    e1_den: u64,
) -> Result<SinglePieceC2FloorWitness, HybridCertError> {
    Ok(kernel::verify_single_piece_c2_flux_deg10_floor(
        e1_num, e1_den,
    )?)
}

/// Verify the elementary degree-free bulk lower bound `(65 / 48) * W^3 / (W - 1) >= 585 / 64`
/// for any rational peak `W = w_num / w_den > 1`, plus the `W >= 2 => >= 65/6 > 10011/1000` cutoff.
pub fn verify_degree_free_elementary_bulk_floor(
    w_num: u64,
    w_den: u64,
) -> Result<ElementaryBulkFloorSummary, HybridCertError> {
    Ok(kernel::verify_degree_free_elementary_bulk_floor(
        w_num, w_den,
    )?)
}

#[cfg(test)]
mod tests;
