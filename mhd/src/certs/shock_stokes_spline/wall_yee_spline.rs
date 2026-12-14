//! Safe Tier-1 boundary API for conducting-wall 3D Yee stress/Cartan bounds,
//! zero-ghost cubic and quartic `C^1` boundary solenoidal splines, 4D fold Krawczyk
//! and square-root-free guide-field slab-corridor verification, sealed signed-interval
//! quotient verification, and cancellation-free close-input Biermann entropy weights.
//!
//! Wraps the `core`-only, Charon/Aeneas-ready [`kernel`] module with typed domain
//! errors and sealed value types.

use core::fmt;

pub mod kernel;

pub use kernel::{
    AffineCorridorFrame, AffineCorridorStepParams, BIERMANN_Q64_BITS, CellBoundarySide,
    CellWallMask, CirculationDualitySummary, CirculationFace, CloseBiermannWeightQ64, DyadicIv,
    FoldCofactorIntervalParams, FoldKrawczyk4DParams, FoldOrientation, GuideFieldCorridorParams,
    HighOrderSplineEval1D, HighOrderSplineKind, MAX_CIRCULATION_CELLS, MAX_CIRCULATION_FACES,
    MAX_HIGH_ORDER_SPLINE_DEN, MAX_QUOTIENT_SCALE_BITS, MAX_SBP_BOX_INTERVALS, MAX_SPLINE_EVAL_DEN,
    MacCartanMarginParams, ReproducingCellClass, ReproducingSplineEval1D, ReproducingSplineOrder,
    ResistiveSbpWallRateParams, Sbp1DContractSummary, SbpBoxOrder, SbpPolarizedStabilityParams,
    SeamFoldParams, SignedI256, SplineBasisEval1D, SplineOrder, TraceFreeJacobianEnvelope, U256,
    WallCertReject, WallRt0ReactionParams, WhitneySmoothHelicityParams, Width4ParityClass,
    WindingExclusionParams, YeeConsistencyFloorParams, YeeFloorRegime,
    classify_width4_c2_parity_perturbation,
};

/// Typed domain error returned by `wall_yee_spline_cert` boundary verifiers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WallCertError {
    /// Positivity, interval ordering (`lo <= hi`), wall mask, or parameter range failed.
    Domain,
    /// Margin, contraction, corridor containment, exit disjointness, or quotient enclosure failed.
    MarginFailed,
    /// Discrete cell divergence `D_2 F = 0` or conducting-wall normal-flux zero check failed.
    DivergenceFailed,
    /// Inputs exceeded the close-temperature series regime `|b - a| * 8 <= a + b` (`|z| <= 1/8`).
    OutOfCloseRegime,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}

impl From<WallCertReject> for WallCertError {
    fn from(reason: WallCertReject) -> Self {
        match reason {
            WallCertReject::Domain => Self::Domain,
            WallCertReject::MarginFailed => Self::MarginFailed,
            WallCertReject::DivergenceFailed => Self::DivergenceFailed,
            WallCertReject::OutOfCloseRegime => Self::OutOfCloseRegime,
            WallCertReject::Overflow => Self::Overflow,
        }
    }
}

impl fmt::Display for WallCertError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Domain => f.write_str("positivity, interval ordering, or parameter range failed"),
            Self::MarginFailed => f.write_str(
                "margin, contraction, corridor containment, exit disjointness, or quotient check failed",
            ),
            Self::DivergenceFailed => {
                f.write_str("cell divergence D_2 F = 0 or conducting-wall zero normal flux failed")
            }
            Self::OutOfCloseRegime => {
                f.write_str("temperature pair lies outside close regime |b - a| <= (a + b) / 8")
            }
            Self::Overflow => f.write_str("checked fixed-width integer arithmetic overflowed"),
        }
    }
}

impl std::error::Error for WallCertError {}

/// Verify the three scalar conducting-wall mass-lumped vs RT0 magnetic pressure and gap
/// identities in exact `U512` for scaled integer numerators
/// `(by_m_num, by_p_num, bz_m_num, bz_p_num)` over common denominator `den > 0`:
/// `p_h_num_x4 == by_m_num^2 + by_p_num^2 + bz_m_num^2 + bz_p_num^2`,
/// `p_rt_num_x6 == by_m_num^2 + by_m_num * by_p_num + by_p_num^2 + bz_m_num^2 + bz_m_num * bz_p_num + bz_p_num^2`,
/// and `gap_num_x12 == (by_p_num - by_m_num)^2 + (bz_p_num - bz_m_num)^2 == 3 * p_h_num_x4 - 2 * p_rt_num_x6`.
///
/// **Caller premises**: Success verifies only the three scalar identities on the supplied
/// tangential samples. Interpreting the nonnegative gap `p_h - p_rt` as a zero-work normal wall
/// reaction additionally requires independently certifying the conducting-wall magnetic boundary
/// condition (`B_n = 0`) and zero wall-relative normal velocity (`u_n = 0` at the wall).
pub fn verify_yee_wall_rt0_reaction(params: WallRt0ReactionParams) -> Result<(), WallCertError> {
    Ok(kernel::verify_yee_wall_rt0_reaction(params)?)
}

/// Verify the aspect-ratio-free 3D conducting-wall MAC Cartan coercivity margin
/// `1 - (tau / 2) * (7 / 2) * L >= gamma` (`7 * tau * L <= 4 * (1 - gamma)`) in exact `U512`.
///
/// **Caller premises**: Conditionally certifies `sigma_{min, W}(A|_V) >= gamma` on any
/// anisotropic Cartesian conducting-wall slab or box `(h_0, h_1, h_2)` for the compact zero-ghost
/// MAC Hall operator with any `eta >= 0`, given independently verified `d y = 0`, `y_n = g_n = 0`
/// on walls, and `L` upper-bounding every face difference `|Delta_b g_a| / h_b` on the
/// post-zeroed face-drift array.
pub fn verify_mac_cartan_anisotropic_margin(
    params: MacCartanMarginParams,
) -> Result<(), WallCertError> {
    Ok(kernel::verify_mac_cartan_anisotropic_margin(params)?)
}

/// Verify the collocated resistive SBP conducting-wall growth-rate bound
/// `(9 / 2) * L + 2 * a / L_x + 8 * a^2 / eta <= R` in exact `U512`.
///
/// **Caller premises**: Conditionally certifies
/// `(1/2) d/dt ||y||_W^2 <= R ||y||_W^2 - (eta / 2) ||C_D y||_W^2` given the collocated SBP Hodge
/// identity, parity-subline trace inequality, compatible resistive wall law `E_t = 0`, and
/// externally verified bounds `L`, `|g_n| <= a`, `L_x > 0`, and `eta > 0`.
pub fn verify_resistive_sbp_wall_rate(
    params: ResistiveSbpWallRateParams,
) -> Result<(), WallCertError> {
    Ok(kernel::verify_resistive_sbp_wall_rate(params)?)
}

/// Evaluate the zero-ghost conducting-wall or interior 1D cardinal solenoidal spline basis
/// (`CubicC0` or `QuarticC1`) at any rational `t = t_num / t_den in [0, 1]`
/// (`1 <= t_den <= MAX_SPLINE_EVAL_DEN`).
///
/// Returns exact scaled nodal values `phi_j(t)`, nodal derivatives `phi'_j(t)`, and histopolation
/// edge weights `psi_k(t)` satisfying `sum phi_j = 1`, `sum psi_k = 1`, and
/// `phi'_j = psi_{j-1} - psi_j`. Note that `QuarticC1` yields a globally continuous Jacobian
/// across cell faces but does not reproduce continuum linear fluxes (`O(1)` curvature error on
/// `x^2 / 2`); use `CubicC0` when interior linear-flux reproduction is required.
pub fn eval_1d_spline_basis_exact(
    order: SplineOrder,
    side: CellBoundarySide,
    t_num: u64,
    t_den: u64,
) -> Result<SplineBasisEval1D, WallCertError> {
    Ok(kernel::eval_1d_spline_basis_exact(
        order, side, t_num, t_den,
    )?)
}

/// Verify exact cellwise discrete solenoidality `D_2 F = 0` and zero conducting-wall normal face
/// fluxes on every face flagged in `mask`.
///
/// Differences assume face-integrated fluxes `(hy * hz * B_x, hx * hz * B_y, hx * hy * B_z)` (or
/// physical face means on an isotropic cell).
pub fn verify_wall_cell_div_free(
    fx: [i128; 2],
    fy: [i128; 2],
    fz: [i128; 2],
    mask: CellWallMask,
) -> Result<(), WallCertError> {
    Ok(kernel::verify_wall_cell_div_free(fx, fy, fz, mask)?)
}

/// Verify the exact 4D Krawczyk self-mapping and strict contraction inequalities in `U512`.
///
/// **Caller premises**: Checks only the scalar 4D Krawczyk inequalities. Concluding a unique
/// unoriented nondegenerate fold inside the isolating box `K` requires independently verifying
/// componentwise center bounds `|(M F(c))_i|`, box-wide entrywise bounds on `I - M DF`,
/// nonsingularity of `M`, box-wide nondegenerate fold curvature (`l . G_mu != 0`,
/// `l . D_x^2 G[v, v] != 0`), and complement exclusion outside `K`. Classifying the fold as a
/// birth (rather than annihilation) as `mu` increases additionally requires checking the sign of
/// `-(l . G_mu) / (l . D_x^2 G[v, v])`.
pub fn verify_4d_fold_krawczyk(params: FoldKrawczyk4DParams) -> Result<(), WallCertError> {
    Ok(kernel::verify_4d_fold_krawczyk(params)?)
}

/// Verify the square-root-free, division-free non-null guide-field slab-corridor
/// containment, strictly disjoint supplied exit-footprint bounds, and positivity of a
/// caller-certified parallel voltage lower bound.
///
/// **Caller premises**: This kernel checks tube containment, disjointness of the supplied exit
/// bounds (`[iy_lo + dy_lo, iy_hi + dy_hi]` vs `old_exit_y`), and positivity `v_min_num > 0`.
/// Concluding tube-wide trajectory containment and a registered connectivity change additionally
/// requires the caller to independently certify, on the same slab and registered exit coordinates:
/// 1. Well-defined field-line flow on the safety tube `[tube_x] x [tube_y] x [z_0, z_1]` (for
///    example, slab-chart slopes `(B_x / B_z, B_y / B_z)` continuous in `z` and locally Lipschitz
///    in `(x, y)`), together with pointwise inequalities `B_z > 0`, `l_x B_z <= B_x <= u_x B_z`,
///    `l_y B_z <= B_y <= u_y B_z`, and `l_V B_z <= E . B <= u_V B_z`, with `params.dx` enclosing
///    `L_z * [l_x, u_x]` and `params.dy` enclosing `L_z * [l_y, u_y]` (never exit-only
///    displacement bounds);
/// 2. That `params.old_exit_y` encloses the reference-time (`t_0`) exits of the **same registered
///    entrance set** `[ix_lo, ix_hi] x [iy_lo, iy_hi]` in the same registered exit coordinates;
/// 3. That `0 < v_min_num / v_den <= L_z * l_V` on that slab (positive voltage alone does not
///    imply connectivity change).
pub fn verify_guide_field_slab_corridor(
    params: GuideFieldCorridorParams,
) -> Result<(), WallCertError> {
    Ok(kernel::verify_guide_field_slab_corridor(params)?)
}

/// Verify the division-free signed-interval quotient enclosure (`claim` encloses
/// `2^scale_bits * (x / d)` for all `x in num` and `d in den`) in exact `SignedI512`.
///
/// Requires `scale_bits <= MAX_QUOTIENT_SCALE_BITS` and strictly positive `den.lo > 0`
/// (interval ordering `lo <= hi` is enforced by [`DyadicIv::new`]).
pub fn verify_interval_quotient_enclosure(
    num: DyadicIv,
    den: DyadicIv,
    claim: DyadicIv,
    scale_bits: u32,
) -> Result<(), WallCertError> {
    Ok(kernel::verify_interval_quotient_enclosure(
        num, den, claim, scale_bits,
    )?)
}

/// Compute the cancellation-free Q64 outward enclosure of `(A(a, b) - L(a, b)) / (b - a)`
/// for positive temperatures `a, b > 0` in the close regime `8 * |b - a| <= a + b` (`|z| <= 1/8`).
///
/// Returns exact `[0, 0]` when `a == b`. For distinct endpoints outside `|z| <= 1/8`, fails closed
/// with [`WallCertError::OutOfCloseRegime`]; callers may route to `crate::outward_log::log_ratio`
/// when both inputs are strictly below `crate::outward_log::ARG_CAP`.
pub fn enclose_close_biermann_weight(
    a: u64,
    b: u64,
) -> Result<CloseBiermannWeightQ64, WallCertError> {
    Ok(kernel::enclose_close_biermann_weight(a, b)?)
}

/// Classify `cell_index` along a bounded conducting-wall axis of `axis_cells` cells for
/// [`ReproducingSplineOrder`].
pub fn classify_axis_cell(
    order: ReproducingSplineOrder,
    axis_cells: usize,
    cell_index: usize,
) -> Result<ReproducingCellClass, WallCertError> {
    Ok(kernel::classify_axis_cell(order, axis_cells, cell_index)?)
}

/// Return the first global node index (`start`) for the stencil of `cell_index` on an axis of
/// `axis_cells` cells (global nodes `0..=axis_cells`, global edges `0..axis_cells`).
///
/// Local node slot `j in 0..node_len` attaches to global node `start + j`, and local edge slot
/// `k in 0..edge_len` attaches to global edge `start + k` (connecting global nodes `start + k`
/// and `start + k + 1` in increasing axis order).
pub fn stencil_first_global_node(
    order: ReproducingSplineOrder,
    axis_cells: usize,
    cell_index: usize,
) -> Result<usize, WallCertError> {
    Ok(kernel::stencil_first_global_node(
        order, axis_cells, cell_index,
    )?)
}

/// Evaluate an exact rational 1D polynomial-reproducing `C^1`-flux conducting-wall spline basis
/// (`QuinticNarrowC1`, `QuinticBalancedWallC1`, `QuarticQuadraticC1`, or `SixNodeQuinticWallC1`)
/// at unit-reference coordinate `t = t_num / t_den in [0, 1]` (`1 <= t_den <= MAX_SPLINE_EVAL_DEN`).
///
/// **Uniform-spacing premise**: All returned derivatives (`dnode_num`, `d2node_num`, `dedge_num`)
/// are derivatives with respect to `t in [0, 1]`. Physical linear (`q = 2`) or quadratic (`q = 3`)
/// flux reproduction and physical `C^2` potential / `C^1` flux seam continuity hold on axes with
/// uniform cell spacing `h_d > 0` (physical derivatives scale by `1 / h_d`, `1 / h_d^2`; quoted 3D
/// Jacobian ceilings on [`ReproducingSplineOrder`] are unit-reference-cell bounds). Use
/// [`stencil_first_global_node`] to map local node slots `0..node_len` and edge slots `0..edge_len`
/// to global axis indices.
pub fn eval_1d_reproducing_c1_spline_exact(
    order: ReproducingSplineOrder,
    class: ReproducingCellClass,
    t_num: u64,
    t_den: u64,
) -> Result<ReproducingSplineEval1D, WallCertError> {
    Ok(kernel::eval_1d_reproducing_c1_spline_exact(
        order, class, t_num, t_den,
    )?)
}

/// Verify the cofactor-vector strict sign exclusion for `(d, a, b)` with explicit
/// row-permutation parity `sigma_row in {-1, +1}`, returning [`FoldOrientation::Birth`] or
/// [`FoldOrientation::Annihilation`].
///
/// **Caller premises**: Checks only scalar interval validity, strict zero exclusion, and
/// orientation sign; callers must independently enclose `(d, a, b)` on the Krawczyk box `K` and
/// verify [`verify_4d_fold_krawczyk`] on `K`.
pub fn verify_4d_fold_cofactor_sign(
    params: FoldCofactorIntervalParams,
) -> Result<FoldOrientation, WallCertError> {
    Ok(kernel::verify_4d_fold_cofactor_sign(params)?)
}

/// Verify the `C^1` seam geometric fold certificate on a single seam-spanning box
/// `K = K_left U K_right` (entrywise-max Krawczyk contraction across both incident pieces +
/// identical pivot parity + common reduced unfolding `a / d` and curvature `b / d^3` signs).
///
/// Rejects opposite-curvature `C^1` counterexamples such as `G = (z |z| - mu, x, y)`.
/// **Caller premises**: Concluding a unique two-branch fold at or crossing the seam additionally
/// requires verifying that `F` is continuous across the seam, both derivative tables use the same
/// nonsingular preconditioner `M` on `K_left` and `K_right`, both cofactor inputs use the exact
/// same `2 x 2` minor pivot and residual equation, and supplying a separate seam-localization
/// witness when asserting the root lies directly on the seam face.
pub fn verify_seam_fold_certificate(
    params: SeamFoldParams,
) -> Result<FoldOrientation, WallCertError> {
    Ok(kernel::verify_seam_fold_certificate(params)?)
}

/// Verify the exact `2 x 2` exit affine-corridor generator propagation `M_{k+1} = S_k M_k`
/// and coordinatewise exit-frame radius containment in exact [`SignedI256`] / `U512` (preventing
/// naive reboxing Fibonacci blowup).
///
/// **Caller premises**: `cap_num / cap_den` bounds ONLY the propagated **exit** affine frame
/// `M_{k+1}` at `z = z_1`. Concluding full slab tube containment over `[z_0, z_1]` additionally
/// requires a separate enclosure of affine center and generator motion at every intermediate slab
/// height `z in [z_0, z_1]`, together with the nonlinear remainder and `B_z > 0`.
pub fn verify_affine_corridor_step(
    params: AffineCorridorStepParams,
) -> Result<AffineCorridorFrame, WallCertError> {
    Ok(kernel::verify_affine_corridor_step(params)?)
}

/// Verify the registration-independent rational winding exclusion
/// `slope_cap_num / slope_cap_den < (|winding_p| * period_y) / (winding_q * period_z)` in `U512`.
///
/// **Caller premises**: Concluding a connectivity change additionally requires certifying a closed
/// field line of winding `(p, q)` at `t_0` on the torus with periods `(period_y, period_z)`,
/// `B_z > 0` and physical `|B_y / B_z| <= slope_cap` at `t_1`, and impermeable walls (`B_n = 0`).
pub fn verify_winding_exclusion(params: WindingExclusionParams) -> Result<(), WallCertError> {
    Ok(kernel::verify_winding_exclusion(params)?)
}

/// Verify that a proposed upper cap `h_num / h_den` is certified by the smooth-data `O(S)`
/// Whitney helicity-ledger upper bound
/// `(|Omega| B S / 4) (8 B U_2 + 16 U B_2 + 3 E_2) <= h_num / h_den` in exact `U512`.
///
/// Accepts `theorem_bound <= h_num / h_den` and fails closed with [`WallCertError::MarginFailed`]
/// when `h_num / h_den < theorem_bound`.
/// **Caller premises**: The unconditional guarantee of this verifier is strictly the scalar cap
/// comparison `(|Omega| B S / 4) (8 B U_2 + 16 U B_2 + 3 E_2) <= h_num / h_den`. Concluding
/// `|dot(H)| <= h_num / h_den` for the discrete Whitney helicity rate `dot(H) = -2 e^T Q b`
/// additionally requires smooth ideal-MHD fields obeying the continuum ideal Ohm's law
/// `E = -u x B` (supplying pointwise `E . B = 0` helicity cancellation), conducting-wall boundary
/// conditions (`B_n = 0`, `E_t = 0`), conservative Yee sampling paired via the relative Whitney
/// operator `Q`, and the supplied `L^inf` and second-derivative bounds on the mesh with
/// `S = h_x^2 + h_y^2 + h_z^2`.
pub fn verify_whitney_smooth_helicity_ledger_bound(
    params: WhitneySmoothHelicityParams,
) -> Result<(), WallCertError> {
    Ok(kernel::verify_whitney_smooth_helicity_ledger_bound(params)?)
}

/// Verify that a claimed consistency-error lower bound `eps = eps_num / eps_den` is certified by
/// the conducting-wall Yee obstruction floor (`eps <= floor(regime, tau)`) in `U512`.
///
/// Accepts `eps <= floor` and fails closed with [`WallCertError::MarginFailed`] when `eps > floor`.
/// **Caller premises**: Concluding that a Yee EMF suffers at least `eps` error requires the
/// structural hypotheses of the conducting-wall obstruction (relative Whitney pairing `W`, exact curls,
/// uniform free-face mass, local bilinear induction, helicity neutrality, work balance, and zero
/// net tangential wall force).
pub fn verify_yee_slab_consistency_floor(
    params: YeeConsistencyFloorParams,
) -> Result<(), WallCertError> {
    Ok(kernel::verify_yee_slab_consistency_floor(params)?)
}

/// Verify the exact nonnegative-weight cone `t in [-t_max(N), 0]` for the all-`N` (`N >= 4`)
/// radius-1 gauge-invariant pairing family `Q_1(t)`.
pub fn verify_q1_nonneg_cone(cells_n: u64, t_num: i64, t_den: u64) -> Result<(), WallCertError> {
    Ok(kernel::verify_q1_nonneg_cone(cells_n, t_num, t_den)?)
}

/// Verify the exact integral-circulation primal-dual witness in checked `i128`
/// (`flow in {-1, 0, 1}`, exact cellwise zero divergence, and weak duality
/// `primal_obj <= dual_upper`).
///
/// **Caller premises**: Returning `Ok(summary)` certifies ONLY that `flow` is a feasible
/// divergence-free circulation with objective `summary.primal_obj`, and `summary.dual_upper` is a
/// valid upper bound over all divergence-free `[-1, 1]` flows on the supplied incidence graph.
/// Certifying sharpness (global optimality) requires checking `summary.primal_obj == summary.dual_upper`,
/// and concluding a spline Jacobian-row bound requires supplying the complete active interior face
/// incidence graph with exact scaled Jacobian weights.
pub fn verify_circulation_weak_duality(
    dual_potential: &[i128],
    faces: &[CirculationFace],
) -> Result<CirculationDualitySummary, WallCertError> {
    Ok(kernel::verify_circulation_weak_duality(
        dual_potential,
        faces,
    )?)
}

/// Evaluate an exact-integer `C^2` solenoidal spline (`B5`, `B7`, `B7a`,
/// `B9Unit`, `B9Dyadic`, or `C6`) at rational `t = t_num / t_den in [0, 1]` on `cell` of an
/// `n_cells`-cell bounded axis (`n_cells >= 3` for width-4 `B*`, `n_cells >= 5` for width-6 `C6`).
///
/// Certifies partition of unity (`sum phi = 1`, `sum psi = 1`) and exact histopolation
/// (`phi'_j = psi_{j-1} - psi_j`) in exact `i128` without floating point or 128-bit division.
pub fn eval_1d_high_order_c2_spline_exact(
    kind: HighOrderSplineKind,
    cell: usize,
    n_cells: usize,
    t_num: u64,
    t_den: u64,
) -> Result<HighOrderSplineEval1D, WallCertError> {
    Ok(kernel::eval_1d_high_order_c2_spline_exact(
        kind, cell, n_cells, t_num, t_den,
    )?)
}

/// Verify the exact algebraic envelopes on a trace-free `3 x 3` integer Jacobian matrix
/// (`tr(matrix) == 0`, `|A_{ij}| <= entry_cap`, row `L^1 <= row_cap`).
pub fn verify_trace_free_3x3_jacobian_envelope(
    matrix: [[i64; 3]; 3],
    entry_cap: u64,
    row_cap: u64,
) -> Result<TraceFreeJacobianEnvelope, WallCertError> {
    Ok(kernel::verify_trace_free_3x3_jacobian_envelope(
        matrix, entry_cap, row_cap,
    )?)
}

/// Verify the 1D collocated diagonal-norm SBP operator contract (`Sbp21` for `n >= 2`,
/// `Sbp42` for `n >= 8`, up to [`MAX_SBP_BOX_INTERVALS`]) and report universal
/// cokernel counts (`cokernel_dim_1d == 2`, `checkerboard_min_dim_3d == 8`).
pub fn verify_sbp_1d_operator_contract(
    order: SbpBoxOrder,
    n: usize,
) -> Result<Sbp1DContractSummary, WallCertError> {
    Ok(kernel::verify_sbp_1d_operator_contract(order, n)?)
}

/// Verify the exact pointwise two-point Maxwell stress identity on collocated SBP boxes:
/// `f_i + b_i * div_b == sum_j (2 * T_{ij}(b, d_j b))` for `i = 0, 1, 2`.
pub fn verify_sbp_two_point_maxwell_pointwise(
    b: [i64; 3],
    dx: [i64; 3],
    dy: [i64; 3],
    dz: [i64; 3],
) -> Result<[i128; 3], WallCertError> {
    Ok(kernel::verify_sbp_two_point_maxwell_pointwise(
        b, dx, dy, dz,
    )?)
}

/// Verify the conducting-wall normal-only Maxwell traction identity (`b[wall_axis] == 0`
/// implies both tangential fluxes `T_{i, wall_axis}(b, b) == 0`) and return the doubled normal
/// wall pressure `2 * T_{wall_axis, wall_axis}(b, b) = -(|b_t|^2)`.
pub fn verify_sbp_normal_only_wall_traction(
    b: [i64; 3],
    wall_axis: usize,
) -> Result<i128, WallCertError> {
    Ok(kernel::verify_sbp_normal_only_wall_traction(b, wall_axis)?)
}

/// Verify the polarized `O(h + dt^2)` collocated SBP stability constant cap in exact `U256`
/// (`(63/17) * sum L_j + ||curl H||_inf / 2 <= cap` for `Sbp42`, or `2 * sum L_j + ||curl H||_inf / 2 <= cap`
/// for `Sbp21`).
///
/// **Caller premises**: Certifies the scalar growth-rate cap given externally verified drift
/// Lipschitz bounds `L_j`, magnetic curl sup-norm `||curl H||_inf`, and an SBP box operator
/// satisfying [`verify_sbp_1d_operator_contract`].
pub fn verify_sbp_polarized_stability_constant(
    params: SbpPolarizedStabilityParams,
) -> Result<(), WallCertError> {
    Ok(kernel::verify_sbp_polarized_stability_constant(params)?)
}

#[cfg(test)]
mod tests;
