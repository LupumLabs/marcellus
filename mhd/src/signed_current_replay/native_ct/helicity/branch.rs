//! Anchored continuation certificates for implicit Hall midpoint branches.
//!
//! Enforces the scalar branch-selection contract in fixed-width
//! checked integer arithmetic: anchor membership at `h = 0`, uniform linear and
//! quadratic contraction slabs with explicit root-containment gluing, atomic
//! rollback on refusal, transverse simple-fold obstruction attachment, physical
//! endpoint error propagation, and decoupled signed helicity readout classification.
//!
//! Trust boundary (analogous to `terminal::stream::Verifier`): the caller
//! obtains per-slab contraction bounds, point enclosures, and transverse fold-chart
//! bounds from its trusted producer channel bound to one immutable `(SubjectId,
//! BranchScale, CenterId)` identity. This module verifies every scalar, geometric,
//! seam-gluing, concave-bracket, and zero-Hall consistency inequality in allocation-free
//! fixed-width arithmetic without trusting nonlinear solvers or floating-point BLAS.

use std::{
    error::Error,
    fmt,
    num::{NonZeroU64, NonZeroU128},
};

mod authoritative;
mod kernel;

#[cfg(test)]
mod tests;

pub use authoritative::{
    AuthoritativeAnchor, AuthoritativeAttachedPointReceipt, AuthoritativeBranchError,
    AuthoritativeBranchVerifier, AuthoritativeFoldReceipt, AuthoritativeReadout,
    AuthoritativeSlabReceipt, AuthorityId, PremiseChannel, SealedPremise,
};
pub use kernel::{ReadoutInterval, ReadoutSign};

/// Opaque digest or identifier binding all certificates to one immutable physical step family
/// (grid dimensions, spacings, sampled Hall coefficient `k`, guide `g`, initial fluctuation `z_0`,
/// chart isomorphism `P`, one fixed regular coordinate norm `|.|_X`, and its lift `C_P`).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct SubjectId(pub u64);

/// Physical subject declaration binding the subject identifier together with an upper bound on
/// `||k||_inf` (zero means `k = 0`, where the midpoint step `m = z_0` is globally regular and
/// cannot fold).
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BranchSubject {
    /// Immutable physical subject identifier.
    pub id: SubjectId,
    /// Upper bound on `max_q |k(q)|` in caller units; zero certifies `k = 0` identically.
    pub hall_coeff_sup: u128,
}

/// Opaque digest identifying an exact center vector `c(h)` for seam and readout binding.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct CenterId(pub u64);

/// Common exact rational scales for one anchored continuation chain.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BranchScale {
    /// Positive denominator converting step ticks to physical step size `h = tick / step_den`.
    pub step_den: NonZeroU64,
    /// Positive denominator converting integer coordinate magnitudes to chart units.
    pub coord_den: NonZeroU64,
    /// Positive denominator for contraction caps `gamma = gamma_num / contraction_den`.
    pub contraction_den: NonZeroU64,
    /// Numerator of the metric transfer constant `C_P = lift_num / lift_den` (`||P v||_2 <= C_P |v|_X`).
    pub lift_num: NonZeroU64,
    /// Denominator of the metric transfer constant `C_P = lift_num / lift_den`.
    pub lift_den: NonZeroU64,
}

/// Policy governing whether inclusion and seam margins must be strict (`<`) or may be tight (`<=`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MarginPolicy {
    /// Require strict inequality `beta + gamma * rho < rho` and strict seam containment
    /// (exact shared centers `seam_center_gap_num == 0` on regular/point seams still use the
    /// shared-center uniqueness shortcut).
    Strict,
    /// Permit non-strict inequality `beta + gamma * rho <= rho` (mathematically sufficient for `gamma < 1`).
    Closed,
}

impl MarginPolicy {
    const fn is_strict(self) -> bool {
        matches!(self, Self::Strict)
    }
}

/// Verified bounds for one closed timestep slab `[start_tick, end_tick]`.
///
/// The producer attests that `c(h)` is continuous on `[start_tick, end_tick]` and certifies
/// bounds in the regular coordinate norm `|.|_X` for `T_h(x) = x - Y_h F_h(x)`, where `F_h` is
/// the Hall midpoint residual and `Y_h` is a square linear preconditioner fixed with respect to
/// `x` on each `h`-fiber, with `||DT_h(x)|| <= gamma` uniformly on every closed `B(c(h), rho)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlabEvidence {
    /// Immutable physical subject declaration.
    pub subject: SubjectId,
    /// Exact rational scales under which every tick and bound in this record was certified.
    pub scale: BranchScale,
    /// Left endpoint of the closed parameter slab (must equal the current frontier tick).
    pub start_tick: u64,
    /// Right endpoint of the closed parameter slab (`start_tick < end_tick`).
    pub end_tick: u64,
    /// Center digest of the previous frontier matched at `start_tick`.
    pub prev_center: CenterId,
    /// Center digest of the new certified frontier at `end_tick`.
    pub end_center: CenterId,
    /// Uniform preconditioned center residual bound `beta` in coordinate units.
    pub beta_num: u128,
    /// Uniform derivative defect cap numerator (`gamma = gamma_num / contraction_den < 1`).
    pub gamma_num: u64,
    /// Positive uniqueness tube radius `rho` in coordinate units.
    pub radius_num: NonZeroU128,
    /// Pointwise preconditioned residual at `end_tick`, in coordinate units.
    pub endpoint_residual_num: u128,
    /// Coordinate distance `|c_prev(start_tick) - c_next(start_tick)|` at the seam.
    /// Zero indicates an exact shared center, which nests automatically regardless of radii.
    pub seam_center_gap_num: u128,
}

/// How the incoming side `s_lo` of a transverse simple-fold chart attaches to the regular frontier.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FoldAttachment {
    /// Direct attachment at `s_lo` when `h(s_lo)` equals `frontier_tick` exactly
    /// (`left_endpoint_lower_tick == frontier_tick && left_endpoint_upper_tick == frontier_tick`).
    DirectAtFrontier,
    /// Certified monotone transverse bridge connecting the exact `frontier_tick` root
    /// to the fold chart's incoming endpoint `s_lo` (`frontier_tick <= left_endpoint_lower_tick`).
    ///
    /// The producer attests that the bridge center curve is continuous over its prescribed-reading
    /// interval and certifies bounds in the bridge norm for `T_s(y) = y - Y_s F_s(y)` (with `F_s`
    /// the transverse augmented Hall residual and square linear `Y_s` fixed with respect to `y` on
    /// each `s`-fiber), `||DT_s(y)|| <= gamma_bridge` on each closed `bridge_radius_num` ball, and
    /// `dh/ds >= bridge_slope_lower_num > 0` along the unique roots selected by that curve.
    MonotoneBridge {
        /// Exact certified start tick where the bridge attaches to the regular frontier
        /// (must equal `frontier_tick` and satisfy `bridge_start_tick <= left_endpoint_lower_tick`).
        bridge_start_tick: u64,
        /// Bridge chart uniform residual bound `beta_bridge` in coordinate units.
        bridge_beta_num: u128,
        /// Bridge chart contraction numerator (`gamma_bridge = bridge_gamma_num / contraction_den < 1`).
        bridge_gamma_num: u64,
        /// Bridge uniqueness radius `rho_bridge` in coordinate units.
        bridge_radius_num: NonZeroU128,
        /// Pointwise bridge residual at the frontier attachment point, in coordinate units.
        frontier_bridge_residual_num: u128,
        /// Uniform strictly positive lower bound on `dh/ds` along the bridge in `slope_scale` units.
        bridge_slope_lower_num: NonZeroU128,
        /// Distance between bridge and fold chart centers at the shared reading `s_lo`,
        /// in the bridge chart's seam norm.
        fold_seam_center_gap_num: u128,
        /// Certified norm-transfer numerator `T = fold_to_bridge_norm_num / fold_to_bridge_norm_den`
        /// mapping fold-chart root errors into the bridge chart's seam norm (`||v||_bridge <= T ||v||_fold`).
        fold_to_bridge_norm_num: NonZeroU64,
        /// Certified norm-transfer denominator.
        fold_to_bridge_norm_den: NonZeroU64,
    },
}

/// Evidence attaching a certified strictly concave transverse simple fold to the current frontier.
///
/// The producer attests that the fold center curve is continuous over `[s_lo, s_hi]` and certifies
/// bounds in the chart seam norm for `T_s(y) = y - Y_s F_s(y)` (with `F_s` the transverse
/// augmented Hall residual and square linear `Y_s` fixed with respect to `y` on each `s`-fiber),
/// `||DT_s(y)|| <= gamma_chart` on each closed `target_radius_num` ball, and that all endpoint,
/// slope, concavity, and seam bounds refer to the unique roots selected by that curve (and bridge).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FoldObstructionEvidence {
    /// Immutable physical subject declaration.
    pub subject: SubjectId,
    /// Exact rational scales under which this fold chart was certified.
    pub scale: BranchScale,
    /// Frontier center digest at which the incoming chart attaches at `frontier_tick`.
    pub seam_center: CenterId,
    /// How the incoming side `s_lo` connects to `frontier_tick` (directly or via monotone bridge).
    pub attachment: FoldAttachment,
    /// Transverse augmented chart uniform residual bound `beta_chart` in coordinate units.
    pub chart_beta_num: u128,
    /// Transverse augmented chart contraction numerator (`gamma_chart = chart_gamma_num / contraction_den < 1`).
    pub chart_gamma_num: u64,
    /// Pointwise preconditioned residual of the transverse fold chart at `s_lo`, in coordinate units.
    pub left_endpoint_residual_num: u128,
    /// Outward lower tick enclosing incoming endpoint `h(s_lo)` (`<= left_endpoint_upper_tick`).
    pub left_endpoint_lower_tick: u64,
    /// Outward upper tick enclosing incoming endpoint `h(s_lo)`.
    pub left_endpoint_upper_tick: u64,
    /// Outward lower tick enclosing returning endpoint `h(s_hi)` (`<= right_endpoint_upper_tick`).
    pub right_endpoint_lower_tick: u64,
    /// Outward upper tick enclosing returning endpoint `h(s_hi)`.
    pub right_endpoint_upper_tick: u64,
    /// Common positive scale denominator for `left_slope_*`, `right_slope_neg_*`,
    /// `concavity_lower_num`, `chart_width_num`, and `bridge_slope_lower_num`.
    pub slope_scale: NonZeroU128,
    /// Strictly positive lower bound on `h'(s_lo) > 0` in `slope_scale` units.
    pub left_slope_lower_num: NonZeroU128,
    /// Upper bound on `h'(s_lo)` in `slope_scale` units (`>= left_slope_lower_num`).
    pub left_slope_upper_num: NonZeroU128,
    /// Strictly positive lower bound on `-h'(s_hi) > 0` in `slope_scale` units.
    pub right_slope_neg_lower_num: NonZeroU128,
    /// Upper bound on `-h'(s_hi)` in `slope_scale` units (`>= right_slope_neg_lower_num`).
    pub right_slope_neg_upper_num: NonZeroU128,
    /// Strictly positive lower bound on `-h''(s)` across `[s_lo, s_hi]` in `slope_scale` units.
    pub concavity_lower_num: NonZeroU128,
    /// Strictly positive transverse parameter span `s_hi - s_lo` in `slope_scale` units.
    pub chart_width_num: NonZeroU128,
    /// Cross-chart center distance `|y_c - p(s_0)|` in transverse chart coordinate units.
    pub seam_center_gap_num: u128,
    /// Full regular state-norm distance `||x_c - x_chart_center||_reg` at `frontier_tick`,
    /// explicitly including the prescribed reading coordinate so roots differing only in the
    /// prescribed reading cannot glue across branches.
    pub full_state_seam_gap_num: u128,
    /// Certified projection norm numerator `P = state_projection_num / state_projection_den`
    /// mapping transverse-chart root error into the full regular state norm.
    pub state_projection_num: NonZeroU64,
    /// Certified projection norm denominator.
    pub state_projection_den: NonZeroU64,
    /// Predictor Lipschitz bound numerator `L = lipschitz_num / lipschitz_den`.
    pub lipschitz_num: u64,
    /// Predictor Lipschitz bound denominator.
    pub lipschitz_den: NonZeroU64,
    /// Uniqueness radius of the receiving transverse fold chart in coordinate units.
    pub target_radius_num: NonZeroU128,
}

/// Verified quadratic radii-polynomial bounds for one closed timestep slab (Theorem 1).
///
/// Separates the center inverse defect `Z_0 = z0_num / contraction_den` from the quadratic
/// variation bound `Z_1 * rho = z1_rho_num / contraction_den` for `T_h(x) = x - Y_h F_h(x)` (Hall
/// midpoint residual `F_h` and square linear `Y_h` fixed with respect to `x` on each `h`-fiber).
/// The producer attests that `c(h)` is continuous on `[start_tick, end_tick]` and that
/// `||DT_h(x)|| <= Z_0 + Z_1 |x - c(h)|_X` on every closed `radius_num` ball in `|.|_X`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct QuadraticSlabEvidence {
    /// Immutable physical subject declaration.
    pub subject: SubjectId,
    /// Exact rational scales under which every tick and bound in this record was certified.
    pub scale: BranchScale,
    /// Left endpoint of the closed parameter slab (must equal the current frontier tick).
    pub start_tick: u64,
    /// Right endpoint of the closed parameter slab (`start_tick < end_tick`).
    pub end_tick: u64,
    /// Center digest of the previous frontier matched at `start_tick`.
    pub prev_center: CenterId,
    /// Center digest of the new certified frontier at `end_tick`.
    pub end_center: CenterId,
    /// Uniform preconditioned center residual bound `beta` in coordinate units.
    pub beta_num: u128,
    /// Center inverse defect numerator `Z_0 = z0_num / contraction_den`.
    pub z0_num: u64,
    /// Quadratic variation numerator `Z_1 * rho = z1_rho_num / contraction_den`.
    pub z1_rho_num: u64,
    /// Positive uniqueness tube radius `rho` in coordinate units.
    pub radius_num: NonZeroU128,
    /// Pointwise preconditioned residual at `end_tick`, in coordinate units.
    pub endpoint_residual_num: u128,
    /// Coordinate distance `|c_prev(start_tick) - c_next(start_tick)|` at the seam.
    pub seam_center_gap_num: u128,
}

/// High-precision pointwise enclosure attached to the certified frontier tube (Section 3.2).
///
/// The trusted producer attests that `center_gap_num`, `point_coord_error_num`, and
/// `point_uniqueness_radius_num` are all certified in the SAME regular coordinate norm `|.|_X`
/// bound to `subject` (so coincident centers share a common norm and nest directly).
/// Proves the pointwise root equals the anchored branch root at `frontier_tick` whenever either:
/// - the frontier root enclosure nests inside the point uniqueness ball, or
/// - the point root enclosure nests inside the frontier uniqueness tube.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PointAttachmentEvidence {
    /// Immutable physical subject declaration.
    pub subject: SubjectId,
    /// Exact rational scales under which this point enclosure was certified.
    pub scale: BranchScale,
    /// Target step tick (must equal the current certified frontier tick).
    pub tick: u64,
    /// Frontier center digest to which this point certificate is compared.
    pub frontier_center: CenterId,
    /// Center digest of the high-precision point certificate itself (bound into readout checks).
    pub point_center: CenterId,
    /// Coordinate distance between the frontier center and the high-precision point center.
    pub center_gap_num: u128,
    /// Verified high-precision midpoint coordinate error `eps_pt` of the point certificate.
    pub point_coord_error_num: u128,
    /// Positive uniqueness radius `rho_pt` of the point certificate.
    pub point_uniqueness_radius_num: NonZeroU128,
}

/// Direct signed helicity work bounds evaluated at an identified subject, scale, and chart center.
///
/// Write `P` for the chart coordinate-to-physical lift bound to `subject` and `scale` (whose
/// operator norm is bounded by `scale.lift_num / scale.lift_den`), so a chart coordinate `x`
/// represents physical midpoint fluctuation `m = P x` and physical field `g + P x`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PointWorkEvidence {
    /// Physical subject declaration (ID and Hall coefficient bound) under which work was evaluated.
    pub subject: BranchSubject,
    /// Exact rational scales under which `slope_bound` and `quad_bound` were computed.
    pub scale: BranchScale,
    /// Chart center digest `c` at which `work_center`, `slope_bound`, and `quad_bound` were evaluated.
    pub point_center: CenterId,
    /// Signed work `<E_k(g + P c), g>` in caller work units for the physical field `g + P c`
    /// corresponding to `point_center`.
    pub work_center: i128,
    /// First-order perturbation bound on `x -> <E_k(g + P x), g>` around `c` per regular chart
    /// coordinate unit `|x - c|_X`.
    pub slope_bound: u128,
    /// Quadratic remainder bound on `x -> <E_k(g + P x), g>` around `c` per squared regular chart
    /// coordinate unit `|x - c|_X^2`.
    pub quad_bound: u128,
}

/// Opaque certified receipt returned after attaching a high-precision point enclosure at the frontier.
///
/// Bound internally to `(subject, scale, policy, tick, frontier_center, point_center, frontier_slab_count)`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AttachedPointReceipt {
    subject: BranchSubject,
    scale: BranchScale,
    policy: MarginPolicy,
    tick: u64,
    frontier_center: CenterId,
    point_center: CenterId,
    frontier_slab_count: u64,
    point_coord_error: u128,
    point_physical_error: u128,
}

impl AttachedPointReceipt {
    /// Subject identifier bound to this attached point receipt.
    pub const fn subject(&self) -> SubjectId {
        self.subject.id
    }

    /// Full physical subject declaration bound to this attached point receipt.
    pub const fn subject_declaration(&self) -> BranchSubject {
        self.subject
    }

    /// Exact rational scales bound to this attached point receipt.
    pub const fn scale(&self) -> BranchScale {
        self.scale
    }

    /// Margin policy under which this point attachment was certified.
    pub const fn policy(&self) -> MarginPolicy {
        self.policy
    }

    /// Certified step tick at which attachment succeeded.
    pub const fn tick(&self) -> u64 {
        self.tick
    }

    /// Center digest of the attached high-precision point certificate.
    pub const fn point_center(&self) -> CenterId {
        self.point_center
    }

    /// Sharpened midpoint coordinate error from the attached point certificate.
    pub const fn point_coord_error(&self) -> u128 {
        self.point_coord_error
    }

    /// Outward physical endpoint field error `2 C_P eps_pt` in coordinate units.
    pub const fn point_physical_error(&self) -> u128 {
        self.point_physical_error
    }
}

/// Verified parameters for the stabilized-skew Woodbury inverse reducer (Proposition 3).
///
/// Let `A` be a bounded linear operator on `V` with Hermitian part `S_c = (A + A^*) / 2`, and let
/// `U: W -> V` map from a **finite-dimensional** stabilization space `W` (so the one-sided Schur
/// defect implies two-sided invertibility of the Schur core). Form `D = A + U U^*` with
/// `S_c + U U^* >= (alpha / norm_scale) I` on `V`, solve `D V_0 ≈ U` with residual
/// `||U - D V_0||_2 <= residual_eps / norm_scale`, and form the **downdate** Schur core
/// `H_0 = I - U^* V_0` on `W` (NOT `I + U^* V_0`). All norm fields share `norm_scale`, and
/// [`woodbury_inverse_bound`] returns `mu` certifying `||A^{-1}||_2 <= mu / norm_scale`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct WoodburyEvidence {
    /// Positive coercivity margin `alpha` for `S_c + U U^* >= (alpha / norm_scale) I` on `V`.
    pub alpha: NonZeroU128,
    /// Upper bound on `||U||_2` in `norm_scale` units.
    pub norm_u: u128,
    /// Upper bound on the stabilized solve `||V_0||_2` in `norm_scale` units.
    pub norm_v0: u128,
    /// Upper bound on the stabilization residual `||U - (A + U U^*) V_0||_2` in `norm_scale` units.
    pub residual_eps: u128,
    /// Upper bound on the approximate inverse `||R||_2` of the downdate core `H_0 = I - U^* V_0`.
    pub norm_r: u128,
    /// Upper bound on the downdate core defect `||I - R (I - U^* V_0)||_2` in `norm_scale` units.
    pub core_defect: u128,
    /// Positive shared scale denominator for all norm fields and for the returned inverse bound.
    pub norm_scale: NonZeroU128,
}

/// Outward Neumann inverse bound `ceil(y_bound * contraction_den / (contraction_den - z0_num))`.
///
/// Requires `A` to be a square operator on a finite-dimensional space, `y_bound` to bound `||Y||`
/// (in the caller's operator-norm unit), and `z0_num / contraction_den < 1` to bound `||I - Y A||`
/// in the matching induced operator norm. Returns a bound on `||A^{-1}||` in the unit of `y_bound`.
pub fn neumann_inverse_bound(
    y_bound: u128,
    z0_num: u64,
    contraction_den: NonZeroU64,
) -> Result<u128, BranchError> {
    if z0_num >= contraction_den.get() {
        return Err(BranchError::NotContractive);
    }
    kernel::neumann_inverse_bound(y_bound, z0_num, contraction_den.get())
        .ok_or(BranchError::ArithmeticLimit)
}

/// Check the 2x2 block-splitting contraction condition in a weighted product norm.
///
/// Requires `d_ff / den`, `d_ft / den`, `d_tf / den`, and `d_tt / den` to bound the four
/// block operator norms of the fixed-point defect `I - Y A` on the split space `X_F x X_T`.
/// Returning `Ok(true)` certifies strict contraction (`< 1`) in a suitable weighted product norm.
pub fn block_split_contractive(
    d_ff: u64,
    d_ft: u64,
    d_tf: u64,
    d_tt: u64,
    den: NonZeroU64,
) -> Result<bool, BranchError> {
    kernel::block_split_contractive(d_ff, d_ft, d_tf, d_tt, den.get())
        .ok_or(BranchError::ArithmeticLimit)
}

/// Compute an outward upper bound on `||A^{-1}||_2` via positive stabilization and Woodbury on a
/// finite-dimensional stabilization space `W` (Proposition 3), returning `NotContractive`
/// when Schur contraction fails and `ArithmeticLimit` on fixed-width overflow.
pub fn woodbury_inverse_bound(evidence: WoodburyEvidence) -> Result<u128, BranchError> {
    kernel::woodbury_inverse_bound(
        evidence.alpha.get(),
        evidence.norm_u,
        evidence.norm_v0,
        evidence.residual_eps,
        evidence.norm_r,
        evidence.core_defect,
        evidence.norm_scale.get(),
    )
    .map_err(|err| match err {
        kernel::WoodburyKernelError::InvalidScale
        | kernel::WoodburyKernelError::ArithmeticLimit => BranchError::ArithmeticLimit,
        kernel::WoodburyKernelError::NotContractive => BranchError::NotContractive,
    })
}

/// Certified summary returned after admitting one regular slab.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SlabReceipt {
    /// Closed right endpoint tick now certified on the anchored regular prefix.
    pub frontier_tick: u64,
    /// Outward sharpened midpoint error in coordinate units at `frontier_tick`.
    pub midpoint_coord_error: u128,
    /// Outward physical endpoint field error `2 C_P eps` in coordinate units.
    pub endpoint_physical_error: u128,
    /// Total number of slabs admitted since `h = 0`.
    pub slab_count: u64,
}

/// Certified summary returned after attaching a simple-fold obstruction.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FoldReceipt {
    /// Last regular frontier tick attached to the fold chart.
    pub attached_frontier_tick: u64,
    /// Certified lower bracket for the first critical step `h_f`.
    pub fold_lower_tick: u64,
    /// Certified upper bracket for the first critical step `h_f`.
    pub fold_upper_tick: u64,
}

/// Branch-identity disposition for a requested step size `target_tick / step_den`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum QueryDisposition {
    /// `target_tick` equals the exact certified frontier, with explicit endpoint field error.
    CertifiedEndpoint {
        /// Certified step tick.
        tick: u64,
        /// Outward sharpened midpoint coordinate error.
        midpoint_coord_error: u128,
        /// Outward physical endpoint field error.
        endpoint_physical_error: u128,
    },
    /// `target_tick` lies inside the certified anchored regular prefix (`target_tick <= frontier_tick`):
    /// either `target_tick < self.frontier_tick()` on the slab prefix (where `self.frontier_tick()`
    /// itself returns [`Self::CertifiedEndpoint`] with explicit pointwise endpoint error), or
    /// `self.frontier_tick() < target_tick <= fold_lower_tick` on an attached fold's incoming monotone
    /// arc (where `frontier_tick` is the inclusive certified coverage limit `fold_lower_tick` and
    /// does not carry the regular slab frontier's pointwise endpoint error).
    InsideCertifiedPrefix {
        /// Inclusive upper tick of the certified prefix covering `target_tick` (the regular slab
        /// frontier tick on the slab prefix, or `fold_lower_tick` on an attached fold's incoming arc).
        frontier_tick: u64,
    },
    /// An attached simple fold certifies that NO continuous single-valued graph from `h = 0`
    /// can extend to `target_tick`.
    Obstructed {
        /// Certified upper bound on the first fold step `h_f < target_tick`.
        fold_upper_tick: u64,
    },
    /// Neither a regular prefix nor an attached fold obstruction resolves `target_tick`.
    Unresolved {
        /// Inclusive certified coverage limit: equals the regular slab frontier before fold
        /// attachment, or `fold_lower_tick` when `target_tick` lies inside an attached fold bracket
        /// (only [`BranchVerifier::frontier_tick`] carries the regular slab endpoint error).
        frontier_tick: u64,
    },
}

/// Why an anchor, slab, seam, fold attachment, or readout could not be admitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BranchError {
    /// The initial chart root `P^{-1} z_0` does not lie inside the anchor ball at `h = 0`.
    AnchorOutsideTube,
    /// Evidence refers to a different physical problem declaration.
    SubjectMismatch {
        /// Expected subject bound to the verifier.
        expected: SubjectId,
        /// Subject supplied in the rejected record.
        actual: SubjectId,
    },
    /// Evidence carries the same subject identifier but a different Hall coefficient bound.
    HallCoeffMismatch {
        /// Expected Hall coefficient upper bound of the verifier.
        expected: u128,
        /// Hall coefficient upper bound supplied in the rejected record.
        actual: u128,
    },
    /// Evidence was certified under different rational scales than the verifier.
    ScaleMismatch {
        /// Expected scales bound to the verifier.
        expected: BranchScale,
        /// Scales supplied in the rejected record.
        actual: BranchScale,
    },
    /// Receipt was certified under a weaker margin policy (e.g. `Closed`) than this verifier requires.
    PolicyMismatch {
        /// Margin policy required by the verifier.
        expected: MarginPolicy,
        /// Margin policy under which the rejected receipt was issued.
        actual: MarginPolicy,
    },
    /// Attached point receipt was issued at a different slab count than this verifier's frontier.
    SlabCountMismatch {
        /// Current frontier slab count of the verifier.
        expected: u64,
        /// Slab count recorded when the rejected receipt was issued.
        actual: u64,
    },
    /// Evidence references a different frontier center digest than currently installed.
    CenterMismatch {
        /// Expected frontier center digest.
        expected: CenterId,
        /// Center digest supplied in the rejected record.
        actual: CenterId,
    },
    /// Slab start does not match the current frontier, or `start_tick >= end_tick`.
    DiscontinuousParameter {
        /// Required left endpoint tick.
        expected_start: u64,
        /// Supplied left endpoint tick.
        actual_start: u64,
        /// Supplied right endpoint tick.
        actual_end: u64,
    },
    /// Point attachment or attached-point receipt tick does not match the current frontier tick.
    PointTickMismatch {
        /// Current frontier tick of the verifier.
        expected_tick: u64,
        /// Tick supplied by the point attachment or receipt.
        actual_tick: u64,
    },
    /// Fold or monotone-bridge attachment interval does not match the current frontier tick.
    FoldAttachmentTickMismatch {
        /// Current frontier tick of the verifier.
        expected_frontier: u64,
        /// Supplied attachment start tick (`bridge_start_tick` or `left_endpoint_lower_tick`).
        actual_start: u64,
        /// Supplied attachment end tick (`left_endpoint_lower_tick` or `left_endpoint_upper_tick`).
        actual_end: u64,
    },
    /// The contraction cap `gamma` is not strictly less than one.
    NotContractive,
    /// The radii-polynomial self-map inequality failed.
    InclusionMarginFailed,
    /// The sharpened endpoint error exceeded the tube radius.
    EndpointOutsideTube,
    /// The seam root-containment check failed; overlapping boxes alone cannot glue branches.
    SeamGluingFailed,
    /// A fold obstruction is already attached to this branch frontier.
    FoldAlreadyAttached,
    /// A zero-Hall-coefficient subject (`k = 0`) has a globally regular constant branch and
    /// cannot admit a fold obstruction.
    FoldImpossibleForZeroHall,
    /// A zero-Hall-coefficient subject (`k = 0`) has identically zero Hall electric work and
    /// cannot accept a nonzero `work_center`.
    InconsistentZeroHallWork,
    /// The fold critical-step bracket is inconsistent with the regular frontier or concavity bounds.
    InvalidFoldBracket,
    /// Fixed-width integer arithmetic overflowed; the decision remains fail-closed unresolved.
    ArithmeticLimit,
}

impl fmt::Display for BranchError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match *self {
            Self::SubjectMismatch { expected, actual } => {
                write!(
                    f,
                    "subject mismatch: expected {}, got {}",
                    expected.0, actual.0
                )
            }
            Self::HallCoeffMismatch { expected, actual } => {
                write!(
                    f,
                    "Hall coefficient mismatch: expected {expected}, got {actual}"
                )
            }
            Self::SlabCountMismatch { expected, actual } => {
                write!(
                    f,
                    "receipt slab count mismatch: expected {expected}, got {actual}"
                )
            }
            Self::CenterMismatch { expected, actual } => {
                write!(
                    f,
                    "center mismatch: expected {}, got {}",
                    expected.0, actual.0
                )
            }
            Self::DiscontinuousParameter {
                expected_start,
                actual_start,
                actual_end,
            } => write!(
                f,
                "slab [{actual_start}, {actual_end}] discontinuous at frontier {expected_start}"
            ),
            Self::PointTickMismatch {
                expected_tick,
                actual_tick,
            } => write!(
                f,
                "point tick {actual_tick} does not match frontier {expected_tick}"
            ),
            Self::FoldAttachmentTickMismatch {
                expected_frontier,
                actual_start,
                actual_end,
            } => write!(
                f,
                "fold attachment [{actual_start}, {actual_end}] does not match frontier {expected_frontier}"
            ),
            Self::AnchorOutsideTube => f.write_str("anchor initial state outside tube"),
            Self::ScaleMismatch { .. } => f.write_str("certificate scale mismatch"),
            Self::PolicyMismatch { .. } => f.write_str("receipt policy weaker than verifier"),
            Self::NotContractive => f.write_str("contraction cap not strictly below one"),
            Self::InclusionMarginFailed => f.write_str("radii-polynomial margin failed"),
            Self::EndpointOutsideTube => f.write_str("endpoint error exceeds tube radius"),
            Self::SeamGluingFailed => f.write_str("seam root-containment gluing failed"),
            Self::FoldAlreadyAttached => f.write_str("simple-fold obstruction already attached"),
            Self::FoldImpossibleForZeroHall => f.write_str("zero-Hall branch cannot fold"),
            Self::InconsistentZeroHallWork => f.write_str("zero-Hall subject has nonzero work"),
            Self::InvalidFoldBracket => f.write_str("fold chart bounds or bracket invalid"),
            Self::ArithmeticLimit => f.write_str("certificate arithmetic limit exceeded"),
        }
    }
}

impl Error for BranchError {}

/// Streaming deterministic verifier for an anchored implicit Hall midpoint branch.
///
/// Maintains constant state independent of the number of slabs. Every rejected operation
/// leaves the accepted prefix untouched so callers can subdivide or refine and retry.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BranchVerifier {
    subject: BranchSubject,
    scale: BranchScale,
    policy: MarginPolicy,
    frontier_tick: u64,
    frontier_center: CenterId,
    frontier_radius: u128,
    endpoint_coord_error: u128,
    endpoint_physical_error: u128,
    slab_count: u64,
    attached_fold: Option<FoldReceipt>,
}

struct SlabHeader {
    subject: SubjectId,
    scale: BranchScale,
    prev_center: CenterId,
    start_tick: u64,
    end_tick: u64,
    seam_center_gap_num: u128,
    radius_num: NonZeroU128,
}

impl BranchVerifier {
    /// Anchor a new continuation chain at `h = 0` with initial chart center digest `anchor_center`.
    ///
    /// Write `P` for the chart lift bound to `subject` and `scale`, so the initial physical
    /// fluctuation `z_0` has chart coordinate `x_0 = P^{-1} z_0`. `anchor_error_num` must bound
    /// `scale.coord_den * |c_0 - P^{-1} z_0|_X` in the regular chart coordinate norm `|.|_X`, and
    /// `anchor_radius_num` is the anchor uniqueness radius in the same `scale.coord_den` units.
    /// Requires `anchor_error_num <= anchor_radius_num` (strictly `<` under `MarginPolicy::Strict`).
    pub fn anchor(
        subject: BranchSubject,
        scale: BranchScale,
        policy: MarginPolicy,
        anchor_center: CenterId,
        anchor_error_num: u128,
        anchor_radius_num: NonZeroU128,
    ) -> Result<Self, BranchError> {
        let contained = if policy.is_strict() {
            anchor_error_num < anchor_radius_num.get()
        } else {
            anchor_error_num <= anchor_radius_num.get()
        };
        if !contained {
            return Err(BranchError::AnchorOutsideTube);
        }
        let endpoint_physical_error = kernel::physical_endpoint_error(
            anchor_error_num,
            scale.lift_num.get(),
            scale.lift_den.get(),
        )
        .ok_or(BranchError::ArithmeticLimit)?;
        Ok(Self {
            subject,
            scale,
            policy,
            frontier_tick: 0,
            frontier_center: anchor_center,
            frontier_radius: anchor_radius_num.get(),
            endpoint_coord_error: anchor_error_num,
            endpoint_physical_error,
            slab_count: 0,
            attached_fold: None,
        })
    }

    /// Subject identifier bound to this verifier.
    pub const fn subject(&self) -> SubjectId {
        self.subject.id
    }

    /// Full physical subject declaration bound to this verifier.
    pub const fn subject_declaration(&self) -> BranchSubject {
        self.subject
    }

    /// Exact scales bound to this verifier.
    pub const fn scale(&self) -> BranchScale {
        self.scale
    }

    /// Current certified regular frontier tick.
    pub const fn frontier_tick(&self) -> u64 {
        self.frontier_tick
    }

    /// Center digest installed at the current certified frontier.
    pub const fn frontier_center(&self) -> CenterId {
        self.frontier_center
    }

    /// Uniqueness tube radius installed at the current certified frontier.
    pub const fn frontier_radius(&self) -> u128 {
        self.frontier_radius
    }

    /// Attached simple-fold receipt, if one has been certified.
    pub const fn attached_fold(&self) -> Option<FoldReceipt> {
        self.attached_fold
    }

    fn check_binding(
        &self,
        subject: SubjectId,
        scale: BranchScale,
        center: CenterId,
    ) -> Result<(), BranchError> {
        if subject != self.subject.id {
            return Err(BranchError::SubjectMismatch {
                expected: self.subject.id,
                actual: subject,
            });
        }
        if scale != self.scale {
            return Err(BranchError::ScaleMismatch {
                expected: self.scale,
                actual: scale,
            });
        }
        if center != self.frontier_center {
            return Err(BranchError::CenterMismatch {
                expected: self.frontier_center,
                actual: center,
            });
        }
        Ok(())
    }

    fn check_full_subject(&self, actual: BranchSubject) -> Result<(), BranchError> {
        if actual.id != self.subject.id {
            return Err(BranchError::SubjectMismatch {
                expected: self.subject.id,
                actual: actual.id,
            });
        }
        if actual.hall_coeff_sup != self.subject.hall_coeff_sup {
            return Err(BranchError::HallCoeffMismatch {
                expected: self.subject.hall_coeff_sup,
                actual: actual.hall_coeff_sup,
            });
        }
        Ok(())
    }

    fn enclose_work(
        &self,
        work: PointWorkEvidence,
        expected_center: CenterId,
        coord_error: u128,
        tick: u64,
    ) -> Result<ReadoutInterval, BranchError> {
        self.check_full_subject(work.subject)?;
        if work.scale != self.scale {
            return Err(BranchError::ScaleMismatch {
                expected: self.scale,
                actual: work.scale,
            });
        }
        if work.point_center != expected_center {
            return Err(BranchError::CenterMismatch {
                expected: expected_center,
                actual: work.point_center,
            });
        }
        if self.subject.hall_coeff_sup == 0 {
            if work.work_center != 0 {
                return Err(BranchError::InconsistentZeroHallWork);
            }
            return Ok(ReadoutInterval {
                lower: 0,
                upper: 0,
                sign: ReadoutSign::Zero,
            });
        }
        kernel::outward_direct_readout(
            work.work_center,
            work.slope_bound,
            work.quad_bound,
            coord_error,
            self.scale.coord_den.get(),
            tick,
            self.scale.step_den.get(),
        )
        .ok_or(BranchError::ArithmeticLimit)
    }

    fn validate_slab_header(&self, h: SlabHeader) -> Result<(), BranchError> {
        if self.attached_fold.is_some() {
            return Err(BranchError::FoldAlreadyAttached);
        }
        self.check_binding(h.subject, h.scale, h.prev_center)?;
        if h.start_tick != self.frontier_tick || h.start_tick >= h.end_tick {
            return Err(BranchError::DiscontinuousParameter {
                expected_start: self.frontier_tick,
                actual_start: h.start_tick,
                actual_end: h.end_tick,
            });
        }
        let seam_ok = kernel::glues_seam(
            h.seam_center_gap_num,
            self.endpoint_coord_error,
            h.radius_num.get(),
            self.policy.is_strict(),
        )
        .ok_or(BranchError::ArithmeticLimit)?;
        if !seam_ok {
            return Err(BranchError::SeamGluingFailed);
        }
        Ok(())
    }

    fn commit_slab(
        &mut self,
        end_tick: u64,
        end_center: CenterId,
        radius_num: NonZeroU128,
        endpoint_coord_error: u128,
    ) -> Result<SlabReceipt, BranchError> {
        let endpoint_physical_error = kernel::physical_endpoint_error(
            endpoint_coord_error,
            self.scale.lift_num.get(),
            self.scale.lift_den.get(),
        )
        .ok_or(BranchError::ArithmeticLimit)?;
        let slab_count = self
            .slab_count
            .checked_add(1)
            .ok_or(BranchError::ArithmeticLimit)?;
        self.frontier_tick = end_tick;
        self.frontier_center = end_center;
        self.frontier_radius = radius_num.get();
        self.endpoint_coord_error = endpoint_coord_error;
        self.endpoint_physical_error = endpoint_physical_error;
        self.slab_count = slab_count;
        Ok(SlabReceipt {
            frontier_tick: self.frontier_tick,
            midpoint_coord_error: endpoint_coord_error,
            endpoint_physical_error,
            slab_count,
        })
    }

    fn map_slab_err(err: kernel::SlabKernelError) -> BranchError {
        match err {
            kernel::SlabKernelError::InvalidScale | kernel::SlabKernelError::ArithmeticLimit => {
                BranchError::ArithmeticLimit
            }
            kernel::SlabKernelError::NotContractive => BranchError::NotContractive,
            kernel::SlabKernelError::InclusionMargin => BranchError::InclusionMarginFailed,
            kernel::SlabKernelError::EndpointOutsideTube => BranchError::EndpointOutsideTube,
        }
    }

    /// Verify and advance the regular prefix across one closed timestep slab.
    ///
    /// On error, the verifier state is unchanged.
    pub fn push_slab(&mut self, evidence: SlabEvidence) -> Result<SlabReceipt, BranchError> {
        self.validate_slab_header(SlabHeader {
            subject: evidence.subject,
            scale: evidence.scale,
            prev_center: evidence.prev_center,
            start_tick: evidence.start_tick,
            end_tick: evidence.end_tick,
            seam_center_gap_num: evidence.seam_center_gap_num,
            radius_num: evidence.radius_num,
        })?;
        let endpoint_coord_error = kernel::verify_slab(
            evidence.beta_num,
            evidence.gamma_num,
            self.scale.contraction_den.get(),
            evidence.radius_num.get(),
            evidence.endpoint_residual_num,
            self.policy.is_strict(),
        )
        .map_err(Self::map_slab_err)?;
        self.commit_slab(
            evidence.end_tick,
            evidence.end_center,
            evidence.radius_num,
            endpoint_coord_error,
        )
    }

    /// Verify and advance the regular prefix across one closed timestep slab using the sharper
    /// quadratic radii-polynomial self-map `beta + (Z_0 + Z_1 rho / 2) rho <= rho` (Theorem 1).
    ///
    /// On error, the verifier state is unchanged.
    pub fn push_quadratic_slab(
        &mut self,
        evidence: QuadraticSlabEvidence,
    ) -> Result<SlabReceipt, BranchError> {
        self.validate_slab_header(SlabHeader {
            subject: evidence.subject,
            scale: evidence.scale,
            prev_center: evidence.prev_center,
            start_tick: evidence.start_tick,
            end_tick: evidence.end_tick,
            seam_center_gap_num: evidence.seam_center_gap_num,
            radius_num: evidence.radius_num,
        })?;
        let endpoint_coord_error = kernel::verify_quadratic_slab(
            evidence.beta_num,
            evidence.z0_num,
            evidence.z1_rho_num,
            self.scale.contraction_den.get(),
            evidence.radius_num.get(),
            evidence.endpoint_residual_num,
            self.policy.is_strict(),
        )
        .map_err(Self::map_slab_err)?;
        self.commit_slab(
            evidence.end_tick,
            evidence.end_center,
            evidence.radius_num,
            endpoint_coord_error,
        )
    }

    /// Attach a high-precision pointwise enclosure to the current certified frontier (Section 3.2).
    ///
    /// Succeeds when either the certified frontier root ball nests inside the point uniqueness ball
    /// OR the point root ball nests inside the frontier uniqueness tube, proving that the pointwise
    /// root coincides with the anchored branch root.
    pub fn attach_frontier_point(
        &self,
        point: PointAttachmentEvidence,
    ) -> Result<AttachedPointReceipt, BranchError> {
        self.check_binding(point.subject, point.scale, point.frontier_center)?;
        if point.tick != self.frontier_tick {
            return Err(BranchError::PointTickMismatch {
                expected_tick: self.frontier_tick,
                actual_tick: point.tick,
            });
        }
        if point.point_coord_error_num > point.point_uniqueness_radius_num.get() {
            return Err(BranchError::EndpointOutsideTube);
        }
        let frontier_in_point = kernel::glues_seam(
            point.center_gap_num,
            self.endpoint_coord_error,
            point.point_uniqueness_radius_num.get(),
            self.policy.is_strict(),
        )
        .ok_or(BranchError::ArithmeticLimit)?;
        let point_in_frontier = kernel::glues_seam(
            point.center_gap_num,
            point.point_coord_error_num,
            self.frontier_radius,
            self.policy.is_strict(),
        )
        .ok_or(BranchError::ArithmeticLimit)?;
        if !(frontier_in_point || point_in_frontier) {
            return Err(BranchError::SeamGluingFailed);
        }
        let point_physical_error = kernel::physical_endpoint_error(
            point.point_coord_error_num,
            self.scale.lift_num.get(),
            self.scale.lift_den.get(),
        )
        .ok_or(BranchError::ArithmeticLimit)?;
        Ok(AttachedPointReceipt {
            subject: self.subject,
            scale: self.scale,
            policy: self.policy,
            tick: point.tick,
            frontier_center: self.frontier_center,
            point_center: point.point_center,
            frontier_slab_count: self.slab_count,
            point_coord_error: point.point_coord_error_num,
            point_physical_error,
        })
    }

    /// Enclose the direct signed helicity increment `2 h <E_k(g + P x), g>` at an attached
    /// high-precision point certificate (Section 3.2 and Section 9).
    ///
    /// Validates that both the opaque receipt and `work` match this verifier's full subject
    /// declaration (`BranchSubject`), exact scales, margin policy strength (`Strict` refuses
    /// `Closed` receipts), frontier tick, frontier slab count, and the attached `point_center`.
    pub fn enclose_attached_point_readout(
        &self,
        attached: &AttachedPointReceipt,
        work: PointWorkEvidence,
    ) -> Result<ReadoutInterval, BranchError> {
        self.check_full_subject(attached.subject)?;
        if attached.scale != self.scale {
            return Err(BranchError::ScaleMismatch {
                expected: self.scale,
                actual: attached.scale,
            });
        }
        if self.policy.is_strict() && !attached.policy.is_strict() {
            return Err(BranchError::PolicyMismatch {
                expected: self.policy,
                actual: attached.policy,
            });
        }
        if attached.frontier_center != self.frontier_center {
            return Err(BranchError::CenterMismatch {
                expected: self.frontier_center,
                actual: attached.frontier_center,
            });
        }
        if attached.tick != self.frontier_tick {
            return Err(BranchError::PointTickMismatch {
                expected_tick: self.frontier_tick,
                actual_tick: attached.tick,
            });
        }
        if attached.frontier_slab_count != self.slab_count {
            return Err(BranchError::SlabCountMismatch {
                expected: self.slab_count,
                actual: attached.frontier_slab_count,
            });
        }
        self.enclose_work(
            work,
            attached.point_center,
            attached.point_coord_error,
            attached.tick,
        )
    }

    /// Attach a certified strictly concave transverse simple-fold obstruction to the current frontier.
    ///
    /// Verifies `hall_coeff_sup > 0`, subject, scale, `seam_center`, transverse chart contraction,
    /// endpoint intervals, slope sign change, MVT/concavity/peak consistency, and seam identification:
    /// 1. Seam root-identification proof: full-state containment of the transverse/bridge root at
    ///    `frontier_tick` inside `frontier_radius` in the full regular state norm `|.|_X`.
    /// 2. Auxiliary forward cross-chart guard: `|y_c - p(s_0)| + (1 + L) eps <= receiving_radius`
    ///    (which holds under the chart-domain and unit-norm reading/state transfer premises).
    pub fn attach_fold(
        &mut self,
        fold: FoldObstructionEvidence,
    ) -> Result<FoldReceipt, BranchError> {
        if self.attached_fold.is_some() {
            return Err(BranchError::FoldAlreadyAttached);
        }
        if self.subject.hall_coeff_sup == 0 {
            return Err(BranchError::FoldImpossibleForZeroHall);
        }
        self.check_binding(fold.subject, fold.scale, fold.seam_center)?;
        // Intersect the fold's incoming slope interval at s_lo with the bridge's lower bound.
        let eff_left_slope_lo = match fold.attachment {
            FoldAttachment::DirectAtFrontier => fold.left_slope_lower_num.get(),
            FoldAttachment::MonotoneBridge {
                bridge_slope_lower_num,
                ..
            } => fold
                .left_slope_lower_num
                .get()
                .max(bridge_slope_lower_num.get()),
        };
        let bracket = kernel::verify_fold_chart(
            fold.chart_beta_num,
            fold.chart_gamma_num,
            self.scale.contraction_den.get(),
            fold.target_radius_num.get(),
            fold.left_endpoint_residual_num,
            self.policy.is_strict(),
            fold.left_endpoint_lower_tick,
            fold.left_endpoint_upper_tick,
            fold.right_endpoint_lower_tick,
            fold.right_endpoint_upper_tick,
            self.scale.step_den.get(),
            eff_left_slope_lo,
            fold.left_slope_upper_num.get(),
            fold.right_slope_neg_lower_num.get(),
            fold.right_slope_neg_upper_num.get(),
            fold.concavity_lower_num.get(),
            fold.chart_width_num.get(),
            fold.slope_scale.get(),
        )
        .map_err(|err| match err {
            kernel::FoldKernelError::InvalidParameters
            | kernel::FoldKernelError::InvalidBracket => BranchError::InvalidFoldBracket,
            kernel::FoldKernelError::ChartNotContractive => BranchError::NotContractive,
            kernel::FoldKernelError::ChartInclusionMargin => BranchError::InclusionMarginFailed,
            kernel::FoldKernelError::ChartEndpointOutsideTube => BranchError::EndpointOutsideTube,
            kernel::FoldKernelError::ArithmeticLimit => BranchError::ArithmeticLimit,
        })?;
        // Verify full-state seam containment (root proof) plus auxiliary cross-chart guard,
        // carrying exact rational contraction errors through both norm transfers.
        let (receiving_radius, frontier_err_num, frontier_err_den) = match fold.attachment {
            FoldAttachment::DirectAtFrontier => {
                if fold.left_endpoint_lower_tick != self.frontier_tick
                    || fold.left_endpoint_upper_tick != self.frontier_tick
                {
                    return Err(BranchError::FoldAttachmentTickMismatch {
                        expected_frontier: self.frontier_tick,
                        actual_start: fold.left_endpoint_lower_tick,
                        actual_end: fold.left_endpoint_upper_tick,
                    });
                }
                (
                    fold.target_radius_num.get(),
                    bracket.left_root_err_num,
                    bracket.left_root_err_den,
                )
            }
            FoldAttachment::MonotoneBridge {
                bridge_start_tick,
                bridge_beta_num,
                bridge_gamma_num,
                bridge_radius_num,
                frontier_bridge_residual_num,
                bridge_slope_lower_num: _,
                fold_seam_center_gap_num,
                fold_to_bridge_norm_num,
                fold_to_bridge_norm_den,
            } => {
                if bridge_start_tick != self.frontier_tick
                    || fold.left_endpoint_lower_tick < bridge_start_tick
                {
                    return Err(BranchError::FoldAttachmentTickMismatch {
                        expected_frontier: self.frontier_tick,
                        actual_start: bridge_start_tick,
                        actual_end: fold.left_endpoint_lower_tick,
                    });
                }
                let (bridge_err_num, bridge_err_den) = kernel::verify_slab_rational(
                    bridge_beta_num,
                    bridge_gamma_num,
                    self.scale.contraction_den.get(),
                    bridge_radius_num.get(),
                    frontier_bridge_residual_num,
                    self.policy.is_strict(),
                )
                .map_err(Self::map_slab_err)?;
                let fold_in_bridge = kernel::scaled_rational_ball_contained(
                    fold_seam_center_gap_num,
                    bracket.left_root_err_num,
                    bracket.left_root_err_den,
                    fold_to_bridge_norm_num.get(),
                    fold_to_bridge_norm_den.get(),
                    bridge_radius_num.get(),
                    self.policy.is_strict(),
                )
                .ok_or(BranchError::ArithmeticLimit)?;
                if !fold_in_bridge {
                    return Err(BranchError::SeamGluingFailed);
                }
                (bridge_radius_num.get(), bridge_err_num, bridge_err_den)
            }
        };
        let chart_root_in_frontier = kernel::scaled_rational_ball_contained(
            fold.full_state_seam_gap_num,
            frontier_err_num,
            frontier_err_den,
            fold.state_projection_num.get(),
            fold.state_projection_den.get(),
            self.frontier_radius,
            self.policy.is_strict(),
        )
        .ok_or(BranchError::ArithmeticLimit)?;
        if !chart_root_in_frontier {
            return Err(BranchError::SeamGluingFailed);
        }
        let seam_ok = kernel::glues_chart_change(
            fold.seam_center_gap_num,
            self.endpoint_coord_error,
            fold.lipschitz_num,
            fold.lipschitz_den.get(),
            receiving_radius,
            self.policy.is_strict(),
        )
        .ok_or(BranchError::ArithmeticLimit)?;
        if !seam_ok {
            return Err(BranchError::SeamGluingFailed);
        }
        let receipt = FoldReceipt {
            attached_frontier_tick: self.frontier_tick,
            fold_lower_tick: bracket.lower_tick,
            fold_upper_tick: bracket.upper_tick,
        };
        self.attached_fold = Some(receipt);
        Ok(receipt)
    }

    /// Query the branch-identity disposition at a requested step size `target_tick / step_den`.
    ///
    /// When a simple fold is attached, ticks in `(frontier_tick, fold_lower_tick]` are certified
    /// inside the regular anchored prefix by the incoming monotone arc (without assigning the
    /// regular frontier's pointwise endpoint error to those ticks), ticks in
    /// `(fold_lower_tick, fold_upper_tick]` remain unresolved inside the fold bracket, and ticks
    /// strictly above `fold_upper_tick` are obstructed.
    pub const fn query(&self, target_tick: u64) -> QueryDisposition {
        if target_tick == self.frontier_tick {
            QueryDisposition::CertifiedEndpoint {
                tick: self.frontier_tick,
                midpoint_coord_error: self.endpoint_coord_error,
                endpoint_physical_error: self.endpoint_physical_error,
            }
        } else if target_tick < self.frontier_tick {
            QueryDisposition::InsideCertifiedPrefix {
                frontier_tick: self.frontier_tick,
            }
        } else if let Some(fold) = self.attached_fold {
            if target_tick <= fold.fold_lower_tick {
                QueryDisposition::InsideCertifiedPrefix {
                    frontier_tick: fold.fold_lower_tick,
                }
            } else if target_tick > fold.fold_upper_tick {
                QueryDisposition::Obstructed {
                    fold_upper_tick: fold.fold_upper_tick,
                }
            } else {
                QueryDisposition::Unresolved {
                    frontier_tick: fold.fold_lower_tick,
                }
            }
        } else {
            QueryDisposition::Unresolved {
                frontier_tick: self.frontier_tick,
            }
        }
    }

    /// Enclose the direct signed helicity increment `2 h <E_k(g + P x), g>` at the current
    /// certified frontier endpoint using its sharpened regular chart coordinate error.
    ///
    /// Requires `work` to match this verifier's full subject declaration, exact scales, and
    /// `frontier_center`.
    pub fn enclose_frontier_readout(
        &self,
        work: PointWorkEvidence,
    ) -> Result<ReadoutInterval, BranchError> {
        self.enclose_work(
            work,
            self.frontier_center,
            self.endpoint_coord_error,
            self.frontier_tick,
        )
    }
}
