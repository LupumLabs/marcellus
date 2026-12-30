//! Pure safe `core`-only Tier-1 kernels for conducting-wall 3D Yee stress/Cartan
//! bounds, zero-ghost cubic and quartic `C^1` boundary solenoidal splines, 4D fold
//! Krawczyk and square-root-free guide-field slab-corridor certificates, sealed
//! signed-interval quotient verification, and cancellation-free close-input Biermann
//! entropy weights.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit
//! `while` loops, zero closures, zero `?`, zero floats, and zero 128-bit division
//! intrinsics.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

pub use crate::outward_log::kernel::U256;

mod high_order_splines;
mod quotient_biermann;
mod sbp_box;
mod splines;
mod topology;
mod wall_stress;

pub use high_order_splines::{
    HighOrderSplineEval1D, HighOrderSplineKind, MAX_HIGH_ORDER_SPLINE_DEN,
    TraceFreeJacobianEnvelope, Width4ParityClass, classify_width4_c2_parity_perturbation,
    eval_1d_high_order_c2_spline_exact, verify_trace_free_3x3_jacobian_envelope,
};
pub use quotient_biermann::{
    CloseBiermannWeightQ64, DyadicIv, SignedI256, enclose_close_biermann_weight,
    verify_interval_quotient_enclosure,
};
pub use sbp_box::{
    MAX_SBP_BOX_INTERVALS, Sbp1DContractSummary, SbpBoxOrder, SbpPolarizedStabilityParams,
    verify_sbp_1d_operator_contract, verify_sbp_normal_only_wall_traction,
    verify_sbp_polarized_stability_constant, verify_sbp_two_point_maxwell_pointwise,
};
pub use splines::{
    CellBoundarySide, CellWallMask, ReproducingCellClass, ReproducingSplineEval1D,
    ReproducingSplineOrder, SplineBasisEval1D, SplineOrder, classify_axis_cell,
    eval_1d_reproducing_c1_spline_exact, eval_1d_spline_basis_exact, stencil_first_global_node,
    verify_wall_cell_div_free,
};
pub use topology::{
    AffineCorridorFrame, AffineCorridorStepParams, FoldCofactorIntervalParams,
    FoldKrawczyk4DParams, FoldOrientation, GuideFieldCorridorParams, SeamFoldParams,
    WindingExclusionParams, verify_4d_fold_cofactor_sign, verify_4d_fold_krawczyk,
    verify_affine_corridor_step, verify_guide_field_slab_corridor, verify_seam_fold_certificate,
    verify_winding_exclusion,
};
pub use wall_stress::{
    CirculationDualitySummary, CirculationFace, MAX_CIRCULATION_CELLS, MAX_CIRCULATION_FACES,
    MacCartanMarginParams, ResistiveSbpWallRateParams, WallRt0ReactionParams,
    WhitneySmoothHelicityParams, YeeConsistencyFloorParams, YeeFloorRegime,
    verify_circulation_weak_duality, verify_mac_cartan_anisotropic_margin, verify_q1_nonneg_cone,
    verify_resistive_sbp_wall_rate, verify_whitney_smooth_helicity_ledger_bound,
    verify_yee_slab_consistency_floor, verify_yee_wall_rt0_reaction,
};
/// Inclusive cap (`1024`) on the rational evaluation denominator `t_den` in
/// [`eval_1d_spline_basis_exact`](super::eval_1d_spline_basis_exact) so `2 * t_den^4 <= 2^41` fits well inside `i128`.
pub const MAX_SPLINE_EVAL_DEN: u64 = 1_024;

/// Maximum dyadic scale shift (`128`) accepted by [`verify_interval_quotient_enclosure`](super::verify_interval_quotient_enclosure) so
/// `2^scale_bits * U256` fits cleanly inside `U512` (`<= 384` bits).
pub const MAX_QUOTIENT_SCALE_BITS: u32 = 128;

/// Fixed-point fractional bits (`64`) for [`enclose_close_biermann_weight`](super::enclose_close_biermann_weight).
pub const BIERMANN_Q64_BITS: u32 = 64;

/// Fail-closed rejection reason shared across `wall_yee_spline_cert` Tier-1 kernels.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum WallCertReject {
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
