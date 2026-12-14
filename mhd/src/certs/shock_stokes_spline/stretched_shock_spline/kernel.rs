//! Core-only, Charon/Aeneas-ready verification kernels for in-house frontiers
//! - [`verify_curved_roof_obstruction`] / [`classify_all_sonic_second_green_cutoff`]: individual
//!   capped curved-roof 2T shock cubed-rational obstruction witnesses strictly above the
//!   mathematical limiting threshold `s_0` (capped resolution leaves a small gap above `s_0`) and
//!   sharp `s = 9/5` all-sonic second-Green long-range dichotomy.
//! - [`audit_stretched_block_transfer`] / [`verify_noslip_corner_and_envelope_pareto`]: signed
//!   stretched block transfer variance certificates (`<= 5`-cell row stencil under deterministic
//!   pairing, `<= 6`-cell row stencil under unrestricted `{2, 3}`-block DP), strong no-slip MAC
//!   corner obstruction, universal symmetric local-weight Pareto impossibility, and global
//!   smooth-envelope rescue.
//! - [`verify_two_pattern_primal_ceiling_below_target`] /
//!   [`verify_endpoint_c3_repair_regularity_bracket`] /
//!   [`verify_c2_flux_single_piece_jet_and_wall`]: unconditional `< 10` quartic primal ceiling on
//!   the two-pattern spline relaxation, certified universal `W^{4, infinity}` dual lower
//!   bound `864000/124789` and 4-piece reference witness cap `317/45` for one-sided `C^3` endpoint
//!   repairs, and single-piece `C^2`-flux third-jet and wall-compatibility checks.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

mod shocks;
mod spline_bounds;
mod stretched_noslip;

pub use shocks::{
    CurvedRoofObstructionParams, CurvedRoofObstructionSummary, MAX_DYADIC_EXP, MAX_SHOCK_PARAM,
    MAX_SONIC_PARAM, ShockMaterialNorm, SonicSecondGreenParams, SonicSecondGreenVerdict,
    classify_all_sonic_second_green_cutoff, verify_curved_roof_obstruction,
};
pub use spline_bounds::{
    EndpointRepairQuarticParams, EndpointRepairRegularityAudit, MAX_BULK_ETA_COEFFS, MAX_JET_PARAM,
    MAX_PRIMAL_PANELS, MAX_PRIMAL_TARGET_PARAM, MAX_REPAIR_KNOT_DEN, MAX_REPAIR_SLOPE_DEN,
    MAX_REPAIR_SLOPE_NUM_ABS, SinglePieceC2JetParams, TwoPatternPrimalCeilingSummary,
    verify_c2_flux_single_piece_jet_and_wall, verify_endpoint_c3_repair_regularity_bracket,
    verify_two_pattern_primal_ceiling_below_target,
};
pub use stretched_noslip::{
    ExactRatioU128, MAX_BLOCK_TRANSFER_CELLS, MAX_BLOCK_TRANSFER_WIDTH, MAX_NOSLIP_PARAM,
    MAX_TRANSFER_TARGET_PARAM, NoslipCornerParetoParams, NoslipCornerParetoSummary,
    StretchedBlockTransferAudit, audit_stretched_block_transfer,
    verify_noslip_corner_and_envelope_pareto,
};

/// Rejection codes returned by `stretched_shock_spline_cert::kernel` routines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum StretchedShockSplineReject {
    /// Positivity, interval ordering, grid size, or documented parameter cap failed.
    Domain,
    /// Required certificate inequality or margin check failed.
    MarginFailed,
    /// Exact moment, third-jet, or wall-endpoint polynomial identity failed.
    IdentityFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}
