//! Core-only, Charon/Aeneas-ready verification kernels for these verification frontiers:
//! - [`audit_unpinned_singular_shock_core`] / [`classify_conditional_transonic_sh3`]: consistent
//!   equilibrium reservoir check (`T_- = I_- = 3 / (10 s)`), exact polynomial entropy excess
//!   factorization, unpinned singular fast-plus-exchange sonic clearance `D_+ > 0` on `(1, 19/15)`,
//!   conditional transonic exclusion (SH3) on `(19/15, 9/5]`, and `C(J/2) < 0` necessity flag.
//! - [`audit_mac_wall_weight_and_slip`] / [`audit_collocated_noslip_cokernel_and_cubic_cliff`]:
//!   exact MAC tangential wall-weight corner ceiling and Robin slip length, exact 3D collocated
//!   centered no-slip gradient nullity (`dim ker(G) = dim coker(G^T) = 4(n_x + n_y + n_z) + 4`),
//!   and universal 3-point slope-jump cubic cliff lower bound with sharp `p = 5/2` exponent flag.
//! - [`verify_sextic_endpoint_repair_bracket`] /
//!   [`verify_5cell_conducting_box_circulation`] /
//!   [`verify_300face_circulation_and_f3_extraction`]: full 16-digit `U512` exact isolating
//!   bracket for `9 C^6 - 54 C^5 - 63 C^4 + 36 C^3 - 9 C^2 - 6 C - 1 = 0`, exact 300-face 125-cell
//!   conducting-box circulation divergence/boundary/cap audit evaluating the quartic relaxed
//!   witness to `1_431_896_709 / 134_217_728 > 10`, and exact 5-cell bulk/wall `F_3` extraction.
//!
//! Designed for Charon/Aeneas extraction: `core`-only, zero heap allocations, explicit `while`
//! loops, zero closures, zero `?`, zero floats, and zero 128-bit division.

#![allow(clippy::question_mark, clippy::too_many_arguments)]

mod exact_repair_circulation;
mod pressure_obstructions;
mod unpinned_shocks;

pub use exact_repair_circulation::{
    CANONICAL_300FACE_PLANES, ConductingBoxCirculationAudit, F3ExtractionAudit, MAX_SEXTIC_DEN,
    MAX_SEXTIC_NUM, QUARTIC_EVAL_SCALE_2_30, SexticRepairBracketAudit, SexticRepairBracketParams,
    verify_5cell_conducting_box_circulation, verify_300face_circulation_and_f3_extraction,
    verify_sextic_endpoint_repair_bracket,
};
#[cfg(test)]
pub(crate) use exact_repair_circulation::{build_planar_f3_planes, verify_planar_f3_stencil};
pub use pressure_obstructions::{
    MAX_COKERNEL_CELLS, MAX_PRESSURE_PARAM, MacWallWeightAudit, MacWallWeightParams,
    ThreePointCubicCliffAudit, ThreePointCubicCliffParams,
    audit_collocated_noslip_cokernel_and_cubic_cliff, audit_mac_wall_weight_and_slip,
};
pub use unpinned_shocks::{
    ConditionalTransonicAudit, ConditionalTransonicParams, MAX_UNPINNED_SHOCK_PARAM,
    UnpinnedShockCoreAudit, UnpinnedShockCoreParams, UnpinnedShockMaterial, UnpinnedShockRegime,
    audit_unpinned_singular_shock_core, classify_conditional_transonic_sh3,
};

/// Rejection codes returned by `unpinned_shock_exact_repair_cert::kernel` routines.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum UnpinnedShockRepairReject {
    /// Positivity, interval ordering, cell count, cap, or grid bound failed.
    Domain,
    /// Certificate inequality, sign change, or margin check failed.
    MarginFailed,
    /// Exact divergence, polynomial factorization, or extraction identity failed.
    IdentityFailed,
    /// Checked fixed-width integer arithmetic overflowed.
    Overflow,
}
