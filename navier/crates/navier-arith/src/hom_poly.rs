//! Fixed-width homogeneous Bernstein polynomial, outward-dyadic price enclosure,
//! degree-12 de Casteljau bisection, dual-price LP observations and Schur bounds.

#![deny(missing_docs)]

pub mod cyclic;
pub mod jet;
pub mod kernel;
pub mod schur;

pub use kernel::{
    DEG12, DEG12_SLOTS, Deg12HalvesResult, DwrSignedMarginInput, EnergyEnstrophySubstepInput,
    HOM_COEFF_SLOTS, HOM_MAT_MAX_DEG, HOM_MAT_MAX_DIM, HOM_MAT_MAX_ROWS, HOM_MAT_ROW_DEG,
    HOM_MAT_ROW_SLOTS, HOM_MAT_ROW_TOTAL, HOM_MAT_SLOTS, HOM_MAT_TOTAL, HOM_MAT_TRI,
    HOM_MAT_ZERO_ROW, HOM_MAX_DEGREE, HOM_POLY_ZERO, HomMatrixFactorRow, HomPoly, HomPolyResult,
    HomStatus, I256, I256_ZERO, MixedDualBoundInput, ParametricContinuationGateInput,
    SYM_DD_MAX_DIM, SYM_DD_MAX_RANK, SobolevSubstepInput, TEMPORAL_BLOCK_MAX_DIM, U512, U512_ZERO,
    WeightedMatrix2x2Input, check_content_reduction, check_dual_price_bound,
    check_dwr_signed_margin, check_energy_enstrophy_substep, check_fraction_reduction,
    check_hom_endpoint_match, check_hom_matrix_factor_dd, check_mixed_dual_terminal_bound,
    check_outward_dyadic_bracket, check_parametric_continuation_gate,
    check_radii_polynomial_contraction, check_relative_gap_le, check_residual_energy_primitive,
    check_signed_outward_dyadic_bracket, check_sobolev_barrier_substep,
    check_sym_matrix_factor_dd_deg0, check_temporal_block_majorant, check_u512_product_lt_shifted,
    check_weighted_matrix_contraction_2x2, de_casteljau_halves_deg12, hom_add_aligned,
    hom_add_dyadic_aligned, hom_binom_16, hom_controls_nonneg, hom_controls_positive, hom_deriv,
    hom_elevate, hom_elevate_one, hom_equal, hom_mat_entry_index_checked,
    hom_mat_row_index_checked, hom_mat_upper_slot_checked, hom_mul, hom_wronskian, i256_add,
    i256_from_i64, i256_from_i128, i256_is_canonical, i256_mag_is_zero, i256_mul, i256_mul_u64,
    i256_neg, i256_sub, mul_mag4_full, sym_dd_factor_index_checked, sym_dd_upper_slot_checked,
    u256_shl_to_u512, u512_add, u512_cmp, u512_from_u64, u512_is_zero, validate_hom_poly,
};

#[cfg(test)]
mod tests;
