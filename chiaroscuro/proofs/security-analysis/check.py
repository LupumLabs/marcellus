#!/usr/bin/env python3
"""Integrity-check and replay the Security Analysis Lean 4 proof package.

Python 3.11+ and the standard library suffice for the default, read-only check.
This default validates manifest pins, production source hashes, generated Lean
hashes, zero local stdlib models, zero forbidden declarations or holes across
generated and hand-written proof files, and AxiomAudit coverage.

Fresh extraction and Lean proof replay (no downloads or tool builds):
  python3 check.py --regenerate --lean-check \
    --aeneas-root /path/to/aeneas \
    --rust-bin /path/to/rust/nightly/bin \
    --lean-bin /path/to/lean/bin \
    --evidence-dir NEW_DIR

Lean checking copies project sources to a fresh directory, disables project
artifact restoration, and trusts only the existing pinned upstream package
caches under .lake/packages. Evidence is create-only; accepted source hashes,
generated Lean, package pins, and theorems are never mutated.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass, field
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import signal
import subprocess
import tarfile
import tempfile
import time
import tomllib


class CheckError(RuntimeError):
    """An integrity, tool-pin, translation, or proof-replay failure."""


MAX_JSON_BYTES = 16 * 1024 * 1024
MAX_LLBC_BYTES = 64 * 1024 * 1024
MAX_LOG_BYTES = 16 * 1024 * 1024
MAX_ARCHIVE_BYTES = 128 * 1024 * 1024
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}

THEOREMS = [
    "SecurityAnalysis.mul_u128_wide_spec",
    "SecurityAnalysis.cmp_u256_spec",
    "SecurityAnalysis.cmp_u128_ratio_spec",
    "SecurityAnalysis.gcd_u128_spec",
    "SecurityAnalysis.u128_to_non_negative_i128_spec",
    "SecurityAnalysis.non_negative_i128_to_u128_spec",
    "SecurityAnalysis.negative_i128_magnitude_spec",
    "SecurityAnalysis.negate_u128_to_i128_spec",
    "SecurityAnalysis.checked_sub_u128_to_i128_spec",
    "SecurityAnalysis.checked_sub_i128_u128_spec",
    "SecurityAnalysis.abs_i128_to_u128_spec",
    "SecurityAnalysis.add_u256_u128_spec",
    "SecurityAnalysis.sub_u256_to_u128_spec",
    "SecurityAnalysis.acc_add_i128_spec",
    "SecurityAnalysis.acc_abs_u128_spec",
    "SecurityAnalysis.acc_to_i128_spec",
    "SecurityAnalysis.compute_asset_floors_spec",
    "SecurityAnalysis.asset_floors_monotonic_ladder",
    "SecurityAnalysis.asset_floors_balance_sheet_identity",
    "SecurityAnalysis.compute_scaled_liquidating_value_spec",
    "SecurityAnalysis.liquidating_value_upper_bound",
    "SecurityAnalysis.liquidating_value_cash_floor",
    "SecurityAnalysis.liquidating_value_weight_monotone",
    "SecurityAnalysis.reduce_rational_u128_spec",
    "SecurityAnalysis.stock_split_adjust_spec",
    "SecurityAnalysis.stock_split_claim_invariance",
    "SecurityAnalysis.stock_split_composition",
    "SecurityAnalysis.adjust_conversion_price_spec",
    "SecurityAnalysis.weighted_average_bounds",
    "SecurityAnalysis.full_ratchet_dominates_weighted_average",
    "SecurityAnalysis.classify_coverage_spec",
    "SecurityAnalysis.evaluate_waterfall_spec",
    "SecurityAnalysis.waterfall_conservation",
    "SecurityAnalysis.waterfall_overall_coverage_monotone",
    "SecurityAnalysis.waterfall_deficit_qualitative",
    "SecurityAnalysis.claim_eps_lt_spec",
    "SecurityAnalysis.sort_claims_by_incremental_eps_spec",
    "SecurityAnalysis.evaluate_diluted_earning_power_spec",
    "SecurityAnalysis.dilution_deficit_invariance",
    "SecurityAnalysis.dilution_monotone_non_increasing",
    "SecurityAnalysis.dilution_global_subset_optimality",
    "SecurityAnalysis.step_holding_tier_spec",
    "SecurityAnalysis.tier_non_negative_overall_earnings_spec",
    "SecurityAnalysis.evaluate_corporate_pyramid_spec",
    "SecurityAnalysis.pyramid_economic_equity_monotone",
    "SecurityAnalysis.pyramid_overall_coverage_collapse",
    "SecurityAnalysis.pyramid_structural_subordination_wipeout",
    "SecurityAnalysis.evaluate_clean_surplus_spec",
    "SecurityAnalysis.clean_surplus_telescoping_conservation",
    "SecurityAnalysis.clean_surplus_zero_bypass_exact_articulation",
    "SecurityAnalysis.clean_surplus_bypass_l1_linf_bound",
    "SecurityAnalysis.clean_surplus_max_bypass_attained",
    "SecurityAnalysis.reduce_rational_i128_spec",
    "SecurityAnalysis.add_rational_i128_spec",
    "SecurityAnalysis.evaluate_unconsolidated_subsidiaries_spec",
    "SecurityAnalysis.subsidiary_reconciliation_conservation",
    "SecurityAnalysis.subsidiary_distortion_sign_direction",
    "SecurityAnalysis.subsidiary_abandonable_loss_bracket",
    "SecurityAnalysis.evaluate_income_bond_schedule_spec",
    "SecurityAnalysis.income_bond_arrearage_conservation",
    "SecurityAnalysis.income_bond_non_cumulative_zero_arrears",
    "SecurityAnalysis.income_bond_dividend_stopper_sound",
    "SecurityAnalysis.income_bond_overall_coverage_never_exceeds_senior",
    "SecurityAnalysis.scale_u128_by_ratio_spec",
    "SecurityAnalysis.add_u128_and_rational_spec",
    "SecurityAnalysis.div_rational_by_u128_spec",
    "SecurityAnalysis.evaluate_participating_allocation_spec",
    "SecurityAnalysis.participating_pool_conservation",
    "SecurityAnalysis.participating_westinghouse_dominance",
    "SecurityAnalysis.participating_cap_monotonicity",
    "SecurityAnalysis.participating_pool_monotonicity",
    "SecurityAnalysis.max_slack_preserving_ratio_spec",
    "SecurityAnalysis.evaluate_covenant_clause_spec",
    "SecurityAnalysis.evaluate_indenture_covenants_spec",
    "SecurityAnalysis.covenant_dividend_ceiling_sound",
    "SecurityAnalysis.covenant_dividend_ceiling_sharp",
    "SecurityAnalysis.covenant_remedy_escalation_sound",
    "SecurityAnalysis.covenant_threshold_monotonicity",
    "SecurityAnalysis.compute_margin_of_safety_spec",
    "SecurityAnalysis.coverage_outcome_lt_spec",
    "SecurityAnalysis.evaluate_multi_year_coverage_spec",
    "SecurityAnalysis.coverage_min_le_average_le_max",
    "SecurityAnalysis.coverage_pro_forma_debt_growth_dominance",
    "SecurityAnalysis.coverage_margin_of_safety_identity",
    "SecurityAnalysis.coverage_deficit_period_detection",
    "SecurityAnalysis.evaluate_reserve_smoothing_spec",
    "SecurityAnalysis.reserve_balance_conservation",
    "SecurityAnalysis.reserve_earnings_reconciliation",
    "SecurityAnalysis.reserve_pure_income_self_canceling",
    "SecurityAnalysis.reserve_wilson_swift_surplus_pipeline_law",
    "SecurityAnalysis.reserve_distortion_l1_linf_bound",
    "SecurityAnalysis.reserve_peak_distortion_attained",
    "SecurityAnalysis.scaled_u128_sub_two_u128_spec",
    "SecurityAnalysis.normalized_earnings_rational_spec",
    "SecurityAnalysis.evaluate_depreciation_normalization_spec",
    "SecurityAnalysis.depreciation_three_way_decomposition",
    "SecurityAnalysis.depreciation_earnings_conservation",
    "SecurityAnalysis.depreciation_writedown_artifice_overstatement",
    "SecurityAnalysis.depreciation_hall_printing_surplus_bypass",
    "SecurityAnalysis.depreciation_rate_monotonicity",
    "SecurityAnalysis.depreciation_zero_distortion_exact_match",
    "SecurityAnalysis.evaluate_capitalization_leverage_spec",
    "SecurityAnalysis.evaluate_leverage_sensitivity_spec",
    "SecurityAnalysis.capitalization_dupont_leverage_identity",
    "SecurityAnalysis.capitalization_leverage_crossover_law",
    "SecurityAnalysis.capitalization_unlevered_roe_equals_roic",
    "SecurityAnalysis.capitalization_amplification_identity",
    "SecurityAnalysis.capitalization_sensitivity_amplification_law",
    "SecurityAnalysis.capitalization_senior_charge_monotonicity",
    "SecurityAnalysis.div_rational_u128_spec",
    "SecurityAnalysis.add_i128_and_rational_u128_spec",
    "SecurityAnalysis.evaluate_lease_coverage_spec",
    "SecurityAnalysis.lease_coverage_conservation",
    "SecurityAnalysis.lease_graham_dodd_simplified_formula",
    "SecurityAnalysis.lease_coverage_compression_theorem",
    "SecurityAnalysis.lease_inclusion_and_cap_rate_monotonicity",
    "SecurityAnalysis.lease_effective_leverage_dominance_and_zero_rental",
    "SecurityAnalysis.acc_sub_i128_spec",
    "SecurityAnalysis.evaluate_nonrecurrent_audit_spec",
    "SecurityAnalysis.nonrecurrent_three_way_bridge",
    "SecurityAnalysis.nonrecurrent_overstatement_decomposition",
    "SecurityAnalysis.nonrecurrent_reclassification_invariance",
    "SecurityAnalysis.nonrecurrent_manhattan_asymmetry_law",
    "SecurityAnalysis.nonrecurrent_gulf_oil_sign_reversal",
    "SecurityAnalysis.nonrecurrent_clean_and_l1_linf_bound",
    "SecurityAnalysis.evaluate_working_capital_spec",
    "SecurityAnalysis.working_capital_liquidity_ladder",
    "SecurityAnalysis.working_capital_current_ratio_threshold_law",
    "SecurityAnalysis.working_capital_acid_test_inventory_equivalence",
    "SecurityAnalysis.working_capital_inventory_share_bounds",
    "SecurityAnalysis.working_capital_window_dressing_law",
    "SecurityAnalysis.working_capital_voluntary_reserve_book_value_law",
    "SecurityAnalysis.working_capital_liability_monotonicity",
    "SecurityAnalysis.combine_wide_int_and_ratio_spec",
    "SecurityAnalysis.evaluate_debt_discount_spec",
    "SecurityAnalysis.debt_discount_life_conservation",
    "SecurityAnalysis.debt_discount_earnings_interest_conservation",
    "SecurityAnalysis.debt_discount_surplus_writeoff_artifice_law",
    "SecurityAnalysis.debt_discount_coverage_illusion_law",
    "SecurityAnalysis.debt_discount_par_issuance_and_premium_laws",
    "SecurityAnalysis.debt_discount_proceeds_and_term_monotonicity",
    "SecurityAnalysis.warrant_strike_lt_spec",
    "SecurityAnalysis.sort_warrants_by_strike_spec",
    "SecurityAnalysis.evaluate_warrant_dilution_spec",
    "SecurityAnalysis.warrant_full_exercise_equity_conservation",
    "SecurityAnalysis.warrant_single_tranche_bvps_direction_law",
    "SecurityAnalysis.warrant_zero_return_eps_dilution_law",
    "SecurityAnalysis.warrant_proceeds_return_crossover_law",
    "SecurityAnalysis.warrant_min_bvps_global_subset_optimality",
    "SecurityAnalysis.evaluate_dividend_policy_spec",
    "SecurityAnalysis.dividend_earnings_and_equity_conservation",
    "SecurityAnalysis.dividend_payout_retention_and_growth_identity",
    "SecurityAnalysis.dividend_coverage_reciprocal_and_surplus_law",
    "SecurityAnalysis.stock_dividend_zero_wealth_ownership_invariance",
    "SecurityAnalysis.stock_dividend_surplus_depletion_law",
    "SecurityAnalysis.dividend_zero_stock_dividend_identity",
    "SecurityAnalysis.dividend_cash_payout_monotonicity",
    "SecurityAnalysis.evaluate_wasting_asset_depletion_spec",
    "SecurityAnalysis.depletion_reserve_exhaustion_conservation",
    "SecurityAnalysis.depletion_earnings_charge_conservation",
    "SecurityAnalysis.depletion_omission_anaconda_artifice_law",
    "SecurityAnalysis.depletion_marland_oil_drilling_switch_law",
    "SecurityAnalysis.depletion_dividend_return_of_capital_conservation_and_illusion",
    "SecurityAnalysis.depletion_remaining_life_conservation",
    "SecurityAnalysis.depletion_cost_base_and_extraction_monotonicity",
    "SecurityAnalysis.evaluate_debt_maturity_wall_spec",
    "SecurityAnalysis.debt_maturity_telescoping_cash_conservation",
    "SecurityAnalysis.debt_maturity_stokely_current_ratio_compression_law",
    "SecurityAnalysis.debt_maturity_dividend_suspension_dominance_law",
    "SecurityAnalysis.debt_maturity_peak_shortfall_sufficiency_and_sharpness",
    "SecurityAnalysis.debt_maturity_first_wall_minimality_law",
    "SecurityAnalysis.debt_maturity_concentration_and_bank_share_bounds",
    "SecurityAnalysis.debt_maturity_sinking_fund_frontloading_and_cash_monotonicity",
    "SecurityAnalysis.evaluate_income_source_spec",
    "SecurityAnalysis.income_source_earnings_and_per_share_conservation",
    "SecurityAnalysis.income_source_cost_interest_equivalence_law",
    "SecurityAnalysis.income_source_price_leverage_amplification_law",
    "SecurityAnalysis.income_source_high_cost_producer_dominance_law",
    "SecurityAnalysis.income_source_blended_return_weighted_average_law",
    "SecurityAnalysis.income_source_earnings_share_decomposition_law",
    "SecurityAnalysis.income_source_zero_passive_and_zero_shift_identities",
    "SecurityAnalysis.add_u256_spec",
    "SecurityAnalysis.sub_u256_spec",
    "SecurityAnalysis.div_rem_u256_by_u128_spec",
    "SecurityAnalysis.gcd_u256_u128_spec",
    "SecurityAnalysis.reduce_u256_over_u128_spec",
    "SecurityAnalysis.reduce_signed_u256_over_u128_spec",
    "SecurityAnalysis.evaluate_wc_conversion_spec",
    "SecurityAnalysis.wc_conversion_liquidity_decomposition",
    "SecurityAnalysis.wc_conversion_haircut_wedge_identity",
    "SecurityAnalysis.wc_conversion_manhattan_shirt_paradox_law",
    "SecurityAnalysis.wc_conversion_us_rubber_expansion_drag_law",
    "SecurityAnalysis.wc_conversion_liquidating_total_return_conservation",
    "SecurityAnalysis.wc_conversion_full_realization_collapse",
    "SecurityAnalysis.wc_conversion_inventory_to_cash_dominance",
    "SecurityAnalysis.evaluate_earnings_record_spec",
    "SecurityAnalysis.earnings_record_order_and_average_bracket",
    "SecurityAnalysis.earnings_record_mad_half_range_bound",
    "SecurityAnalysis.earnings_record_stability_characterization",
    "SecurityAnalysis.earnings_record_drawdown_and_monotonicity_law",
    "SecurityAnalysis.earnings_record_partition_and_deficit_qualitative_law",
    "SecurityAnalysis.earnings_record_half_period_conservation",
    "SecurityAnalysis.earnings_record_shift_invariance",
    "SecurityAnalysis.evaluate_book_tax_divergence_spec",
    "SecurityAnalysis.book_tax_divergence_conservation",
    "SecurityAnalysis.book_tax_park_tilford_padding_law",
    "SecurityAnalysis.book_tax_statutory_match_identity",
    "SecurityAnalysis.book_tax_effective_rate_bracket_law",
    "SecurityAnalysis.book_tax_untaxed_padding_invariance_law",
    "SecurityAnalysis.book_tax_zero_tax_overstatement_law",
    "SecurityAnalysis.book_tax_period_count_and_tax_monotonicity",
    "SecurityAnalysis.evaluate_effective_par_spec",
    "SecurityAnalysis.effective_par_equity_conservation",
    "SecurityAnalysis.effective_par_tier_waterfall_monotonicity",
    "SecurityAnalysis.effective_par_island_creek_overstatement_law",
    "SecurityAnalysis.effective_par_tubize_chatillon_wipeout_law",
    "SecurityAnalysis.effective_par_call_cap_dominance_law",
    "SecurityAnalysis.effective_par_cap_rate_and_arrears_monotonicity",
    "SecurityAnalysis.effective_par_exact_par_match_identity",
    "SecurityAnalysis.evaluate_financing_cost_spec",
    "SecurityAnalysis.financing_cost_dollar_conservation",
    "SecurityAnalysis.financing_cost_aeronca_three_way_dilution_law",
    "SecurityAnalysis.financing_cost_promoter_windfall_law",
    "SecurityAnalysis.financing_cost_warrant_siphon_law",
    "SecurityAnalysis.financing_cost_public_ownership_bound",
    "SecurityAnalysis.financing_cost_fair_par_offering_identity",
    "SecurityAnalysis.financing_cost_commission_and_warrant_monotonicity",
    "SecurityAnalysis.evaluate_segment_durability_spec",
    "SecurityAnalysis.segment_durability_profit_conservation",
    "SecurityAnalysis.segment_durability_calumet_hecla_exhaustion_law",
    "SecurityAnalysis.segment_durability_freeport_royalty_compression_law",
    "SecurityAnalysis.segment_durability_interborough_trap_law",
    "SecurityAnalysis.segment_durability_clean_permanent_identity",
    "SecurityAnalysis.segment_durability_finite_runoff_conservation",
    "SecurityAnalysis.segment_durability_senior_charge_and_cap_monotonicity",
    "SecurityAnalysis.evaluate_property_lien_coverage_spec",
    "SecurityAnalysis.property_lien_upkeep_conservation",
    "SecurityAnalysis.property_lien_maintenance_depreciation_substitution_invariance",
    "SecurityAnalysis.property_lien_under_maintenance_overstatement_law",
    "SecurityAnalysis.property_lien_ltv_property_coverage_reciprocity",
    "SecurityAnalysis.property_lien_equipment_trust_cushion_law",
    "SecurityAnalysis.property_lien_standard_upkeep_exact_match_identity",
    "SecurityAnalysis.property_lien_norm_and_debt_monotonicity",
    "SecurityAnalysis.evaluate_repurchase_allocation_spec",
    "SecurityAnalysis.repurchase_allocation_zero_sum_transfer_conservation",
    "SecurityAnalysis.repurchase_allocation_white_motor_discount_law",
    "SecurityAnalysis.repurchase_allocation_pro_rata_dividend_neutrality",
    "SecurityAnalysis.repurchase_allocation_eps_yield_crossover_law",
    "SecurityAnalysis.repurchase_allocation_repurchase_vs_dividend_dominance",
    "SecurityAnalysis.repurchase_allocation_idle_hoard_identity",
    "SecurityAnalysis.repurchase_allocation_price_and_yield_monotonicity",
    "SecurityAnalysis.evaluate_ttm_alignment_spec",
    "SecurityAnalysis.ttm_alignment_conservation",
    "SecurityAnalysis.ttm_alignment_dupont_factorization",
    "SecurityAnalysis.ttm_alignment_seasonality_distortion_law",
    "SecurityAnalysis.ttm_alignment_stationary_interim_identity",
    "SecurityAnalysis.ttm_alignment_overall_coverage_monotonicity",
    "SecurityAnalysis.ttm_alignment_interim_improvement_monotonicity",
    "SecurityAnalysis.ttm_alignment_stub_invariance_under_fiscal_recentering",
    "SecurityAnalysis.evaluate_guaranteed_obligations_spec",
    "SecurityAnalysis.guaranteed_obligations_shortfall_and_coverage_conservation",
    "SecurityAnalysis.guaranteed_obligations_non_detraction_law",
    "SecurityAnalysis.guaranteed_obligations_unguaranteed_parent_exclusion_law",
    "SecurityAnalysis.guaranteed_obligations_indiana_harbor_distress_masking_law",
    "SecurityAnalysis.guaranteed_obligations_joint_dominates_several_law",
    "SecurityAnalysis.guaranteed_obligations_distressed_guarantor_immunity",
    "SecurityAnalysis.guaranteed_obligations_guarantor_ebit_monotonicity",
    "SecurityAnalysis.evaluate_senior_maximum_valuation_spec",
    "SecurityAnalysis.senior_max_val_enterprise_conservation",
    "SecurityAnalysis.senior_max_val_communized_and_claim_upper_bounds",
    "SecurityAnalysis.senior_max_val_arrears_invariance_and_illusion_law",
    "SecurityAnalysis.senior_max_val_arrears_common_antisynergy_law",
    "SecurityAnalysis.senior_max_val_common_carveout_dominance_law",
    "SecurityAnalysis.senior_max_val_ncav_par_coverage_law",
    "SecurityAnalysis.senior_max_val_earnings_and_cap_rate_monotonicity",
    "SecurityAnalysis.evaluate_sinking_fund_retirement_spec",
    "SecurityAnalysis.sinking_fund_principal_charge_and_call_conservation",
    "SecurityAnalysis.sinking_fund_coverage_amplification_law",
    "SecurityAnalysis.sinking_fund_below_par_discount_acceleration_law",
    "SecurityAnalysis.sinking_fund_par_retirement_identity",
    "SecurityAnalysis.sinking_fund_call_extinguishment_savings_law",
    "SecurityAnalysis.sinking_fund_full_and_zero_retirement_identities",
    "SecurityAnalysis.sinking_fund_retirement_and_call_price_monotonicity",
    "SecurityAnalysis.evaluate_inventory_valuation_spec",
    "SecurityAnalysis.inventory_valuation_reserve_and_clean_surplus_conservation",
    "SecurityAnalysis.inventory_valuation_rising_market_paper_profit_law",
    "SecurityAnalysis.inventory_valuation_full_cycle_self_cancellation_law",
    "SecurityAnalysis.inventory_valuation_base_stock_liquidation_release_law",
    "SecurityAnalysis.inventory_valuation_distortion_l1_linf_bound_and_attainment",
    "SecurityAnalysis.inventory_valuation_zero_base_stock_collapse_identity",
    "SecurityAnalysis.inventory_valuation_ending_cost_monotonicity",
    "SecurityAnalysis.evaluate_idle_plant_abandonment_spec",
    "SecurityAnalysis.idle_plant_ebit_and_value_conservation",
    "SecurityAnalysis.idle_plant_three_tier_earnings_and_coverage_ladder",
    "SecurityAnalysis.idle_plant_cumberland_pure_abandonment_law",
    "SecurityAnalysis.idle_plant_exit_cost_crossover_law",
    "SecurityAnalysis.idle_plant_stewart_warner_surplus_bypass_invariance",
    "SecurityAnalysis.idle_plant_zero_idle_identity",
    "SecurityAnalysis.idle_plant_carrying_proceeds_and_cap_rate_monotonicity",
    "SecurityAnalysis.evaluate_operating_ratio_safety_spec",
    "SecurityAnalysis.operating_ratio_form_i_partition_conservation",
    "SecurityAnalysis.operating_ratio_coverage_margin_master_identity",
    "SecurityAnalysis.operating_ratio_high_op_ratio_illusion_law",
    "SecurityAnalysis.operating_ratio_rigid_cost_breakeven_identity",
    "SecurityAnalysis.operating_ratio_revenue_shock_breakeven_law",
    "SecurityAnalysis.operating_ratio_zero_shock_identity",
    "SecurityAnalysis.operating_ratio_cost_flexibility_and_senior_charge_monotonicity",
    "SecurityAnalysis.evaluate_sliding_scale_conversion_spec",
    "SecurityAnalysis.sliding_scale_principal_and_share_conservation",
    "SecurityAnalysis.sliding_scale_harmonic_mean_conversion_price_bracket",
    "SecurityAnalysis.sliding_scale_hiram_walker_overhang_illusion_and_savings",
    "SecurityAnalysis.sliding_scale_competitive_forestalling_law",
    "SecurityAnalysis.sliding_scale_flat_schedule_collapse",
    "SecurityAnalysis.sliding_scale_zero_and_full_conversion_boundaries",
    "SecurityAnalysis.sliding_scale_converted_principal_monotonicity",
    "SecurityAnalysis.evaluate_deferred_charges_spec",
    "SecurityAnalysis.deferred_charges_roll_forward_and_overstatement_conservation",
    "SecurityAnalysis.deferred_charges_pure_income_cycle_self_cancellation",
    "SecurityAnalysis.deferred_charges_kraft_cheese_permanent_surplus_bypass",
    "SecurityAnalysis.deferred_charges_capitalization_buildup_illusion",
    "SecurityAnalysis.deferred_charges_distortion_l1_linf_and_peak_attainment",
    "SecurityAnalysis.deferred_charges_zero_deferral_immediate_expensing_identity",
    "SecurityAnalysis.deferred_charges_surplus_writeoff_and_capitalization_monotonicity",
    "SecurityAnalysis.evaluate_balance_sheet_earnings_proof_spec",
    "SecurityAnalysis.balance_sheet_earnings_four_way_conservation",
    "SecurityAnalysis.balance_sheet_earnings_us_industrial_alcohol_masked_loss",
    "SecurityAnalysis.balance_sheet_earnings_financing_masked_wc_erosion",
    "SecurityAnalysis.balance_sheet_earnings_reallocation_invariance",
    "SecurityAnalysis.balance_sheet_earnings_full_corroboration_identity",
    "SecurityAnalysis.balance_sheet_earnings_dividend_cash_substitution_invariance",
    "SecurityAnalysis.balance_sheet_earnings_ending_asset_and_financing_monotonicity",
    "SecurityAnalysis.evaluate_additional_bonds_capacity_spec",
    "SecurityAnalysis.additional_bonds_three_way_binding_min_law",
    "SecurityAnalysis.additional_bonds_soundness_and_sharpness_law",
    "SecurityAnalysis.additional_bonds_pro_forma_coverage_compression_law",
    "SecurityAnalysis.additional_bonds_pere_marquette_lower_of_cost_or_fv_law",
    "SecurityAnalysis.additional_bonds_zero_capacity_block_law",
    "SecurityAnalysis.additional_bonds_coupon_inverse_scaling_law",
    "SecurityAnalysis.additional_bonds_earnings_property_and_equity_monotonicity",
    "SecurityAnalysis.evaluate_restricted_shares_dilution_spec",
    "SecurityAnalysis.restricted_shares_pool_and_share_conservation",
    "SecurityAnalysis.restricted_shares_trico_three_column_ladder",
    "SecurityAnalysis.restricted_shares_preference_threshold_and_excess_law",
    "SecurityAnalysis.restricted_shares_release_invariance_and_compression_law",
    "SecurityAnalysis.restricted_shares_zero_restricted_and_zero_preference_collapse",
    "SecurityAnalysis.restricted_shares_management_profit_share_drag_law",
    "SecurityAnalysis.restricted_shares_overhang_and_earnings_monotonicity",
    "SecurityAnalysis.evaluate_stock_dividend_artifice_spec",
    "SecurityAnalysis.stock_dividend_three_way_overstatement_conservation",
    "SecurityAnalysis.stock_dividend_tobacco_products_pyramiding_law",
    "SecurityAnalysis.stock_dividend_nyse_rule_sufficiency_and_incompleteness_law",
    "SecurityAnalysis.stock_dividend_zero_wealth_booking_invariance",
    "SecurityAnalysis.stock_dividend_masked_consolidated_deficit_law",
    "SecurityAnalysis.stock_dividend_clean_consolidation_exact_match",
    "SecurityAnalysis.stock_dividend_markup_and_revaluation_monotonicity",
    "SecurityAnalysis.evaluate_collateral_margin_covenant_spec",
    "SecurityAnalysis.collateral_margin_par_deleveraging_conservation_and_restoration",
    "SecurityAnalysis.collateral_margin_liquidation_multiplier_and_crossover_law",
    "SecurityAnalysis.collateral_margin_insolvency_liquidation_impossibility_law",
    "SecurityAnalysis.collateral_margin_dividend_and_issuance_soundness_and_sharpness",
    "SecurityAnalysis.collateral_margin_duality_law",
    "SecurityAnalysis.collateral_margin_unlevered_and_compliant_identities",
    "SecurityAnalysis.collateral_margin_asset_debt_and_ratio_monotonicity",
    "SecurityAnalysis.evaluate_intangible_writeup_artifice_spec",
    "SecurityAnalysis.intangible_writeup_roll_forward_and_earnings_conservation",
    "SecurityAnalysis.intangible_writeup_park_tilford_tangible_invariance_law",
    "SecurityAnalysis.intangible_writeup_park_tilford_masked_loss_law",
    "SecurityAnalysis.intangible_writeup_surplus_bypass_cycle_law",
    "SecurityAnalysis.intangible_writeup_l1_linf_and_peak_attainment",
    "SecurityAnalysis.intangible_writeup_clean_accounting_exact_match",
    "SecurityAnalysis.intangible_writeup_padding_and_surplus_charge_monotonicity",
    "SecurityAnalysis.evaluate_circular_dividend_artifice_spec",
    "SecurityAnalysis.circular_dividend_four_way_overstatement_conservation",
    "SecurityAnalysis.circular_dividend_western_pacific_round_trip_invariance_law",
    "SecurityAnalysis.circular_dividend_wabash_legal_list_coverage_manufacture_law",
    "SecurityAnalysis.circular_dividend_erie_special_dividend_stripping_law",
    "SecurityAnalysis.circular_dividend_masked_consolidated_deficit_law",
    "SecurityAnalysis.circular_dividend_clean_full_payout_exact_match",
    "SecurityAnalysis.circular_dividend_laundering_and_unpaid_monotonicity",
    "SecurityAnalysis.evaluate_long_range_capital_productivity_spec",
    "SecurityAnalysis.long_range_capital_conservation_and_retention_identities",
    "SecurityAnalysis.long_range_capital_weighted_mediant_bracket_law",
    "SecurityAnalysis.long_range_capital_us_steel_productivity_erosion_law",
    "SecurityAnalysis.long_range_capital_reinvestment_destruction_trap_law",
    "SecurityAnalysis.long_range_capital_stock_dividend_non_distribution_invariance",
    "SecurityAnalysis.long_range_capital_single_era_collapse_identity",
    "SecurityAnalysis.long_range_capital_earnings_and_cash_dividend_monotonicity",
    "SecurityAnalysis.evaluate_wasting_asset_sinking_fund_spec",
    "SecurityAnalysis.wasting_asset_sinking_fund_conservation_and_bounds",
    "SecurityAnalysis.wasting_asset_iron_steamboat_forgone_retirement_law",
    "SecurityAnalysis.wasting_asset_expiration_horizon_solvency_law",
    "SecurityAnalysis.wasting_asset_sinking_fund_pace_sufficiency_and_sharpness",
    "SecurityAnalysis.wasting_asset_federal_mining_dividend_redirect_law",
    "SecurityAnalysis.wasting_asset_salvage_backed_and_full_retirement_identities",
    "SecurityAnalysis.wasting_asset_retirement_decay_and_dividend_monotonicity",
    "SecurityAnalysis.evaluate_leasehold_appreciation_artifice_spec",
    "SecurityAnalysis.leasehold_appreciation_three_tier_ladder_conservation",
    "SecurityAnalysis.leasehold_appreciation_united_cigar_reverse_sign_paradox_law",
    "SecurityAnalysis.leasehold_appreciation_padding_invariance_law",
    "SecurityAnalysis.leasehold_appreciation_zero_cost_full_amortization_omission_law",
    "SecurityAnalysis.leasehold_appreciation_masked_loss_ladder_law",
    "SecurityAnalysis.leasehold_appreciation_exact_absorption_and_clean_cost_identities",
    "SecurityAnalysis.leasehold_appreciation_appraisal_life_and_dilution_monotonicity",
    "SecurityAnalysis.evaluate_contractual_earnings_ceiling_spec",
    "SecurityAnalysis.contractual_ceiling_conservation_and_bridges",
    "SecurityAnalysis.contractual_ceiling_interborough_leverage_cliff",
    "SecurityAnalysis.contractual_ceiling_preferential_exhaustion_law",
    "SecurityAnalysis.contractual_ceiling_upper_bound_dominance",
    "SecurityAnalysis.contractual_ceiling_non_binding_and_unlevered_collapse",
    "SecurityAnalysis.contractual_ceiling_illusion_of_positive_common_law",
    "SecurityAnalysis.contractual_ceiling_comparative_statics_monotonicity",
    "SecurityAnalysis.evaluate_maintenance_adequacy_spec",
    "SecurityAnalysis.maintenance_adequacy_conservation_and_margin_identity",
    "SecurityAnalysis.maintenance_adequacy_under_over_trichotomy",
    "SecurityAnalysis.maintenance_adequacy_gaming_invariance_law",
    "SecurityAnalysis.maintenance_adequacy_coverage_compression_and_overall_waterfall",
    "SecurityAnalysis.maintenance_adequacy_masked_deficit_and_manufactured_coverage_ladder",
    "SecurityAnalysis.maintenance_adequacy_exact_standard_parity",
    "SecurityAnalysis.maintenance_adequacy_standard_and_upkeep_monotonicity",
    "SecurityAnalysis.evaluate_redundant_cash_distribution_spec",
    "SecurityAnalysis.redundant_cash_conservation_identities",
    "SecurityAnalysis.redundant_cash_post_return_creditor_safety_law",
    "SecurityAnalysis.redundant_cash_northern_pipeline_roe_drag_law",
    "SecurityAnalysis.redundant_cash_white_motor_and_westmoreland_asymmetry_law",
    "SecurityAnalysis.redundant_cash_masks_operating_loss_law",
    "SecurityAnalysis.redundant_cash_zero_hoard_collapse",
    "SecurityAnalysis.redundant_cash_comparative_statics_monotonicity",
]

RUST_ENTRIES = [
    "scuro_kernel::wide::mul_u128_wide",
    "scuro_kernel::wide::cmp_u256",
    "scuro_kernel::wide::cmp_u128_ratio",
    "scuro_kernel::wide::gcd_u128",
    "scuro_kernel::wide::checked_sub_u128_to_i128",
    "scuro_kernel::wide::checked_sub_i128_u128",
    "scuro_kernel::wide::abs_i128_to_u128",
    "scuro_kernel::wide::add_u256_u128",
    "scuro_kernel::wide::sub_u256_to_u128",
    "scuro_kernel::wide::add_u256",
    "scuro_kernel::wide::sub_u256",
    "scuro_kernel::wide::div_rem_u256_by_u128",
    "scuro_kernel::wide::gcd_u256_u128",
    "scuro_kernel::wide::reduce_u256_over_u128",
    "scuro_kernel::wide::reduce_signed_u256_over_u128",
    "scuro_kernel::wide::acc_add_i128",
    "scuro_kernel::wide::acc_abs_u128",
    "scuro_kernel::wide::acc_to_i128",
    "scuro_kernel::waterfall::classify_coverage",
    "scuro_kernel::waterfall::evaluate_waterfall",
    "scuro_kernel::asset_floors::compute_asset_floors",
    "scuro_kernel::asset_floors::compute_scaled_liquidating_value",
    "scuro_kernel::dilution::evaluate_diluted_earning_power",
    "scuro_kernel::antidilution::adjust_conversion_price",
    "scuro_kernel::antidilution::stock_split_adjust",
    "scuro_kernel::pyramid::step_holding_tier",
    "scuro_kernel::pyramid::evaluate_corporate_pyramid",
    "scuro_kernel::pyramid::tier_non_negative_overall_earnings",
    "scuro_kernel::clean_surplus::evaluate_clean_surplus",
    "scuro_kernel::subsidiary_earnings::reduce_rational_i128",
    "scuro_kernel::subsidiary_earnings::add_rational_i128",
    "scuro_kernel::subsidiary_earnings::evaluate_unconsolidated_subsidiaries",
    "scuro_kernel::income_bond::evaluate_income_bond_schedule",
    "scuro_kernel::participating::scale_u128_by_ratio",
    "scuro_kernel::participating::add_u128_and_rational",
    "scuro_kernel::participating::div_rational_by_u128",
    "scuro_kernel::participating::evaluate_participating_allocation",
    "scuro_kernel::covenants::max_slack_preserving_ratio",
    "scuro_kernel::covenants::evaluate_covenant_clause",
    "scuro_kernel::covenants::evaluate_indenture_covenants",
    "scuro_kernel::bond_coverage::compute_margin_of_safety",
    "scuro_kernel::bond_coverage::coverage_outcome_lt",
    "scuro_kernel::bond_coverage::evaluate_multi_year_coverage",
    "scuro_kernel::reserve_smoothing::evaluate_reserve_smoothing",
    "scuro_kernel::depreciation::scaled_u128_sub_two_u128",
    "scuro_kernel::depreciation::normalized_earnings_rational",
    "scuro_kernel::depreciation::evaluate_depreciation_normalization",
    "scuro_kernel::capitalization::evaluate_capitalization_leverage",
    "scuro_kernel::capitalization::evaluate_leverage_sensitivity",
    "scuro_kernel::lease_coverage::div_rational_u128",
    "scuro_kernel::lease_coverage::add_i128_and_rational_u128",
    "scuro_kernel::lease_coverage::evaluate_lease_coverage",
    "scuro_kernel::nonrecurrent::acc_sub_i128",
    "scuro_kernel::nonrecurrent::evaluate_nonrecurrent_audit",
    "scuro_kernel::working_capital::evaluate_working_capital",
    "scuro_kernel::debt_discount::combine_wide_int_and_ratio",
    "scuro_kernel::debt_discount::evaluate_debt_discount",
    "scuro_kernel::warrant_dilution::warrant_strike_lt",
    "scuro_kernel::warrant_dilution::sort_warrants_by_strike",
    "scuro_kernel::warrant_dilution::evaluate_warrant_dilution",
    "scuro_kernel::dividend_policy::evaluate_dividend_policy",
    "scuro_kernel::depletion::evaluate_wasting_asset_depletion",
    "scuro_kernel::debt_maturity::evaluate_debt_maturity_wall",
    "scuro_kernel::income_source::evaluate_income_source",
    "scuro_kernel::wc_conversion::evaluate_wc_conversion",
    "scuro_kernel::earnings_record::evaluate_earnings_record",
    "scuro_kernel::book_tax_divergence::evaluate_book_tax_divergence",
    "scuro_kernel::effective_par::evaluate_effective_par",
    "scuro_kernel::financing_cost::evaluate_financing_cost",
    "scuro_kernel::segment_durability::evaluate_segment_durability",
    "scuro_kernel::property_lien_coverage::evaluate_property_lien_coverage",
    "scuro_kernel::repurchase_allocation::evaluate_repurchase_allocation",
    "scuro_kernel::ttm_alignment::evaluate_ttm_alignment",
    "scuro_kernel::guaranteed_obligations::evaluate_guaranteed_obligations",
    "scuro_kernel::senior_maximum_valuation::evaluate_senior_maximum_valuation",
    "scuro_kernel::sinking_fund_retirement::evaluate_sinking_fund_retirement",
    "scuro_kernel::inventory_valuation::evaluate_inventory_valuation",
    "scuro_kernel::idle_plant_abandonment::evaluate_idle_plant_abandonment",
    "scuro_kernel::operating_ratio_safety::evaluate_operating_ratio_safety",
    "scuro_kernel::sliding_scale_conversion::evaluate_sliding_scale_conversion",
    "scuro_kernel::deferred_charges::evaluate_deferred_charges",
    "scuro_kernel::balance_sheet_earnings_proof::evaluate_balance_sheet_earnings_proof",
    "scuro_kernel::additional_bonds_capacity::evaluate_additional_bonds_capacity",
    "scuro_kernel::restricted_shares_dilution::evaluate_restricted_shares_dilution",
    "scuro_kernel::stock_dividend_artifice::evaluate_stock_dividend_artifice",
    "scuro_kernel::collateral_margin_covenant::evaluate_collateral_margin_covenant",
    "scuro_kernel::intangible_writeup_artifice::evaluate_intangible_writeup_artifice",
    "scuro_kernel::circular_dividend_artifice::evaluate_circular_dividend_artifice",
    "scuro_kernel::long_range_capital_productivity::evaluate_long_range_capital_productivity",
    "scuro_kernel::wasting_asset_sinking_fund::evaluate_wasting_asset_sinking_fund",
    "scuro_kernel::leasehold_appreciation_artifice::evaluate_leasehold_appreciation_artifice",
    "scuro_kernel::contractual_earnings_ceiling::evaluate_contractual_earnings_ceiling",
    "scuro_kernel::maintenance_adequacy::evaluate_maintenance_adequacy",
    "scuro_kernel::redundant_cash_distribution::evaluate_redundant_cash_distribution",
]

REQUIRED_LOCAL_FUNCTIONS = [
    "scuro_kernel::wide::mul_u128_wide",
    "scuro_kernel::wide::cmp_u256",
    "scuro_kernel::wide::cmp_u128_ratio",
    "scuro_kernel::wide::gcd_u128",
    "scuro_kernel::wide::u128_to_non_negative_i128",
    "scuro_kernel::wide::non_negative_i128_to_u128",
    "scuro_kernel::wide::negative_i128_magnitude",
    "scuro_kernel::wide::negate_u128_to_i128",
    "scuro_kernel::wide::checked_sub_u128_to_i128",
    "scuro_kernel::wide::checked_sub_i128_u128",
    "scuro_kernel::wide::abs_i128_to_u128",
    "scuro_kernel::wide::add_u256_u128",
    "scuro_kernel::wide::sub_u256_to_u128",
    "scuro_kernel::wide::add_u256",
    "scuro_kernel::wide::sub_u256",
    "scuro_kernel::wide::div_rem_u256_by_u128",
    "scuro_kernel::wide::gcd_u256_u128",
    "scuro_kernel::wide::reduce_u256_over_u128",
    "scuro_kernel::wide::reduce_signed_u256_over_u128",
    "scuro_kernel::wide::acc_add_i128",
    "scuro_kernel::wide::acc_abs_u128",
    "scuro_kernel::wide::acc_to_i128",
    "scuro_kernel::waterfall::classify_coverage",
    "scuro_kernel::waterfall::evaluate_waterfall",
    "scuro_kernel::asset_floors::compute_asset_floors",
    "scuro_kernel::asset_floors::compute_scaled_liquidating_value",
    "scuro_kernel::dilution::claim_eps_lt",
    "scuro_kernel::dilution::sift_claim_down",
    "scuro_kernel::dilution::sort_claims_by_incremental_eps",
    "scuro_kernel::dilution::validate_and_copy_claims",
    "scuro_kernel::dilution::accumulate_dilutive_tranches",
    "scuro_kernel::dilution::evaluate_diluted_earning_power",
    "scuro_kernel::antidilution::reduce_rational_u128",
    "scuro_kernel::antidilution::stock_split_adjust",
    "scuro_kernel::antidilution::adjust_conversion_price",
    "scuro_kernel::pyramid::step_holding_tier",
    "scuro_kernel::pyramid::evaluate_corporate_pyramid",
    "scuro_kernel::pyramid::tier_non_negative_overall_earnings",
    "scuro_kernel::clean_surplus::evaluate_clean_surplus",
    "scuro_kernel::subsidiary_earnings::reduce_rational_i128",
    "scuro_kernel::subsidiary_earnings::add_rational_i128",
    "scuro_kernel::subsidiary_earnings::evaluate_unconsolidated_subsidiaries",
    "scuro_kernel::income_bond::evaluate_income_bond_schedule",
    "scuro_kernel::participating::scale_u128_by_ratio",
    "scuro_kernel::participating::add_u128_and_rational",
    "scuro_kernel::participating::div_rational_by_u128",
    "scuro_kernel::participating::evaluate_participating_allocation",
    "scuro_kernel::covenants::max_slack_preserving_ratio",
    "scuro_kernel::covenants::clamp_to_cash",
    "scuro_kernel::covenants::evaluate_covenant_clause",
    "scuro_kernel::covenants::evaluate_indenture_covenants",
    "scuro_kernel::bond_coverage::compute_margin_of_safety",
    "scuro_kernel::bond_coverage::coverage_rank",
    "scuro_kernel::bond_coverage::coverage_outcome_lt",
    "scuro_kernel::bond_coverage::step_coverage_state",
    "scuro_kernel::bond_coverage::accumulate_coverage_periods",
    "scuro_kernel::bond_coverage::evaluate_multi_year_coverage",
    "scuro_kernel::reserve_smoothing::eval_reserve_period",
    "scuro_kernel::reserve_smoothing::step_reserve_state",
    "scuro_kernel::reserve_smoothing::accumulate_reserve_periods",
    "scuro_kernel::reserve_smoothing::evaluate_reserve_smoothing",
    "scuro_kernel::depreciation::diff_u256_signed",
    "scuro_kernel::depreciation::signed_u256_diff_to_rational",
    "scuro_kernel::depreciation::scaled_u128_sub_two_u128",
    "scuro_kernel::depreciation::normalized_earnings_rational",
    "scuro_kernel::depreciation::step_depreciation_state",
    "scuro_kernel::depreciation::accumulate_depreciation_periods",
    "scuro_kernel::depreciation::evaluate_depreciation_normalization",
    "scuro_kernel::capitalization::reduced_delta_over_u128",
    "scuro_kernel::capitalization::evaluate_capitalization_leverage",
    "scuro_kernel::capitalization::evaluate_leverage_sensitivity",
    "scuro_kernel::lease_coverage::div_rational_u128",
    "scuro_kernel::lease_coverage::add_i128_and_rational_u128",
    "scuro_kernel::lease_coverage::evaluate_lease_coverage",
    "scuro_kernel::nonrecurrent::acc_sub_i128",
    "scuro_kernel::nonrecurrent::update_max_distortion",
    "scuro_kernel::nonrecurrent::step_nonrecurrent_state",
    "scuro_kernel::nonrecurrent::accumulate_nonrecurrent_items",
    "scuro_kernel::nonrecurrent::evaluate_nonrecurrent_audit",
    "scuro_kernel::working_capital::evaluate_working_capital",
    "scuro_kernel::debt_discount::reduce_signed_mag_ratio",
    "scuro_kernel::debt_discount::combine_wide_int_and_ratio",
    "scuro_kernel::debt_discount::acc_add_signed_u128",
    "scuro_kernel::debt_discount::add_to_term_bucket",
    "scuro_kernel::debt_discount::add_same_den_proper",
    "scuro_kernel::debt_discount::add_proper_frac_to_den_bucket",
    "scuro_kernel::debt_discount::step_term_bucket_split",
    "scuro_kernel::debt_discount::split_term_buckets",
    "scuro_kernel::debt_discount::sift_frac_down",
    "scuro_kernel::debt_discount::sort_frac_buckets_by_den",
    "scuro_kernel::debt_discount::add_proper_frac_running",
    "scuro_kernel::debt_discount::fold_sorted_proper_fracs",
    "scuro_kernel::debt_discount::compute_debt_discount_coverage",
    "scuro_kernel::debt_discount::finalize_debt_discount_audit",
    "scuro_kernel::debt_discount::evaluate_debt_discount",
    "scuro_kernel::warrant_dilution::warrant_strike_lt",
    "scuro_kernel::warrant_dilution::sift_warrant_down",
    "scuro_kernel::warrant_dilution::sort_warrants_by_strike",
    "scuro_kernel::warrant_dilution::validate_and_sum_warrants",
    "scuro_kernel::warrant_dilution::accumulate_bvps_dilutive_warrants",
    "scuro_kernel::warrant_dilution::div_rational_i128_by_u128_signed",
    "scuro_kernel::warrant_dilution::finalize_warrant_dilution_audit",
    "scuro_kernel::warrant_dilution::evaluate_warrant_dilution",
    "scuro_kernel::dividend_policy::div_i128_by_pos_rational_u128",
    "scuro_kernel::dividend_policy::finalize_dividend_ratios_and_per_share",
    "scuro_kernel::dividend_policy::evaluate_dividend_policy",
    "scuro_kernel::depletion::step_depletion_period",
    "scuro_kernel::depletion::accumulate_depletion_periods",
    "scuro_kernel::depletion::decompose_dividend_return_of_capital",
    "scuro_kernel::depletion::compute_depletion_earnings_restatement",
    "scuro_kernel::depletion::finalize_depletion_audit",
    "scuro_kernel::depletion::evaluate_wasting_asset_depletion",
    "scuro_kernel::debt_maturity::add_u256",
    "scuro_kernel::debt_maturity::cmp_signed_acc256",
    "scuro_kernel::debt_maturity::update_min_acc",
    "scuro_kernel::debt_maturity::step_maturity_horizon",
    "scuro_kernel::debt_maturity::accumulate_maturity_horizons",
    "scuro_kernel::debt_maturity::optional_ratio_u128",
    "scuro_kernel::debt_maturity::finalize_maturity_audit",
    "scuro_kernel::debt_maturity::evaluate_debt_maturity_wall",
    "scuro_kernel::income_source::optional_ratio_i128",
    "scuro_kernel::income_source::compute_shifted_earnings_change_pct",
    "scuro_kernel::income_source::compute_price_leverage_fields",
    "scuro_kernel::income_source::compute_earnings_share_fields",
    "scuro_kernel::income_source::finalize_income_source_ratios",
    "scuro_kernel::income_source::combine_i128_and_scaled_u128_ratio",
    "scuro_kernel::income_source::evaluate_income_source",
    "scuro_kernel::wc_conversion::sum_four_u256",
    "scuro_kernel::wc_conversion::sum_three_u256",
    "scuro_kernel::wc_conversion::acc_sub",
    "scuro_kernel::wc_conversion::signed_scaled_ratio",
    "scuro_kernel::wc_conversion::snapshot_scaled_liquidation",
    "scuro_kernel::wc_conversion::snapshot_stocks_acc",
    "scuro_kernel::wc_conversion::diff_u128_to_i128",
    "scuro_kernel::wc_conversion::compute_liquidation_outputs",
    "scuro_kernel::wc_conversion::compute_liquidity_outputs",
    "scuro_kernel::wc_conversion::compute_asset_debt_deltas",
    "scuro_kernel::wc_conversion::compute_book_surplus_outputs",
    "scuro_kernel::wc_conversion::evaluate_wc_conversion",
    "scuro_kernel::earnings_record::sub_i128_ge_to_u128",
    "scuro_kernel::earnings_record::acc_abs_u256",
    "scuro_kernel::earnings_record::step_earnings_scan",
    "scuro_kernel::earnings_record::scan_earnings_periods",
    "scuro_kernel::earnings_record::sum_scaled_abs_deviations_wide",
    "scuro_kernel::earnings_record::reduce_u256_over_product",
    "scuro_kernel::earnings_record::finalize_earnings_record",
    "scuro_kernel::earnings_record::evaluate_earnings_record",
    "scuro_kernel::book_tax_divergence::limb_at",
    "scuro_kernel::book_tax_divergence::big_cmp",
    "scuro_kernel::book_tax_divergence::big_add",
    "scuro_kernel::book_tax_divergence::big_sub_ge",
    "scuro_kernel::book_tax_divergence::big_mul_limb",
    "scuro_kernel::book_tax_divergence::big_mul_u128",
    "scuro_kernel::book_tax_divergence::big_reverse_limbs",
    "scuro_kernel::book_tax_divergence::big_div_rem_u128",
    "scuro_kernel::book_tax_divergence::big_to_u128",
    "scuro_kernel::book_tax_divergence::signed_acc_mag",
    "scuro_kernel::book_tax_divergence::validate_tax_rates",
    "scuro_kernel::book_tax_divergence::period_book_exceeds_tax",
    "scuro_kernel::book_tax_divergence::add_proper_frac_exact",
    "scuro_kernel::book_tax_divergence::extract_whole_carries",
    "scuro_kernel::book_tax_divergence::reduce_exact_frac_by_factors",
    "scuro_kernel::book_tax_divergence::finalize_exact_frac",
    "scuro_kernel::book_tax_divergence::step_book_tax_period",
    "scuro_kernel::book_tax_divergence::accumulate_book_tax_periods",
    "scuro_kernel::book_tax_divergence::optional_tax_rate",
    "scuro_kernel::book_tax_divergence::finalize_book_tax_audit",
    "scuro_kernel::book_tax_divergence::evaluate_book_tax_divergence",
    "scuro_kernel::effective_par::mul_u256_by_u128",
    "scuro_kernel::effective_par::scale_i128_to_signed_acc",
    "scuro_kernel::effective_par::reduce_signed_u256_over_product",
    "scuro_kernel::effective_par::validate_preferred_tiers",
    "scuro_kernel::effective_par::compute_tier_effective_par",
    "scuro_kernel::effective_par::step_preferred_tier",
    "scuro_kernel::effective_par::accumulate_preferred_tiers",
    "scuro_kernel::effective_par::finalize_effective_par_audit",
    "scuro_kernel::effective_par::evaluate_effective_par",
    "scuro_kernel::financing_cost::reduce_product_ratio_u128",
    "scuro_kernel::financing_cost::reduce_u256_over_product",
    "scuro_kernel::financing_cost::reduce_signed_u256_over_product",
    "scuro_kernel::financing_cost::scale_i128_wide",
    "scuro_kernel::financing_cost::compute_post_offering_basics",
    "scuro_kernel::financing_cost::compute_book_dilution_outputs",
    "scuro_kernel::financing_cost::compute_warrant_siphon_outputs",
    "scuro_kernel::financing_cost::evaluate_financing_cost",
    "scuro_kernel::segment_durability::validate_segments",
    "scuro_kernel::segment_durability::div_rational_i128_by_u128",
    "scuro_kernel::segment_durability::eval_permanent_segment",
    "scuro_kernel::segment_durability::sub_i128_rational_u128",
    "scuro_kernel::segment_durability::sub_rational_i128_u128",
    "scuro_kernel::segment_durability::step_durability_segment",
    "scuro_kernel::segment_durability::accumulate_durability_segments",
    "scuro_kernel::segment_durability::finalize_royalty_drag",
    "scuro_kernel::segment_durability::compute_senior_coverages",
    "scuro_kernel::segment_durability::finalize_durability_audit",
    "scuro_kernel::segment_durability::evaluate_segment_durability",
    "scuro_kernel::property_lien_coverage::reduce_u256_over_product",
    "scuro_kernel::property_lien_coverage::reduce_signed_u256_over_product",
    "scuro_kernel::property_lien_coverage::scale_i128_acc",
    "scuro_kernel::property_lien_coverage::compute_upkeep_outputs",
    "scuro_kernel::property_lien_coverage::evaluate_property_lien_coverage",
    "scuro_kernel::repurchase_allocation::reduce_u256_over_product",
    "scuro_kernel::repurchase_allocation::reduce_signed_u256_over_product",
    "scuro_kernel::repurchase_allocation::scale_i128_acc",
    "scuro_kernel::repurchase_allocation::compute_transfer_outputs",
    "scuro_kernel::repurchase_allocation::compute_earnings_outputs",
    "scuro_kernel::repurchase_allocation::evaluate_repurchase_allocation",
    "scuro_kernel::ttm_alignment::scale_i128_acc",
    "scuro_kernel::ttm_alignment::sub_i128_exact",
    "scuro_kernel::ttm_alignment::add_signed_acc_diff",
    "scuro_kernel::ttm_alignment::compute_ttm_flow_totals",
    "scuro_kernel::ttm_alignment::compute_seasonality_outputs",
    "scuro_kernel::ttm_alignment::evaluate_ttm_alignment",
    "scuro_kernel::guaranteed_obligations::reduce_u256_over_product",
    "scuro_kernel::guaranteed_obligations::reduce_signed_u256_over_product",
    "scuro_kernel::guaranteed_obligations::scale_i128_acc",
    "scuro_kernel::guaranteed_obligations::rational_i128_lt",
    "scuro_kernel::guaranteed_obligations::positive_cushion",
    "scuro_kernel::guaranteed_obligations::issuer_shortfall",
    "scuro_kernel::guaranteed_obligations::validate_several_weights",
    "scuro_kernel::guaranteed_obligations::several_weight_gcd",
    "scuro_kernel::guaranteed_obligations::accumulate_syndicate_totals",
    "scuro_kernel::guaranteed_obligations::accumulate_several_pro_rata",
    "scuro_kernel::guaranteed_obligations::compute_several_regime_outputs",
    "scuro_kernel::guaranteed_obligations::compute_regime_outputs",
    "scuro_kernel::guaranteed_obligations::reduce_signed_u256_over_u128_sum",
    "scuro_kernel::guaranteed_obligations::evaluate_guaranteed_obligations",
    "scuro_kernel::senior_maximum_valuation::reduce_u256_over_product",
    "scuro_kernel::senior_maximum_valuation::reduce_signed_u256_over_product",
    "scuro_kernel::senior_maximum_valuation::scale_i128_acc",
    "scuro_kernel::senior_maximum_valuation::add_u128_with_carry",
    "scuro_kernel::senior_maximum_valuation::add_u256_to_u384",
    "scuro_kernel::senior_maximum_valuation::mul_u256_u128",
    "scuro_kernel::senior_maximum_valuation::cmp_u384",
    "scuro_kernel::senior_maximum_valuation::div_rem_u384_by_u128",
    "scuro_kernel::senior_maximum_valuation::gcd_u384_u128",
    "scuro_kernel::senior_maximum_valuation::reduce_u384_over_3_factors",
    "scuro_kernel::senior_maximum_valuation::claim_as_signed_rational",
    "scuro_kernel::senior_maximum_valuation::compute_carveout_senior_value",
    "scuro_kernel::senior_maximum_valuation::compute_claim_cap_split",
    "scuro_kernel::senior_maximum_valuation::compute_valuation_cap_outputs",
    "scuro_kernel::senior_maximum_valuation::evaluate_senior_maximum_valuation",
    "scuro_kernel::sinking_fund_retirement::reduce_u256_over_product",
    "scuro_kernel::sinking_fund_retirement::reduce_signed_u256_over_product",
    "scuro_kernel::sinking_fund_retirement::scale_i128_acc",
    "scuro_kernel::sinking_fund_retirement::sum_principal_retired_bounded",
    "scuro_kernel::sinking_fund_retirement::sum_cash_applied",
    "scuro_kernel::sinking_fund_retirement::compute_charge_and_call_outputs",
    "scuro_kernel::sinking_fund_retirement::evaluate_sinking_fund_retirement",
    "scuro_kernel::inventory_valuation::validate_period_unit_costs",
    "scuro_kernel::inventory_valuation::compute_snapshot",
    "scuro_kernel::inventory_valuation::sub_i128_ge_to_u128",
    "scuro_kernel::inventory_valuation::abs_diff_i128",
    "scuro_kernel::inventory_valuation::acc_add_u128_diff",
    "scuro_kernel::inventory_valuation::step_inventory_period",
    "scuro_kernel::inventory_valuation::accumulate_inventory_periods",
    "scuro_kernel::inventory_valuation::sub_i128_checked",
    "scuro_kernel::inventory_valuation::evaluate_inventory_valuation",
    "scuro_kernel::idle_plant_abandonment::scale_i128_acc",
    "scuro_kernel::idle_plant_abandonment::add_signed_acc",
    "scuro_kernel::idle_plant_abandonment::checked_add_i128_u128",
    "scuro_kernel::idle_plant_abandonment::reduce_u256_over_product",
    "scuro_kernel::idle_plant_abandonment::reduce_signed_u256_over_product",
    "scuro_kernel::idle_plant_abandonment::compute_abandonment_values",
    "scuro_kernel::idle_plant_abandonment::evaluate_idle_plant_abandonment",
    "scuro_kernel::operating_ratio_safety::add_u128_with_carry",
    "scuro_kernel::operating_ratio_safety::sub_u128_with_borrow",
    "scuro_kernel::operating_ratio_safety::mul_u256_u128",
    "scuro_kernel::operating_ratio_safety::cmp_u384",
    "scuro_kernel::operating_ratio_safety::sub_u384_ge",
    "scuro_kernel::operating_ratio_safety::div_rem_u384_by_u128",
    "scuro_kernel::operating_ratio_safety::gcd_u384_u128",
    "scuro_kernel::operating_ratio_safety::reduce_u384_over_3_factors",
    "scuro_kernel::operating_ratio_safety::reduce_signed_u384_over_3_factors",
    "scuro_kernel::operating_ratio_safety::reduce_breakeven_over_u256",
    "scuro_kernel::operating_ratio_safety::compute_shock_and_breakeven",
    "scuro_kernel::operating_ratio_safety::compute_form_i_ratios",
    "scuro_kernel::operating_ratio_safety::evaluate_operating_ratio_safety",
    "scuro_kernel::sliding_scale_conversion::validate_blocks",
    "scuro_kernel::sliding_scale_conversion::validate_converted_principal",
    "scuro_kernel::sliding_scale_conversion::step_block_scan",
    "scuro_kernel::sliding_scale_conversion::scan_conversion_blocks",
    "scuro_kernel::sliding_scale_conversion::reduce_u256_over_product",
    "scuro_kernel::sliding_scale_conversion::ratio_of_conversion_prices",
    "scuro_kernel::sliding_scale_conversion::add_whole_and_scaled_fraction",
    "scuro_kernel::sliding_scale_conversion::compute_conversion_share_outputs",
    "scuro_kernel::sliding_scale_conversion::evaluate_sliding_scale_conversion",
    "scuro_kernel::deferred_charges::validate_deferred_periods",
    "scuro_kernel::deferred_charges::step_balance_roll_forward",
    "scuro_kernel::deferred_charges::validate_deferred_roll_forward",
    "scuro_kernel::deferred_charges::acc_add_u128_diff",
    "scuro_kernel::deferred_charges::u128_abs_diff",
    "scuro_kernel::deferred_charges::sub_i128_checked",
    "scuro_kernel::deferred_charges::sub_i128_u128_checked",
    "scuro_kernel::deferred_charges::step_deferred_period",
    "scuro_kernel::deferred_charges::accumulate_deferred_periods",
    "scuro_kernel::deferred_charges::evaluate_deferred_charges",
    "scuro_kernel::balance_sheet_earnings_proof::acc_sub_i128",
    "scuro_kernel::balance_sheet_earnings_proof::acc_add_u128_pos",
    "scuro_kernel::balance_sheet_earnings_proof::acc_add_u128_neg",
    "scuro_kernel::balance_sheet_earnings_proof::equity_from_components",
    "scuro_kernel::balance_sheet_earnings_proof::sub_i128_exact",
    "scuro_kernel::balance_sheet_earnings_proof::sub_i128_u128_exact",
    "scuro_kernel::balance_sheet_earnings_proof::reduce_i128_over_product",
    "scuro_kernel::balance_sheet_earnings_proof::compute_verified_deltas",
    "scuro_kernel::balance_sheet_earnings_proof::evaluate_balance_sheet_earnings_proof",
    "scuro_kernel::additional_bonds_capacity::add_u128_with_carry",
    "scuro_kernel::additional_bonds_capacity::mul_u256_u128",
    "scuro_kernel::additional_bonds_capacity::div_rem_u384_by_u128",
    "scuro_kernel::additional_bonds_capacity::gcd_u384_u128",
    "scuro_kernel::additional_bonds_capacity::reduce_u384_over_2_factors",
    "scuro_kernel::additional_bonds_capacity::cmp_u384",
    "scuro_kernel::additional_bonds_capacity::evaluate_additional_bonds_capacity",
    "scuro_kernel::restricted_shares_dilution::add_u128_with_carry",
    "scuro_kernel::restricted_shares_dilution::sub_u128_with_borrow",
    "scuro_kernel::restricted_shares_dilution::mul_u256_u128",
    "scuro_kernel::restricted_shares_dilution::cmp_u384",
    "scuro_kernel::restricted_shares_dilution::add_u384",
    "scuro_kernel::restricted_shares_dilution::sub_u384_ge",
    "scuro_kernel::restricted_shares_dilution::div_rem_u384_by_u128",
    "scuro_kernel::restricted_shares_dilution::gcd_u384_u128",
    "scuro_kernel::restricted_shares_dilution::reduce_u384_over_3_factors",
    "scuro_kernel::restricted_shares_dilution::reduce_signed_u384_over_3_factors",
    "scuro_kernel::restricted_shares_dilution::div_rational_i128_by_u128",
    "scuro_kernel::restricted_shares_dilution::validate_tranche_shares_positive",
    "scuro_kernel::restricted_shares_dilution::validate_tranche_sum_bounded",
    "scuro_kernel::restricted_shares_dilution::sum_triggered_releases",
    "scuro_kernel::restricted_shares_dilution::compute_split_eps",
    "scuro_kernel::restricted_shares_dilution::evaluate_restricted_shares_dilution",
    "scuro_kernel::stock_dividend_artifice::acc_add_u128_pos",
    "scuro_kernel::stock_dividend_artifice::acc_add_u128_neg",
    "scuro_kernel::stock_dividend_artifice::acc_to_signed_mag",
    "scuro_kernel::stock_dividend_artifice::acc_add_scaled_u128",
    "scuro_kernel::stock_dividend_artifice::acc_sub_scaled_u128",
    "scuro_kernel::stock_dividend_artifice::acc_add_scaled_i128",
    "scuro_kernel::stock_dividend_artifice::acc_sub_scaled_i128",
    "scuro_kernel::stock_dividend_artifice::reduce_acc_over_u128",
    "scuro_kernel::stock_dividend_artifice::reduce_acc_over_product",
    "scuro_kernel::stock_dividend_artifice::scale_i128_by_ratio",
    "scuro_kernel::stock_dividend_artifice::compute_parent_reported_outputs",
    "scuro_kernel::stock_dividend_artifice::compute_consolidated_outputs",
    "scuro_kernel::stock_dividend_artifice::compute_overstatement_outputs",
    "scuro_kernel::stock_dividend_artifice::evaluate_stock_dividend_artifice",
    "scuro_kernel::collateral_margin_covenant::ratio_lt",
    "scuro_kernel::collateral_margin_covenant::compute_cure_outputs",
    "scuro_kernel::collateral_margin_covenant::compute_headroom_outputs",
    "scuro_kernel::collateral_margin_covenant::evaluate_collateral_margin_covenant",
    "scuro_kernel::intangible_writeup_artifice::step_intangible_roll_forward",
    "scuro_kernel::intangible_writeup_artifice::validate_intangible_roll_forward",
    "scuro_kernel::intangible_writeup_artifice::step_intangible_period",
    "scuro_kernel::intangible_writeup_artifice::accumulate_intangible_periods",
    "scuro_kernel::intangible_writeup_artifice::compute_per_share_outputs",
    "scuro_kernel::intangible_writeup_artifice::has_surplus_writeoff_bypass",
    "scuro_kernel::intangible_writeup_artifice::evaluate_intangible_writeup_artifice",
    "scuro_kernel::circular_dividend_artifice::acc_add_u128_pos",
    "scuro_kernel::circular_dividend_artifice::acc_add_u128_neg",
    "scuro_kernel::circular_dividend_artifice::acc_add_scaled_u128",
    "scuro_kernel::circular_dividend_artifice::acc_sub_scaled_u128",
    "scuro_kernel::circular_dividend_artifice::acc_add_scaled_i128",
    "scuro_kernel::circular_dividend_artifice::acc_sub_scaled_i128",
    "scuro_kernel::circular_dividend_artifice::acc_to_signed_mag",
    "scuro_kernel::circular_dividend_artifice::reduce_acc_over_u128",
    "scuro_kernel::circular_dividend_artifice::reduce_acc_over_product",
    "scuro_kernel::circular_dividend_artifice::scale_i128_by_ratio",
    "scuro_kernel::circular_dividend_artifice::coverage_meets_threshold",
    "scuro_kernel::circular_dividend_artifice::compute_parent_reported_outputs",
    "scuro_kernel::circular_dividend_artifice::compute_prior_surplus_and_loss_components",
    "scuro_kernel::circular_dividend_artifice::compute_consolidated_outputs",
    "scuro_kernel::circular_dividend_artifice::compute_ratios_and_coverage",
    "scuro_kernel::circular_dividend_artifice::evaluate_circular_dividend_artifice",
    "scuro_kernel::long_range_capital_productivity::u256_zero",
    "scuro_kernel::long_range_capital_productivity::u256_of_u128",
    "scuro_kernel::long_range_capital_productivity::signed_double_to_u256_pair",
    "scuro_kernel::long_range_capital_productivity::reduce_double_signed_over_u128",
    "scuro_kernel::long_range_capital_productivity::reduce_double_u128_over_u128",
    "scuro_kernel::long_range_capital_productivity::cmp_rational_i128",
    "scuro_kernel::long_range_capital_productivity::validate_eras",
    "scuro_kernel::long_range_capital_productivity::acc_sub_u128",
    "scuro_kernel::long_range_capital_productivity::compute_era_common_and_retained",
    "scuro_kernel::long_range_capital_productivity::step_era_state",
    "scuro_kernel::long_range_capital_productivity::compute_incremental_return",
    "scuro_kernel::long_range_capital_productivity::evaluate_long_range_capital_productivity",
    "scuro_kernel::wasting_asset_sinking_fund::u256_of_u128",
    "scuro_kernel::wasting_asset_sinking_fund::validate_decay_and_retirement",
    "scuro_kernel::wasting_asset_sinking_fund::sum_common_dividends_and_cash",
    "scuro_kernel::wasting_asset_sinking_fund::reduce_u128_over_u128",
    "scuro_kernel::wasting_asset_sinking_fund::evaluate_wasting_asset_sinking_fund",
    "scuro_kernel::leasehold_appreciation_artifice::u256_zero",
    "scuro_kernel::leasehold_appreciation_artifice::u256_of_u128",
    "scuro_kernel::leasehold_appreciation_artifice::reduce_i128_over_u128",
    "scuro_kernel::leasehold_appreciation_artifice::compute_omitted_amortization_numerator",
    "scuro_kernel::leasehold_appreciation_artifice::compute_appraisal_earnings_pos_neg",
    "scuro_kernel::leasehold_appreciation_artifice::evaluate_leasehold_appreciation_artifice",
    "scuro_kernel::contractual_earnings_ceiling::u256_zero",
    "scuro_kernel::contractual_earnings_ceiling::scale_i128_acc",
    "scuro_kernel::contractual_earnings_ceiling::acc_sub_u256",
    "scuro_kernel::contractual_earnings_ceiling::compute_ceiling_haircut",
    "scuro_kernel::contractual_earnings_ceiling::compute_regime_waterfall",
    "scuro_kernel::contractual_earnings_ceiling::evaluate_contractual_earnings_ceiling",
    "scuro_kernel::maintenance_adequacy::u256_zero",
    "scuro_kernel::maintenance_adequacy::u256_of_u128",
    "scuro_kernel::maintenance_adequacy::reduce_i128_over_u128",
    "scuro_kernel::maintenance_adequacy::scale_i128_acc",
    "scuro_kernel::maintenance_adequacy::acc_add_pos_sub_neg",
    "scuro_kernel::maintenance_adequacy::compute_coverage_outputs",
    "scuro_kernel::maintenance_adequacy::evaluate_maintenance_adequacy",
    "scuro_kernel::redundant_cash_distribution::u256_zero",
    "scuro_kernel::redundant_cash_distribution::u256_of_u128",
    "scuro_kernel::redundant_cash_distribution::reduce_i128_over_u128",
    "scuro_kernel::redundant_cash_distribution::compute_total_reported_earnings",
    "scuro_kernel::redundant_cash_distribution::compute_roe_outputs",
    "scuro_kernel::redundant_cash_distribution::evaluate_redundant_cash_distribution",
]

# Reviewed Rust wiring in scuro that delegates to scuro-kernel. These files are
# bound in production-inputs.json so bridge drift is detected immediately; the
# Lean proofs cover the extracted scuro-kernel functions directly.
SCURO_WIRING_FILES = [
    "crates/scuro/src/accounting/kernel_bridge.rs",
    "crates/scuro/src/accounting/senior_waterfall.rs",
    "crates/scuro/src/accounting/asset_floors.rs",
    "crates/scuro/src/accounting/dilution.rs",
    "crates/scuro/src/accounting/convertible_antidilution.rs",
    "crates/scuro/src/accounting/corporate_pyramid.rs",
    "crates/scuro/src/accounting/clean_surplus.rs",
    "crates/scuro/src/accounting/subsidiary_earnings.rs",
    "crates/scuro/src/accounting/income_bond.rs",
    "crates/scuro/src/accounting/participating.rs",
    "crates/scuro/src/accounting/covenants.rs",
    "crates/scuro/src/accounting/bond_coverage.rs",
    "crates/scuro/src/accounting/reserve_smoothing.rs",
    "crates/scuro/src/accounting/depreciation.rs",
    "crates/scuro/src/accounting/capitalization.rs",
    "crates/scuro/src/accounting/lease_coverage.rs",
    "crates/scuro/src/accounting/nonrecurrent.rs",
    "crates/scuro/src/accounting/working_capital.rs",
    "crates/scuro/src/accounting/debt_discount.rs",
    "crates/scuro/src/accounting/warrant_dilution.rs",
    "crates/scuro/src/accounting/dividend_policy.rs",
    "crates/scuro/src/accounting/depletion.rs",
    "crates/scuro/src/accounting/debt_maturity.rs",
    "crates/scuro/src/accounting/income_source.rs",
    "crates/scuro/src/accounting/wc_conversion.rs",
    "crates/scuro/src/accounting/earnings_record.rs",
    "crates/scuro/src/accounting/book_tax_divergence.rs",
    "crates/scuro/src/accounting/effective_par.rs",
    "crates/scuro/src/accounting/financing_cost.rs",
    "crates/scuro/src/accounting/segment_durability.rs",
    "crates/scuro/src/accounting/property_lien_coverage.rs",
    "crates/scuro/src/accounting/repurchase_allocation.rs",
    "crates/scuro/src/accounting/ttm_alignment.rs",
    "crates/scuro/src/accounting/guaranteed_obligations.rs",
    "crates/scuro/src/accounting/senior_maximum_valuation.rs",
    "crates/scuro/src/accounting/sinking_fund_retirement.rs",
    "crates/scuro/src/accounting/inventory_valuation.rs",
    "crates/scuro/src/accounting/idle_plant_abandonment.rs",
    "crates/scuro/src/accounting/operating_ratio_safety.rs",
    "crates/scuro/src/accounting/sliding_scale_conversion.rs",
    "crates/scuro/src/accounting/deferred_charges.rs",
    "crates/scuro/src/accounting/balance_sheet_earnings_proof.rs",
    "crates/scuro/src/accounting/additional_bonds_capacity.rs",
    "crates/scuro/src/accounting/restricted_shares_dilution.rs",
    "crates/scuro/src/accounting/stock_dividend_artifice.rs",
    "crates/scuro/src/accounting/collateral_margin_covenant.rs",
    "crates/scuro/src/accounting/intangible_writeup_artifice.rs",
    "crates/scuro/src/accounting/circular_dividend_artifice.rs",
    "crates/scuro/src/accounting/long_range_capital_productivity.rs",
    "crates/scuro/src/accounting/wasting_asset_sinking_fund.rs",
    "crates/scuro/src/accounting/leasehold_appreciation_artifice.rs",
    "crates/scuro/src/accounting/contractual_earnings_ceiling.rs",
    "crates/scuro/src/accounting/maintenance_adequacy.rs",
    "crates/scuro/src/accounting/redundant_cash_distribution.rs",
]

PROOF_MODULES = [
    "SecurityAnalysis.lean",
    "SecurityAnalysis/Wide.lean",
    "SecurityAnalysis/AssetFloors.lean",
    "SecurityAnalysis/AntiDilution.lean",
    "SecurityAnalysis/Waterfall.lean",
    "SecurityAnalysis/Dilution.lean",
    "SecurityAnalysis/Pyramid.lean",
    "SecurityAnalysis/CleanSurplus.lean",
    "SecurityAnalysis/SubsidiaryEarnings.lean",
    "SecurityAnalysis/IncomeBond.lean",
    "SecurityAnalysis/Participating.lean",
    "SecurityAnalysis/Covenants.lean",
    "SecurityAnalysis/BondCoverage.lean",
    "SecurityAnalysis/ReserveSmoothing.lean",
    "SecurityAnalysis/Depreciation.lean",
    "SecurityAnalysis/Capitalization.lean",
    "SecurityAnalysis/LeaseCoverage.lean",
    "SecurityAnalysis/Nonrecurrent.lean",
    "SecurityAnalysis/WorkingCapital.lean",
    "SecurityAnalysis/DebtDiscount.lean",
    "SecurityAnalysis/WarrantDilution.lean",
    "SecurityAnalysis/DividendPolicy.lean",
    "SecurityAnalysis/Depletion.lean",
    "SecurityAnalysis/DebtMaturity.lean",
    "SecurityAnalysis/IncomeSource.lean",
    "SecurityAnalysis/WcConversion.lean",
    "SecurityAnalysis/EarningsRecord.lean",
    "SecurityAnalysis/BookTaxDivergence.lean",
    "SecurityAnalysis/EffectivePar.lean",
    "SecurityAnalysis/FinancingCost.lean",
    "SecurityAnalysis/SegmentDurability.lean",
    "SecurityAnalysis/PropertyLienCoverage.lean",
    "SecurityAnalysis/RepurchaseAllocation.lean",
    "SecurityAnalysis/TtmAlignment.lean",
    "SecurityAnalysis/GuaranteedObligations.lean",
    "SecurityAnalysis/SeniorMaximumValuation.lean",
    "SecurityAnalysis/SinkingFundRetirement.lean",
    "SecurityAnalysis/InventoryValuation.lean",
    "SecurityAnalysis/IdlePlantAbandonment.lean",
    "SecurityAnalysis/OperatingRatioSafety.lean",
    "SecurityAnalysis/SlidingScaleConversion.lean",
    "SecurityAnalysis/DeferredCharges.lean",
    "SecurityAnalysis/BalanceSheetEarningsProof.lean",
    "SecurityAnalysis/AdditionalBondsCapacity.lean",
    "SecurityAnalysis/RestrictedSharesDilution.lean",
    "SecurityAnalysis/StockDividendArtifice.lean",
    "SecurityAnalysis/CollateralMarginCovenant.lean",
    "SecurityAnalysis/IntangibleWriteupArtifice.lean",
    "SecurityAnalysis/CircularDividendArtifice.lean",
    "SecurityAnalysis/LongRangeCapitalProductivity.lean",
    "SecurityAnalysis/WastingAssetSinkingFund.lean",
    "SecurityAnalysis/LeaseholdAppreciationArtifice.lean",
    "SecurityAnalysis/ContractualEarningsCeiling.lean",
    "SecurityAnalysis/MaintenanceAdequacy.lean",
    "SecurityAnalysis/RedundantCashDistribution.lean",
]

UNSET_RUST_ENV = {
    "RUSTFLAGS", "CARGO_ENCODED_RUSTFLAGS", "RUSTC", "RUSTC_WRAPPER",
    "RUSTC_WORKSPACE_WRAPPER", "RUSTC_BOOTSTRAP",
}
FORBIDDEN_LEAN_PATTERN = re.compile(
    r"\b(axiom|opaque|sorry|sorryAx|admit|native_decide|unsafe)\b"
)
_cancelled_signal: int | None = None


def require(condition: bool, message: str) -> None:
    if not condition:
        raise CheckError(message)


def identity(path: Path) -> dict:
    require(path.is_file() and not path.is_symlink(), f"expected regular nonsymlink file: {path}")
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return {"sha256": digest.hexdigest(), "bytes": path.stat().st_size}


def read_json(path: Path, max_bytes: int | None = None) -> dict:
    limit = MAX_JSON_BYTES if max_bytes is None else max_bytes
    require(path.is_file(), f"missing manifest: {path}")
    require(path.stat().st_size <= limit, f"JSON exceeds {limit} bytes: {path}")
    value = json.loads(path.read_text())
    require(isinstance(value, dict), f"expected JSON object: {path}")
    return value


def relative_path(value: str) -> Path:
    path = PurePosixPath(value)
    require(not path.is_absolute() and ".." not in path.parts and str(path) == value,
            f"invalid manifest-relative path: {value!r}")
    return Path(*path.parts)


def production_paths(repo: Path) -> list[str]:
    paths = {"Cargo.toml", "Cargo.lock", "crates/scuro-kernel/Cargo.toml"}
    paths.update(SCURO_WIRING_FILES)
    build_script = "crates/scuro-kernel/build.rs"
    if (repo / build_script).exists():
        paths.add(build_script)
    kernel_src = repo / "crates/scuro-kernel/src"
    require(kernel_src.is_dir(), f"missing kernel source directory: {kernel_src}")
    paths.update(path.relative_to(repo).as_posix() for path in kernel_src.rglob("*") if path.is_file())
    return sorted(paths)


def source_hashes(repo: Path) -> dict[str, str]:
    return {name: identity(repo / relative_path(name))["sha256"] for name in production_paths(repo)}


def check_sources(repo: Path, expected: dict[str, str]) -> dict[str, str]:
    actual_paths = set(production_paths(repo))
    expected_paths = set(expected)
    require(actual_paths == expected_paths,
            f"production input set changed; missing={sorted(expected_paths - actual_paths)}, "
            f"unexpected={sorted(actual_paths - expected_paths)}")
    actual = source_hashes(repo)
    changed = [name for name in expected if actual[name] != expected[name]]
    require(not changed, f"stale production source identities: {changed}")
    return actual


def lean_code(text: str) -> str:
    """Remove nested Lean comments and strings before checking declarations."""
    output: list[str] = []
    index = depth = 0
    string = False
    while index < len(text):
        pair = text[index:index + 2]
        char = text[index]
        if depth:
            if pair == "/-":
                depth += 1
                index += 2
            elif pair == "-/":
                depth -= 1
                index += 2
            else:
                output.append("\n" if char == "\n" else " ")
                index += 1
        elif string:
            if char == "\\":
                index += 2
            else:
                string = char != '"'
                output.append("\n" if char == "\n" else " ")
                index += 1
        elif pair == "--":
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
        elif pair == "/-":
            depth = 1
            index += 2
        elif char == '"':
            string = True
            index += 1
        else:
            output.append(char)
            index += 1
    require(depth == 0 and not string, "unterminated Lean comment or string")
    return "".join(output)


def proof_source_paths(proof: Path) -> list[Path]:
    """Return the complete Lean source inventory scanned and replayed."""
    paths = list(proof.glob("*.lean"))
    pkg_dir = proof / "SecurityAnalysis"
    if pkg_dir.is_dir():
        paths.extend(pkg_dir.rglob("*.lean"))
    return sorted(set(paths))


def check_generated(root: Path, artifact: dict) -> None:
    generated_dir = root / "SecurityAnalysis/Generated"
    require(generated_dir.is_dir(), f"missing generated Lean directory: {generated_dir}")
    actual_generated = sorted(
        path.relative_to(root).as_posix() for path in generated_dir.rglob("*.lean")
    )
    expected_generated = sorted(artifact["generated"].keys())
    require(actual_generated == expected_generated,
            f"unexpected generated Lean file set: actual={actual_generated}, expected={expected_generated}")
    for name, expected in artifact["generated"].items():
        path = root / relative_path(name)
        require(identity(path) == expected, f"generated artifact drift: {path}")
        code = lean_code(path.read_text())
        forbidden = FORBIDDEN_LEAN_PATTERN.search(code)
        require(forbidden is None, f"forbidden generated declaration/hole in {path}: "
                f"{forbidden.group(0) if forbidden else ''}")
    funs = lean_code((root / "SecurityAnalysis/Generated/Funs.lean").read_text())
    require("namespace SecurityAnalysis.Generated" in funs,
            "generated namespace differs from SecurityAnalysis.Generated")
    definitions = set(re.findall(r"\b(?:def|impl_def)\s+([\w.]+)", funs))
    expected_definitions = set(artifact["required_definitions"])
    missing = expected_definitions - definitions
    unlisted = definitions - expected_definitions
    require(not missing, f"missing concrete generated local definitions: {sorted(missing)}")
    require(not unlisted, f"unlisted concrete generated local definitions: {sorted(unlisted)}")
    types = lean_code((root / "SecurityAnalysis/Generated/Types.lean").read_text())
    type_definitions = set(re.findall(r"\b(?:structure|inductive|def)\s+([\w.]+)", types))
    expected_types = set(artifact.get("required_type_definitions", []))
    missing_types = expected_types - type_definitions
    unlisted_types = type_definitions - expected_types
    require(not missing_types, f"missing concrete generated type definitions: {sorted(missing_types)}")
    require(not unlisted_types, f"unlisted concrete generated type definitions: {sorted(unlisted_types)}")


def check_proof_files(proof: Path) -> None:
    discovered = {path.relative_to(proof).as_posix(): path for path in proof_source_paths(proof)}
    for name in PROOF_MODULES:
        require(name in discovered, f"missing proof module: {proof / relative_path(name)}")
    require("AxiomAudit.lean" in discovered, f"missing AxiomAudit.lean: {proof / 'AxiomAudit.lean'}")
    for rel_name, path in sorted(discovered.items()):
        code = lean_code(path.read_text())
        forbidden = FORBIDDEN_LEAN_PATTERN.search(code)
        require(forbidden is None, f"forbidden proof declaration/hole in {rel_name}: "
                f"{forbidden.group(0) if forbidden else ''}")
    expected_audit = "import SecurityAnalysis " + " ".join(f"#print axioms {name}" for name in THEOREMS)
    actual_audit = " ".join(lean_code((proof / "AxiomAudit.lean").read_text()).split())
    require(actual_audit == expected_audit,
            "AxiomAudit.lean must import SecurityAnalysis and print exactly the required theorem axiom closures")


def check_package_pins(proof: Path, tools: dict) -> None:
    package = tomllib.loads((proof / "lakefile.toml").read_text())
    aeneas = [item for item in package.get("require", []) if item.get("name") == "aeneas"]
    require(len(aeneas) == 1 and aeneas[0].get("rev") == tools["aeneas"]["revision"],
            "lakefile Aeneas pin disagrees with toolchain.json")
    require(aeneas[0].get("subDir") == "backends/lean", "unexpected Aeneas package subdirectory")
    require((proof / "lean-toolchain").read_text().strip() == tools["lean"]["toolchain"],
            "Lean toolchain pin disagrees with toolchain.json")
    packages = read_json(proof / "lake-manifest.json")["packages"]
    revisions = {item["name"]: item["rev"] for item in packages}
    require(revisions.get("aeneas") == tools["aeneas"]["revision"], "Lake Aeneas lock pin differs")
    require(revisions.get("mathlib") == tools["lean"]["mathlib_revision"], "Lake Mathlib lock pin differs")


def reject_cargo_configuration(directory: Path, *, ancestors: bool = False) -> None:
    """This pinned recipe accepts no unbound Cargo configuration or patches."""
    directories = [directory, *directory.parents] if ancestors else [directory]
    for parent in directories:
        for name in ["config", "config.toml"]:
            path = parent / ".cargo" / name
            require(not path.exists(), f"unbound Cargo configuration would affect replay: {path}")


def validate_integrity(repo: Path, proof: Path) -> tuple[dict, dict, dict]:
    inputs = read_json(proof / "production-inputs.json")
    tools = read_json(proof / "toolchain.json")
    artifacts = read_json(proof / "artifacts.json")
    require(all(doc.get("schema_version") == 1 for doc in [inputs, tools, artifacts]),
            "unsupported proof manifest schema")
    require(inputs["base_commit"] == artifacts["base_commit"], "base commit manifests disagree")
    require(inputs["base_archive_sha256"] == artifacts["base_archive"]["sha256"],
            "base archive manifests disagree")
    for name, expected in artifacts["accepted_manifests"].items():
        require(identity(proof / relative_path(name)) == expected, f"accepted manifest drift: {name}")
    require(artifacts.get("cargo_configuration_policy") == "reject_unbound_snapshot_ancestor_and_cargo_home_configs",
            "missing explicit Cargo configuration policy")
    require(artifacts.get("scope", {}).get("rust_entries") == RUST_ENTRIES,
            "manifest scope.rust_entries disagrees with check.py RUST_ENTRIES")
    check_package_pins(proof, tools)
    check_sources(repo, inputs["files"])
    check_generated(proof, artifacts)
    check_proof_files(proof)
    return inputs, tools, artifacts


def audit_llbc(path: Path, expected_version: str) -> dict:
    llbc = read_json(path, max_bytes=MAX_LLBC_BYTES)
    require(llbc.get("has_errors") is False, "Charon LLBC reports extraction errors")
    require(llbc.get("charon_version") == expected_version, "LLBC Charon version differs from pin")
    translated = llbc.get("translated", {})
    require(translated.get("crate_name") == "scuro_kernel", "LLBC crate is not production scuro_kernel")
    ordered = set()
    for group in translated.get("ordered_decls", []):
        functions = group.get("Fun", {})
        if "NonRec" in functions:
            ordered.add(functions["NonRec"])
        ordered.update(functions.get("Rec", []))
    local_names = []
    ordered_local_names = []
    for function in translated.get("fun_decls", []):
        if not function or not function.get("item_meta", {}).get("is_local"):
            continue
        name = "::".join(part["Ident"][0] for part in function["item_meta"]["name"] if "Ident" in part)
        body = function.get("body")
        require(isinstance(body, dict) and "Structured" in body,
                f"opaque/missing local LLBC body: {name}")
        local_names.append(name)
        if function.get("def_id") in ordered:
            ordered_local_names.append(name)
    for entry in REQUIRED_LOCAL_FUNCTIONS:
        require(entry in local_names, f"missing concrete production LLBC entry: {entry}")
        require(entry in ordered_local_names, f"production LLBC entry missing from extraction order: {entry}")
    return {"local_function_count": len(local_names), "local_functions": sorted(local_names),
            "ordered_local_functions": sorted(ordered_local_names),
            "has_errors": False, "charon_version": llbc["charon_version"]}


def audit_axioms(text: str) -> dict[str, list[str]]:
    results: dict[str, list[str]] = {}
    pattern = r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)"
    for match in re.finditer(pattern, text, re.S):
        theorem, raw = match.groups()
        names = [part.strip() for part in (raw or "").split(",") if part.strip()]
        require(not (set(names) - ALLOWED_AXIOMS),
                f"unexpected theorem axioms for {theorem}: {names}")
        require(theorem not in results, f"duplicate theorem axiom audit: {theorem}")
        results[theorem] = names
    require(set(results) == set(THEOREMS),
            f"missing/unexpected theorem axiom audit: missing={sorted(set(THEOREMS) - set(results))}, "
            f"unexpected={sorted(set(results) - set(THEOREMS))}")
    require("sorry" not in text.lower(), "Lean audit contains a sorry warning")
    return results


def cancel(signum: int, _frame: object) -> None:
    global _cancelled_signal
    _cancelled_signal = signum


def stop_group(process: subprocess.Popen) -> None:
    try:
        os.killpg(process.pid, signal.SIGTERM)
    except ProcessLookupError:
        return
    try:
        process.wait(timeout=2)
    except subprocess.TimeoutExpired:
        pass
    try:
        os.killpg(process.pid, signal.SIGKILL)
    except ProcessLookupError:
        pass
    process.wait()


@dataclass
class Runner:
    evidence: Path
    timeout: int = 900
    commands: list[dict] = field(default_factory=list)

    def run(self, label: str, argv: list[str], cwd: Path, env: dict | None = None,
            stdout_path: Path | None = None, output_limit: int = MAX_LOG_BYTES) -> str:
        require(_cancelled_signal is None, f"cancelled by signal {_cancelled_signal}")
        log = self.evidence / f"{len(self.commands):02d}-{label}.log"
        record = {"argv": argv, "cwd": str(cwd), "log": str(log),
                  "timeout_seconds": self.timeout, "started_unix_seconds": time.time()}
        self.commands.append(record)
        started = time.monotonic()
        process = None
        try:
            with log.open("xb") as stderr:
                with (stdout_path.open("xb") if stdout_path else open(os.devnull, "wb")) as output:
                    process = subprocess.Popen(argv, cwd=cwd, env=env, start_new_session=True,
                                               stdout=output if stdout_path else stderr,
                                               stderr=stderr)
                    while process.poll() is None:
                        require(_cancelled_signal is None, f"cancelled by signal {_cancelled_signal}")
                        require(time.monotonic() - started < self.timeout,
                                f"command deadline exceeded: {label}; see {log}")
                        require(log.stat().st_size <= MAX_LOG_BYTES, f"command log exceeded ceiling: {log}")
                        if stdout_path:
                            require(stdout_path.stat().st_size <= output_limit,
                                    f"command output exceeded ceiling: {stdout_path}")
                        try:
                            process.wait(timeout=0.1)
                        except subprocess.TimeoutExpired:
                            pass
                    record["exit_code"] = process.returncode
            require(_cancelled_signal is None, f"cancelled by signal {_cancelled_signal}")
            require(process.returncode == 0, f"command failed ({process.returncode}): {label}; see {log}")
            require(log.stat().st_size <= MAX_LOG_BYTES, f"command log exceeded ceiling: {log}")
            if stdout_path:
                require(stdout_path.stat().st_size <= output_limit, f"command output exceeded ceiling: {stdout_path}")
            return log.read_text(errors="replace")
        except BaseException as error:
            record["error"] = str(error)
            raise
        finally:
            if process is not None:
                stop_group(process)
                record["exit_code"] = process.returncode
            record["elapsed_seconds"] = time.monotonic() - started


def check_git(runner: Runner, source: Path, revision: str, label: str) -> None:
    actual = runner.run(f"{label}-revision", ["git", "-C", str(source), "rev-parse", "HEAD"], source).strip()
    require(actual == revision, f"wrong {label} source pin: expected {revision}, got {actual}")
    dirty = runner.run(f"{label}-clean", ["git", "-C", str(source), "status", "--porcelain",
                                       "--untracked-files=normal"], source).strip()
    require(not dirty, f"{label} source checkout is modified: {dirty}")


def check_tools(aeneas_root: Path, rust_bin: Path, cargo_registry: Path | None,
                tools: dict, runner: Runner, evidence: Path, report: dict) -> tuple[Path, Path, dict]:
    charon = aeneas_root / relative_path(tools["charon"]["binary"])
    charon_driver = aeneas_root / relative_path(tools["charon"]["driver"])
    aeneas = aeneas_root / relative_path(tools["aeneas"]["binary"])
    rustc = rust_bin / "rustc"
    cargo = rust_bin / "cargo"

    if (aeneas_root / ".git").exists():
        check_git(runner, aeneas_root, tools["aeneas"]["revision"], "aeneas")
        pinned_charon = [line.strip() for line in (aeneas_root / "charon-pin").read_text().splitlines()
                         if line and not line.startswith("#")]
        require(pinned_charon == [tools["charon"]["revision"]], "Aeneas upstream charon-pin differs")
    if (aeneas_root / "charon/.git").exists():
        check_git(runner, aeneas_root / "charon", tools["charon"]["revision"], "charon")

    checked_files = {
        "charon": (charon, tools["charon"]["identity"]),
        "charon-driver": (charon_driver, tools["charon"]["driver_identity"]),
        "aeneas": (aeneas, tools["aeneas"]["identity"]),
        "rustc": (rustc, tools["rust"]["identity"]),
        "cargo": (cargo, tools["cargo"]["identity"]),
    }
    actual_ids = {}
    for label, (path, expected) in checked_files.items():
        actual = identity(path)
        require(actual == expected, f"wrong pinned {label} binary identity: {path}")
        actual_ids[label] = actual
    report["tool_files_before"] = actual_ids

    cargo_home = evidence / "cargo-home"
    cargo_home.mkdir()
    if cargo_registry is not None and cargo_registry.is_dir():
        (cargo_home / "registry").symlink_to(cargo_registry, target_is_directory=True)
    for name in ["config", "config.toml"]:
        require(not (cargo_home / name).exists(),
                f"unbound CARGO_HOME configuration: {cargo_home / name}")
    target_dir = evidence / "cargo-target"
    target_dir.mkdir()
    tmp_dir = evidence / "tmp"
    tmp_dir.mkdir()
    rustup_home = rust_bin.parent.parent.parent

    env = {key: value for key, value in os.environ.items()
           if not key.startswith(("CARGO_", "RUST", "CHARON_", "DYLD_", "LD_"))}
    env.update({
        "PATH": str(rust_bin) + os.pathsep + os.environ.get("PATH", ""),
        "RUSTUP_HOME": str(rustup_home),
        "CARGO_HOME": str(cargo_home),
        "RUSTUP_TOOLCHAIN": tools["rust"]["channel"],
        "CARGO_TARGET_DIR": str(target_dir),
        "CARGO_BUILD_JOBS": "2",
        "CARGO_INCREMENTAL": "0",
        "CARGO_NET_OFFLINE": "true",
        "TMPDIR": str(tmp_dir),
    })
    for key in UNSET_RUST_ENV:
        env.pop(key, None)

    for label, bin_path, spec_key in [
        ("charon", charon, "charon"),
        ("aeneas", aeneas, "aeneas"),
        ("rust", rustc, "rust"),
        ("cargo", cargo, "cargo"),
    ]:
        output = runner.run(f"{label}-version", [str(bin_path), *tools[spec_key]["version_args"]],
                            aeneas_root, env)
        require(output.strip() == tools[spec_key]["version_output"],
                f"wrong {label} version: {output.strip()!r}")

    return charon, aeneas, env


def regenerate(repo: Path, proof: Path, inputs: dict, tools: dict, artifacts: dict,
               aeneas_root: Path, rust_bin: Path, cargo_registry: Path | None,
               runner: Runner, report: dict) -> None:
    charon, aeneas, env = check_tools(
        aeneas_root, rust_bin, cargo_registry, tools, runner, runner.evidence, report
    )
    before = check_sources(repo, inputs["files"])
    report["source_before"] = before
    try:
        with tempfile.TemporaryDirectory(prefix="security-analysis-", dir=runner.evidence / "tmp") as temporary:
            temporary_path = Path(temporary)
            archive = temporary_path / "base.tar"
            runner.run("base-archive", ["git", "archive", "--format=tar", inputs["base_commit"]],
                       repo, stdout_path=archive, output_limit=MAX_ARCHIVE_BYTES)
            require(identity(archive) == artifacts["base_archive"], "pinned base archive identity differs")
            source = temporary_path / "source"
            source.mkdir()
            with tarfile.open(archive) as tar:
                tar.extractall(source, filter="data")
            shutil.rmtree(source / "crates/scuro-kernel/src")
            shutil.copytree(repo / "crates/scuro-kernel/src", source / "crates/scuro-kernel/src")
            for name in before:
                if not name.startswith("crates/scuro-kernel/src/"):
                    (source / name).parent.mkdir(parents=True, exist_ok=True)
                    shutil.copyfile(repo / name, source / name)
            require(source_hashes(source) == before, "fresh snapshot input identities differ")
            reject_cargo_configuration(source, ancestors=True)
            llbc = runner.evidence / "scuro_kernel.llbc"
            entry_args = [argument for entry in RUST_ENTRIES for argument in ["--start-from", entry]]
            runner.run("charon", [
                str(charon), "cargo", "--preset=aeneas", "--sysroot", "default",
                *entry_args,
                "--abort-on-error", "--dest-file", str(llbc), "--",
                "--manifest-path", str(source / "crates/scuro-kernel/Cargo.toml"),
                "--lib", "--locked", "--jobs", "2",
            ], source, env)
            report["llbc"] = {
                **identity(llbc),
                **audit_llbc(llbc, tools["charon"]["llbc_version"]),
                "byte_reproducibility": "not_asserted_fresh_snapshot_paths_are_metadata",
            }
            destination = runner.evidence / "regenerated"
            destination.mkdir()
            runner.run("aeneas", [
                str(aeneas), "-backend", "lean", "-split-files", "-loops-no-rec",
                "-abort-on-error", "-namespace", "SecurityAnalysis.Generated",
                "-subdir", "SecurityAnalysis/Generated",
                "-dest", str(destination), "-sequential", "-no-progress-bar",
                str(llbc),
            ], source, env)
            check_generated(destination, artifacts)
            report["generated"] = {name: identity(destination / name) for name in artifacts["generated"]}
    finally:
        report["source_after"] = source_hashes(repo)
        require(report["source_after"] == before, "production inputs changed during regeneration")
    validate_integrity(repo, proof)


def lean_identities(lean_bin: Path, tools: dict) -> dict:
    files = {"bin/lean": tools["lean"]["identity"], "bin/lake": tools["lean"]["lake_identity"],
             **tools["lean"]["support_files"]}
    actual = {name: identity(lean_bin.parent / relative_path(name)) for name in files}
    mismatches = [name for name in files if actual[name] != files[name]]
    require(not mismatches, f"wrong pinned Lean/Lake binary or library identities: {mismatches}")
    return actual


def lean_environment(lean_bin: Path) -> dict:
    env = {key: value for key, value in os.environ.items()
           if not key.startswith(("LEAN_", "LAKE_", "DYLD_", "LD_"))}
    env.update({
        "LEAN_NUM_THREADS": "2",
        "MATHLIB_NO_CACHE_ON_UPDATE": "1",
        "LAKE_ARTIFACT_CACHE": "false",
        "LAKE_RESTORE_ARTIFACTS": "false",
        "LAKE_NO_CACHE": "true",
        "PATH": str(lean_bin) + os.pathsep + os.environ.get("PATH", ""),
    })
    return env


def proof_source_identities(proof: Path) -> dict:
    return {path.relative_to(proof).as_posix(): identity(path) for path in proof_source_paths(proof)}


def snapshot_lean_project(proof: Path, destination: Path, sources: dict) -> None:
    """Copy source/configuration only; never import this project's cached outputs."""
    destination.mkdir()
    for name in [*sources, "lakefile.toml", "lake-manifest.json", "lean-toolchain"]:
        target = destination / relative_path(name)
        target.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(proof / name, target)
    require(proof_source_identities(destination) == sources, "fresh proof source identities differ")
    packages = (proof / ".lake/packages").resolve()
    require(packages.is_dir(), f"missing pinned upstream dependency caches: {packages}")
    (destination / ".lake").mkdir()
    (destination / ".lake/packages").symlink_to(packages, target_is_directory=True)
    (destination / "lake-global.toml").write_text("")


def lean_check(proof: Path, tools: dict, lean_bin: Path, runner: Runner, report: dict) -> None:
    report["lean_toolchain_root"] = str(lean_bin.parent)
    report["lean_files_before"] = lean_identities(lean_bin, tools)
    env = lean_environment(lean_bin)
    version = runner.run("lean-version", [str(lean_bin / "lean"), "--version"], proof, env)
    require(version.strip() == tools["lean"]["version_output"], "wrong Lean executable version")
    for package in read_json(proof / "lake-manifest.json")["packages"]:
        check_git(runner, proof / ".lake/packages" / package["name"], package["rev"], package["name"])
    report["proof_source_before"] = proof_source_identities(proof)
    fresh = runner.evidence / "proof-replay"
    snapshot_lean_project(proof, fresh, report["proof_source_before"])
    env["LAKE_CONFIG"] = str(fresh / "lake-global.toml")
    report["proof_replay"] = {
        "directory": str(fresh),
        "project_outputs": "fresh_source_compilation",
        "trusted_upstream_dependency_caches": str((proof / ".lake/packages").resolve()),
        "project_artifact_cache": "disabled",
        "download_build_caches": "disabled",
    }
    try:
        runner.run("lake-build", [str(lean_bin / "lake"), "--no-cache", "build"], fresh, env)
        audit = runner.run("axiom-audit", [str(lean_bin / "lake"), "--no-cache", "env", "lean", "AxiomAudit.lean"],
                           fresh, env)
        report["theorem_axioms"] = audit_axioms(audit)
        report["verified_theorem_count"] = len(report["theorem_axioms"])
    finally:
        report["proof_replay_source_after"] = proof_source_identities(fresh)
        require(report["proof_replay_source_after"] == report["proof_source_before"],
                "fresh proof snapshot sources changed during checking")
        report["proof_source_after"] = proof_source_identities(proof)
        require(report["proof_source_after"] == report["proof_source_before"],
                "proof sources changed during Lean checking")
        report["lean_files_after"] = lean_identities(lean_bin, tools)
        require(report["lean_files_after"] == report["lean_files_before"],
                "Lean/Lake binaries or libraries changed during checking")


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--regenerate", action="store_true", help="fresh pinned Rust/Charon/Aeneas replay")
    parser.add_argument("--aeneas-root", type=Path, help="root containing Aeneas bin/aeneas and charon/bin/charon")
    parser.add_argument("--rust-bin", type=Path, help="directory containing pinned nightly rustc and cargo")
    parser.add_argument("--cargo-registry", type=Path,
                        help="optional read-only Cargo registry cache directory for offline lockfile resolution")
    parser.add_argument("--lean-check", action="store_true", help="build theorem package and audit theorem axioms")
    parser.add_argument("--lean-bin", type=Path, help="directory containing pinned lean and lake executables")
    parser.add_argument("--evidence-dir", type=Path, help="new create-only directory for external-command evidence")
    parser.add_argument("--timeout-seconds", type=int, default=900, help="per-command deadline, 1..3600")
    args = parser.parse_args(argv)
    if args.regenerate and (not args.aeneas_root or not args.rust_bin):
        parser.error("--regenerate requires --aeneas-root and --rust-bin")
    if args.lean_check and not args.lean_bin:
        parser.error("--lean-check requires --lean-bin")
    active = args.regenerate or args.lean_check
    if active and not args.evidence_dir:
        parser.error("replay requires --evidence-dir")
    if not 1 <= args.timeout_seconds <= 3600:
        parser.error("--timeout-seconds must be in 1..3600")

    global _cancelled_signal
    _cancelled_signal = None
    proof = Path(__file__).resolve().parent
    repo = proof.parent.parent
    report = {
        "schema_version": 1,
        "scope": "integrity_only",
        "status": "running",
        "trust_boundary": (
            "pinned Rust/Charon/Aeneas translation and upstream Aeneas Lean models; "
            "zero local stdlib bridges; not a Rust compiler or decimal-adapter proof"
        ),
    }
    runner = None
    try:
        inputs, tools, artifacts = validate_integrity(repo, proof)
        report.update({
            "base_commit": inputs["base_commit"],
            "production_input_count": len(inputs["files"]),
            "expected_theorem_count": len(THEOREMS),
        })
        report["checker_and_manifests"] = {
            name: identity(proof / name) for name in [
                "check.py", "artifacts.json", "toolchain.json", "production-inputs.json",
                "lakefile.toml", "lake-manifest.json", "lean-toolchain", "AxiomAudit.lean",
            ]
        }
        if active:
            evidence = args.evidence_dir.absolute()
            evidence.mkdir(parents=False, exist_ok=False)
            runner = Runner(evidence, args.timeout_seconds)
            for signum in [signal.SIGINT, signal.SIGTERM, signal.SIGHUP]:
                signal.signal(signum, cancel)
            if args.regenerate:
                report["scope"] = "fresh_regeneration"
                cargo_registry = args.cargo_registry
                if cargo_registry is None:
                    default_cargo = Path(os.environ.get("CARGO_HOME", str(Path.home() / ".cargo"))) / "registry"
                    if default_cargo.is_dir():
                        cargo_registry = default_cargo
                regenerate(repo, proof, inputs, tools, artifacts,
                           args.aeneas_root.resolve(), args.rust_bin.resolve(),
                           cargo_registry.resolve() if cargo_registry is not None else None,
                           runner, report)
            if args.lean_check:
                report["scope"] += "_and_lean_proof" if args.regenerate else "_and_lean_proof_no_regeneration"
                lean_check(proof, tools, args.lean_bin.resolve(), runner, report)
            validate_integrity(repo, proof)
        require(_cancelled_signal is None, f"cancelled by signal {_cancelled_signal}")
        report["status"] = "passed"
        return_code = 0
    except (CheckError, OSError, ValueError, KeyError, tarfile.TarError) as error:
        report.update({"status": "failed", "error": str(error)})
        return_code = 1
    finally:
        if runner:
            report["commands"] = runner.commands
            with (runner.evidence / "result.json").open("x") as stream:
                json.dump(report, stream, indent=2)
                stream.write("\n")
    print(json.dumps(report, indent=2))
    return return_code


if __name__ == "__main__":
    raise SystemExit(main())
