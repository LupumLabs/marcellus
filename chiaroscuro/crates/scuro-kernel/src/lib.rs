//! Pure `#![no_std]`, zero-dependency, `forbid(unsafe_code)` accounting-law
//! kernels for Benjamin Graham and David L. Dodd's *Security Analysis* (1940).
//!
//! Each module computes exact integer and reduced-rational accounting outputs
//! over bounded 128-, 256-, 384-bit, or multi-limb exact arithmetic so the
//! production Rust entrypoints can be extracted directly to Lean 4 via pinned
//! Charon and Aeneas with zero local standard-library bridges.

#![no_std]
#![forbid(unsafe_code)]
#![deny(clippy::pedantic)]
#![allow(
    clippy::missing_errors_doc,
    clippy::must_use_candidate,
    clippy::module_name_repetitions
)]

extern crate alloc;

pub mod additional_bonds_capacity;
pub mod antidilution;
pub mod asset_floors;
pub mod balance_sheet_earnings_proof;
pub mod bond_coverage;
pub mod book_tax_divergence;
pub mod capitalization;
pub mod circular_dividend_artifice;
pub mod clean_surplus;
pub mod collateral_margin_covenant;
pub mod contractual_earnings_ceiling;
pub mod covenants;
pub mod debt_discount;
pub mod debt_maturity;
pub mod deferred_charges;
pub mod depletion;
pub mod depreciation;
pub mod dilution;
pub mod dividend_policy;
pub mod earnings_record;
pub mod effective_par;
pub mod financing_cost;
pub mod guaranteed_obligations;
pub mod idle_plant_abandonment;
pub mod income_bond;
pub mod income_source;
pub mod intangible_writeup_artifice;
pub mod inventory_valuation;
pub mod lease_coverage;
pub mod leasehold_appreciation_artifice;
pub mod long_range_capital_productivity;
pub mod maintenance_adequacy;
pub mod nonrecurrent;
pub mod operating_ratio_safety;
pub mod participating;
pub mod property_lien_coverage;
pub mod pyramid;
pub mod redundant_cash_distribution;
pub mod repurchase_allocation;
pub mod reserve_smoothing;
pub mod restricted_shares_dilution;
pub mod segment_durability;
pub mod senior_maximum_valuation;
pub mod sinking_fund_retirement;
pub mod sliding_scale_conversion;
pub mod stock_dividend_artifice;
pub mod subsidiary_earnings;
pub mod ttm_alignment;
pub mod warrant_dilution;
pub mod wasting_asset_sinking_fund;
pub mod waterfall;
pub mod wc_conversion;
pub mod wide;
pub mod working_capital;

#[cfg(test)]
mod tests;
