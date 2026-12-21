//! Deterministic, zero-network release showcase for `chiaroscuro` v0.14.0.
//!
//! Demonstrates three Lean-verified Graham and Dodd *Security Analysis*
//! accounting audits in `scuro` (backed by `scuro-kernel`) alongside a paired
//! Common-Random-Numbers (CRN) counterfactual stress suite in `claro`.
//!
//! Run with:
//! `cargo run -p claro --example release_showcase --locked`

#![warn(clippy::pedantic)]

use std::error::Error;

use claro::{
    CorporateDynamicsParameters, CorporateDynamicsParametersInput, EnterpriseValuationLens,
    EnterpriseValuationLensSpec, FirmFundamentalState, FirmFundamentalStateInput,
    FundamentalStressScenario, FundamentalStressSuite, MacroCreditRegime, MacroRegimeSpec,
    MacroRegimeSpecInput, OperatingEarningPowerMetric, StressScenarioLabel, TerminalFloorPolicy,
};
use rust_decimal::Decimal;
use scuro::{
    Basis, CivilDate, ContractualEarningsCeilingAudit, ContractualEarningsCeilingInput, Currency,
    FirmId, FiscalPeriod, KnowledgeTime, LiquidationRealizationSchedule, MaintenanceAdequacyAudit,
    MaintenanceAdequacyInput, Money, Month, NonNegativeMoney, OutstandingShares, RealizationFactor,
    RedundantCashDistributionAudit, RedundantCashDistributionInput, ShareQuantity,
    StatutoryTaxRate,
};

fn dec(raw: &str) -> Result<Decimal, Box<dyn Error>> {
    Decimal::from_str_exact(raw).map_err(|err| format!("invalid decimal `{raw}`: {err}").into())
}

fn usd(amount: i64) -> Money {
    Money::new(Decimal::from(amount), Currency::USD)
}

fn nn_usd(amount: u64) -> Result<NonNegativeMoney, Box<dyn Error>> {
    Ok(NonNegativeMoney::new(Decimal::from(amount), Currency::USD)?)
}

fn shares(count: u64) -> Result<ShareQuantity, Box<dyn Error>> {
    Ok(ShareQuantity::new(Decimal::from(count))?)
}

fn date(year: u16, month: u8, day: u8) -> Result<CivilDate, Box<dyn Error>> {
    Ok(CivilDate::new(year, Month::try_from(month)?, day)?)
}

fn annual_periods(start_year: u16, count: u16) -> Result<Vec<FiscalPeriod>, Box<dyn Error>> {
    (0..count)
        .map(|offset| {
            let year = start_year + offset;
            Ok(FiscalPeriod::new(
                date(year, 1, 1)?,
                date(year, 12, 31)?,
                Month::DECEMBER,
            )?)
        })
        .collect()
}

fn showcase_contractual_ceiling() -> Result<(), Box<dyn Error>> {
    println!("=== 1. Ch. 38 Contractual Earnings Ceiling (Interborough 1917 & 1928) ===");

    let irt_1917 = ContractualEarningsCeilingInput {
        operating_earnings: usd(9_100_000),
        temporary_preferential_accruals: nn_usd(0)?,
        contractual_operating_ceiling: usd(5_200_000),
        ownership_fraction: Decimal::new(967, 3),
        holding_bond_interest: nn_usd(3_520_000)?,
        holding_preferred_dividends: nn_usd(2_740_000)?,
        holding_preferred_shares: shares(457_405)?,
        holding_common_shares: shares(932_627)?,
    };
    let audit_1917 = ContractualEarningsCeilingAudit::try_new(&irt_1917)?;
    assert!(audit_1917.illusion_of_positive_actual_common());
    assert!(audit_1917.ceiling_extinguishes_common_earnings());
    assert!(audit_1917.ceiling_impairs_preferred_dividend());

    println!(
        "  Interborough 1917: ceiling haircut = {} USD, actual common balance = {} USD, ceiling-max common balance = {} USD",
        audit_1917.ceiling_haircut_amount_ratio_string(),
        audit_1917.actual_balance_for_common_ratio_string(),
        audit_1917.ceiling_max_balance_for_common_ratio_string(),
    );
    println!(
        "    flags: illusion_of_positive_actual_common={}, ceiling_impairs_preferred={}, ceiling_defaults_bonds={}",
        audit_1917.illusion_of_positive_actual_common(),
        audit_1917.ceiling_impairs_preferred_dividend(),
        audit_1917.ceiling_defaults_holding_bonds(),
    );

    let irt_1928 = ContractualEarningsCeilingInput {
        operating_earnings: usd(3_000_000),
        temporary_preferential_accruals: nn_usd(4_000_000)?,
        contractual_operating_ceiling: usd(5_200_000),
        ownership_fraction: Decimal::ONE,
        holding_bond_interest: nn_usd(0)?,
        holding_preferred_dividends: nn_usd(0)?,
        holding_preferred_shares: shares(1)?,
        holding_common_shares: shares(350_000)?,
    };
    let audit_1928 = ContractualEarningsCeilingAudit::try_new(&irt_1928)?;
    assert!(audit_1928.preferential_exhaustion_masks_operating_deficit());

    println!(
        "  Interborough 1928: recurring operating earnings = {} USD, masks_operating_deficit={}",
        audit_1928.recurring_operating_earnings_ratio_string(),
        audit_1928.preferential_exhaustion_masks_operating_deficit(),
    );
    println!();
    Ok(())
}

fn showcase_maintenance_adequacy() -> Result<(), Box<dyn Error>> {
    println!("=== 2. Ch. 49 Form I Maintenance Adequacy & Gaming Invariance ===");

    let base_railroad = MaintenanceAdequacyInput {
        gross_revenues: nn_usd(100_000_000)?,
        maintenance_primary: nn_usd(10_000_000)?,
        maintenance_secondary: nn_usd(12_000_000)?,
        depreciation_charge: nn_usd(3_000_000)?,
        reported_operating_income: usd(15_000_000),
        fixed_charges: nn_usd(10_000_000)?,
        preferred_dividends: nn_usd(2_000_000)?,
        common_shares: shares(1_000_000)?,
        standard_upkeep_ratio: Decimal::new(33, 2),
    };
    let base_audit = MaintenanceAdequacyAudit::try_new(&base_railroad)?;

    // Cutting maintenance by $5M inflates reported operating income by $5M,
    // but normalized income, EPS, and coverage remain identically invariant.
    let gamed_railroad = MaintenanceAdequacyInput {
        maintenance_primary: nn_usd(5_000_000)?,
        reported_operating_income: usd(20_000_000),
        ..base_railroad
    };
    let gamed_audit = MaintenanceAdequacyAudit::try_new(&gamed_railroad)?;

    assert_eq!(
        base_audit.normalized_operating_income_ratio_string(),
        gamed_audit.normalized_operating_income_ratio_string()
    );
    assert_eq!(
        base_audit.normalized_common_eps_ratio_string(),
        gamed_audit.normalized_common_eps_ratio_string()
    );
    assert_eq!(
        base_audit.normalized_fixed_charge_coverage_ratio_string(),
        gamed_audit.normalized_fixed_charge_coverage_ratio_string()
    );
    assert_eq!(
        base_audit.normalized_overall_coverage_ratio_string(),
        gamed_audit.normalized_overall_coverage_ratio_string()
    );

    println!(
        "  Baseline (25% upkeep vs 33% standard): reported EPS = {} USD -> normalized EPS = {} USD",
        base_audit.reported_common_eps_ratio_string(),
        base_audit.normalized_common_eps_ratio_string(),
    );
    println!(
        "    fixed-charge coverage: reported = {} -> normalized = {} (manufactures_fixed_coverage={})",
        base_audit
            .reported_fixed_charge_coverage_ratio_string()
            .as_deref()
            .unwrap_or("n/a"),
        base_audit
            .normalized_fixed_charge_coverage_ratio_string()
            .as_deref()
            .unwrap_or("n/a"),
        base_audit.deferred_maintenance_manufactures_fixed_coverage(),
    );
    println!(
        "  After $5M maintenance cut: reported EPS jumps to {} USD, normalized EPS stays {} USD (invariant)",
        gamed_audit.reported_common_eps_ratio_string(),
        gamed_audit.normalized_common_eps_ratio_string(),
    );
    println!();
    Ok(())
}

fn showcase_redundant_cash() -> Result<(), Box<dyn Error>> {
    println!("=== 3. Ch. 44 Redundant Cash Distribution (White Motor & Northern Pipe Line) ===");

    let white_motor = RedundantCashDistributionInput {
        cash_and_marketable_securities: nn_usd(10_000_000)?,
        other_current_assets: nn_usd(14_000_000)?,
        fixed_and_other_tangible_assets: nn_usd(12_000_000)?,
        current_liabilities: nn_usd(2_000_000)?,
        senior_debt_and_preferred: nn_usd(0)?,
        operating_cash_requirement: nn_usd(3_000_000)?,
        operating_earnings_before_cash_yield: usd(-200_000),
        redundant_cash_yield: nn_usd(300_000)?,
        historical_annual_common_dividend: nn_usd(1_600_000)?,
        current_common_dividend_paid: nn_usd(0)?,
        open_market_repurchase_cash_spent: nn_usd(2_500_000)?,
        common_shares: shares(800_000)?,
    };
    let wm_audit = RedundantCashDistributionAudit::try_new(&white_motor)?;
    assert!(wm_audit.white_motor_repurchase_over_dividend_asymmetry());
    assert!(wm_audit.redundant_cash_masks_operating_loss());

    println!(
        "  White Motor 1931: distributable redundant cash = {} USD ({} USD/sh), dividend coverage = {} yrs",
        wm_audit.distributable_redundant_cash_ratio_string(),
        wm_audit.redundant_cash_per_share_ratio_string(),
        wm_audit
            .dividend_coverage_years_from_redundant_cash_ratio_string()
            .as_deref()
            .unwrap_or("n/a"),
    );
    println!(
        "    flags: repurchase_over_dividend_asymmetry={}, masks_operating_loss={}",
        wm_audit.white_motor_repurchase_over_dividend_asymmetry(),
        wm_audit.redundant_cash_masks_operating_loss(),
    );

    let northern_pipe = RedundantCashDistributionInput {
        cash_and_marketable_securities: nn_usd(3_200_000)?,
        other_current_assets: nn_usd(300_000)?,
        fixed_and_other_tangible_assets: nn_usd(1_500_000)?,
        current_liabilities: nn_usd(200_000)?,
        senior_debt_and_preferred: nn_usd(0)?,
        operating_cash_requirement: nn_usd(400_000)?,
        operating_earnings_before_cash_yield: usd(300_000),
        redundant_cash_yield: nn_usd(100_000)?,
        historical_annual_common_dividend: nn_usd(240_000)?,
        current_common_dividend_paid: nn_usd(240_000)?,
        open_market_repurchase_cash_spent: nn_usd(0)?,
        common_shares: shares(40_000)?,
    };
    let npl_audit = RedundantCashDistributionAudit::try_new(&northern_pipe)?;
    assert!(npl_audit.redundant_cash_dilutes_operating_roe());

    println!(
        "  Northern Pipe Line: reported ROTE = {} vs operating ROE ex redundant cash = {} (roe_drag={})",
        npl_audit
            .reported_return_on_tangible_equity_ratio_string()
            .as_deref()
            .unwrap_or("n/a"),
        npl_audit
            .operating_return_on_operating_equity_ratio_string()
            .as_deref()
            .unwrap_or("n/a"),
        npl_audit.redundant_cash_dilutes_operating_roe(),
    );
    println!();
    Ok(())
}

fn baseline_dynamics_input() -> Result<CorporateDynamicsParametersInput, Box<dyn Error>> {
    Ok(CorporateDynamicsParametersInput {
        initial_revenue: nn_usd(1_000)?,
        initial_fixed_operating_costs: nn_usd(180)?,
        initial_nol_carryforward: nn_usd(0)?,
        initial_preferred_arrears: nn_usd(0)?,
        revenue_growth_drift: dec("0.04")?,
        revenue_growth_volatility: dec("0.12")?,
        initial_variable_cost_ratio: dec("0.60")?,
        equilibrium_variable_cost_ratio: dec("0.60")?,
        variable_cost_reversion_speed: dec("0.40")?,
        variable_cost_volatility: dec("0.04")?,
        fixed_cost_upward_scaling: dec("0.50")?,
        fixed_cost_downward_stickiness: dec("0.85")?,
        target_receivables_to_revenue: dec("0.15")?,
        target_inventories_to_revenue: dec("0.10")?,
        target_payables_to_revenue: dec("0.10")?,
        working_capital_adjustment_speed: dec("0.75")?,
        depreciation_rate_on_ppe: dec("0.10")?,
        maintenance_capex_to_depreciation: Decimal::ONE,
        growth_capex_to_revenue_increment: dec("0.15")?,
        base_debt_interest_rate: dec("0.05")?,
        distress_interest_coverage_threshold: dec("2.0")?,
        distress_credit_spread_addon: dec("0.03")?,
        annual_lt_debt_maturity_fraction: dec("0.20")?,
        short_term_debt_paydown_fraction: dec("0.20")?,
        allow_debt_refinancing_when_distressed: true,
        statutory_tax_rate: StatutoryTaxRate::try_new(dec("0.25")?)?,
        nol_utilization_cap: RealizationFactor::try_new(dec("0.80")?)?,
        target_operating_cash_to_revenue: dec("0.05")?,
        excess_cash_debt_sweep_fraction: dec("0.50")?,
        preferred_dividend_rate: Decimal::ZERO,
        common_dividend_payout_ratio: dec("0.25")?,
        macro_regime: MacroRegimeSpec::try_new(MacroRegimeSpecInput {
            initial_regime: MacroCreditRegime::Expansion,
            p_stay_expansion: dec("0.85")?,
            p_stay_recession: dec("0.45")?,
            recession_revenue_growth_shift: dec("-0.15")?,
            recession_variable_cost_ratio_shift: dec("0.02")?,
            recession_credit_spread_addon: dec("0.02")?,
            allow_debt_refinancing_in_recession: true,
        })?,
    })
}

fn build_stress_scenarios(
    base_params: &CorporateDynamicsParameters,
) -> Result<[FundamentalStressScenario; 3], Box<dyn Error>> {
    let identity = FundamentalStressScenario::new(
        StressScenarioLabel::try_new("identity_baseline")?,
        *base_params,
    );

    let mut shock_in = baseline_dynamics_input()?;
    shock_in.base_debt_interest_rate = dec("0.12")?;
    shock_in.annual_lt_debt_maturity_fraction = dec("0.35")?;
    shock_in.allow_debt_refinancing_when_distressed = false;
    shock_in.macro_regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Recession,
        p_stay_expansion: dec("0.70")?,
        p_stay_recession: dec("0.70")?,
        recession_revenue_growth_shift: dec("-0.22")?,
        recession_variable_cost_ratio_shift: dec("0.04")?,
        recession_credit_spread_addon: dec("0.04")?,
        allow_debt_refinancing_in_recession: false,
    })?;
    let credit_freeze = FundamentalStressScenario::new(
        StressScenarioLabel::try_new("rate_shock_and_credit_freeze")?,
        CorporateDynamicsParameters::try_new(shock_in)?,
    );

    let mut upside_in = baseline_dynamics_input()?;
    upside_in.base_debt_interest_rate = dec("0.02")?;
    upside_in.revenue_growth_drift = dec("0.08")?;
    let benign_growth = FundamentalStressScenario::new(
        StressScenarioLabel::try_new("benign_growth_low_rates")?,
        CorporateDynamicsParameters::try_new(upside_in)?,
    );

    Ok([identity, credit_freeze, benign_growth])
}

fn build_valuation_lens() -> Result<EnterpriseValuationLens, Box<dyn Error>> {
    Ok(EnterpriseValuationLens::try_new(
        EnterpriseValuationLensSpec {
            operating_metric: OperatingEarningPowerMetric::RecurringEbit,
            enterprise_multiplier: Decimal::from(8),
            discount_factor_per_period: dec("0.92")?,
            operating_cash_to_revenue_ratio: RealizationFactor::try_new(dec("0.05")?)?,
            surplus_cash_agency_haircut: RealizationFactor::ONE,
            non_operating_investment_realization: RealizationFactor::ONE,
            liquidation_schedule: LiquidationRealizationSchedule {
                cash_assets: RealizationFactor::ONE,
                receivables: RealizationFactor::try_new(dec("0.80")?)?,
                inventories: RealizationFactor::try_new(dec("0.60")?)?,
                other_current_assets: RealizationFactor::try_new(dec("0.50")?)?,
                net_fixed_and_misc_tangible_assets: RealizationFactor::try_new(dec("0.50")?)?,
                intangible_assets: RealizationFactor::ZERO,
            },
            terminal_floor_policy: TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
        },
    )?)
}

fn showcase_crn_stress_suite() -> Result<(), Box<dyn Error>> {
    println!("=== 4. Claro Constrained Corporate Dynamics & Paired CRN Stress Suite ===");

    let cutoff: KnowledgeTime = "2025-03-01T00:00:00Z".parse()?;
    let initial_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("LEVERCO")?,
        as_of: date(2024, 12, 31)?,
        known_at: cutoff,
        basis: Basis::new("US-GAAP")?,
        cash_assets: nn_usd(120)?,
        receivables: nn_usd(150)?,
        inventories: nn_usd(100)?,
        other_current_assets: nn_usd(0)?,
        net_fixed_assets: nn_usd(500)?,
        intangible_assets: nn_usd(0)?,
        trade_and_accrued_current_liabilities: nn_usd(100)?,
        short_term_debt: nn_usd(50)?,
        long_term_debt: nn_usd(600)?,
        other_non_current_liabilities: nn_usd(0)?,
        prior_equity_claims: nn_usd(0)?,
        outstanding_shares: OutstandingShares::new(shares(100)?),
    })?;
    let periods = annual_periods(2025, 5)?;
    let base_params = CorporateDynamicsParameters::try_new(baseline_dynamics_input()?)?;
    let scenarios = build_stress_scenarios(&base_params)?;
    let lens = build_valuation_lens()?;

    let suite = FundamentalStressSuite::run(
        cutoff,
        &initial_state,
        &periods,
        base_params,
        &scenarios,
        lens,
        None,
        2026_0140,
        32,
    )?;

    let base_val = suite.baseline_valuation();
    println!(
        "  Baseline ({} paths, 5y): p10 = {}, median = {}, p90 = {}, IQR = {}, insolvency_rate = {}",
        suite.sample_count(),
        base_val.p10().amount(),
        base_val.median().amount(),
        base_val.p90().amount(),
        base_val.interquartile_range().amount(),
        suite.baseline_insolvency_rate(),
    );

    for outcome in suite.outcomes() {
        println!(
            "  Scenario `{}`: median = {}, paired_median_delta = {}, paired_p10_delta = {}, insolvency_rate = {} (newly_insolvent = {})",
            outcome.label(),
            outcome.valuation_distribution().median().amount(),
            outcome.paired_median_intrinsic_value_delta().amount(),
            outcome.paired_p10_intrinsic_value_delta().amount(),
            outcome.insolvency_rate(),
            outcome.newly_insolvent_path_count(),
        );
    }

    // CRN invariants: identical parameters yield exact zero deltas across every
    // path; adverse credit freeze degrades value and increases insolvency;
    // benign growth improves paired median intrinsic value.
    let id_out = &suite.outcomes()[0];
    assert_eq!(
        id_out.paired_median_intrinsic_value_delta().amount(),
        Decimal::ZERO
    );
    assert_eq!(
        id_out.paired_better_intrinsic_value_fraction(),
        Decimal::ZERO
    );
    assert_eq!(
        id_out.paired_worse_intrinsic_value_fraction(),
        Decimal::ZERO
    );
    assert_eq!(id_out.delta_insolvency_rate(), Decimal::ZERO);
    let freeze_out = &suite.outcomes()[1];
    assert!(freeze_out.paired_median_intrinsic_value_delta().amount() < Decimal::ZERO);
    assert!(freeze_out.delta_insolvency_rate() > Decimal::ZERO);
    assert!(freeze_out.newly_insolvent_path_count() > 0);
    let upside_out = &suite.outcomes()[2];
    assert!(upside_out.paired_median_intrinsic_value_delta().amount() > Decimal::ZERO);
    Ok(())
}

fn main() -> Result<(), Box<dyn Error>> {
    showcase_contractual_ceiling()?;
    showcase_maintenance_adequacy()?;
    showcase_redundant_cash()?;
    showcase_crn_stress_suite()?;
    Ok(())
}
