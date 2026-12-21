use rust_decimal::Decimal;
use scuro::{
    Basis, CivilDate, Currency, FirmId, FiscalPeriod, KnowledgeTime,
    LiquidationRealizationSchedule, Money, Month, NonNegativeMoney, OutstandingShares,
    RealizationFactor, ShareQuantity, StatutoryTaxRate,
};

use crate::{
    CorporateDynamicsParameters, CorporateDynamicsParametersInput, EnterpriseValuationLens,
    EnterpriseValuationLensSpec, FirmFundamentalState, FirmFundamentalStateInput,
    FundamentalStressScenario, FundamentalStressSuite, InvalidStressScenarioLabel,
    MAX_STRESS_SCENARIO_LABEL_LEN, MAX_STRESS_SCENARIOS, MacroCreditRegime, MacroRegimeSpec,
    MacroRegimeSpecInput, OperatingEarningPowerMetric, StressScenarioLabel, StressSuiteError,
    TerminalFloorPolicy,
};

macro_rules! dec {
    ($lit:expr) => {
        Decimal::from_str_exact(&stringify!($lit).replace(' ', "")).expect("valid decimal")
    };
}

fn usd_nn(amount: Decimal) -> NonNegativeMoney {
    NonNegativeMoney::new(amount, Currency::USD).unwrap()
}

fn eur_nn(amount: Decimal) -> NonNegativeMoney {
    NonNegativeMoney::new(amount, Currency::EUR).unwrap()
}

fn date(year: u16, month: u8, day: u8) -> CivilDate {
    CivilDate::new(year, Month::try_from(month).unwrap(), day).unwrap()
}

fn cutoff() -> KnowledgeTime {
    "2025-03-01T00:00:00Z".parse().unwrap()
}

fn annual_periods(start_year: u16, count: u16) -> Vec<FiscalPeriod> {
    (0..count)
        .map(|offset| {
            let y = start_year + offset;
            FiscalPeriod::new(date(y, 1, 1), date(y, 12, 31), Month::DECEMBER).unwrap()
        })
        .collect()
}

fn levered_firm_state() -> FirmFundamentalState {
    FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("LEVERCO").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::new("US-GAAP").unwrap(),
        cash_assets: usd_nn(dec!(120)),
        receivables: usd_nn(dec!(150)),
        inventories: usd_nn(dec!(100)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(dec!(500)),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(100)),
        short_term_debt: usd_nn(dec!(50)),
        long_term_debt: usd_nn(dec!(600)),
        other_non_current_liabilities: usd_nn(dec!(0)),
        prior_equity_claims: usd_nn(dec!(0)),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap()
}

fn baseline_input() -> CorporateDynamicsParametersInput {
    CorporateDynamicsParametersInput {
        initial_revenue: usd_nn(dec!(1000)),
        initial_fixed_operating_costs: usd_nn(dec!(180)),
        initial_nol_carryforward: usd_nn(dec!(0)),
        initial_preferred_arrears: usd_nn(dec!(0)),
        revenue_growth_drift: dec!(0.04),
        revenue_growth_volatility: dec!(0.12),
        initial_variable_cost_ratio: dec!(0.60),
        equilibrium_variable_cost_ratio: dec!(0.60),
        variable_cost_reversion_speed: dec!(0.40),
        variable_cost_volatility: dec!(0.04),
        fixed_cost_upward_scaling: dec!(0.50),
        fixed_cost_downward_stickiness: dec!(0.85),
        target_receivables_to_revenue: dec!(0.15),
        target_inventories_to_revenue: dec!(0.10),
        target_payables_to_revenue: dec!(0.10),
        working_capital_adjustment_speed: dec!(0.75),
        depreciation_rate_on_ppe: dec!(0.10),
        maintenance_capex_to_depreciation: dec!(1),
        growth_capex_to_revenue_increment: dec!(0.15),
        base_debt_interest_rate: dec!(0.05),
        distress_interest_coverage_threshold: dec!(2.0),
        distress_credit_spread_addon: dec!(0.03),
        annual_lt_debt_maturity_fraction: dec!(0.20),
        short_term_debt_paydown_fraction: dec!(0.20),
        allow_debt_refinancing_when_distressed: true,
        statutory_tax_rate: StatutoryTaxRate::try_new(dec!(0.25)).unwrap(),
        nol_utilization_cap: RealizationFactor::try_new(dec!(0.80)).unwrap(),
        target_operating_cash_to_revenue: dec!(0.05),
        excess_cash_debt_sweep_fraction: dec!(0.50),
        preferred_dividend_rate: dec!(0),
        common_dividend_payout_ratio: dec!(0.25),
        macro_regime: MacroRegimeSpec::try_new(MacroRegimeSpecInput {
            initial_regime: MacroCreditRegime::Expansion,
            p_stay_expansion: dec!(0.85),
            p_stay_recession: dec!(0.45),
            recession_revenue_growth_shift: dec!(-0.15),
            recession_variable_cost_ratio_shift: dec!(0.02),
            recession_credit_spread_addon: dec!(0.02),
            allow_debt_refinancing_in_recession: true,
        })
        .unwrap(),
    }
}

fn valuation_lens() -> EnterpriseValuationLens {
    EnterpriseValuationLens::try_new(EnterpriseValuationLensSpec {
        operating_metric: OperatingEarningPowerMetric::RecurringEbit,
        enterprise_multiplier: dec!(8),
        discount_factor_per_period: dec!(0.92),
        operating_cash_to_revenue_ratio: RealizationFactor::try_new(dec!(0.05)).unwrap(),
        surplus_cash_agency_haircut: RealizationFactor::ONE,
        non_operating_investment_realization: RealizationFactor::ONE,
        liquidation_schedule: LiquidationRealizationSchedule {
            cash_assets: RealizationFactor::ONE,
            receivables: RealizationFactor::try_new(dec!(0.80)).unwrap(),
            inventories: RealizationFactor::try_new(dec!(0.60)).unwrap(),
            other_current_assets: RealizationFactor::try_new(dec!(0.50)).unwrap(),
            net_fixed_and_misc_tangible_assets: RealizationFactor::try_new(dec!(0.50)).unwrap(),
            intangible_assets: RealizationFactor::ZERO,
        },
        terminal_floor_policy: TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    })
    .unwrap()
}

fn lbl(s: &str) -> StressScenarioLabel {
    StressScenarioLabel::try_new(s).unwrap()
}

#[test]
fn crn_identity_scenario_produces_exact_zero_deltas_and_adverse_shocks_are_monotone() {
    let base_params = CorporateDynamicsParameters::try_new(baseline_input()).unwrap();

    // 1) Identical counterfactual -> exact zero paired deltas across every path.
    let identity_scenario = FundamentalStressScenario::new(lbl("identity_baseline"), base_params);

    // 2) Severe rate shock + recession refinancing freeze -> strictly adverse CRN delta!
    let mut shock_in = baseline_input();
    shock_in.base_debt_interest_rate = dec!(0.12);
    shock_in.annual_lt_debt_maturity_fraction = dec!(0.35);
    shock_in.allow_debt_refinancing_when_distressed = false;
    shock_in.macro_regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Recession,
        p_stay_expansion: dec!(0.70),
        p_stay_recession: dec!(0.70),
        recession_revenue_growth_shift: dec!(-0.22),
        recession_variable_cost_ratio_shift: dec!(0.04),
        recession_credit_spread_addon: dec!(0.04),
        allow_debt_refinancing_in_recession: false,
    })
    .unwrap();
    let shock_scenario = FundamentalStressScenario::new(
        lbl("rate_shock_and_credit_freeze"),
        CorporateDynamicsParameters::try_new(shock_in).unwrap(),
    );

    // 3) Upside benign scenario (lower interest rate, higher growth) -> positive CRN delta!
    let mut upside_in = baseline_input();
    upside_in.base_debt_interest_rate = dec!(0.02);
    upside_in.revenue_growth_drift = dec!(0.08);
    let upside_scenario = FundamentalStressScenario::new(
        lbl("benign_growth_low_rates"),
        CorporateDynamicsParameters::try_new(upside_in).unwrap(),
    );

    let scenarios = [identity_scenario, shock_scenario, upside_scenario];
    let state = levered_firm_state();
    let periods = annual_periods(2025, 5);

    let suite1 = FundamentalStressSuite::run(
        cutoff(),
        &state,
        &periods,
        base_params,
        &scenarios,
        valuation_lens(),
        None,
        12345,
        24,
    )
    .unwrap();
    // Determinism: identical seed yields bit-identical report.
    let suite2 = FundamentalStressSuite::run(
        cutoff(),
        &state,
        &periods,
        base_params,
        &scenarios,
        valuation_lens(),
        None,
        12345,
        24,
    )
    .unwrap();
    assert_eq!(suite1, suite2);

    // Check identity scenario: exact zero everywhere!
    let id_out = &suite1.outcomes()[0];
    assert_eq!(id_out.delta_insolvency_rate(), dec!(0));
    assert_eq!(id_out.newly_insolvent_path_count(), 0);
    assert_eq!(id_out.cured_insolvency_path_count(), 0);
    assert_eq!(
        id_out.median_intrinsic_value_change(),
        Money::zero(Currency::USD)
    );
    assert_eq!(id_out.median_intrinsic_value_change_ratio(), Some(dec!(0)));
    assert_eq!(id_out.paired_worse_intrinsic_value_fraction(), dec!(0));
    assert_eq!(id_out.paired_better_intrinsic_value_fraction(), dec!(0));
    assert_eq!(
        id_out.paired_median_intrinsic_value_delta(),
        Money::zero(Currency::USD)
    );
    assert_eq!(
        id_out.paired_p10_intrinsic_value_delta(),
        Money::zero(Currency::USD)
    );
    assert_eq!(
        id_out.paired_p90_intrinsic_value_delta(),
        Money::zero(Currency::USD)
    );

    // Check severe rate shock + credit freeze: higher insolvency, negative paired median delta.
    let shock_out = &suite1.outcomes()[1];
    assert!(shock_out.delta_insolvency_rate() > dec!(0));
    assert!(shock_out.newly_insolvent_path_count() > 0);
    assert_eq!(shock_out.cured_insolvency_path_count(), 0);
    assert!(shock_out.paired_worse_intrinsic_value_fraction() > dec!(0.5));
    assert!(shock_out.paired_median_intrinsic_value_delta().amount() < dec!(0));
    assert!(shock_out.refinancing_blocked_path_fraction() > dec!(0));

    // Check upside benign scenario: strictly positive paired median delta.
    let up_out = &suite1.outcomes()[2];
    assert!(up_out.paired_better_intrinsic_value_fraction() > dec!(0.5));
    assert!(up_out.paired_median_intrinsic_value_delta().amount() > dec!(0));
}

#[test]
fn stress_suite_validates_labels_bounds_duplicates_and_currencies() {
    assert_eq!(
        StressScenarioLabel::try_new(""),
        Err(InvalidStressScenarioLabel::Empty)
    );
    assert_eq!(
        StressScenarioLabel::try_new(" padded"),
        Err(InvalidStressScenarioLabel::InvalidCharacter)
    );
    assert_eq!(
        StressScenarioLabel::try_new("x".repeat(MAX_STRESS_SCENARIO_LABEL_LEN + 1)),
        Err(InvalidStressScenarioLabel::TooLong {
            limit: MAX_STRESS_SCENARIO_LABEL_LEN,
        })
    );
    let overlong_json = format!("\"{}\"", "a".repeat(MAX_STRESS_SCENARIO_LABEL_LEN + 1));
    assert!(serde_json::from_str::<StressScenarioLabel>(&overlong_json).is_err());

    let base_params = CorporateDynamicsParameters::try_new(baseline_input()).unwrap();
    let state = levered_firm_state();
    let periods = annual_periods(2025, 2);

    // Empty scenarios rejected.
    assert!(matches!(
        FundamentalStressSuite::run(
            cutoff(),
            &state,
            &periods,
            base_params,
            &[],
            valuation_lens(),
            None,
            1,
            4
        ),
        Err(StressSuiteError::EmptyScenarios)
    ));

    // Duplicate scenario labels rejected.
    let dup = FundamentalStressScenario::new(lbl("same"), base_params);
    assert!(matches!(
        FundamentalStressSuite::run(
            cutoff(),
            &state,
            &periods,
            base_params,
            &[dup.clone(), dup],
            valuation_lens(),
            None,
            1,
            4
        ),
        Err(StressSuiteError::DuplicateScenarioLabel { .. })
    ));

    // Too many scenarios rejected.
    let too_many: Vec<FundamentalStressScenario> = (0..=MAX_STRESS_SCENARIOS)
        .map(|i| FundamentalStressScenario::new(lbl(&format!("scen-{i}")), base_params))
        .collect();
    assert!(matches!(
        FundamentalStressSuite::run(
            cutoff(),
            &state,
            &periods,
            base_params,
            &too_many,
            valuation_lens(),
            None,
            1,
            4
        ),
        Err(StressSuiteError::TooManyScenarios {
            limit: MAX_STRESS_SCENARIOS
        })
    ));

    // Currency mismatch rejected upfront.
    let mut eur_in = baseline_input();
    eur_in.initial_revenue = eur_nn(dec!(1000));
    eur_in.initial_fixed_operating_costs = eur_nn(dec!(180));
    eur_in.initial_nol_carryforward = eur_nn(dec!(0));
    eur_in.initial_preferred_arrears = eur_nn(dec!(0));
    let eur_params = CorporateDynamicsParameters::try_new(eur_in).unwrap();
    let eur_scen = FundamentalStressScenario::new(lbl("eur_shock"), eur_params);
    assert!(matches!(
        FundamentalStressSuite::run(
            cutoff(),
            &state,
            &periods,
            base_params,
            &[eur_scen],
            valuation_lens(),
            None,
            1,
            4
        ),
        Err(StressSuiteError::CurrencyMismatch { .. })
    ));

    // Scenario JSON round-trip.
    let scenario = FundamentalStressScenario::new(lbl("round_trip"), base_params);
    let json = serde_json::to_string(&scenario).unwrap();
    let restored: FundamentalStressScenario = serde_json::from_str(&json).unwrap();
    assert_eq!(restored, scenario);
}

#[test]
fn mixed_scale_repeating_discount_and_cured_insolvency_hold() {
    // 1) Mixed-scale repeating discount factor (0.9090909090909090909090909091) where
    // terminal equities of 100 and 1 produce 28-digit rounded valuations whose exact
    // difference needs 29 digits: must succeed via single rounded difference!
    let repeating_lens = repeating_liquidation_lens();
    let clean_state = simple_cash_state("SCALECO", dec!(100), dec!(0), dec!(0));
    let base_in = zero_vol_flat_input();
    let base_p = CorporateDynamicsParameters::try_new(base_in).unwrap();

    // Scenario burns 99 cash via fixed operating cost -> terminal equity = 1.
    let mut burn_in = base_in;
    burn_in.initial_fixed_operating_costs = usd_nn(dec!(99));
    let burn_scen = FundamentalStressScenario::new(
        lbl("mixed_scale_burn"),
        CorporateDynamicsParameters::try_new(burn_in).unwrap(),
    );

    let scale_suite = FundamentalStressSuite::run(
        cutoff(),
        &clean_state,
        &annual_periods(2025, 1),
        base_p,
        &[burn_scen],
        repeating_lens,
        None,
        7,
        4,
    )
    .unwrap();
    let sc_out = &scale_suite.outcomes()[0];
    assert_eq!(sc_out.paired_worse_intrinsic_value_fraction(), dec!(1));
    assert!(sc_out.paired_median_intrinsic_value_delta().amount() < dec!(-89));
    assert!(sc_out.paired_median_intrinsic_value_delta().amount() > dec!(-91));

    // 2) Cured insolvency + zero baseline median -> median_intrinsic_value_change_ratio == None,
    // cured_insolvency_path_count == sample_count.
    let mut insolvent_base_in = base_in;
    insolvent_base_in.initial_fixed_operating_costs = usd_nn(dec!(150));
    let insolvent_base = CorporateDynamicsParameters::try_new(insolvent_base_in).unwrap();

    let mut cured_in = base_in;
    cured_in.initial_fixed_operating_costs = usd_nn(dec!(20));
    let cured_scen = FundamentalStressScenario::new(
        lbl("cost_cut_cure"),
        CorporateDynamicsParameters::try_new(cured_in).unwrap(),
    );

    let cure_suite = FundamentalStressSuite::run(
        cutoff(),
        &clean_state,
        &annual_periods(2025, 1),
        insolvent_base,
        &[cured_scen],
        repeating_lens,
        None,
        7,
        6,
    )
    .unwrap();
    let cure_out = &cure_suite.outcomes()[0];
    assert_eq!(cure_suite.baseline_insolvency_rate(), dec!(1));
    assert_eq!(cure_out.insolvency_rate(), dec!(0));
    assert_eq!(cure_out.delta_insolvency_rate(), dec!(-1));
    assert_eq!(cure_out.cured_insolvency_path_count(), 6);
    assert_eq!(cure_out.newly_insolvent_path_count(), 0);
    assert_eq!(cure_out.median_intrinsic_value_change_ratio(), None);
    assert_eq!(cure_out.paired_better_intrinsic_value_fraction(), dec!(1));
    assert!(cure_out.paired_p10_intrinsic_value_delta().amount() > dec!(0));
    assert!(cure_out.paired_p90_intrinsic_value_delta().amount() > dec!(0));
}

#[test]
fn scenario_specific_preferred_arrears_reduce_paired_equity_value() {
    let repeating_lens = repeating_liquidation_lens();
    let pref_state = simple_cash_state("PREFCO", dec!(10), dec!(800), dec!(500));
    let base_in = zero_vol_flat_input();

    let mut pref_base_in = base_in;
    pref_base_in.preferred_dividend_rate = dec!(0);
    let mut pref_stress_in = base_in;
    pref_stress_in.preferred_dividend_rate = dec!(0.20); // 100 due, only 10 cash -> 90 arrears
    let pref_suite = FundamentalStressSuite::run(
        cutoff(),
        &pref_state,
        &annual_periods(2025, 1),
        CorporateDynamicsParameters::try_new(pref_base_in).unwrap(),
        &[FundamentalStressScenario::new(
            lbl("preferred_arrears_stress"),
            CorporateDynamicsParameters::try_new(pref_stress_in).unwrap(),
        )],
        repeating_lens,
        None,
        11,
        4,
    )
    .unwrap();
    let pref_out = &pref_suite.outcomes()[0];
    assert_eq!(pref_out.preferred_arrears_path_fraction(), dec!(1));
    assert_eq!(pref_out.paired_worse_intrinsic_value_fraction(), dec!(1));
    assert!(pref_out.paired_median_intrinsic_value_delta().amount() < dec!(-80));
}

fn repeating_liquidation_lens() -> EnterpriseValuationLens {
    EnterpriseValuationLens::try_new(EnterpriseValuationLensSpec {
        operating_metric: OperatingEarningPowerMetric::RecurringEbit,
        enterprise_multiplier: dec!(1),
        discount_factor_per_period: Decimal::from_str_exact("0.9090909090909090909090909091")
            .unwrap(),
        operating_cash_to_revenue_ratio: RealizationFactor::ZERO,
        surplus_cash_agency_haircut: RealizationFactor::ONE,
        non_operating_investment_realization: RealizationFactor::ONE,
        liquidation_schedule: LiquidationRealizationSchedule {
            cash_assets: RealizationFactor::ONE,
            receivables: RealizationFactor::ONE,
            inventories: RealizationFactor::ONE,
            other_current_assets: RealizationFactor::ONE,
            net_fixed_and_misc_tangible_assets: RealizationFactor::ONE,
            intangible_assets: RealizationFactor::ZERO,
        },
        terminal_floor_policy: TerminalFloorPolicy::LiquidationFloorOnly,
    })
    .unwrap()
}

fn simple_cash_state(
    firm: &str,
    cash: Decimal,
    net_ppe: Decimal,
    preferred: Decimal,
) -> FirmFundamentalState {
    FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new(firm).unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::new("US-GAAP").unwrap(),
        cash_assets: usd_nn(cash),
        receivables: usd_nn(dec!(0)),
        inventories: usd_nn(dec!(0)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(net_ppe),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(0)),
        short_term_debt: usd_nn(dec!(0)),
        long_term_debt: usd_nn(dec!(0)),
        other_non_current_liabilities: usd_nn(dec!(0)),
        prior_equity_claims: usd_nn(preferred),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap()
}

fn zero_vol_flat_input() -> CorporateDynamicsParametersInput {
    let mut base_in = baseline_input();
    base_in.initial_revenue = usd_nn(dec!(0));
    base_in.initial_fixed_operating_costs = usd_nn(dec!(0));
    base_in.revenue_growth_drift = dec!(0);
    base_in.revenue_growth_volatility = dec!(0);
    base_in.variable_cost_volatility = dec!(0);
    base_in.working_capital_adjustment_speed = dec!(0);
    base_in.depreciation_rate_on_ppe = dec!(0);
    base_in.common_dividend_payout_ratio = dec!(0);
    base_in
}

#[test]
fn run_models_matches_run_and_isolates_fixed_vs_floating_debt_schedule() {
    use crate::{
        CorporateDynamicsModel, DebtRolloverSchedule, DebtRolloverScheduleInput,
        FundamentalStressModelScenario,
    };
    use scuro::{DebtMaturityLadder, DebtRateType, DebtSeniority, DebtTranche, DebtTrancheLabel};

    let base_params = CorporateDynamicsParameters::try_new(baseline_input()).unwrap();
    let mut shock_in = baseline_input();
    shock_in.base_debt_interest_rate = dec!(0.10);
    let shock_params = CorporateDynamicsParameters::try_new(shock_in).unwrap();

    let state = levered_firm_state();
    let periods = annual_periods(2025, 4);
    let legacy = FundamentalStressSuite::run(
        cutoff(),
        &state,
        &periods,
        base_params,
        &[FundamentalStressScenario::new(lbl("rate_up"), shock_params)],
        valuation_lens(),
        None,
        777,
        16,
    )
    .unwrap();
    let via_models = FundamentalStressSuite::run_models(
        cutoff(),
        &state,
        &periods,
        &CorporateDynamicsModel::new(base_params),
        &[FundamentalStressModelScenario::from(
            FundamentalStressScenario::new(lbl("rate_up"), shock_params),
        )],
        valuation_lens(),
        None,
        777,
        16,
    )
    .unwrap();
    assert_eq!(legacy, via_models);

    let as_of = date(2024, 12, 31);
    let make_schedule = |rate_type: DebtRateType| {
        let ladder = DebtMaturityLadder::try_new(
            as_of,
            Currency::USD,
            vec![
                DebtTranche::try_new(
                    DebtTrancheLabel::try_new("revolver").unwrap(),
                    usd_nn(dec!(50)),
                    date(2025, 12, 31),
                    DebtSeniority::SeniorUnsecured,
                    rate_type,
                )
                .unwrap(),
                DebtTranche::try_new(
                    DebtTrancheLabel::try_new("term_notes").unwrap(),
                    usd_nn(dec!(600)),
                    date(2029, 12, 31),
                    DebtSeniority::SeniorUnsecured,
                    rate_type,
                )
                .unwrap(),
            ],
        )
        .unwrap();
        DebtRolloverSchedule::try_new(DebtRolloverScheduleInput {
            ladder,
            expansion_benchmark_rate: dec!(0.04),
            recession_benchmark_rate: dec!(0.11),
            refinancing_spread: dec!(0.02),
            rollover_tenor_years: 5,
        })
        .unwrap()
    };

    let fixed_model = CorporateDynamicsModel::new(base_params)
        .try_with_debt_schedule(make_schedule(DebtRateType::try_fixed(dec!(0.05)).unwrap()))
        .unwrap();
    let floating_model = CorporateDynamicsModel::new(base_params)
        .try_with_debt_schedule(make_schedule(
            DebtRateType::try_floating(dec!(0.03), dec!(0.04)).unwrap(),
        ))
        .unwrap();

    let suite = FundamentalStressSuite::run_models(
        cutoff(),
        &state,
        &periods,
        &fixed_model,
        &[FundamentalStressModelScenario::new(
            lbl("floating_rate_exposure"),
            floating_model,
        )],
        valuation_lens(),
        None,
        2026,
        16,
    )
    .unwrap();
    let out = &suite.outcomes()[0];
    assert_eq!(out.label().as_str(), "floating_rate_exposure");
    assert_eq!(out.paired_better_intrinsic_value_fraction(), dec!(0));
    assert!(out.paired_worse_intrinsic_value_fraction() > dec!(0.5));
    assert!(out.paired_median_intrinsic_value_delta().amount() < dec!(0));
}

fn cash_rich_float_state() -> FirmFundamentalState {
    FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("CASHCO").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: usd_nn(dec!(400)),
        receivables: usd_nn(dec!(100)),
        inventories: usd_nn(dec!(50)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(dec!(300)),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(120)),
        short_term_debt: usd_nn(dec!(0)),
        long_term_debt: usd_nn(dec!(0)),
        other_non_current_liabilities: usd_nn(dec!(0)),
        prior_equity_claims: usd_nn(dec!(0)),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap()
}

#[test]
fn run_models_isolates_buyback_agency_haircut_unlock() {
    use crate::{
        BookMultipleBuybackPolicy, BookMultipleBuybackPolicyInput, CorporateDynamicsExtensions,
        CorporateDynamicsExtensionsInput, CorporateDynamicsModel, FundamentalStressModelScenario,
    };

    // Buyback unlocks surplus cash that would otherwise suffer a 50% terminal agency haircut.
    let mut cash_in = baseline_input();
    cash_in.common_dividend_payout_ratio = dec!(0);
    cash_in.target_operating_cash_to_revenue = dec!(0.05);
    let cash_params = CorporateDynamicsParameters::try_new(cash_in).unwrap();
    let cash_state = cash_rich_float_state();
    let buyback_ext = CorporateDynamicsExtensions::try_new(CorporateDynamicsExtensionsInput {
        intangible_amortization_rate: dec!(0),
        lease_charge_rate_on_other_non_current_liabilities: dec!(0),
        buyback_policy: Some(
            BookMultipleBuybackPolicy::try_new(BookMultipleBuybackPolicyInput {
                excess_cash_buyback_fraction: dec!(0.80),
                buyback_book_multiple: dec!(1.0),
                max_annual_share_retirement_fraction: dec!(0.20),
                require_zero_debt_before_buybacks: true,
            })
            .unwrap(),
        ),
    })
    .unwrap();
    let haircut_lens = EnterpriseValuationLens::try_new(EnterpriseValuationLensSpec {
        operating_metric: OperatingEarningPowerMetric::RecurringEbit,
        enterprise_multiplier: dec!(8),
        discount_factor_per_period: dec!(0.92),
        operating_cash_to_revenue_ratio: RealizationFactor::try_new(dec!(0.05)).unwrap(),
        surplus_cash_agency_haircut: RealizationFactor::try_new(dec!(0.50)).unwrap(),
        non_operating_investment_realization: RealizationFactor::ONE,
        liquidation_schedule: LiquidationRealizationSchedule {
            cash_assets: RealizationFactor::ONE,
            receivables: RealizationFactor::try_new(dec!(0.80)).unwrap(),
            inventories: RealizationFactor::try_new(dec!(0.60)).unwrap(),
            other_current_assets: RealizationFactor::try_new(dec!(0.50)).unwrap(),
            net_fixed_and_misc_tangible_assets: RealizationFactor::try_new(dec!(0.50)).unwrap(),
            intangible_assets: RealizationFactor::ZERO,
        },
        terminal_floor_policy: TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    })
    .unwrap();

    let buyback_suite = FundamentalStressSuite::run_models(
        cutoff(),
        &cash_state,
        &annual_periods(2025, 3),
        &CorporateDynamicsModel::new(cash_params),
        &[FundamentalStressModelScenario::new(
            lbl("buyback_unlock"),
            CorporateDynamicsModel::with_extensions(cash_params, buyback_ext),
        )],
        haircut_lens,
        None,
        42,
        12,
    )
    .unwrap();
    let bb_out = &buyback_suite.outcomes()[0];
    assert_eq!(bb_out.paired_better_intrinsic_value_fraction(), dec!(1));
    assert!(bb_out.paired_median_intrinsic_value_delta().amount() > dec!(0));
}

#[test]
fn run_models_isolates_deferred_revenue_float_unwind() {
    use crate::{
        CorporateDynamicsModel, DeferredRevenueBalanceSheetPlacement, DeferredRevenueFloatPolicy,
        DeferredRevenueFloatPolicyInput, FundamentalStressModelScenario,
    };

    // Rapid customer deferred-revenue unwind drains liquidity during a temporary
    // recession trough: fast unwind triggers Year-1 insolvency while sticky float
    // survives the dip and captures going-concern earning power in the recovery.
    let mut rec_in = baseline_input();
    rec_in.initial_revenue = usd_nn(dec!(500));
    rec_in.initial_fixed_operating_costs = usd_nn(dec!(75));
    rec_in.initial_variable_cost_ratio = dec!(0.65);
    rec_in.equilibrium_variable_cost_ratio = dec!(0.65);
    rec_in.revenue_growth_drift = dec!(0.08);
    rec_in.revenue_growth_volatility = dec!(0.06);
    rec_in.target_receivables_to_revenue = dec!(0.05);
    rec_in.target_inventories_to_revenue = dec!(0.05);
    rec_in.target_payables_to_revenue = dec!(0.04);
    rec_in.common_dividend_payout_ratio = dec!(0);
    rec_in.macro_regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Recession,
        p_stay_expansion: dec!(0.90),
        p_stay_recession: dec!(0.70),
        recession_revenue_growth_shift: dec!(-0.35),
        recession_variable_cost_ratio_shift: dec!(0.02),
        recession_credit_spread_addon: dec!(0.02),
        allow_debt_refinancing_in_recession: true,
    })
    .unwrap();
    let rec_params = CorporateDynamicsParameters::try_new(rec_in).unwrap();
    let float_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("FLOATCO").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: usd_nn(dec!(25)),
        receivables: usd_nn(dec!(25)),
        inventories: usd_nn(dec!(25)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(dec!(120)),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(220)),
        short_term_debt: usd_nn(dec!(0)),
        long_term_debt: usd_nn(dec!(50)),
        other_non_current_liabilities: usd_nn(dec!(0)),
        prior_equity_claims: usd_nn(dec!(0)),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap();
    let sticky_float = DeferredRevenueFloatPolicy::try_new(DeferredRevenueFloatPolicyInput {
        initial_deferred_revenue: usd_nn(dec!(200)),
        placement:
            DeferredRevenueBalanceSheetPlacement::IncludedInTradeAndAccruedCurrentLiabilities,
        target_deferred_revenue_to_revenue: dec!(0.40),
        expansion_adjustment_speed: dec!(0.50),
        contraction_unwind_speed: dec!(0.10),
    })
    .unwrap();
    let fast_unwind = DeferredRevenueFloatPolicy::try_new(DeferredRevenueFloatPolicyInput {
        initial_deferred_revenue: usd_nn(dec!(200)),
        placement:
            DeferredRevenueBalanceSheetPlacement::IncludedInTradeAndAccruedCurrentLiabilities,
        target_deferred_revenue_to_revenue: dec!(0.40),
        expansion_adjustment_speed: dec!(0.50),
        contraction_unwind_speed: dec!(1.0),
    })
    .unwrap();
    let float_suite = FundamentalStressSuite::run_models(
        cutoff(),
        &float_state,
        &annual_periods(2025, 3),
        &CorporateDynamicsModel::new(rec_params)
            .try_with_deferred_revenue_float(sticky_float)
            .unwrap(),
        &[FundamentalStressModelScenario::new(
            lbl("fast_float_unwind"),
            CorporateDynamicsModel::new(rec_params)
                .try_with_deferred_revenue_float(fast_unwind)
                .unwrap(),
        )],
        valuation_lens(),
        None,
        99,
        16,
    )
    .unwrap();
    let fl_out = &float_suite.outcomes()[0];
    assert_eq!(fl_out.cured_insolvency_path_count(), 0);
    assert!(fl_out.newly_insolvent_path_count() > 0);
    assert!(fl_out.delta_insolvency_rate() > dec!(0));
    assert!(fl_out.paired_median_intrinsic_value_delta().amount() < dec!(0));
}

#[test]
fn run_models_validates_bounds_duplicates_and_currencies() {
    use crate::{CorporateDynamicsModel, FundamentalStressModelScenario};

    let base_params = CorporateDynamicsParameters::try_new(baseline_input()).unwrap();
    let base_model = CorporateDynamicsModel::new(base_params);
    let state = levered_firm_state();
    let periods = annual_periods(2025, 2);
    let run = |base: &CorporateDynamicsModel, scens: &[FundamentalStressModelScenario]| {
        FundamentalStressSuite::run_models(
            cutoff(),
            &state,
            &periods,
            base,
            scens,
            valuation_lens(),
            None,
            1,
            4,
        )
    };

    assert_eq!(
        run(&base_model, &[]).unwrap_err(),
        StressSuiteError::EmptyScenarios
    );

    let too_many: Vec<_> = (0..=MAX_STRESS_SCENARIOS)
        .map(|i| FundamentalStressModelScenario::new(lbl(&format!("m_{i}")), base_model.clone()))
        .collect();
    assert_eq!(
        run(&base_model, &too_many).unwrap_err(),
        StressSuiteError::TooManyScenarios {
            limit: MAX_STRESS_SCENARIOS
        }
    );

    let dup = [
        FundamentalStressModelScenario::new(lbl("dup"), base_model.clone()),
        FundamentalStressModelScenario::new(lbl("dup"), base_model.clone()),
    ];
    assert_eq!(
        run(&base_model, &dup).unwrap_err(),
        StressSuiteError::DuplicateScenarioLabel { label: lbl("dup") }
    );

    let mut eur_in = baseline_input();
    eur_in.initial_revenue = eur_nn(dec!(1000));
    eur_in.initial_fixed_operating_costs = eur_nn(dec!(180));
    eur_in.initial_nol_carryforward = eur_nn(dec!(0));
    eur_in.initial_preferred_arrears = eur_nn(dec!(0));
    let eur_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(eur_in).unwrap());
    assert_eq!(
        run(
            &eur_model,
            &[FundamentalStressModelScenario::new(
                lbl("usd_scen"),
                base_model.clone(),
            )],
        )
        .unwrap_err(),
        StressSuiteError::CurrencyMismatch {
            expected: Currency::USD,
            actual: Currency::EUR,
        }
    );
    assert_eq!(
        run(
            &base_model,
            &[FundamentalStressModelScenario::new(
                lbl("eur_scen"),
                eur_model,
            )],
        )
        .unwrap_err(),
        StressSuiteError::CurrencyMismatch {
            expected: Currency::USD,
            actual: Currency::EUR,
        }
    );
}

#[test]
fn run_models_isolates_market_saturation_runway_and_expensed_growth_opex() {
    use crate::{
        CorporateDynamicsModel, CustomerAcquisitionOpexPolicy, CustomerAcquisitionOpexPolicyInput,
        FundamentalStressModelScenario, MarketSaturationPolicy, MarketSaturationPolicyInput,
    };

    let mut grow_in = baseline_input();
    grow_in.revenue_growth_drift = dec!(0.12);
    grow_in.revenue_growth_volatility = dec!(0.06);
    grow_in.common_dividend_payout_ratio = dec!(0.20);
    let grow_params = CorporateDynamicsParameters::try_new(grow_in).unwrap();
    let state = cash_rich_float_state();
    let periods = annual_periods(2025, 4);

    let long_runway = CorporateDynamicsModel::new(grow_params)
        .try_with_market_saturation(
            MarketSaturationPolicy::try_new(MarketSaturationPolicyInput {
                saturation_revenue_ceiling: usd_nn(dec!(10000)),
                mature_revenue_growth_drift: dec!(0.02),
            })
            .unwrap(),
        )
        .unwrap();
    let short_runway = CorporateDynamicsModel::new(grow_params)
        .try_with_market_saturation(
            MarketSaturationPolicy::try_new(MarketSaturationPolicyInput {
                saturation_revenue_ceiling: usd_nn(dec!(1150)),
                mature_revenue_growth_drift: dec!(0.01),
            })
            .unwrap(),
        )
        .unwrap();
    let heavy_acq_opex = long_runway.clone().with_customer_acquisition_opex(
        CustomerAcquisitionOpexPolicy::try_new(CustomerAcquisitionOpexPolicyInput {
            growth_acquisition_opex_to_revenue_increment: dec!(0.60),
        })
        .unwrap(),
    );

    let suite = FundamentalStressSuite::run_models(
        cutoff(),
        &state,
        &periods,
        &long_runway,
        &[
            FundamentalStressModelScenario::new(lbl("identity_attached"), long_runway.clone()),
            FundamentalStressModelScenario::new(lbl("short_runway"), short_runway),
            FundamentalStressModelScenario::new(lbl("expensed_growth_cac"), heavy_acq_opex),
        ],
        valuation_lens(),
        None,
        2027,
        16,
    )
    .unwrap();

    // Identity attached model -> exact zero paired deltas across every path.
    let id_out = &suite.outcomes()[0];
    assert_eq!(
        id_out.paired_median_intrinsic_value_delta(),
        Money::zero(Currency::USD)
    );
    assert_eq!(id_out.paired_worse_intrinsic_value_fraction(), dec!(0));
    assert_eq!(id_out.paired_better_intrinsic_value_fraction(), dec!(0));

    // Tight market saturation ceiling curtails compounding runway -> strictly adverse CRN delta.
    let sat_out = &suite.outcomes()[1];
    assert!(sat_out.paired_worse_intrinsic_value_fraction() > dec!(0.5));
    assert!(sat_out.paired_median_intrinsic_value_delta().amount() < dec!(0));

    // Expensed growth CAC depresses operating cash flow during expansion -> strictly adverse CRN delta.
    let cac_out = &suite.outcomes()[2];
    assert_eq!(cac_out.paired_better_intrinsic_value_fraction(), dec!(0));
    assert!(cac_out.paired_worse_intrinsic_value_fraction() > dec!(0.5));
    assert!(cac_out.paired_median_intrinsic_value_delta().amount() < dec!(0));
}
