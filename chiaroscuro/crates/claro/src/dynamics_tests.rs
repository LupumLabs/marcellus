use proptest::prelude::*;
use rust_decimal::Decimal;
use scuro::{
    Basis, CivilDate, Currency, FirmId, FiscalPeriod, KnowledgeTime, Money, Month,
    NonNegativeMoney, OutstandingShares, RealizationFactor, ShareQuantity, StatutoryTaxRate,
};

use crate::{
    BookMultipleBuybackPolicy, BookMultipleBuybackPolicyInput, CorporateDynamicsError,
    CorporateDynamicsExtensions, CorporateDynamicsExtensionsInput, CorporateDynamicsModel,
    CorporateDynamicsParameters, CorporateDynamicsParametersInput,
    DeferredRevenueBalanceSheetPlacement, DeferredRevenueFloatPolicy,
    DeferredRevenueFloatPolicyInput, DeterministicUnitSampler, EnsembleRolloutError,
    EnterpriseValuationLens, EnterpriseValuationLensSpec, FirmFundamentalState,
    FirmFundamentalStateInput, InvalidCorporateDynamicsParameters, InvalidTrajectory,
    MAX_TRAJECTORY_PERIODS, MacroCreditRegime, MacroRegimeSpec, MacroRegimeSpecInput,
    OperatingEarningPowerMetric, RolloutError, SplitMixUnitSampler, TerminalFloorPolicy,
    TrajectoryStatus,
};

macro_rules! dec {
    ($lit:expr) => {
        Decimal::from_str_exact(&stringify!($lit).replace(' ', "")).expect("valid decimal")
    };
}

fn usd_nn(amount: Decimal) -> NonNegativeMoney {
    NonNegativeMoney::new(amount, Currency::USD).expect("non-negative USD")
}

fn eur_nn(amount: Decimal) -> NonNegativeMoney {
    NonNegativeMoney::new(amount, Currency::EUR).expect("non-negative EUR")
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

#[allow(clippy::too_many_arguments)]
fn base_state(
    cash: Decimal,
    receivables: Decimal,
    inventories: Decimal,
    net_ppe: Decimal,
    payables: Decimal,
    st_debt: Decimal,
    lt_debt: Decimal,
    preferred: Decimal,
) -> FirmFundamentalState {
    FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("ACME").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::new("US-GAAP").unwrap(),
        cash_assets: usd_nn(cash),
        receivables: usd_nn(receivables),
        inventories: usd_nn(inventories),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(net_ppe),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(payables),
        short_term_debt: usd_nn(st_debt),
        long_term_debt: usd_nn(lt_debt),
        other_non_current_liabilities: usd_nn(dec!(0)),
        prior_equity_claims: usd_nn(preferred),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap()
}

fn permanent_expansion_regime() -> MacroRegimeSpec {
    MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Expansion,
        p_stay_expansion: dec!(1),
        p_stay_recession: dec!(1),
        recession_revenue_growth_shift: dec!(-0.25),
        recession_variable_cost_ratio_shift: dec!(0.02),
        recession_credit_spread_addon: dec!(0.03),
        allow_debt_refinancing_in_recession: false,
    })
    .unwrap()
}

fn base_params_input() -> CorporateDynamicsParametersInput {
    CorporateDynamicsParametersInput {
        initial_revenue: usd_nn(dec!(1000)),
        initial_fixed_operating_costs: usd_nn(dec!(200)),
        initial_nol_carryforward: usd_nn(dec!(0)),
        initial_preferred_arrears: usd_nn(dec!(0)),
        revenue_growth_drift: dec!(0.05),
        revenue_growth_volatility: dec!(0),
        initial_variable_cost_ratio: dec!(0.60),
        equilibrium_variable_cost_ratio: dec!(0.60),
        variable_cost_reversion_speed: dec!(0.50),
        variable_cost_volatility: dec!(0),
        fixed_cost_upward_scaling: dec!(0.50),
        fixed_cost_downward_stickiness: dec!(0.85),
        target_receivables_to_revenue: dec!(0.15),
        target_inventories_to_revenue: dec!(0.10),
        target_payables_to_revenue: dec!(0.10),
        working_capital_adjustment_speed: dec!(1),
        depreciation_rate_on_ppe: dec!(0.10),
        maintenance_capex_to_depreciation: dec!(1),
        growth_capex_to_revenue_increment: dec!(0.20),
        base_debt_interest_rate: dec!(0.06),
        distress_interest_coverage_threshold: dec!(2.0),
        distress_credit_spread_addon: dec!(0.04),
        annual_lt_debt_maturity_fraction: dec!(0.20),
        short_term_debt_paydown_fraction: dec!(0),
        allow_debt_refinancing_when_distressed: true,
        statutory_tax_rate: StatutoryTaxRate::try_new(dec!(0.25)).unwrap(),
        nol_utilization_cap: RealizationFactor::try_new(dec!(0.80)).unwrap(),
        target_operating_cash_to_revenue: dec!(0.05),
        excess_cash_debt_sweep_fraction: dec!(0),
        preferred_dividend_rate: dec!(0),
        common_dividend_payout_ratio: dec!(0),
        macro_regime: permanent_expansion_regime(),
    }
}

struct ConstantSampler(f64);

impl DeterministicUnitSampler for ConstantSampler {
    fn next_unit(&mut self) -> f64 {
        self.0
    }
}

#[test]
fn positive_wc_growth_absorbs_cash_while_negative_wc_float_generates_and_unwinds() {
    // 1) High-growth industrial distributor with heavy positive WC (AR 25%, Inv 25%, AP 5% -> 45% net WC)
    // and 25% growth CapEx consumes cash even while reporting positive GAAP net income.
    let mut dist_in = base_params_input();
    dist_in.revenue_growth_drift = dec!(0.30);
    dist_in.initial_variable_cost_ratio = dec!(0.70);
    dist_in.equilibrium_variable_cost_ratio = dec!(0.70);
    dist_in.initial_fixed_operating_costs = usd_nn(dec!(150));
    dist_in.target_receivables_to_revenue = dec!(0.25);
    dist_in.target_inventories_to_revenue = dec!(0.25);
    dist_in.target_payables_to_revenue = dec!(0.05);
    dist_in.growth_capex_to_revenue_increment = dec!(0.25);
    let dist_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(dist_in).unwrap());
    let dist_state = base_state(
        dec!(200),
        dec!(250),
        dec!(250),
        dec!(300),
        dec!(50),
        dec!(0),
        dec!(0),
        dec!(0),
    );
    let dist_out = dist_model
        .rollout(
            cutoff(),
            dist_state,
            annual_periods(2025, 2),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    let step0 = &dist_out.step_diagnostics()[0];
    let t0 = &dist_out.trajectory().transitions()[0];
    assert!(t0.net_income().amount() > dec!(0));
    assert!(step0.working_capital_cash_absorption().amount() > dec!(100));
    assert_eq!(step0.growth_capex(), usd_nn(dec!(75))); // 300 rev growth * 0.25
    assert!(t0.ending().cash_assets().amount() < dec!(200));

    // 2) Negative-WC float firm (AR 5%, Inv 5%, AP 40% -> -30% net WC):
    // growth generates cash inflow, while contraction unwinds float and consumes cash.
    let mut float_in = base_params_input();
    float_in.revenue_growth_drift = dec!(0.20);
    float_in.target_receivables_to_revenue = dec!(0.05);
    float_in.target_inventories_to_revenue = dec!(0.05);
    float_in.target_payables_to_revenue = dec!(0.40);
    float_in.growth_capex_to_revenue_increment = dec!(0);
    let float_state = base_state(
        dec!(200),
        dec!(50),
        dec!(50),
        dec!(200),
        dec!(400),
        dec!(0),
        dec!(0),
        dec!(0),
    );
    let grow_out =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(float_in).unwrap())
            .rollout(
                cutoff(),
                float_state.clone(),
                annual_periods(2025, 1),
                &mut ConstantSampler(0.5),
            )
            .unwrap();
    assert_eq!(
        grow_out.step_diagnostics()[0].working_capital_cash_absorption(),
        Money::new(dec!(-60), Currency::USD) // -30% of +200 rev growth -> +60 float cash inflow
    );

    float_in.revenue_growth_drift = dec!(-0.20);
    let shrink_out =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(float_in).unwrap())
            .rollout(
                cutoff(),
                float_state,
                annual_periods(2025, 1),
                &mut ConstantSampler(0.5),
            )
            .unwrap();
    assert_eq!(
        shrink_out.step_diagnostics()[0].working_capital_cash_absorption(),
        Money::new(dec!(60), Currency::USD) // float unwind absorbs +60 cash on -200 rev drop
    );
}

#[test]
fn sticky_fixed_costs_and_nol_carryforward_operate_across_recession_and_recovery() {
    // Year 1: immediate recession (-25% rev shift, 0% drift -> rev drops 1000 -> 750).
    // Fixed costs start at 300 with 80% downward stickiness -> shrink only 0.2 * 25% = 5% -> 285.
    // Variable cost ratio = 0.60 + 0.02 recession shift = 0.62 -> var opex = 465.
    // Total cash opex = 750, Depreciation = 50 -> EBIT = -50, Pre-tax = -50 -> Tax = 0, NOL = 50.
    //
    // Year 2: p_stay_recession = 0 -> immediate return to Expansion (+20% drift -> rev = 900).
    // Fixed costs scale upward by 0.5 * 20% = 10% -> 285 * 1.10 = 313.50.
    // Variable cost = 900 * 0.60 = 540, Dep = 50 -> EBIT = -3.50? Let's make drift +40% so rev = 1050:
    // Better: set initial_fixed = 250, dep = 50, var = 0.60, rec_shift = -0.30, drift = 0.0:
    // Actually let's use drift = 0.25, rec_shift = -0.50 -> Y1 growth = -25% (rev 750), Y2 growth = +25% (rev 937.50).
    let regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Expansion,
        p_stay_expansion: dec!(0), // Y1 -> Recession
        p_stay_recession: dec!(0), // Y2 -> Expansion
        recession_revenue_growth_shift: dec!(-0.50),
        recession_variable_cost_ratio_shift: dec!(0.05),
        recession_credit_spread_addon: dec!(0),
        allow_debt_refinancing_in_recession: true,
    })
    .unwrap();

    let mut input = base_params_input();
    input.revenue_growth_drift = dec!(0.25);
    input.initial_fixed_operating_costs = usd_nn(dec!(260));
    input.fixed_cost_downward_stickiness = dec!(0.80);
    input.fixed_cost_upward_scaling = dec!(0.20);
    input.working_capital_adjustment_speed = dec!(0);
    input.growth_capex_to_revenue_increment = dec!(0);
    input.macro_regime = regime;

    let state = base_state(
        dec!(500),
        dec!(0),
        dec!(0),
        dec!(500), // dep = 50
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
    );
    let model = CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(input).unwrap());
    let out = model
        .rollout(
            cutoff(),
            state,
            annual_periods(2025, 2),
            &mut ConstantSampler(0.5),
        )
        .unwrap();

    // Year 1 (Recession): rev = 750, var = 750 * 0.65 = 487.50, fixed = 260 * (1 - 0.2*0.25) = 247,
    // dep = 50 -> EBIT = 750 - 734.50 - 50 = -34.50 -> Tax = 0, NOL = 34.50.
    let d1 = &out.step_diagnostics()[0];
    let t1 = &out.trajectory().transitions()[0];
    assert_eq!(d1.regime(), MacroCreditRegime::Recession);
    assert_eq!(d1.fixed_operating_costs(), usd_nn(dec!(247)));
    assert_eq!(t1.recurring_ebit(), Money::new(dec!(-34.50), Currency::USD));
    assert_eq!(
        t1.proposal().income_tax_expense,
        Money::new(dec!(0), Currency::USD)
    );
    assert_eq!(d1.ending_nol_carryforward(), usd_nn(dec!(34.50)));

    // Year 2 (Expansion): rev = 750 * 1.25 = 937.50, var = 937.50 * 0.60 = 562.50,
    // fixed = 247 * (1 + 0.2*0.25) = 259.35, dep = 50 -> EBIT = 937.50 - 821.85 - 50 = 65.65.
    // Max NOL shield = 80% * 65.65 = 52.52 >= 34.50 -> full 34.50 NOL used!
    // Taxable income = 65.65 - 34.50 = 31.15 -> tax = 25% * 31.15 = 7.79 (instead of 16.41 without NOL!).
    let d2 = &out.step_diagnostics()[1];
    let t2 = &out.trajectory().transitions()[1];
    assert_eq!(d2.regime(), MacroCreditRegime::Expansion);
    assert_eq!(d2.nol_used(), usd_nn(dec!(34.50)));
    assert_eq!(d2.ending_nol_carryforward(), usd_nn(dec!(0)));
    assert_eq!(
        t2.proposal().income_tax_expense,
        Money::new(dec!(7.79), Currency::USD)
    );
}

#[test]
fn distress_spread_and_recession_refinancing_freeze_trigger_liquidity_insolvency() {
    let regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Recession,
        p_stay_expansion: dec!(1),
        p_stay_recession: dec!(1),
        recession_revenue_growth_shift: dec!(-0.20),
        recession_variable_cost_ratio_shift: dec!(0.05),
        recession_credit_spread_addon: dec!(0.03),
        allow_debt_refinancing_in_recession: false,
    })
    .unwrap();

    let mut input = base_params_input();
    input.revenue_growth_drift = dec!(0);
    input.working_capital_adjustment_speed = dec!(0);
    input.base_debt_interest_rate = dec!(0.06);
    input.distress_interest_coverage_threshold = dec!(3.0);
    input.distress_credit_spread_addon = dec!(0.04);
    input.annual_lt_debt_maturity_fraction = dec!(0.25); // 250 mandatory LT maturity on 1000 LT debt
    input.macro_regime = regime;

    let levered_state = base_state(
        dec!(80), // cannot absorb 250 mandatory LT refinancing cliff
        dec!(0),
        dec!(0),
        dec!(500),
        dec!(0),
        dec!(0),
        dec!(1000),
        dec!(0),
    );
    let model = CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(input).unwrap());
    let out = model
        .rollout(
            cutoff(),
            levered_state,
            annual_periods(2025, 3),
            &mut ConstantSampler(0.5),
        )
        .unwrap();

    assert!(matches!(
        out.trajectory().status(),
        TrajectoryStatus::LiquidityInsolvency { .. }
    ));
    assert_eq!(out.trajectory().transitions().len(), 0);
    // Diagnostic entry recorded for the failed period!
    assert_eq!(out.step_diagnostics().len(), 1);
    let failed = &out.step_diagnostics()[0];
    assert_eq!(failed.regime(), MacroCreditRegime::Recession);
    assert!(failed.is_credit_distressed());
    assert!(failed.refinancing_blocked());
    // Effective interest rate = 0.06 base + 0.03 recession + 0.04 distress = 0.13.
    assert_eq!(failed.effective_interest_rate(), dec!(0.13));
    assert_eq!(failed.mandatory_debt_paydown(), usd_nn(dec!(250)));
}

#[test]
fn preferred_arrears_stopper_and_verdad_excess_cash_debt_sweep_enforce_waterfall() {
    // Year 1: low cash (10), preferred dividend accrual = 50 (10% of 500 prior equity),
    // operating cash covers only part -> arrears accumulate and block common dividends!
    // Year 2: large cash generation cures arrears, sweeps excess cash to retire debt,
    // then resumes common dividends once arrears == 0 and cash buffer is met.
    let mut input = base_params_input();
    input.revenue_growth_drift = dec!(0);
    input.initial_fixed_operating_costs = usd_nn(dec!(360)); // Rev 1000, Var 600, Fixed 360, Dep 10 -> EBIT 30
    input.working_capital_adjustment_speed = dec!(0);
    input.depreciation_rate_on_ppe = dec!(0.10);
    input.maintenance_capex_to_depreciation = dec!(1);
    input.base_debt_interest_rate = dec!(0.05);
    input.distress_interest_coverage_threshold = dec!(0);
    input.annual_lt_debt_maturity_fraction = dec!(0);
    input.target_operating_cash_to_revenue = dec!(0.05); // 50 cash buffer
    input.excess_cash_debt_sweep_fraction = dec!(0.50);
    input.preferred_dividend_rate = dec!(0.10); // 50/yr on 500 preferred
    input.common_dividend_payout_ratio = dec!(0.50);
    input.statutory_tax_rate = StatutoryTaxRate::try_new(dec!(0.20)).unwrap();

    let state = base_state(
        dec!(10),
        dec!(0),
        dec!(0),
        dec!(100), // dep = 10, maint capex = 10
        dec!(0),
        dec!(0),
        dec!(200), // interest = 10 -> pre-tax = 20 -> tax = 4 -> cash before pref = 10 + 16 = 26
        dec!(500), // pref due = 50 -> pays 26, leaves 24 arrears!
    );
    let model = CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(input).unwrap());
    let out = model
        .rollout(
            cutoff(),
            state,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();

    assert_eq!(out.trajectory().status(), TrajectoryStatus::GoingConcern);
    let d1 = &out.step_diagnostics()[0];
    let t1 = &out.trajectory().transitions()[0];
    assert_eq!(d1.preferred_dividends_paid(), usd_nn(dec!(26)));
    assert_eq!(d1.ending_preferred_arrears(), usd_nn(dec!(24)));
    assert_eq!(t1.proposal().common_dividends_paid, usd_nn(dec!(0)));
    assert_eq!(d1.excess_cash_debt_sweep(), usd_nn(dec!(0)));

    // Now start from a cash-rich state with 24 existing arrears and 200 LT debt:
    // cash=300, EBIT=200, int=10 -> pre-tax=190 -> tax=38 -> net_income=152;
    // pref due=74 (24 arrears + 50 current) -> paid in full!
    // cash_after_pref = 300 + 152 - 74 = 378; target_cash = 50 -> excess = 328;
    // sweep = 50% * 328 = 164 retired from 200 LT debt -> ending LT debt = 36!
    input.initial_fixed_operating_costs = usd_nn(dec!(190)); // EBIT = 1000 - 600 - 190 - 10 = 200
    input.initial_preferred_arrears = usd_nn(dec!(24));
    let rich_state = base_state(
        dec!(300),
        dec!(0),
        dec!(0),
        dec!(100),
        dec!(0),
        dec!(0),
        dec!(200),
        dec!(500),
    );
    let rich_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(input).unwrap());
    let rich_out = rich_model
        .rollout(
            cutoff(),
            rich_state,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    let dr = &rich_out.step_diagnostics()[0];
    let tr = &rich_out.trajectory().transitions()[0];
    assert_eq!(dr.preferred_dividends_paid(), usd_nn(dec!(74)));
    assert_eq!(dr.ending_preferred_arrears(), usd_nn(dec!(0)));
    assert_eq!(dr.excess_cash_debt_sweep(), usd_nn(dec!(164)));
    assert_eq!(tr.ending().long_term_debt(), usd_nn(dec!(36)));
    assert!(tr.proposal().common_dividends_paid.amount() > dec!(0));
    assert!(!dr.common_dividend_gated());
}

#[test]
fn ensemble_is_seed_deterministic_and_bounded_serde_rejects_bad_inputs() {
    let mut input = base_params_input();
    input.revenue_growth_volatility = dec!(0.15);
    input.variable_cost_volatility = dec!(0.05);
    input.macro_regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Expansion,
        p_stay_expansion: dec!(0.80),
        p_stay_recession: dec!(0.50),
        recession_revenue_growth_shift: dec!(-0.18),
        recession_variable_cost_ratio_shift: dec!(0.03),
        recession_credit_spread_addon: dec!(0.03),
        allow_debt_refinancing_in_recession: false,
    })
    .unwrap();
    let params = CorporateDynamicsParameters::try_new(input).unwrap();

    // JSON round-trip preserves exact parameters.
    let json = serde_json::to_string(&params).unwrap();
    let restored: CorporateDynamicsParameters = serde_json::from_str(&json).unwrap();
    assert_eq!(restored, params);

    // Identical base_seed yields bit-identical ensembles.
    let model = CorporateDynamicsModel::new(params);
    let state = base_state(
        dec!(150),
        dec!(150),
        dec!(100),
        dec!(400),
        dec!(100),
        dec!(50),
        dec!(300),
        dec!(0),
    );
    let periods = annual_periods(2025, 5);
    let e1 = model
        .rollout_ensemble(cutoff(), &state, &periods, 42, 16)
        .unwrap();
    let e2 = model
        .rollout_ensemble(cutoff(), &state, &periods, 42, 16)
        .unwrap();
    assert_eq!(e1, e2);
    assert!(e1.recession_period_fraction() >= dec!(0));
    assert!(e1.recession_period_fraction() <= dec!(1));

    // Currency mismatch rejected on both parameter construction and rollout validation.
    let mut bad_cur = input;
    bad_cur.initial_nol_carryforward = eur_nn(dec!(10));
    assert!(matches!(
        CorporateDynamicsParameters::try_new(bad_cur),
        Err(InvalidCorporateDynamicsParameters::CurrencyMismatch { .. })
    ));

    // Subnormal IEEE-754 draw (valid in [0, 1)) handled cleanly without panic or misclassification.
    let tiny_out = model
        .rollout(
            cutoff(),
            state,
            annual_periods(2025, 1),
            &mut ConstantSampler(f64::MIN_POSITIVE / 1024.0),
        )
        .unwrap();
    // Draw < 0.80 -> stays in Expansion!
    assert_eq!(
        tiny_out.step_diagnostics()[0].regime(),
        MacroCreditRegime::Expansion
    );

    // Invalid sampler draw fails closed.
    let bad_draw = model.rollout(
        cutoff(),
        base_state(
            dec!(100),
            dec!(0),
            dec!(0),
            dec!(100),
            dec!(0),
            dec!(0),
            dec!(0),
            dec!(0),
        ),
        annual_periods(2025, 1),
        &mut ConstantSampler(1.0),
    );
    assert!(matches!(
        bad_draw,
        Err(RolloutError::Model(
            CorporateDynamicsError::InvalidSamplerDraw
        ))
    ));

    // Over-precision JSON monetary anchor rejected.
    let bad_json = json.replace("\"1000\"", "\"1.00000000000000000000000000001\"");
    assert!(serde_json::from_str::<CorporateDynamicsParameters>(&bad_json).is_err());
}

struct CountingSampler<S> {
    inner: S,
    draws: usize,
}

impl<S: DeterministicUnitSampler> DeterministicUnitSampler for CountingSampler<S> {
    fn next_unit(&mut self) -> f64 {
        self.draws += 1;
        self.inner.next_unit()
    }
}

#[test]
fn schedule_rejects_quarterly_skipped_year_and_oversized_even_with_first_period_insolvency() {
    let model = CorporateDynamicsModel::new(
        CorporateDynamicsParameters::try_new(base_params_input()).unwrap(),
    );
    let state = base_state(
        dec!(100),
        dec!(0),
        dec!(0),
        dec!(100),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
    );

    // Quarterly period rejected before consuming any draws.
    let q1 = FiscalPeriod::new(date(2025, 1, 1), date(2025, 3, 31), Month::DECEMBER).unwrap();
    let mut sampler = CountingSampler {
        inner: ConstantSampler(0.5),
        draws: 0,
    };
    let q_err = model.rollout(cutoff(), state.clone(), [q1], &mut sampler);
    assert!(matches!(
        q_err,
        Err(RolloutError::Model(
            CorporateDynamicsError::NonAnnualPeriod { .. }
        ))
    ));
    assert_eq!(sampler.draws, 0);

    // Skipped year (2025 then 2027) rejected before consuming draws.
    let y2025 = FiscalPeriod::new(date(2025, 1, 1), date(2025, 12, 31), Month::DECEMBER).unwrap();
    let y2027 = FiscalPeriod::new(date(2027, 1, 1), date(2027, 12, 31), Month::DECEMBER).unwrap();
    let gap_err = model.rollout(cutoff(), state.clone(), [y2025, y2027], &mut sampler);
    assert!(matches!(
        gap_err,
        Err(RolloutError::Model(
            CorporateDynamicsError::NonContiguousPeriod { .. }
        ))
    ));
    assert_eq!(sampler.draws, 0);

    // Initial-state gap (starting 2026 after 2024-12-31) rejected.
    let init_gap = model.rollout(cutoff(), state.clone(), [y2027], &mut sampler);
    assert!(matches!(
        init_gap,
        Err(RolloutError::Model(
            CorporateDynamicsError::NonContiguousPeriod { .. }
        ))
    ));
    assert_eq!(sampler.draws, 0);

    // 129-period schedule rejected upfront in BOTH rollout and rollout_ensemble
    // even when period 1 would immediately go insolvent.
    let mut insolv_in = base_params_input();
    insolv_in.initial_fixed_operating_costs = usd_nn(dec!(5000));
    let insolv_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(insolv_in).unwrap());
    let oversized = annual_periods(2025, u16::try_from(MAX_TRAJECTORY_PERIODS + 1).unwrap());
    let single_err = insolv_model.rollout(
        cutoff(),
        state.clone(),
        oversized.iter().copied(),
        &mut sampler,
    );
    assert!(matches!(
        single_err,
        Err(RolloutError::Trajectory(
            InvalidTrajectory::TooManyPeriods {
                limit: MAX_TRAJECTORY_PERIODS
            }
        ))
    ));
    assert_eq!(sampler.draws, 0);

    let ens_err = insolv_model.rollout_ensemble(cutoff(), &state, &oversized, 7, 4);
    assert!(matches!(
        ens_err,
        Err(EnsembleRolloutError::Rollout(RolloutError::Trajectory(
            InvalidTrajectory::TooManyPeriods {
                limit: MAX_TRAJECTORY_PERIODS
            }
        )))
    ));
}

#[test]
fn enterprise_value_distribution_deducts_each_paths_own_terminal_preferred_arrears() {
    // 2 paths with different macro regimes:
    // Expansion -> high EBIT -> preferred paid in full -> terminal arrears = 0.
    // Recession -> weak EBIT -> preferred unpaid -> terminal arrears > 0.
    let regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Expansion,
        p_stay_expansion: dec!(0.50),
        p_stay_recession: dec!(0.50),
        recession_revenue_growth_shift: dec!(-0.40),
        recession_variable_cost_ratio_shift: dec!(0.05),
        recession_credit_spread_addon: dec!(0),
        allow_debt_refinancing_in_recession: true,
    })
    .unwrap();

    let mut input = base_params_input();
    input.revenue_growth_drift = dec!(0);
    input.initial_fixed_operating_costs = usd_nn(dec!(200));
    input.working_capital_adjustment_speed = dec!(0);
    input.depreciation_rate_on_ppe = dec!(0.10);
    input.maintenance_capex_to_depreciation = dec!(1);
    input.base_debt_interest_rate = dec!(0);
    input.preferred_dividend_rate = dec!(0.20); // 100 due on 500 preferred
    input.common_dividend_payout_ratio = dec!(0);
    input.statutory_tax_rate = StatutoryTaxRate::try_new(dec!(0.20)).unwrap();
    input.macro_regime = regime;

    let model = CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(input).unwrap());
    let state = base_state(
        dec!(10),
        dec!(0),
        dec!(0),
        dec!(800), // sufficient asset floor above 500 preferred so arrears reduction is observable above 0
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(500),
    );
    let periods = annual_periods(2025, 1);
    let ensemble = model
        .rollout_ensemble(cutoff(), &state, &periods, 99, 8)
        .unwrap();

    // Confirm we actually have both zero-arrears and positive-arrears paths.
    let arrears: Vec<Decimal> = ensemble
        .path_diagnostics()
        .iter()
        .map(|steps| steps.last().unwrap().ending_preferred_arrears().amount())
        .collect();
    assert!(arrears.iter().any(|&a| a == dec!(0)));
    assert!(arrears.iter().any(|&a| a > dec!(0)));

    let lens = EnterpriseValuationLens::try_new(EnterpriseValuationLensSpec {
        operating_metric: OperatingEarningPowerMetric::RecurringEbit,
        enterprise_multiplier: dec!(8),
        discount_factor_per_period: dec!(1),
        operating_cash_to_revenue_ratio: RealizationFactor::try_new(dec!(0)).unwrap(),
        surplus_cash_agency_haircut: RealizationFactor::ONE,
        non_operating_investment_realization: RealizationFactor::ONE,
        liquidation_schedule: scuro::LiquidationRealizationSchedule {
            cash_assets: RealizationFactor::ONE,
            receivables: RealizationFactor::ONE,
            inventories: RealizationFactor::ONE,
            other_current_assets: RealizationFactor::ONE,
            net_fixed_and_misc_tangible_assets: RealizationFactor::ONE,
            intangible_assets: RealizationFactor::ZERO,
        },
        terminal_floor_policy: TerminalFloorPolicy::LiquidationFloorOnly,
    })
    .unwrap();

    let arrears_aware = ensemble.enterprise_value_distribution(lens, None).unwrap();
    let bare_unaware = crate::EnterpriseIntrinsicValueDistribution::from_ensemble(
        ensemble.trajectory_ensemble(),
        lens,
        None,
    )
    .unwrap();
    // Deducting per-path terminal preferred arrears reduces minimum equity value
    // on the arrears path while leaving the zero-arrears maximum path unchanged.
    assert!(arrears_aware.minimum().amount() < bare_unaware.minimum().amount());
    assert_eq!(arrears_aware.maximum(), bare_unaware.maximum());
}

#[test]
fn mixed_scale_nol_and_preferred_arrears_fail_closed_on_inexact_update() {
    let huge = dec!(10000000000000000000000000000); // 10^28; subtracting 0.80 or 0.01 needs 29+ digits

    // 1) NOL: 10^27 opening NOL minus 0.80 used on 1.00 pre-tax income cannot be represented
    // exactly in 96-bit Decimal -> must fail closed with InexactCarryforwardBalance.
    let mut nol_in = base_params_input();
    nol_in.initial_revenue = usd_nn(dec!(10));
    nol_in.initial_fixed_operating_costs = usd_nn(dec!(3)); // Rev 10, Var 6, Fixed 3, Dep 0 -> EBIT = 1.00
    nol_in.initial_nol_carryforward = usd_nn(huge);
    nol_in.revenue_growth_drift = dec!(0);
    nol_in.working_capital_adjustment_speed = dec!(0);
    nol_in.depreciation_rate_on_ppe = dec!(0);
    let nol_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(nol_in).unwrap());
    let state = base_state(
        dec!(100),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
    );
    let nol_err = nol_model.rollout(
        cutoff(),
        state.clone(),
        annual_periods(2025, 1),
        &mut ConstantSampler(0.5),
    );
    assert!(matches!(
        nol_err,
        Err(RolloutError::Model(CorporateDynamicsError::InexactBalance))
    ));

    // 2) Preferred arrears: 10^27 opening arrears minus 0.01 paid -> fails closed with InexactCarryforwardBalance.
    let mut pref_in = base_params_input();
    pref_in.initial_revenue = usd_nn(dec!(0));
    pref_in.initial_fixed_operating_costs = usd_nn(dec!(0));
    pref_in.initial_preferred_arrears = usd_nn(huge);
    pref_in.revenue_growth_drift = dec!(0);
    pref_in.working_capital_adjustment_speed = dec!(0);
    pref_in.depreciation_rate_on_ppe = dec!(0);
    let pref_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(pref_in).unwrap());
    let penny_state = base_state(
        dec!(0.01),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
    );
    let pref_err = pref_model.rollout(
        cutoff(),
        penny_state,
        annual_periods(2025, 1),
        &mut ConstantSampler(0.5),
    );
    assert!(matches!(
        pref_err,
        Err(RolloutError::Model(CorporateDynamicsError::InexactBalance))
    ));
}

#[test]
fn mixed_scale_coverage_and_cash_reserve_are_exact() {
    let tiny = Decimal::from_str_exact("0.0000000000000000000000000001").unwrap(); // 1e-28
    let one_minus_tiny = Decimal::ONE - tiny;
    let ten_28 = dec!(10000000000000000000000000000); // 10^28

    // 1) Exact mixed-scale debt coverage threshold: LT=10, ST=1e-28, payables=1-1e-28 -> valid state.
    // EBIT=1, base_rate=0.1, threshold=1 -> exact coverage = 1 / (1 + 1e-29) < 1 -> distressed & refi blocked!
    let mut cov_in = base_params_input();
    cov_in.initial_revenue = usd_nn(dec!(10));
    cov_in.initial_fixed_operating_costs = usd_nn(dec!(3)); // Rev 10, Var 6, Fixed 3 -> EBIT = 1
    cov_in.revenue_growth_drift = dec!(0);
    cov_in.working_capital_adjustment_speed = dec!(0);
    cov_in.depreciation_rate_on_ppe = dec!(0);
    cov_in.base_debt_interest_rate = dec!(0.10);
    cov_in.distress_interest_coverage_threshold = dec!(1);
    cov_in.distress_credit_spread_addon = dec!(0.05);
    cov_in.annual_lt_debt_maturity_fraction = dec!(0.50);
    cov_in.allow_debt_refinancing_when_distressed = false;
    let cov_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(cov_in).unwrap());
    let cov_state = base_state(
        dec!(100),
        dec!(0),
        dec!(0),
        dec!(0),
        one_minus_tiny,
        tiny,
        dec!(10),
        dec!(0),
    );
    let cov_out = cov_model
        .rollout(
            cutoff(),
            cov_state,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    let cd = &cov_out.step_diagnostics()[0];
    assert!(cd.is_credit_distressed());
    assert!(cd.refinancing_blocked());
    assert_eq!(cd.effective_interest_rate(), dec!(0.15));
    assert_eq!(cd.mandatory_debt_paydown(), usd_nn(dec!(5)));

    // 2) Mixed-scale cash reserve: cash=1e28, LT=1e28, target_cash=0.01, sweep=1.0 -> must fail closed
    // with InexactBalance instead of rounding excess_cash to 1e28 and exhausting reserved cash!
    let mut reserve_in = base_params_input();
    reserve_in.initial_revenue = usd_nn(dec!(0.20));
    reserve_in.initial_fixed_operating_costs = usd_nn(dec!(0.08)); // Rev 0.20, Var 0.12, Fixed 0.08 -> EBIT=0
    reserve_in.revenue_growth_drift = dec!(0);
    reserve_in.working_capital_adjustment_speed = dec!(0);
    reserve_in.depreciation_rate_on_ppe = dec!(0);
    reserve_in.base_debt_interest_rate = dec!(0);
    reserve_in.distress_interest_coverage_threshold = dec!(0);
    reserve_in.target_operating_cash_to_revenue = dec!(0.05); // target_cash = 0.01
    reserve_in.excess_cash_debt_sweep_fraction = dec!(1);
    let reserve_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(reserve_in).unwrap());
    let reserve_state = base_state(
        ten_28,
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        ten_28,
        dec!(0),
    );
    let reserve_err = reserve_model.rollout(
        cutoff(),
        reserve_state,
        annual_periods(2025, 1),
        &mut ConstantSampler(0.5),
    );
    assert!(matches!(
        reserve_err,
        Err(RolloutError::Model(CorporateDynamicsError::InexactBalance))
    ));
}

#[test]
fn mixed_scale_wc_gap_and_subcent_nol_cap_are_exact() {
    let ten_28 = dec!(10000000000000000000000000000); // 10^28

    // 3) Mixed-scale working-capital target gap: receivables=1e28, target=0.01, speed=1 -> InexactBalance!
    let mut wc_in = base_params_input();
    wc_in.initial_revenue = usd_nn(dec!(0.10));
    wc_in.initial_fixed_operating_costs = usd_nn(dec!(0.04));
    wc_in.revenue_growth_drift = dec!(0);
    wc_in.target_receivables_to_revenue = dec!(0.10); // target = 0.01
    wc_in.target_inventories_to_revenue = dec!(0);
    wc_in.target_payables_to_revenue = dec!(0);
    wc_in.working_capital_adjustment_speed = dec!(1);
    wc_in.depreciation_rate_on_ppe = dec!(0);
    let wc_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(wc_in).unwrap());
    let wc_state = base_state(
        dec!(0),
        ten_28,
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
    );
    let wc_err = wc_model.rollout(
        cutoff(),
        wc_state,
        annual_periods(2025, 1),
        &mut ConstantSampler(0.5),
    );
    assert!(matches!(
        wc_err,
        Err(RolloutError::Model(CorporateDynamicsError::InexactBalance))
    ));

    // 4) Sub-cent NOL cap binding: pre_tax=0.01, nol_cap=0.80, prev_nol=10, tax_rate=1.0
    // -> max_shield = 0.008 (NEVER rounded up to 0.01!), taxable = 0.002, tax = 0.002!
    let mut nol_cap_in = base_params_input();
    nol_cap_in.initial_revenue = usd_nn(dec!(0.10));
    nol_cap_in.initial_fixed_operating_costs = usd_nn(dec!(0.03)); // Rev 0.10, Var 0.06, Fixed 0.03 -> EBIT = 0.01
    nol_cap_in.initial_nol_carryforward = usd_nn(dec!(10));
    nol_cap_in.revenue_growth_drift = dec!(0);
    nol_cap_in.working_capital_adjustment_speed = dec!(0);
    nol_cap_in.depreciation_rate_on_ppe = dec!(0);
    nol_cap_in.nol_utilization_cap = RealizationFactor::try_new(dec!(0.80)).unwrap();
    nol_cap_in.statutory_tax_rate = StatutoryTaxRate::try_new(dec!(1)).unwrap();
    let nol_cap_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(nol_cap_in).unwrap());
    let nol_cap_state = base_state(
        dec!(10),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
    );
    let nol_cap_out = nol_cap_model
        .rollout(
            cutoff(),
            nol_cap_state,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    let nd = &nol_cap_out.step_diagnostics()[0];
    let nt = &nol_cap_out.trajectory().transitions()[0];
    assert_eq!(nd.nol_used(), usd_nn(dec!(0.008)));
    assert_eq!(nd.ending_nol_carryforward(), usd_nn(dec!(9.992)));
    assert_eq!(
        nt.proposal().income_tax_expense,
        Money::new(dec!(0.002), Currency::USD)
    );
}

#[test]
fn large_whole_unit_interest_and_full_mixed_scale_debt_sweep_succeed() {
    let ten_28 = dec!(10000000000000000000000000000); // 10^28
    let ten_27 = dec!(1000000000000000000000000000); // 10^27

    // 1) Debt 1e28 at 10% rate -> exact interest 1e27 succeeds despite 1e29 cent count.
    let mut big_int_in = base_params_input();
    big_int_in.initial_revenue = usd_nn(dec!(0));
    big_int_in.initial_fixed_operating_costs = usd_nn(dec!(0));
    big_int_in.revenue_growth_drift = dec!(0);
    big_int_in.working_capital_adjustment_speed = dec!(0);
    big_int_in.depreciation_rate_on_ppe = dec!(0);
    big_int_in.base_debt_interest_rate = dec!(0.10);
    big_int_in.distress_interest_coverage_threshold = dec!(0);
    big_int_in.annual_lt_debt_maturity_fraction = dec!(0);
    let big_int_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(big_int_in).unwrap());
    let big_int_state = base_state(
        ten_27,
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        ten_28,
        dec!(0),
    );
    let big_int_out = big_int_model
        .rollout(
            cutoff(),
            big_int_state,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(
        big_int_out.trajectory().transitions()[0]
            .proposal()
            .fixed_interest_expense,
        usd_nn(ten_27)
    );

    // 2) Sweep budget 10 exceeds combined mixed-scale debt (ST=1e-28, LT=5-1e-28 -> total=5),
    // with payables = 1-1e-28 so current liabilities == 1 and the opening state is exact:
    // retires both tranches directly without intermediate 10 - 1e-28 inexact subtraction!
    let tiny = Decimal::from_str_exact("0.0000000000000000000000000001").unwrap();
    let one_minus_tiny = Decimal::ONE - tiny;
    let five_minus_tiny = dec!(5) - tiny;
    let mut sweep_in = base_params_input();
    sweep_in.initial_revenue = usd_nn(dec!(0));
    sweep_in.initial_fixed_operating_costs = usd_nn(dec!(0));
    sweep_in.revenue_growth_drift = dec!(0);
    sweep_in.working_capital_adjustment_speed = dec!(0);
    sweep_in.depreciation_rate_on_ppe = dec!(0);
    sweep_in.base_debt_interest_rate = dec!(0);
    sweep_in.distress_interest_coverage_threshold = dec!(0);
    sweep_in.target_operating_cash_to_revenue = dec!(0);
    sweep_in.excess_cash_debt_sweep_fraction = dec!(1);
    let sweep_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(sweep_in).unwrap());
    let sweep_state = base_state(
        dec!(10),
        dec!(0),
        dec!(0),
        dec!(0),
        one_minus_tiny,
        tiny,
        five_minus_tiny,
        dec!(0),
    );
    let sweep_out = sweep_model
        .rollout(
            cutoff(),
            sweep_state,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    let st = &sweep_out.trajectory().transitions()[0];
    let sd = &sweep_out.step_diagnostics()[0];
    assert_eq!(sd.excess_cash_debt_sweep(), usd_nn(dec!(5)));
    assert_eq!(st.ending().short_term_debt(), usd_nn(dec!(0)));
    assert_eq!(st.ending().long_term_debt(), usd_nn(dec!(0)));
    assert_eq!(st.ending().cash_assets(), usd_nn(dec!(5)));
}

#[test]
fn extensions_articulate_intangible_amortization_lease_charges_and_price_free_buybacks() {
    // 1) Intangible amortization (non-cash) + lease charges (cash + fixed-charge coverage).
    let state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("CANNIBAL").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::new("US-GAAP").unwrap(),
        cash_assets: usd_nn(dec!(300)),
        receivables: usd_nn(dec!(0)),
        inventories: usd_nn(dec!(0)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(dec!(100)),
        intangible_assets: usd_nn(dec!(200)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(0)),
        short_term_debt: usd_nn(dec!(0)),
        long_term_debt: usd_nn(dec!(0)),
        other_non_current_liabilities: usd_nn(dec!(100)), // lease liability proxy
        prior_equity_claims: usd_nn(dec!(0)),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap();

    let mut input = base_params_input();
    input.revenue_growth_drift = dec!(0);
    input.initial_fixed_operating_costs = usd_nn(dec!(150)); // Rev 1000, Var 600, Fixed 150, Dep 10, IntangAmort 40 -> EBIT 200
    input.working_capital_adjustment_speed = dec!(0);
    input.depreciation_rate_on_ppe = dec!(0.10);
    input.maintenance_capex_to_depreciation = dec!(1);
    input.base_debt_interest_rate = dec!(0);
    input.distress_interest_coverage_threshold = dec!(0);
    input.statutory_tax_rate = StatutoryTaxRate::try_new(dec!(0.20)).unwrap();
    input.target_operating_cash_to_revenue = dec!(0.05); // 50 cash buffer
    input.common_dividend_payout_ratio = dec!(0);

    let buyback = BookMultipleBuybackPolicy::try_new(BookMultipleBuybackPolicyInput {
        excess_cash_buyback_fraction: dec!(0.50),
        buyback_book_multiple: dec!(1),
        max_annual_share_retirement_fraction: dec!(0.20),
        require_zero_debt_before_buybacks: true,
    })
    .unwrap();
    let ext = CorporateDynamicsExtensions::try_new(CorporateDynamicsExtensionsInput {
        intangible_amortization_rate: dec!(0.20), // 40 non-cash amort on 200 intangibles
        lease_charge_rate_on_other_non_current_liabilities: dec!(0.10), // 10 cash lease charge
        buyback_policy: Some(buyback),
    })
    .unwrap();

    // JSON round-trip for extensions and buyback policy.
    let ext_json = serde_json::to_string(&ext).unwrap();
    let restored_ext: CorporateDynamicsExtensions = serde_json::from_str(&ext_json).unwrap();
    assert_eq!(restored_ext, ext);

    let model = CorporateDynamicsModel::with_extensions(
        CorporateDynamicsParameters::try_new(input).unwrap(),
        ext,
    );
    let out = model
        .rollout(
            cutoff(),
            state,
            annual_periods(2025, 2),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(out.trajectory().status(), TrajectoryStatus::GoingConcern);
    let d0 = &out.step_diagnostics()[0];
    let t0 = &out.trajectory().transitions()[0];
    assert_eq!(d0.intangible_amortization(), usd_nn(dec!(40)));
    assert_eq!(d0.lease_equivalent_charges(), usd_nn(dec!(10)));
    assert_eq!(t0.recurring_ebit(), Money::new(dec!(200), Currency::USD));
    assert_eq!(t0.ending().intangible_assets(), usd_nn(dec!(160)));
    // Pre-tax = 200 - 10 = 190, tax = 38, NI = 152.
    // Cash before buyback = 300 + (1000 - 750 - 10 - 38 - 10) = 492; excess above 50 = 442;
    // raw budget = 221; pre-buyback equity = 500 + 152 = 652 -> book/share = 6.52;
    // max retirement = 20 shares -> 20 * 6.52 = 130.40 spent, 20 shares retired!
    assert_eq!(d0.shares_retired(), dec!(20));
    assert_eq!(d0.share_buyback_cash(), usd_nn(dec!(130.40)));
    assert_eq!(
        t0.ending().outstanding_shares().quantity().amount(),
        dec!(80)
    );
    assert!(t0.ending().cash_assets().amount() >= dec!(50));

    // Connects cleanly into Gannon's capital-allocation cannibal summary!
    let cap_summary =
        crate::TrajectoryCapitalAllocationSummary::from_trajectory(out.trajectory()).unwrap();
    assert!(cap_summary.is_net_cannibal());
    assert!(cap_summary.cumulative_share_count_change_ratio().unwrap() < dec!(-0.20));
}

#[test]
fn buybacks_respect_zero_debt_gate_preferred_stopper_and_negative_book_equity() {
    let buyback = BookMultipleBuybackPolicy::try_new(BookMultipleBuybackPolicyInput {
        excess_cash_buyback_fraction: dec!(1),
        buyback_book_multiple: dec!(1),
        max_annual_share_retirement_fraction: dec!(0.20),
        require_zero_debt_before_buybacks: true,
    })
    .unwrap();
    let ext = CorporateDynamicsExtensions::try_new(CorporateDynamicsExtensionsInput {
        intangible_amortization_rate: dec!(0),
        lease_charge_rate_on_other_non_current_liabilities: dec!(0),
        buyback_policy: Some(buyback),
    })
    .unwrap();

    // 1) Remaining LT debt blocks buybacks when require_zero_debt_before_buybacks == true.
    let mut input = base_params_input();
    input.revenue_growth_drift = dec!(0);
    input.working_capital_adjustment_speed = dec!(0);
    input.depreciation_rate_on_ppe = dec!(0);
    input.base_debt_interest_rate = dec!(0);
    input.distress_interest_coverage_threshold = dec!(0);
    input.excess_cash_debt_sweep_fraction = dec!(0);
    let model = CorporateDynamicsModel::with_extensions(
        CorporateDynamicsParameters::try_new(input).unwrap(),
        ext,
    );
    let indebted = base_state(
        dec!(500),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(100),
        dec!(0),
    );
    let out = model
        .rollout(
            cutoff(),
            indebted,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(
        out.step_diagnostics()[0].share_buyback_cash(),
        usd_nn(dec!(0))
    );
    assert_eq!(out.step_diagnostics()[0].shares_retired(), dec!(0));

    // 2) Unpaid preferred arrears trigger the preferred stopper and block buybacks.
    let mut pref_in = input;
    pref_in.initial_fixed_operating_costs = usd_nn(dec!(380)); // EBIT = 20, tax = 5 -> NI = 15
    pref_in.preferred_dividend_rate = dec!(0.20); // 100 due on 500 preferred
    let pref_model = CorporateDynamicsModel::with_extensions(
        CorporateDynamicsParameters::try_new(pref_in).unwrap(),
        ext,
    );
    let pref_state = base_state(
        dec!(60), // 60 + 15 = 75 < 100 preferred due -> 25 arrears!
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(500),
    );
    let pref_out = pref_model
        .rollout(
            cutoff(),
            pref_state,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert!(
        pref_out.step_diagnostics()[0]
            .ending_preferred_arrears()
            .amount()
            > dec!(0)
    );
    assert_eq!(
        pref_out.step_diagnostics()[0].share_buyback_cash(),
        usd_nn(dec!(0))
    );
    assert_eq!(pref_out.step_diagnostics()[0].shares_retired(), dec!(0));
}

#[test]
fn lease_only_firm_triggers_credit_distress_and_invalid_buyback_bounds_fail() {
    assert!(
        BookMultipleBuybackPolicy::try_new(BookMultipleBuybackPolicyInput {
            excess_cash_buyback_fraction: dec!(0.5),
            buyback_book_multiple: dec!(0),
            max_annual_share_retirement_fraction: dec!(0.10),
            require_zero_debt_before_buybacks: true,
        })
        .is_err()
    );
    assert!(
        BookMultipleBuybackPolicy::try_new(BookMultipleBuybackPolicyInput {
            excess_cash_buyback_fraction: dec!(0.5),
            buyback_book_multiple: dec!(1),
            max_annual_share_retirement_fraction: dec!(0.60),
            require_zero_debt_before_buybacks: true,
        })
        .is_err()
    );

    let ext = CorporateDynamicsExtensions::try_new(CorporateDynamicsExtensionsInput {
        intangible_amortization_rate: dec!(0),
        lease_charge_rate_on_other_non_current_liabilities: dec!(0.10),
        buyback_policy: None,
    })
    .unwrap();

    let mut lease_in = base_params_input();
    lease_in.revenue_growth_drift = dec!(0);
    lease_in.initial_fixed_operating_costs = usd_nn(dec!(385)); // EBIT = 1000 - 600 - 385 = 15
    lease_in.working_capital_adjustment_speed = dec!(0);
    lease_in.depreciation_rate_on_ppe = dec!(0);
    lease_in.distress_interest_coverage_threshold = dec!(2); // requires EBIT >= 2 * 10 = 20
    let lease_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("LEASECO").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::new("US-GAAP").unwrap(),
        cash_assets: usd_nn(dec!(200)),
        receivables: usd_nn(dec!(0)),
        inventories: usd_nn(dec!(0)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(dec!(0)),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(0)),
        short_term_debt: usd_nn(dec!(0)),
        long_term_debt: usd_nn(dec!(0)),
        other_non_current_liabilities: usd_nn(dec!(100)), // 10 lease charge
        prior_equity_claims: usd_nn(dec!(0)),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap();
    let lease_model = CorporateDynamicsModel::with_extensions(
        CorporateDynamicsParameters::try_new(lease_in).unwrap(),
        ext,
    );
    let lease_out = lease_model
        .rollout(
            cutoff(),
            lease_state,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert!(lease_out.step_diagnostics()[0].is_credit_distressed());
}

#[test]
fn unrounded_lease_coverage_triggers_distress_and_blocks_refinancing() {
    // Debt=100 @ 5% (=5), other_ncl=100.04 @ 10% (=10.004), EBIT=30, threshold=2
    // -> exact required EBIT = 30.008 > 30 -> distressed and refinancing blocked.
    let lease_ext = CorporateDynamicsExtensions::try_new(CorporateDynamicsExtensionsInput {
        intangible_amortization_rate: dec!(0),
        lease_charge_rate_on_other_non_current_liabilities: dec!(0.10),
        buyback_policy: None,
    })
    .unwrap();
    let mut cov_in = base_params_input();
    cov_in.initial_revenue = usd_nn(dec!(100));
    cov_in.initial_fixed_operating_costs = usd_nn(dec!(10));
    cov_in.revenue_growth_drift = dec!(0);
    cov_in.working_capital_adjustment_speed = dec!(0);
    cov_in.depreciation_rate_on_ppe = dec!(0);
    cov_in.base_debt_interest_rate = dec!(0.05);
    cov_in.distress_interest_coverage_threshold = dec!(2);
    cov_in.annual_lt_debt_maturity_fraction = dec!(0.50);
    cov_in.allow_debt_refinancing_when_distressed = false;
    let cov_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("LEASECOV").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::new("US-GAAP").unwrap(),
        cash_assets: usd_nn(dec!(200)),
        receivables: usd_nn(dec!(0)),
        inventories: usd_nn(dec!(0)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(dec!(0)),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(0)),
        short_term_debt: usd_nn(dec!(0)),
        long_term_debt: usd_nn(dec!(100)),
        other_non_current_liabilities: usd_nn(dec!(100.04)),
        prior_equity_claims: usd_nn(dec!(0)),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap();
    let cov_out = CorporateDynamicsModel::with_extensions(
        CorporateDynamicsParameters::try_new(cov_in).unwrap(),
        lease_ext,
    )
    .rollout(
        cutoff(),
        cov_state,
        annual_periods(2025, 1),
        &mut ConstantSampler(0.5),
    )
    .unwrap();
    assert!(cov_out.step_diagnostics()[0].is_credit_distressed());
    assert!(cov_out.step_diagnostics()[0].refinancing_blocked());
    assert_eq!(
        cov_out.step_diagnostics()[0].mandatory_debt_paydown(),
        usd_nn(dec!(50))
    );
}

#[test]
fn fractional_buyback_settlement_ceils_cents_and_nonpositive_equity_gates_buybacks() {
    // 1) Equity=300, 100 shares, 1x book (=3.00/sh), budget=0.02
    // -> 0.0066 shares retired worth 0.0198 -> settled at 0.02 (never undercharged to 0.01).
    let buyback_ext = CorporateDynamicsExtensions::try_new(CorporateDynamicsExtensionsInput {
        intangible_amortization_rate: dec!(0),
        lease_charge_rate_on_other_non_current_liabilities: dec!(0),
        buyback_policy: Some(
            BookMultipleBuybackPolicy::try_new(BookMultipleBuybackPolicyInput {
                excess_cash_buyback_fraction: dec!(1),
                buyback_book_multiple: dec!(1),
                max_annual_share_retirement_fraction: dec!(0.20),
                require_zero_debt_before_buybacks: true,
            })
            .unwrap(),
        ),
    })
    .unwrap();
    let mut small_in = base_params_input();
    small_in.initial_revenue = usd_nn(dec!(0));
    small_in.initial_fixed_operating_costs = usd_nn(dec!(0));
    small_in.revenue_growth_drift = dec!(0);
    small_in.working_capital_adjustment_speed = dec!(0);
    small_in.depreciation_rate_on_ppe = dec!(0);
    small_in.target_operating_cash_to_revenue = dec!(0);
    let small_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("TINYBUY").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::new("US-GAAP").unwrap(),
        cash_assets: usd_nn(dec!(0.02)),
        receivables: usd_nn(dec!(0)),
        inventories: usd_nn(dec!(0)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(dec!(299.98)),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(0)),
        short_term_debt: usd_nn(dec!(0)),
        long_term_debt: usd_nn(dec!(0)),
        other_non_current_liabilities: usd_nn(dec!(0)),
        prior_equity_claims: usd_nn(dec!(0)),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap();
    let small_out = CorporateDynamicsModel::with_extensions(
        CorporateDynamicsParameters::try_new(small_in).unwrap(),
        buyback_ext,
    )
    .rollout(
        cutoff(),
        small_state,
        annual_periods(2025, 1),
        &mut ConstantSampler(0.5),
    )
    .unwrap();
    assert_eq!(
        small_out.step_diagnostics()[0].shares_retired(),
        dec!(0.0066)
    );
    assert_eq!(
        small_out.step_diagnostics()[0].share_buyback_cash(),
        usd_nn(dec!(0.02))
    );

    // 2) Isolated non-positive common-equity gate: cash-rich (500), debt-free, zero preferred,
    // other_non_current_liabilities=600 -> common_book_equity = -100 -> buybacks paused.
    let neg_eq_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("NEGEQ").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::new("US-GAAP").unwrap(),
        cash_assets: usd_nn(dec!(500)),
        receivables: usd_nn(dec!(0)),
        inventories: usd_nn(dec!(0)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(dec!(0)),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(0)),
        short_term_debt: usd_nn(dec!(0)),
        long_term_debt: usd_nn(dec!(0)),
        other_non_current_liabilities: usd_nn(dec!(600)),
        prior_equity_claims: usd_nn(dec!(0)),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap();
    let neg_out = CorporateDynamicsModel::with_extensions(
        CorporateDynamicsParameters::try_new(small_in).unwrap(),
        buyback_ext,
    )
    .rollout(
        cutoff(),
        neg_eq_state,
        annual_periods(2025, 1),
        &mut ConstantSampler(0.5),
    )
    .unwrap();
    assert_eq!(
        neg_out.step_diagnostics()[0].share_buyback_cash(),
        usd_nn(dec!(0))
    );
    assert_eq!(neg_out.step_diagnostics()[0].shares_retired(), dec!(0));
}

#[test]
fn sub_cent_working_capital_adjustment_never_overshoots_target_gap() {
    // Receivables 0.994 vs target 1.00 at speed 0.9: exact gap is +0.006, 0.0054 rounds to 0.01,
    // which must clamp at +0.006 so ending receivables == 1.000 and 0.006 cash avoids insolvency!
    let mut input = base_params_input();
    input.initial_revenue = usd_nn(dec!(10));
    input.initial_fixed_operating_costs = usd_nn(dec!(4)); // Rev 10, Var 6, Fixed 4 -> EBIT = 0
    input.revenue_growth_drift = dec!(0);
    input.target_receivables_to_revenue = dec!(0.10); // target = 1.00
    input.target_inventories_to_revenue = dec!(0.10); // target = 1.00
    input.target_payables_to_revenue = dec!(0);
    input.working_capital_adjustment_speed = dec!(0.90);
    input.depreciation_rate_on_ppe = dec!(0);
    let model = CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(input).unwrap());

    // Below target (0.994 -> 1.000) and above target (1.006 -> 1.000) simultaneously!
    // Net WC delta = +0.006 - 0.006 = 0; check individual deltas are bounded by exact gap.
    let state = base_state(
        dec!(0.006),
        dec!(0.994),
        dec!(1.006),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
    );
    let out = model
        .rollout(
            cutoff(),
            state,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(out.trajectory().status(), TrajectoryStatus::GoingConcern);
    let t0 = &out.trajectory().transitions()[0];
    assert_eq!(t0.proposal().delta_receivables.amount(), dec!(0.006));
    assert_eq!(t0.proposal().delta_inventories.amount(), dec!(-0.006));
    assert_eq!(t0.ending().receivables(), usd_nn(dec!(1)));
    assert_eq!(t0.ending().inventories(), usd_nn(dec!(1)));
}

#[test]
fn seven_draws_per_period_contract_and_debt_free_recession_refinancing_flag() {
    // Debt-free firm in recession with refinancing disabled must NOT be flagged refinancing_blocked,
    // and must consume exactly 7 draws per period (both going-concern and insolvency).
    let mut input = base_params_input();
    input.macro_regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Recession,
        p_stay_expansion: dec!(1),
        p_stay_recession: dec!(1),
        recession_revenue_growth_shift: dec!(-0.10),
        recession_variable_cost_ratio_shift: dec!(0),
        recession_credit_spread_addon: dec!(0.03),
        allow_debt_refinancing_in_recession: false,
    })
    .unwrap();
    let model = CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(input).unwrap());
    let debt_free = base_state(
        dec!(500),
        dec!(100),
        dec!(100),
        dec!(300),
        dec!(100),
        dec!(0),
        dec!(0),
        dec!(0),
    );
    let mut counter = CountingSampler {
        inner: SplitMixUnitSampler::new(7),
        draws: 0,
    };
    let out = model
        .rollout(
            cutoff(),
            debt_free.clone(),
            annual_periods(2025, 4),
            &mut counter,
        )
        .unwrap();
    assert_eq!(out.step_diagnostics().len(), 4);
    assert_eq!(counter.draws, 28); // 4 * 7
    assert!(
        out.step_diagnostics()
            .iter()
            .all(|d| !d.refinancing_blocked())
    );

    let ens = model
        .rollout_ensemble(cutoff(), &debt_free, &annual_periods(2025, 3), 7, 4)
        .unwrap();
    assert_eq!(ens.refinancing_blocked_path_fraction(), dec!(0));

    // Insolvency in period 1 consumes exactly 7 draws for that failed period.
    let mut insolv_in = input;
    insolv_in.initial_fixed_operating_costs = usd_nn(dec!(5000));
    let insolv_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(insolv_in).unwrap());
    let mut fail_counter = CountingSampler {
        inner: SplitMixUnitSampler::new(7),
        draws: 0,
    };
    let fail_out = insolv_model
        .rollout(
            cutoff(),
            debt_free,
            annual_periods(2025, 4),
            &mut fail_counter,
        )
        .unwrap();
    assert!(matches!(
        fail_out.trajectory().status(),
        TrajectoryStatus::LiquidityInsolvency { .. }
    ));
    assert_eq!(fail_out.step_diagnostics().len(), 1);
    assert_eq!(fail_counter.draws, 7);
}

proptest! {
    #[test]
    fn arbitrary_valid_parameters_always_produce_accounting_admissible_trajectories(
        seed in any::<u64>(),
        drift_bps in -2000i64..2000,
        vol_bps in 0i64..3000,
        sticky_bps in 0i64..=10000,
        wc_speed_bps in 0i64..=10000,
        sweep_bps in 0i64..=10000,
        lt_mat_bps in 0i64..=5000,
        p_exp_bps in 0i64..=10000,
        p_rec_bps in 0i64..=10000,
        allow_rec_refi in any::<bool>(),
    ) {
        let mut input = base_params_input();
        input.revenue_growth_drift = Decimal::new(drift_bps, 4);
        input.revenue_growth_volatility = Decimal::new(vol_bps, 4);
        input.fixed_cost_downward_stickiness = Decimal::new(sticky_bps, 4);
        input.working_capital_adjustment_speed = Decimal::new(wc_speed_bps, 4);
        input.excess_cash_debt_sweep_fraction = Decimal::new(sweep_bps, 4);
        input.annual_lt_debt_maturity_fraction = Decimal::new(lt_mat_bps, 4);
        input.preferred_dividend_rate = dec!(0.06);
        input.common_dividend_payout_ratio = dec!(0.40);
        input.macro_regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
            initial_regime: MacroCreditRegime::Expansion,
            p_stay_expansion: Decimal::new(p_exp_bps, 4),
            p_stay_recession: Decimal::new(p_rec_bps, 4),
            recession_revenue_growth_shift: dec!(-0.20),
            recession_variable_cost_ratio_shift: dec!(0.03),
            recession_credit_spread_addon: dec!(0.03),
            allow_debt_refinancing_in_recession: allow_rec_refi,
        })
        .unwrap();

        let params = CorporateDynamicsParameters::try_new(input).unwrap();
        let model = CorporateDynamicsModel::new(params);
        let state = base_state(
            dec!(120),
            dec!(120),
            dec!(80),
            dec!(350),
            dec!(90),
            dec!(40),
            dec!(250),
            dec!(100),
        );
        let periods = annual_periods(2025, 6);
        let mut sampler = SplitMixUnitSampler::new(seed);
        let out = model.rollout(cutoff(), state, periods, &mut sampler).unwrap();

        match out.trajectory().status() {
            TrajectoryStatus::GoingConcern => {
                prop_assert_eq!(out.step_diagnostics().len(), out.trajectory().transitions().len());
                prop_assert_eq!(out.trajectory().transitions().len(), 6);
            }
            TrajectoryStatus::LiquidityInsolvency { .. } => {
                prop_assert_eq!(
                    out.step_diagnostics().len(),
                    out.trajectory().transitions().len() + 1
                );
            }
        }
    }
}

#[test]
fn deferred_revenue_float_separates_customer_prepayments_with_asymmetric_unwind() {
    // Opening: revenue=300, trade_and_accrued=150 (deferred=90 + trade_payables=60).
    // Start in Recession with p_stay=0 so Year 1 flips to Expansion (+20% -> rev=360)
    // and Year 2 flips to Recession (-50% -> rev=180):
    //   Year 1: deferred target=108 (+18 @ 0.50 -> +9, ending 99),
    //           trade target=72 (+12 @ 0.50 -> +6, ending 66), total=165 (wc_abs=-15).
    //   Year 2: deferred target=54 (-45 @ 1.00 -> -45, ending 54),
    //           trade target=36 (-30 @ 0.50 -> -15, ending 51), total=105 (wc_abs=+60).
    let mut p_in = base_params_input();
    p_in.initial_revenue = usd_nn(dec!(300));
    p_in.initial_fixed_operating_costs = usd_nn(dec!(30));
    p_in.revenue_growth_drift = dec!(0.20);
    p_in.revenue_growth_volatility = dec!(0);
    p_in.target_receivables_to_revenue = dec!(0);
    p_in.target_inventories_to_revenue = dec!(0);
    p_in.target_payables_to_revenue = dec!(0.20);
    p_in.working_capital_adjustment_speed = dec!(0.50);
    p_in.depreciation_rate_on_ppe = dec!(0);
    p_in.macro_regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Recession,
        p_stay_expansion: dec!(0),
        p_stay_recession: dec!(0),
        recession_revenue_growth_shift: dec!(-0.70),
        recession_variable_cost_ratio_shift: dec!(0),
        recession_credit_spread_addon: dec!(0),
        allow_debt_refinancing_in_recession: true,
    })
    .unwrap();

    let float_policy = DeferredRevenueFloatPolicy::try_new(DeferredRevenueFloatPolicyInput {
        initial_deferred_revenue: usd_nn(dec!(90)),
        placement:
            DeferredRevenueBalanceSheetPlacement::IncludedInTradeAndAccruedCurrentLiabilities,
        target_deferred_revenue_to_revenue: dec!(0.30),
        expansion_adjustment_speed: dec!(0.50),
        contraction_unwind_speed: dec!(1),
    })
    .unwrap();
    let model = CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(p_in).unwrap())
        .try_with_deferred_revenue_float(float_policy)
        .unwrap();

    let state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("SAASFLOAT").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: usd_nn(dec!(200)),
        receivables: usd_nn(dec!(0)),
        inventories: usd_nn(dec!(0)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(dec!(100)),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(150)),
        short_term_debt: usd_nn(dec!(0)),
        long_term_debt: usd_nn(dec!(0)),
        other_non_current_liabilities: usd_nn(dec!(0)),
        prior_equity_claims: usd_nn(dec!(0)),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap();

    let out = model
        .rollout(
            cutoff(),
            state,
            annual_periods(2025, 2),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    let t = out.trajectory().transitions();
    let d = out.step_diagnostics();

    assert_eq!(
        d[0].delta_deferred_revenue(),
        Money::new(dec!(9), Currency::USD)
    );
    assert_eq!(d[0].ending_deferred_revenue(), usd_nn(dec!(99)));
    assert_eq!(
        t[0].ending().trade_and_accrued_current_liabilities(),
        usd_nn(dec!(165))
    );
    assert_eq!(
        d[0].working_capital_cash_absorption(),
        Money::new(dec!(-15), Currency::USD)
    );

    assert_eq!(
        d[1].delta_deferred_revenue(),
        Money::new(dec!(-45), Currency::USD)
    );
    assert_eq!(d[1].ending_deferred_revenue(), usd_nn(dec!(54)));
    assert_eq!(
        t[1].ending().trade_and_accrued_current_liabilities(),
        usd_nn(dec!(105))
    );
    assert_eq!(
        d[1].working_capital_cash_absorption(),
        Money::new(dec!(60), Currency::USD)
    );
}

#[test]
fn deferred_revenue_float_validates_bounds_opening_containment_currency_and_serde() {
    let policy = DeferredRevenueFloatPolicy::try_new(DeferredRevenueFloatPolicyInput {
        initial_deferred_revenue: usd_nn(dec!(200)),
        placement:
            DeferredRevenueBalanceSheetPlacement::IncludedInTradeAndAccruedCurrentLiabilities,
        target_deferred_revenue_to_revenue: dec!(0.30),
        expansion_adjustment_speed: dec!(0.50),
        contraction_unwind_speed: dec!(1),
    })
    .unwrap();

    let model = CorporateDynamicsModel::new(
        CorporateDynamicsParameters::try_new(base_params_input()).unwrap(),
    )
    .try_with_deferred_revenue_float(policy)
    .unwrap();
    let state = base_state(
        dec!(100),
        dec!(0),
        dec!(0),
        dec!(100),
        dec!(150),
        dec!(0),
        dec!(0),
        dec!(0),
    );
    assert!(matches!(
        model.rollout(
            cutoff(),
            state,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5)
        ),
        Err(RolloutError::Model(
            CorporateDynamicsError::DeferredRevenueExceedsHostLiability
        ))
    ));

    let eur_policy = DeferredRevenueFloatPolicy::try_new(DeferredRevenueFloatPolicyInput {
        initial_deferred_revenue: NonNegativeMoney::new(dec!(10), Currency::EUR).unwrap(),
        placement:
            DeferredRevenueBalanceSheetPlacement::IncludedInTradeAndAccruedCurrentLiabilities,
        target_deferred_revenue_to_revenue: dec!(0.30),
        expansion_adjustment_speed: dec!(0.50),
        contraction_unwind_speed: dec!(1),
    })
    .unwrap();
    assert_eq!(
        CorporateDynamicsModel::new(
            CorporateDynamicsParameters::try_new(base_params_input()).unwrap(),
        )
        .try_with_deferred_revenue_float(eur_policy)
        .unwrap_err(),
        InvalidCorporateDynamicsParameters::CurrencyMismatch {
            expected: Currency::USD,
            actual: Currency::EUR,
        }
    );

    assert_eq!(
        DeferredRevenueFloatPolicy::try_new(DeferredRevenueFloatPolicyInput {
            initial_deferred_revenue: usd_nn(dec!(10)),
            placement:
                DeferredRevenueBalanceSheetPlacement::IncludedInTradeAndAccruedCurrentLiabilities,
            target_deferred_revenue_to_revenue: dec!(5.01),
            expansion_adjustment_speed: dec!(0.50),
            contraction_unwind_speed: dec!(1),
        })
        .unwrap_err(),
        InvalidCorporateDynamicsParameters::OutOfRange("target_deferred_revenue_to_revenue")
    );
    assert_eq!(
        DeferredRevenueFloatPolicy::try_new(DeferredRevenueFloatPolicyInput {
            initial_deferred_revenue: usd_nn(dec!(10)),
            placement:
                DeferredRevenueBalanceSheetPlacement::IncludedInTradeAndAccruedCurrentLiabilities,
            target_deferred_revenue_to_revenue: dec!(0.30),
            expansion_adjustment_speed: dec!(1.01),
            contraction_unwind_speed: dec!(1),
        })
        .unwrap_err(),
        InvalidCorporateDynamicsParameters::OutOfUnitInterval("expansion_adjustment_speed")
    );

    let json = serde_json::to_string(&policy).unwrap();
    let decoded: DeferredRevenueFloatPolicy = serde_json::from_str(&json).unwrap();
    assert_eq!(decoded, policy);
    assert!(
        serde_json::from_str::<DeferredRevenueFloatPolicy>(&json.replace("\"0.3\"", "\"3e-1\""))
            .is_err()
    );
    assert!(
        serde_json::from_str::<DeferredRevenueFloatPolicy>(&json.replace('}', ",\"extra\":1}"))
            .is_err()
    );
}

#[test]
fn deferred_revenue_in_other_ncl_handles_large_float_and_excludes_lease_charges() {
    // Separate liabilities: trade_payables = 50, deferred_revenue = 120 (> 50!)
    // inside other_non_current_liabilities = 170 (50 leases + 120 deferred revenue).
    // Flat revenue (200) with target_payables=0.25 and target_deferred=0.60 produces
    // exact zero WC change (zero double-counting), and 10% lease rate charges ONLY
    // the 50 non-deferred lease liability (= 5, NOT 17!).
    let mut p_in = base_params_input();
    p_in.initial_revenue = usd_nn(dec!(200));
    p_in.initial_fixed_operating_costs = usd_nn(dec!(20));
    p_in.revenue_growth_drift = dec!(0);
    p_in.revenue_growth_volatility = dec!(0);
    p_in.target_receivables_to_revenue = dec!(0);
    p_in.target_inventories_to_revenue = dec!(0);
    p_in.target_payables_to_revenue = dec!(0.25);
    p_in.working_capital_adjustment_speed = dec!(1);
    p_in.depreciation_rate_on_ppe = dec!(0);

    let ext = CorporateDynamicsExtensions::try_new(CorporateDynamicsExtensionsInput {
        intangible_amortization_rate: dec!(0),
        lease_charge_rate_on_other_non_current_liabilities: dec!(0.10),
        buyback_policy: None,
    })
    .unwrap();
    let float_policy = DeferredRevenueFloatPolicy::try_new(DeferredRevenueFloatPolicyInput {
        initial_deferred_revenue: usd_nn(dec!(120)),
        placement: DeferredRevenueBalanceSheetPlacement::IncludedInOtherNonCurrentLiabilities,
        target_deferred_revenue_to_revenue: dec!(0.60),
        expansion_adjustment_speed: dec!(1),
        contraction_unwind_speed: dec!(1),
    })
    .unwrap();
    let model = CorporateDynamicsModel::with_extensions(
        CorporateDynamicsParameters::try_new(p_in).unwrap(),
        ext,
    )
    .try_with_deferred_revenue_float(float_policy)
    .unwrap();

    let state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("BIGFLOAT").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: usd_nn(dec!(100)),
        receivables: usd_nn(dec!(0)),
        inventories: usd_nn(dec!(0)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(dec!(200)),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(50)),
        short_term_debt: usd_nn(dec!(0)),
        long_term_debt: usd_nn(dec!(0)),
        other_non_current_liabilities: usd_nn(dec!(170)),
        prior_equity_claims: usd_nn(dec!(0)),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap();

    let out = model
        .rollout(
            cutoff(),
            state,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    let d0 = out.step_diagnostics()[0];
    assert_eq!(d0.lease_equivalent_charges(), usd_nn(dec!(5)));
    assert_eq!(d0.delta_deferred_revenue(), Money::zero(Currency::USD));
    assert_eq!(d0.ending_deferred_revenue(), usd_nn(dec!(120)));
    assert_eq!(
        d0.working_capital_cash_absorption(),
        Money::zero(Currency::USD)
    );
}

#[test]
fn deferred_revenue_zero_speed_short_circuits_mixed_scale_gap() {
    // Mixed-scale regression: 1e-28 opening deferred revenue inside
    // other_non_current_liabilities = 10 makes `10 - 1e-28` unrepresentable in
    // Decimal. Both disabled lease rate (0) and active lease rate (0.10 via
    // ExactRat) must succeed cleanly without false InexactBalance.
    let tiny = Decimal::from_str_exact("0.0000000000000000000000000001").unwrap();
    let zero_exp_policy = DeferredRevenueFloatPolicy::try_new(DeferredRevenueFloatPolicyInput {
        initial_deferred_revenue: usd_nn(tiny),
        placement: DeferredRevenueBalanceSheetPlacement::IncludedInOtherNonCurrentLiabilities,
        target_deferred_revenue_to_revenue: dec!(0.10),
        expansion_adjustment_speed: dec!(0),
        contraction_unwind_speed: dec!(1),
    })
    .unwrap();
    let mut z_in = base_params_input();
    z_in.initial_revenue = usd_nn(dec!(100));
    z_in.initial_fixed_operating_costs = usd_nn(dec!(20));
    z_in.revenue_growth_drift = dec!(0);
    z_in.revenue_growth_volatility = dec!(0);
    z_in.target_receivables_to_revenue = dec!(0);
    z_in.target_inventories_to_revenue = dec!(0);
    z_in.target_payables_to_revenue = dec!(0);
    z_in.working_capital_adjustment_speed = dec!(0);
    z_in.depreciation_rate_on_ppe = dec!(0);
    let params = CorporateDynamicsParameters::try_new(z_in).unwrap();

    let z_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("ZEROEXP").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: usd_nn(dec!(50)),
        receivables: usd_nn(dec!(0)),
        inventories: usd_nn(dec!(0)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(dec!(100)),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(1)),
        short_term_debt: usd_nn(dec!(0)),
        long_term_debt: usd_nn(dec!(0)),
        other_non_current_liabilities: usd_nn(dec!(10)),
        prior_equity_claims: usd_nn(dec!(0)),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap();

    let z_model = CorporateDynamicsModel::new(params)
        .try_with_deferred_revenue_float(zero_exp_policy)
        .unwrap();
    let z_out = z_model
        .rollout(
            cutoff(),
            z_state.clone(),
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(
        z_out.step_diagnostics()[0].delta_deferred_revenue(),
        Money::zero(Currency::USD)
    );
    assert_eq!(
        z_out.step_diagnostics()[0].lease_equivalent_charges(),
        usd_nn(dec!(0))
    );

    let active_lease_ext = CorporateDynamicsExtensions::try_new(CorporateDynamicsExtensionsInput {
        intangible_amortization_rate: dec!(0),
        lease_charge_rate_on_other_non_current_liabilities: dec!(0.10),
        buyback_policy: None,
    })
    .unwrap();
    let active_model = CorporateDynamicsModel::with_extensions(params, active_lease_ext)
        .try_with_deferred_revenue_float(zero_exp_policy)
        .unwrap();
    let active_out = active_model
        .rollout(
            cutoff(),
            z_state,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(
        active_out.step_diagnostics()[0].delta_deferred_revenue(),
        Money::zero(Currency::USD)
    );
    assert_eq!(
        active_out.step_diagnostics()[0].lease_equivalent_charges(),
        usd_nn(dec!(1))
    );
}

#[test]
fn market_saturation_fades_growth_drift_clamps_at_ceiling_and_validates_serde() {
    use crate::{MarketSaturationPolicy, MarketSaturationPolicyInput};

    let mut p_in = base_params_input();
    p_in.initial_revenue = usd_nn(dec!(100));
    p_in.initial_fixed_operating_costs = usd_nn(dec!(20));
    p_in.revenue_growth_drift = dec!(0.20);
    p_in.revenue_growth_volatility = dec!(0);
    p_in.variable_cost_volatility = dec!(0);
    let params = CorporateDynamicsParameters::try_new(p_in).unwrap();

    let sat = MarketSaturationPolicy::try_new(MarketSaturationPolicyInput {
        saturation_revenue_ceiling: usd_nn(dec!(200)),
        mature_revenue_growth_drift: dec!(0.02),
    })
    .unwrap();
    let model = CorporateDynamicsModel::new(params)
        .try_with_market_saturation(sat)
        .unwrap();
    assert_eq!(model.market_saturation(), Some(sat));

    let st = base_state(
        dec!(100),
        dec!(20),
        dec!(10),
        dec!(200),
        dec!(20),
        dec!(0),
        dec!(0),
        dec!(0),
    );
    let out = model
        .rollout(
            cutoff(),
            st.clone(),
            annual_periods(2025, 2),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    let d0 = out.step_diagnostics()[0];
    let d1 = out.step_diagnostics()[1];
    // Year 1: headroom = 1 - 100/200 = 0.50 -> drift = 0.02 + 0.18*0.50 = 0.11 -> rev = 111.
    assert_eq!(d0.effective_revenue_growth_drift(), dec!(0.11));
    assert_eq!(d0.realized_revenue_growth(), dec!(0.11));
    // Year 2: headroom = 1 - 111/200 = 0.445 -> drift = 0.02 + 0.18*0.445 = 0.1001.
    assert_eq!(d1.effective_revenue_growth_drift(), dec!(0.1001));
    assert_eq!(d1.realized_revenue_growth(), dec!(0.1001));

    // At or above ceiling (250 >= 200), effective drift locks at mature_revenue_growth_drift.
    let mut above_in = p_in;
    above_in.initial_revenue = usd_nn(dec!(250));
    let above_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(above_in).unwrap())
            .try_with_market_saturation(sat)
            .unwrap();
    let above_out = above_model
        .rollout(
            cutoff(),
            st,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(
        above_out.step_diagnostics()[0].effective_revenue_growth_drift(),
        dec!(0.02)
    );
}

#[test]
fn market_saturation_near_ceiling_preserves_exact_rational_fade() {
    use crate::{MarketSaturationPolicy, MarketSaturationPolicyInput};

    // Near-ceiling exact rational regression: 999,999,000 vs ceiling 1,000,000,000 with
    // base_drift = 0.1, mature = 0 -> exact drift = 1e-7 -> +100.00 revenue (not frozen at 0!).
    let mut near_in = base_params_input();
    near_in.initial_revenue = usd_nn(dec!(999999000));
    near_in.initial_fixed_operating_costs = usd_nn(dec!(0));
    near_in.revenue_growth_drift = dec!(0.1);
    near_in.revenue_growth_volatility = dec!(0);
    near_in.variable_cost_volatility = dec!(0);
    near_in.target_receivables_to_revenue = dec!(0);
    near_in.target_inventories_to_revenue = dec!(0);
    near_in.target_payables_to_revenue = dec!(0);
    near_in.working_capital_adjustment_speed = dec!(0);
    let near_sat = MarketSaturationPolicy::try_new(MarketSaturationPolicyInput {
        saturation_revenue_ceiling: usd_nn(dec!(1000000000)),
        mature_revenue_growth_drift: dec!(0),
    })
    .unwrap();
    let near_out =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(near_in).unwrap())
            .try_with_market_saturation(near_sat)
            .unwrap()
            .rollout(
                cutoff(),
                base_state(
                    dec!(100000000),
                    dec!(0),
                    dec!(0),
                    dec!(100000000),
                    dec!(0),
                    dec!(0),
                    dec!(0),
                    dec!(0),
                ),
                annual_periods(2025, 1),
                &mut ConstantSampler(0.5),
            )
            .unwrap();
    assert_eq!(
        near_out.step_diagnostics()[0].effective_revenue_growth_drift(),
        dec!(0.0000001)
    );
    assert_eq!(
        near_out.trajectory().transitions()[0]
            .proposal()
            .revenue
            .amount(),
        dec!(999999100)
    );
}

#[test]
fn market_saturation_validates_bounds_currency_and_serde() {
    use crate::{MarketSaturationPolicy, MarketSaturationPolicyInput};

    let params = CorporateDynamicsParameters::try_new(base_params_input()).unwrap();
    let sat = MarketSaturationPolicy::try_new(MarketSaturationPolicyInput {
        saturation_revenue_ceiling: usd_nn(dec!(200)),
        mature_revenue_growth_drift: dec!(0.02),
    })
    .unwrap();
    assert_eq!(
        MarketSaturationPolicy::try_new(MarketSaturationPolicyInput {
            saturation_revenue_ceiling: usd_nn(dec!(0)),
            mature_revenue_growth_drift: dec!(0.02),
        }),
        Err(InvalidCorporateDynamicsParameters::OutOfRange(
            "saturation_revenue_ceiling"
        ))
    );
    assert_eq!(
        MarketSaturationPolicy::try_new(MarketSaturationPolicyInput {
            saturation_revenue_ceiling: usd_nn(dec!(200)),
            mature_revenue_growth_drift: dec!(0.60),
        }),
        Err(InvalidCorporateDynamicsParameters::OutOfRange(
            "mature_revenue_growth_drift"
        ))
    );
    let eur_sat = MarketSaturationPolicy::try_new(MarketSaturationPolicyInput {
        saturation_revenue_ceiling: NonNegativeMoney::new(dec!(200), Currency::EUR).unwrap(),
        mature_revenue_growth_drift: dec!(0.02),
    })
    .unwrap();
    assert_eq!(
        CorporateDynamicsModel::new(params).try_with_market_saturation(eur_sat),
        Err(InvalidCorporateDynamicsParameters::CurrencyMismatch {
            expected: Currency::USD,
            actual: Currency::EUR,
        })
    );
    let json = serde_json::to_string(&sat).unwrap();
    assert_eq!(
        serde_json::from_str::<MarketSaturationPolicy>(&json).unwrap(),
        sat
    );
    let mut lossy: serde_json::Value = serde_json::from_str(&json).unwrap();
    lossy["mature_revenue_growth_drift"] = serde_json::json!("0.02000000000000000000000000001");
    assert!(serde_json::from_value::<MarketSaturationPolicy>(lossy).is_err());
}

struct TwoStepRegimeSampler(usize);
impl DeterministicUnitSampler for TwoStepRegimeSampler {
    fn next_unit(&mut self) -> f64 {
        let idx = self.0;
        self.0 += 1;
        // Period 1 regime draw (idx 0): 0.2 < 0.6 -> stays Expansion (+20%).
        // Period 2 regime draw (idx 7): 0.9 >= 0.6 -> switches to Recession (0% growth).
        if idx == 7 { 0.9 } else { 0.2 }
    }
}

#[test]
fn customer_acquisition_opex_expenses_growth_with_tax_shield_and_releases_margin_at_maturity() {
    use crate::{CustomerAcquisitionOpexPolicy, CustomerAcquisitionOpexPolicyInput};

    let mut p_in = base_params_input();
    p_in.initial_revenue = usd_nn(dec!(100));
    p_in.initial_fixed_operating_costs = usd_nn(dec!(20));
    p_in.initial_variable_cost_ratio = dec!(0.50);
    p_in.equilibrium_variable_cost_ratio = dec!(0.50);
    p_in.fixed_cost_upward_scaling = dec!(0);
    p_in.revenue_growth_drift = dec!(0.20);
    p_in.revenue_growth_volatility = dec!(0);
    p_in.variable_cost_volatility = dec!(0);
    p_in.depreciation_rate_on_ppe = dec!(0);
    p_in.maintenance_capex_to_depreciation = dec!(0);
    p_in.growth_capex_to_revenue_increment = dec!(0);
    p_in.working_capital_adjustment_speed = dec!(0);
    p_in.base_debt_interest_rate = dec!(0);
    p_in.initial_nol_carryforward = usd_nn(dec!(0));
    p_in.statutory_tax_rate = StatutoryTaxRate::try_new(dec!(0.25)).unwrap();
    p_in.macro_regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Expansion,
        p_stay_expansion: dec!(0.60),
        p_stay_recession: dec!(1),
        recession_revenue_growth_shift: dec!(-0.20),
        recession_variable_cost_ratio_shift: dec!(0),
        recession_credit_spread_addon: dec!(0),
        allow_debt_refinancing_in_recession: true,
    })
    .unwrap();
    let params = CorporateDynamicsParameters::try_new(p_in).unwrap();

    let acq = CustomerAcquisitionOpexPolicy::try_new(CustomerAcquisitionOpexPolicyInput {
        growth_acquisition_opex_to_revenue_increment: dec!(0.50),
    })
    .unwrap();
    let no_acq_model = CorporateDynamicsModel::new(params);
    let acq_model = CorporateDynamicsModel::new(params).with_customer_acquisition_opex(acq);
    assert_eq!(acq_model.customer_acquisition_opex(), Some(acq));

    let st = base_state(
        dec!(100),
        dec!(0),
        dec!(0),
        dec!(200),
        dec!(0),
        dec!(0),
        dec!(0),
        dec!(0),
    );
    let out_base = no_acq_model
        .rollout(
            cutoff(),
            st.clone(),
            annual_periods(2025, 2),
            &mut TwoStepRegimeSampler(0),
        )
        .unwrap();
    let out_acq = acq_model
        .rollout(
            cutoff(),
            st,
            annual_periods(2025, 2),
            &mut TwoStepRegimeSampler(0),
        )
        .unwrap();

    let b0 = &out_base.trajectory().transitions()[0];
    let a = out_acq.trajectory().transitions();
    let d = out_acq.step_diagnostics();

    // Year 1: Rev 120, acq_opex = 10 -> EBIT 30 vs 40, tax 7.50 vs 10.00 (2.50 tax shield!).
    assert_eq!(d[0].growth_customer_acquisition_opex(), usd_nn(dec!(10)));
    assert_eq!(b0.recurring_ebit().amount(), dec!(40));
    assert_eq!(a[0].recurring_ebit().amount(), dec!(30));
    assert_eq!(b0.proposal().income_tax_expense.amount(), dec!(10));
    assert_eq!(a[0].proposal().income_tax_expense.amount(), dec!(7.5));

    // Year 2 (same continuous trajectory): Rev flat at 120 -> acq_opex drops to 0, EBIT rebounds to 40!
    assert_eq!(a[1].proposal().revenue.amount(), dec!(120));
    assert_eq!(d[1].growth_customer_acquisition_opex(), usd_nn(dec!(0)));
    assert_eq!(a[1].recurring_ebit().amount(), dec!(40));
}

#[test]
fn customer_acquisition_opex_validates_bounds_and_serde() {
    use crate::{CustomerAcquisitionOpexPolicy, CustomerAcquisitionOpexPolicyInput};

    let acq = CustomerAcquisitionOpexPolicy::try_new(CustomerAcquisitionOpexPolicyInput {
        growth_acquisition_opex_to_revenue_increment: dec!(0.50),
    })
    .unwrap();

    for bad in [dec!(-0.01), dec!(5.01)] {
        assert_eq!(
            CustomerAcquisitionOpexPolicy::try_new(CustomerAcquisitionOpexPolicyInput {
                growth_acquisition_opex_to_revenue_increment: bad,
            }),
            Err(InvalidCorporateDynamicsParameters::OutOfRange(
                "growth_acquisition_opex_to_revenue_increment"
            ))
        );
    }
    let json = serde_json::to_string(&acq).unwrap();
    assert_eq!(
        serde_json::from_str::<CustomerAcquisitionOpexPolicy>(&json).unwrap(),
        acq
    );
}
