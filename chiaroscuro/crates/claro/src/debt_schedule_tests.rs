use rust_decimal::Decimal;
use scuro::{
    Basis, CivilDate, Currency, DebtMaturityLadder, DebtRateType, DebtSeniority, DebtTranche,
    DebtTrancheLabel, FirmId, FiscalPeriod, KnowledgeTime, Month, NonNegativeMoney,
    OutstandingShares, RealizationFactor, ShareQuantity, StatutoryTaxRate,
};

use super::*;
use crate::{
    CorporateDynamicsError, CorporateDynamicsModel, CorporateDynamicsParameters,
    CorporateDynamicsParametersInput, DeterministicUnitSampler, FirmFundamentalState,
    FirmFundamentalStateInput, InvalidCorporateDynamicsParameters, MacroCreditRegime,
    MacroRegimeSpec, MacroRegimeSpecInput, RolloutError, TrajectoryStatus,
};

macro_rules! dec {
    ($lit:expr) => {
        Decimal::from_str_exact(&stringify!($lit).replace(' ', "")).expect("valid decimal")
    };
}

struct ConstantSampler(f64);
impl DeterministicUnitSampler for ConstantSampler {
    fn next_unit(&mut self) -> f64 {
        self.0
    }
}

fn usd_nn(amount: Decimal) -> NonNegativeMoney {
    NonNegativeMoney::new(amount, Currency::USD).unwrap()
}

fn date(y: u16, m: u8, d: u8) -> CivilDate {
    CivilDate::new(y, Month::new(m).unwrap(), d).unwrap()
}

fn cutoff() -> KnowledgeTime {
    "2025-03-01T00:00:00Z".parse().unwrap()
}

fn annual_periods(start_year: u16, count: u16) -> Vec<FiscalPeriod> {
    (0..count)
        .map(|off| {
            let y = start_year + off;
            FiscalPeriod::new(date(y, 1, 1), date(y, 12, 31), Month::DECEMBER).unwrap()
        })
        .collect()
}

fn tranche(
    label: &str,
    principal: Decimal,
    maturity_date: CivilDate,
    rate_type: DebtRateType,
) -> DebtTranche {
    DebtTranche::try_new(
        DebtTrancheLabel::try_new(label).unwrap(),
        usd_nn(principal),
        maturity_date,
        DebtSeniority::SeniorUnsecured,
        rate_type,
    )
    .unwrap()
}

fn flat_params(cash_sweep: Decimal) -> CorporateDynamicsParametersInput {
    CorporateDynamicsParametersInput {
        initial_revenue: usd_nn(dec!(100)),
        initial_fixed_operating_costs: usd_nn(dec!(20)), // Rev 100 - Var 50 - Fixed 20 -> EBIT 30
        initial_nol_carryforward: usd_nn(dec!(1000)),
        initial_preferred_arrears: usd_nn(dec!(0)),
        revenue_growth_drift: dec!(0),
        revenue_growth_volatility: dec!(0),
        initial_variable_cost_ratio: dec!(0.50),
        equilibrium_variable_cost_ratio: dec!(0.50),
        variable_cost_reversion_speed: dec!(0),
        variable_cost_volatility: dec!(0),
        fixed_cost_upward_scaling: dec!(0),
        fixed_cost_downward_stickiness: dec!(0),
        target_receivables_to_revenue: dec!(0),
        target_inventories_to_revenue: dec!(0),
        target_payables_to_revenue: dec!(0),
        working_capital_adjustment_speed: dec!(0),
        depreciation_rate_on_ppe: dec!(0),
        maintenance_capex_to_depreciation: dec!(0),
        growth_capex_to_revenue_increment: dec!(0),
        base_debt_interest_rate: dec!(0.99), // Superseded by schedule.
        distress_interest_coverage_threshold: dec!(2),
        distress_credit_spread_addon: dec!(0.05),
        annual_lt_debt_maturity_fraction: dec!(0.99), // Superseded by schedule.
        short_term_debt_paydown_fraction: dec!(0.99), // Superseded by schedule.
        allow_debt_refinancing_when_distressed: true,
        statutory_tax_rate: StatutoryTaxRate::try_new(dec!(0.25)).unwrap(),
        nol_utilization_cap: RealizationFactor::ONE,
        target_operating_cash_to_revenue: dec!(0),
        excess_cash_debt_sweep_fraction: cash_sweep,
        preferred_dividend_rate: dec!(0),
        common_dividend_payout_ratio: dec!(0),
        macro_regime: MacroRegimeSpec::try_new(MacroRegimeSpecInput {
            initial_regime: MacroCreditRegime::Expansion,
            p_stay_expansion: dec!(1),
            p_stay_recession: dec!(1),
            recession_revenue_growth_shift: dec!(0),
            recession_variable_cost_ratio_shift: dec!(0),
            recession_credit_spread_addon: dec!(0.02),
            allow_debt_refinancing_in_recession: true,
        })
        .unwrap(),
    }
}

fn state_with_debt(cash: Decimal, short_debt: Decimal, long_debt: Decimal) -> FirmFundamentalState {
    FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("LADDERCO").unwrap(),
        as_of: date(2024, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: usd_nn(cash),
        receivables: usd_nn(dec!(0)),
        inventories: usd_nn(dec!(0)),
        other_current_assets: usd_nn(dec!(0)),
        net_fixed_assets: usd_nn(dec!(500)),
        intangible_assets: usd_nn(dec!(0)),
        trade_and_accrued_current_liabilities: usd_nn(dec!(0)),
        short_term_debt: usd_nn(short_debt),
        long_term_debt: usd_nn(long_debt),
        other_non_current_liabilities: usd_nn(dec!(0)),
        prior_equity_claims: usd_nn(dec!(0)),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap()),
    })
    .unwrap()
}

#[test]
fn cpltd_reclassification_and_persistent_refinancing_coupon_reset_articulate_zero_plug() {
    // 200 bond maturing 2026-12-31 at 4% fixed (starts as LT debt at 2024-12-31).
    let ladder = DebtMaturityLadder::try_new(
        date(2024, 12, 31),
        Currency::USD,
        vec![tranche(
            "2026 Senior Notes",
            dec!(200),
            date(2026, 12, 31),
            DebtRateType::try_fixed(dec!(0.04)).unwrap(),
        )],
    )
    .unwrap();
    let schedule = DebtRolloverSchedule::try_new(DebtRolloverScheduleInput {
        ladder,
        expansion_benchmark_rate: dec!(0.05),
        recession_benchmark_rate: dec!(0.07),
        refinancing_spread: dec!(0.03),
        rollover_tenor_years: 5,
    })
    .unwrap();
    let model = CorporateDynamicsModel::new(
        CorporateDynamicsParameters::try_new(flat_params(dec!(0))).unwrap(),
    )
    .try_with_debt_schedule(schedule)
    .unwrap();

    let opening = state_with_debt(dec!(50), dec!(0), dec!(200));
    let out = model
        .rollout(
            cutoff(),
            opening.clone(),
            annual_periods(2025, 3),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    let transitions = out.trajectory().transitions();
    let diags = out.step_diagnostics();

    // Year 1 (2025): bond still 4% -> interest=8, maturing=0, reclassified to ST debt at 2025-12-31!
    assert_eq!(diags[0].effective_interest_rate(), dec!(0.04));
    assert_eq!(diags[0].maturing_debt_principal(), usd_nn(dec!(0)));
    assert_eq!(diags[0].refinanced_debt_principal(), usd_nn(dec!(0)));
    assert_eq!(transitions[0].ending().short_term_debt(), usd_nn(dec!(200)));
    assert_eq!(transitions[0].ending().long_term_debt(), usd_nn(dec!(0)));
    // Zero phantom cash flow: cash = 50 + (30 EBIT - 8 interest) = 72!
    assert_eq!(transitions[0].ending().cash_assets(), usd_nn(dec!(72)));

    // Year 2 (2026): bond matures -> pays 4% (=8) for 2026, refinances 200 into 2031 at 5%+3%=8%!
    assert_eq!(diags[1].effective_interest_rate(), dec!(0.04));
    assert_eq!(diags[1].maturing_debt_principal(), usd_nn(dec!(200)));
    assert_eq!(diags[1].refinanced_debt_principal(), usd_nn(dec!(200)));
    assert_eq!(transitions[1].ending().short_term_debt(), usd_nn(dec!(0)));
    assert_eq!(transitions[1].ending().long_term_debt(), usd_nn(dec!(200)));
    assert_eq!(transitions[1].ending().cash_assets(), usd_nn(dec!(94)));

    // Year 3 (2027): persistent 8% reset coupon -> interest doubles to 16!
    assert_eq!(diags[2].effective_interest_rate(), dec!(0.08));
    assert_eq!(diags[2].maturing_debt_principal(), usd_nn(dec!(0)));
    assert_eq!(transitions[2].ending().cash_assets(), usd_nn(dec!(108)));

    // Prefix invariance: 1-year rollout matches Year 1 of 3-year rollout identically.
    let one_yr = model
        .rollout(
            cutoff(),
            opening,
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(one_yr.trajectory().transitions()[0], transitions[0]);
    assert_eq!(one_yr.step_diagnostics()[0], diags[0]);
}

#[test]
fn fixed_vs_floating_regime_repricing_and_rate_floor_hold() {
    // 100 fixed @ 4% + 100 floating @ (benchmark + 2%, floor 5%).
    let ladder = DebtMaturityLadder::try_new(
        date(2024, 12, 31),
        Currency::USD,
        vec![
            tranche(
                "Fixed Notes",
                dec!(100),
                date(2028, 12, 31),
                DebtRateType::try_fixed(dec!(0.04)).unwrap(),
            ),
            tranche(
                "Floating Term Loan",
                dec!(100),
                date(2028, 12, 31),
                DebtRateType::try_floating(dec!(0.02), dec!(0.05)).unwrap(),
            ),
        ],
    )
    .unwrap();
    let schedule = DebtRolloverSchedule::try_new(DebtRolloverScheduleInput {
        ladder,
        expansion_benchmark_rate: dec!(0.02), // 2%+2%=4% < 5% floor -> floating = 5%!
        recession_benchmark_rate: dec!(0.06), // 6%+2%=8% > 5% floor -> floating = 8%!
        refinancing_spread: dec!(0.03),
        rollover_tenor_years: 5,
    })
    .unwrap();

    // Expansion: fixed 4% (4) + floating floor 5% (5) = 9 / 200 = 4.5%.
    let exp_model = CorporateDynamicsModel::new(
        CorporateDynamicsParameters::try_new(flat_params(dec!(0))).unwrap(),
    )
    .try_with_debt_schedule(schedule.clone())
    .unwrap();
    let exp_out = exp_model
        .rollout(
            cutoff(),
            state_with_debt(dec!(50), dec!(0), dec!(200)),
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(
        exp_out.step_diagnostics()[0].effective_interest_rate(),
        dec!(0.045)
    );
    assert_eq!(
        exp_out.trajectory().transitions()[0].ending().cash_assets(),
        usd_nn(dec!(71)) // 50 + 30 EBIT - 9 interest
    );

    // Recession: fixed stays 4% (4) + floating jumps to 8% (8) = 12 / 200 = 6.0%.
    let mut rec_in = flat_params(dec!(0));
    rec_in.macro_regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Recession,
        p_stay_expansion: dec!(1),
        p_stay_recession: dec!(1),
        recession_revenue_growth_shift: dec!(0),
        recession_variable_cost_ratio_shift: dec!(0),
        recession_credit_spread_addon: dec!(0.02),
        allow_debt_refinancing_in_recession: true,
    })
    .unwrap();
    let rec_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(rec_in).unwrap())
            .try_with_debt_schedule(schedule)
            .unwrap();
    let rec_out = rec_model
        .rollout(
            cutoff(),
            state_with_debt(dec!(50), dec!(0), dec!(200)),
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(
        rec_out.step_diagnostics()[0].effective_interest_rate(),
        dec!(0.06)
    );
    assert_eq!(
        rec_out.trajectory().transitions()[0].ending().cash_assets(),
        usd_nn(dec!(68)) // 50 + 30 EBIT - 12 interest
    );
}

#[test]
fn excess_cash_sweep_retires_nearest_maturity_highest_coupon_first_before_refinancing() {
    // 2025-12-31 maturing: 100 @ 5% and 100 @ 9%; 2028-12-31 non-maturing: 200 @ 12%.
    // Total opening interest = 5 + 9 + 24 = 38.
    // Opening cash = 158, EBIT = 30 -> cash_before_dist = 158 + 30 - 38 = 150.
    // With 100% sweep & 0 target cash: 150 sweeps 100 of 2025 @ 9% FIRST, then 50 of 2025 @ 5%,
    // refinancing ONLY the remaining 50 into 2030 at 6% (= 4% bench + 2% spread)!
    let ladder = DebtMaturityLadder::try_new(
        date(2024, 12, 31),
        Currency::USD,
        vec![
            tranche(
                "2025 Low Coupon",
                dec!(100),
                date(2025, 12, 31),
                DebtRateType::try_fixed(dec!(0.05)).unwrap(),
            ),
            tranche(
                "2025 High Coupon",
                dec!(100),
                date(2025, 12, 31),
                DebtRateType::try_fixed(dec!(0.09)).unwrap(),
            ),
            tranche(
                "2028 Long Bond",
                dec!(200),
                date(2028, 12, 31),
                DebtRateType::try_fixed(dec!(0.12)).unwrap(),
            ),
        ],
    )
    .unwrap();
    let schedule = DebtRolloverSchedule::try_new(DebtRolloverScheduleInput {
        ladder,
        expansion_benchmark_rate: dec!(0.04),
        recession_benchmark_rate: dec!(0.04),
        refinancing_spread: dec!(0.02),
        rollover_tenor_years: 5,
    })
    .unwrap();
    let mut p_in = flat_params(dec!(1));
    p_in.distress_interest_coverage_threshold = dec!(0); // disable distress addon for clean coupon check
    let model = CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(p_in).unwrap())
        .try_with_debt_schedule(schedule)
        .unwrap();

    let out = model
        .rollout(
            cutoff(),
            state_with_debt(dec!(158), dec!(200), dec!(200)),
            annual_periods(2025, 2),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    let d0 = out.step_diagnostics()[0];
    assert_eq!(d0.maturing_debt_principal(), usd_nn(dec!(200)));
    assert_eq!(d0.excess_cash_debt_sweep(), usd_nn(dec!(150)));
    assert_eq!(d0.refinanced_debt_principal(), usd_nn(dec!(50)));
    assert_eq!(
        out.trajectory().transitions()[0].ending().short_term_debt(),
        usd_nn(dec!(0))
    );
    assert_eq!(
        out.trajectory().transitions()[0].ending().long_term_debt(),
        usd_nn(dec!(250)) // 200 @ 12% + 50 @ 6%
    );

    // Year 2 weighted average coupon verifies exact remaining book: (200*12% + 50*6%) / 250 = 27 / 250 = 10.8%!
    assert_eq!(
        out.step_diagnostics()[1].effective_interest_rate(),
        dec!(0.108)
    );
}

#[test]
fn lumpy_maturity_wall_triggers_insolvency_when_refinancing_gate_is_closed() {
    let ladder = DebtMaturityLadder::try_new(
        date(2024, 12, 31),
        Currency::USD,
        vec![tranche(
            "2026 Bullet Wall",
            dec!(300),
            date(2026, 12, 31),
            DebtRateType::try_fixed(dec!(0.05)).unwrap(),
        )],
    )
    .unwrap();
    let schedule = DebtRolloverSchedule::try_new(DebtRolloverScheduleInput {
        ladder,
        expansion_benchmark_rate: dec!(0.04),
        recession_benchmark_rate: dec!(0.06),
        refinancing_spread: dec!(0.03),
        rollover_tenor_years: 5,
    })
    .unwrap();
    let mut p_in = flat_params(dec!(0));
    p_in.macro_regime = MacroRegimeSpec::try_new(MacroRegimeSpecInput {
        initial_regime: MacroCreditRegime::Recession,
        p_stay_expansion: dec!(1),
        p_stay_recession: dec!(1),
        recession_revenue_growth_shift: dec!(0),
        recession_variable_cost_ratio_shift: dec!(0),
        recession_credit_spread_addon: dec!(0.02),
        allow_debt_refinancing_in_recession: false,
    })
    .unwrap();
    let model = CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(p_in).unwrap())
        .try_with_debt_schedule(schedule)
        .unwrap();

    let out = model
        .rollout(
            cutoff(),
            state_with_debt(dec!(50), dec!(0), dec!(300)),
            annual_periods(2025, 3),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    // Year 1 (2025) passes cleanly: maturing = 0, refinancing_blocked = false.
    assert!(!out.step_diagnostics()[0].refinancing_blocked());
    // Year 2 (2026) hits the 300 bullet wall in recession -> blocked -> liquidity insolvency!
    assert!(out.step_diagnostics()[1].refinancing_blocked());
    assert_eq!(
        out.step_diagnostics()[1].mandatory_debt_paydown(),
        usd_nn(dec!(300))
    );
    assert_eq!(
        out.step_diagnostics()[1].refinanced_debt_principal(),
        usd_nn(dec!(0))
    );
    assert!(matches!(
        out.trajectory().status(),
        TrajectoryStatus::LiquidityInsolvency { .. }
    ));
    assert_eq!(out.trajectory().transitions().len(), 1);
}

#[test]
fn validation_leap_year_tenor_and_bounded_serde_enforce_contracts() {
    // Feb 29 + 1 year clamps cleanly to Feb 28.
    assert_eq!(
        add_calendar_years(date(2024, 2, 29), 1),
        Some(date(2025, 2, 28))
    );
    assert_eq!(
        add_calendar_years(date(2024, 2, 29), 4),
        Some(date(2028, 2, 29))
    );

    let ladder = DebtMaturityLadder::try_new(
        date(2024, 12, 31),
        Currency::USD,
        vec![tranche(
            "2026 Notes",
            dec!(100),
            date(2026, 12, 31),
            DebtRateType::try_fixed(dec!(0.05)).unwrap(),
        )],
    )
    .unwrap();
    let sched = DebtRolloverSchedule::try_new(DebtRolloverScheduleInput {
        ladder: ladder.clone(),
        expansion_benchmark_rate: dec!(0.04),
        recession_benchmark_rate: dec!(0.06),
        refinancing_spread: dec!(0.02),
        rollover_tenor_years: 5,
    })
    .unwrap();

    // Invalid tenor bounds fail closed.
    for bad_tenor in [0, 31] {
        assert_eq!(
            DebtRolloverSchedule::try_new(DebtRolloverScheduleInput {
                ladder: ladder.clone(),
                expansion_benchmark_rate: dec!(0.04),
                recession_benchmark_rate: dec!(0.06),
                refinancing_spread: dec!(0.02),
                rollover_tenor_years: bad_tenor,
            })
            .unwrap_err(),
            InvalidCorporateDynamicsParameters::OutOfRange("rollover_tenor_years")
        );
    }

    // Mismatched opening principal partition (ladder says 0 ST / 100 LT, state says 50 ST / 50 LT) fails closed.
    let model = CorporateDynamicsModel::new(
        CorporateDynamicsParameters::try_new(flat_params(dec!(0))).unwrap(),
    )
    .try_with_debt_schedule(sched.clone())
    .unwrap();
    assert!(matches!(
        model.rollout(
            cutoff(),
            state_with_debt(dec!(50), dec!(50), dec!(50)),
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        ),
        Err(RolloutError::Model(
            CorporateDynamicsError::DebtSchedulePrincipalMismatch
        ))
    ));

    // Serde round-trip and strict bounded-decimal / deny_unknown_fields checks.
    let json = serde_json::to_string(&sched).unwrap();
    let decoded: DebtRolloverSchedule = serde_json::from_str(&json).unwrap();
    assert_eq!(decoded, sched);
    assert!(
        serde_json::from_str::<DebtRolloverSchedule>(&json.replace("\"0.04\"", "\"4e-2\""))
            .is_err()
    );
    let huge = format!("\"0.{}\"", "0".repeat(70));
    assert!(
        serde_json::from_str::<DebtRolloverSchedule>(&json.replace("\"0.04\"", &huge)).is_err()
    );
    assert!(
        serde_json::from_str::<DebtRolloverSchedule>(&json.replace('}', ",\"extra\":1}")).is_err()
    );
}

fn default_schedule(ladder: DebtMaturityLadder) -> DebtRolloverSchedule {
    DebtRolloverSchedule::try_new(DebtRolloverScheduleInput {
        ladder,
        expansion_benchmark_rate: dec!(0.04),
        recession_benchmark_rate: dec!(0.06),
        refinancing_spread: dec!(0.02),
        rollover_tenor_years: 5,
    })
    .unwrap()
}

#[test]
fn debt_schedule_rejects_currency_or_date_mismatch_and_runs_isolated_ensembles() {
    let eur_ladder = DebtMaturityLadder::try_new(
        date(2024, 12, 31),
        Currency::EUR,
        vec![
            DebtTranche::try_new(
                DebtTrancheLabel::try_new("EUR Notes").unwrap(),
                NonNegativeMoney::new(dec!(100), Currency::EUR).unwrap(),
                date(2026, 12, 31),
                DebtSeniority::SeniorUnsecured,
                DebtRateType::try_fixed(dec!(0.05)).unwrap(),
            )
            .unwrap(),
        ],
    )
    .unwrap();
    assert_eq!(
        CorporateDynamicsModel::new(
            CorporateDynamicsParameters::try_new(flat_params(dec!(0))).unwrap(),
        )
        .try_with_debt_schedule(default_schedule(eur_ladder))
        .unwrap_err(),
        InvalidCorporateDynamicsParameters::CurrencyMismatch {
            expected: Currency::USD,
            actual: Currency::EUR,
        }
    );

    let wrong_date_ladder = DebtMaturityLadder::try_new(
        date(2024, 6, 30),
        Currency::USD,
        vec![tranche(
            "2026 Notes",
            dec!(100),
            date(2026, 12, 31),
            DebtRateType::try_fixed(dec!(0.05)).unwrap(),
        )],
    )
    .unwrap();
    let wrong_date_model = CorporateDynamicsModel::new(
        CorporateDynamicsParameters::try_new(flat_params(dec!(0))).unwrap(),
    )
    .try_with_debt_schedule(default_schedule(wrong_date_ladder))
    .unwrap();
    assert!(matches!(
        wrong_date_model.rollout(
            cutoff(),
            state_with_debt(dec!(50), dec!(0), dec!(100)),
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        ),
        Err(RolloutError::Model(
            CorporateDynamicsError::DebtScheduleDateMismatch { .. }
        ))
    ));

    let ladder = DebtMaturityLadder::try_new(
        date(2024, 12, 31),
        Currency::USD,
        vec![tranche(
            "2026 Notes",
            dec!(100),
            date(2026, 12, 31),
            DebtRateType::try_fixed(dec!(0.05)).unwrap(),
        )],
    )
    .unwrap();
    let model = CorporateDynamicsModel::new(
        CorporateDynamicsParameters::try_new(flat_params(dec!(0))).unwrap(),
    )
    .try_with_debt_schedule(default_schedule(ladder))
    .unwrap();
    let ensemble = model
        .rollout_ensemble(
            cutoff(),
            &state_with_debt(dec!(50), dec!(0), dec!(100)),
            &annual_periods(2025, 3),
            42,
            4,
        )
        .unwrap();
    assert_eq!(ensemble.trajectory_ensemble().trajectories().len(), 4);
}

#[test]
fn highest_coupon_first_sweep_retires_more_expensive_same_maturity_non_maturing_tranche() {
    // Two non-maturing tranches sharing identical 2028-12-31 maturity: 100 @ 4% and 100 @ 12%.
    // Year 1 interest = 4 + 12 = 16; opening cash = 86, EBIT = 30 -> excess cash = 86 + 30 - 16 = 100.
    // Partial sweep of 100 MUST retire the 12% tranche first, leaving ONLY 100 @ 4% in Year 2.
    let ladder = DebtMaturityLadder::try_new(
        date(2024, 12, 31),
        Currency::USD,
        vec![
            tranche(
                "2028 Low Coupon",
                dec!(100),
                date(2028, 12, 31),
                DebtRateType::try_fixed(dec!(0.04)).unwrap(),
            ),
            tranche(
                "2028 High Coupon",
                dec!(100),
                date(2028, 12, 31),
                DebtRateType::try_fixed(dec!(0.12)).unwrap(),
            ),
        ],
    )
    .unwrap();
    let mut p_in = flat_params(dec!(1));
    p_in.distress_interest_coverage_threshold = dec!(0);
    let model = CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(p_in).unwrap())
        .try_with_debt_schedule(default_schedule(ladder))
        .unwrap();

    let out = model
        .rollout(
            cutoff(),
            state_with_debt(dec!(86), dec!(0), dec!(200)),
            annual_periods(2025, 2),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(
        out.step_diagnostics()[0].excess_cash_debt_sweep(),
        usd_nn(dec!(100))
    );
    assert_eq!(
        out.trajectory().transitions()[0].ending().long_term_debt(),
        usd_nn(dec!(100))
    );
    // Uniquely verifies 12% was retired and 4% remains (reversing comparator would yield 0.12).
    assert_eq!(
        out.step_diagnostics()[1].effective_interest_rate(),
        dec!(0.04)
    );
}

#[test]
fn mixed_scale_full_and_partial_sweeps_succeed_without_false_inexact_balance() {
    let tiny = Decimal::from_str_exact("0.0000000000000000000000000001").unwrap();
    let complement = Decimal::from(5) - tiny;

    // 1) Full repayment: budget=10 vs tranches [1e-28, 5 - 1e-28] -> total sweep = 5, ending cash = 5.
    let full_ladder = DebtMaturityLadder::try_new(
        date(2024, 12, 31),
        Currency::USD,
        vec![
            tranche(
                "Tiny Tranche",
                tiny,
                date(2027, 12, 31),
                DebtRateType::try_fixed(dec!(0)).unwrap(),
            ),
            tranche(
                "Complement Tranche",
                complement,
                date(2028, 12, 31),
                DebtRateType::try_fixed(dec!(0)).unwrap(),
            ),
        ],
    )
    .unwrap();
    let mut p_in = flat_params(dec!(1));
    p_in.initial_revenue = usd_nn(dec!(0));
    p_in.initial_fixed_operating_costs = usd_nn(dec!(0));
    p_in.distress_interest_coverage_threshold = dec!(0);
    let full_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(p_in).unwrap())
            .try_with_debt_schedule(default_schedule(full_ladder))
            .unwrap();
    let full_out = full_model
        .rollout(
            cutoff(),
            state_with_debt(dec!(10), dec!(0), dec!(5)),
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(
        full_out.step_diagnostics()[0].excess_cash_debt_sweep(),
        usd_nn(dec!(5))
    );
    assert_eq!(
        full_out.trajectory().transitions()[0]
            .ending()
            .long_term_debt(),
        usd_nn(dec!(0))
    );
    assert_eq!(
        full_out.trajectory().transitions()[0]
            .ending()
            .cash_assets(),
        usd_nn(dec!(5))
    );

    // 2) Partial repayment: budget=10 vs tranches [1e-28, 5 - 1e-28, 100] -> sweep=10, ending LT debt=95.
    let partial_ladder = DebtMaturityLadder::try_new(
        date(2024, 12, 31),
        Currency::USD,
        vec![
            tranche(
                "Tiny Tranche",
                tiny,
                date(2027, 12, 31),
                DebtRateType::try_fixed(dec!(0)).unwrap(),
            ),
            tranche(
                "Complement Tranche",
                complement,
                date(2028, 12, 31),
                DebtRateType::try_fixed(dec!(0)).unwrap(),
            ),
            tranche(
                "Long Tranche",
                dec!(100),
                date(2029, 12, 31),
                DebtRateType::try_fixed(dec!(0)).unwrap(),
            ),
        ],
    )
    .unwrap();
    let partial_model =
        CorporateDynamicsModel::new(CorporateDynamicsParameters::try_new(p_in).unwrap())
            .try_with_debt_schedule(default_schedule(partial_ladder))
            .unwrap();
    let partial_out = partial_model
        .rollout(
            cutoff(),
            state_with_debt(dec!(10), dec!(0), dec!(105)),
            annual_periods(2025, 1),
            &mut ConstantSampler(0.5),
        )
        .unwrap();
    assert_eq!(
        partial_out.step_diagnostics()[0].excess_cash_debt_sweep(),
        usd_nn(dec!(10))
    );
    assert_eq!(
        partial_out.trajectory().transitions()[0]
            .ending()
            .long_term_debt(),
        usd_nn(dec!(95))
    );
}

#[test]
fn past_due_or_same_day_opening_tranches_fail_closed_at_schedule_construction() {
    for bad_maturity in [date(2024, 6, 30), date(2024, 12, 31)] {
        let ladder = DebtMaturityLadder::try_new(
            date(2024, 12, 31),
            Currency::USD,
            vec![tranche(
                "Expired Bond",
                dec!(100),
                bad_maturity,
                DebtRateType::try_fixed(dec!(0.10)).unwrap(),
            )],
        )
        .unwrap();
        assert_eq!(
            DebtRolloverSchedule::try_new(DebtRolloverScheduleInput {
                ladder,
                expansion_benchmark_rate: dec!(0.04),
                recession_benchmark_rate: dec!(0.06),
                refinancing_spread: dec!(0.02),
                rollover_tenor_years: 5,
            })
            .unwrap_err(),
            InvalidCorporateDynamicsParameters::PastDueDebtTranche
        );
    }
}
