use proptest::prelude::*;
use scuro::{
    Basis, CivilDate, CorporateStructureLayer, CorporateStructureLayerInput, Currency, Decimal,
    FirmId, FiscalPeriod, KnowledgeTime, LeaseAccountingRegime, LiquidationRealizationSchedule,
    Money, MoneyError, Month, NonNegativeMoney, OutstandingShares, RealizationFactor,
    ShareQuantity, ZombieStreakThreshold,
};

use super::*;
use crate::{FirmFundamentalStateInput, FundamentalTrajectory, PeriodFlowProposal};

const USD: Currency = Currency::USD;
const EUR: Currency = Currency::EUR;

fn usd(amount: i64) -> Money {
    Money::new(Decimal::from(amount), USD)
}

fn nn_usd(amount: i64) -> NonNegativeMoney {
    NonNegativeMoney::try_from(usd(amount)).unwrap()
}

fn nn_eur(amount: i64) -> NonNegativeMoney {
    NonNegativeMoney::try_from(Money::new(Decimal::from(amount), EUR)).unwrap()
}

fn date(y: u16, m: u8, d: u8) -> CivilDate {
    CivilDate::new(y, Month::new(m).unwrap(), d).unwrap()
}

fn cutoff() -> KnowledgeTime {
    "2026-03-01T00:00:00Z".parse().unwrap()
}

fn fy(year: u16) -> FiscalPeriod {
    FiscalPeriod::new(date(year, 1, 1), date(year, 12, 31), Month::DECEMBER).unwrap()
}

fn base_state(cash: i64, st_debt: i64, lt_debt: i64, prior_eq: i64) -> FirmFundamentalState {
    FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-corp").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(cash),
        receivables: nn_usd(200),
        inventories: nn_usd(200),
        other_current_assets: nn_usd(50),
        net_fixed_assets: nn_usd(600),
        intangible_assets: nn_usd(100),
        trade_and_accrued_current_liabilities: nn_usd(150),
        short_term_debt: nn_usd(st_debt),
        long_term_debt: nn_usd(lt_debt),
        other_non_current_liabilities: nn_usd(50),
        prior_equity_claims: nn_usd(prior_eq),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(100)).unwrap()),
    })
    .unwrap()
}

fn clean_proposal() -> PeriodFlowProposal {
    PeriodFlowProposal {
        revenue: nn_usd(1_000),
        cash_operating_expenses: nn_usd(600),
        depreciation_and_amortization_ppe: nn_usd(80),
        intangible_amortization: nn_usd(20),
        fixed_interest_expense: nn_usd(30),
        lease_equivalent_charges: nn_usd(10),
        income_tax_expense: usd(50),
        non_operating_cash_items: usd(0),
        delta_receivables: usd(10),
        delta_inventories: usd(5),
        delta_other_current_assets: usd(0),
        delta_trade_and_accrued_current_liabilities: usd(5),
        delta_other_non_current_liabilities: usd(0),
        capital_expenditures: nn_usd(100),
        ppe_disposals_book_value: nn_usd(0),
        intangible_additions: nn_usd(0),
        ppe_revaluations_and_impairments: usd(0),
        intangible_impairments: nn_usd(0),
        net_short_term_debt_change: usd(0),
        net_long_term_debt_change: usd(-50),
        net_prior_equity_change: usd(0),
        preferred_dividends_paid: nn_usd(10),
        common_dividends_paid: nn_usd(40),
        net_common_equity_issuance: usd(0),
        fx_cash_translation: usd(0),
        net_share_count_change: Decimal::ZERO,
    }
}

fn sample_ev_lens(
    metric: OperatingEarningPowerMetric,
    op_cash_ratio: Decimal,
    agency_haircut: Decimal,
    mochiai_realization: Decimal,
    floor: TerminalFloorPolicy,
) -> EnterpriseValuationLens {
    EnterpriseValuationLens::try_new(EnterpriseValuationLensSpec {
        operating_metric: metric,
        enterprise_multiplier: Decimal::from(10),
        discount_factor_per_period: Decimal::ONE,
        operating_cash_to_revenue_ratio: RealizationFactor::try_new(op_cash_ratio).unwrap(),
        surplus_cash_agency_haircut: RealizationFactor::try_new(agency_haircut).unwrap(),
        non_operating_investment_realization: RealizationFactor::try_new(mochiai_realization)
            .unwrap(),
        liquidation_schedule: LiquidationRealizationSchedule {
            cash_assets: RealizationFactor::ONE,
            receivables: RealizationFactor::try_new(Decimal::new(80, 2)).unwrap(),
            inventories: RealizationFactor::try_new(Decimal::new(60, 2)).unwrap(),
            other_current_assets: RealizationFactor::ZERO,
            net_fixed_and_misc_tangible_assets: RealizationFactor::try_new(Decimal::new(20, 2))
                .unwrap(),
            intangible_assets: RealizationFactor::ZERO,
        },
        terminal_floor_policy: floor,
    })
    .unwrap()
}

#[test]
fn owner_earnings_reconciles_exactly_and_excludes_non_operating_windfalls() {
    let start = base_state(200, 50, 300, 50);
    let mut prop = clean_proposal();
    prop.non_operating_cash_items = usd(500);
    let tr = AdmissiblePeriodTransition::try_apply(&start, fy(2026), prop).unwrap();
    let oe = tr.owner_earnings().unwrap();

    // Revenue 1000 - OpEx 600 = EBITDA 400; EBIT = 400 - 80 - 20 = 300.
    // WC investment = 10 + 5 + 0 - 5 - 0 = 10; CapEx = 100.
    assert_eq!(oe.recurring_ebit(), usd(300));
    assert_eq!(oe.ebitda(), usd(400));
    assert_eq!(oe.ebitda_less_capex(), usd(300));
    assert_eq!(oe.working_capital_investment(), usd(10));
    assert_eq!(oe.pre_tax_owner_earnings(), usd(290));
    // Recurring balance for common = 300 - 30 - 10 - 50 - 10 = 200 (excludes +500 windfall).
    assert_eq!(tr.recurring_balance_for_common().unwrap(), usd(200));
    assert_eq!(tr.balance_for_common(), usd(700));
    // After-tax owner earnings = 200 + 80 + 20 - 100 - 10 = 190.
    assert_eq!(oe.after_tax_owner_earnings(), usd(190));

    // Exact double-entry identity:
    // after_tax_owner_earnings + non_op == OCF - CapEx - preferred_dividends_paid.
    let lhs = oe
        .after_tax_owner_earnings()
        .checked_add(prop.non_operating_cash_items)
        .unwrap();
    let rhs = tr
        .cash_bridge()
        .operating()
        .checked_sub(prop.capital_expenditures.money())
        .unwrap()
        .checked_sub(prop.preferred_dividends_paid.money())
        .unwrap();
    assert_eq!(lhs, rhs);

    // Net debt paydown = beginning_net_debt (350 - 200 = 150) - ending_net_debt.
    let begin_nd = 50 + 300 - 200;
    let end_nd = tr.ending().short_term_debt().amount() + tr.ending().long_term_debt().amount()
        - tr.ending().cash_assets().amount();
    assert_eq!(
        oe.net_debt_paydown().amount(),
        Decimal::from(begin_nd) - end_nd
    );
}

#[test]
fn cumulative_preferred_covenant_enforces_dividend_stopper_and_arrears_cure() {
    let start = base_state(300, 50, 200, 100);
    assert!(matches!(
        CumulativePreferredCovenant::try_new(nn_usd(15), nn_eur(0)),
        Err(MoneyError::CurrencyMismatch(_))
    ));
    let cov = CumulativePreferredCovenant::try_new(nn_usd(15), nn_usd(10)).unwrap();
    let json = serde_json::to_string(&cov).unwrap();
    assert_eq!(
        serde_json::from_str::<CumulativePreferredCovenant>(&json).unwrap(),
        cov
    );

    // Total preferred due = 10 arrears + 15 entitlement = 25.
    // Paying only 10 leaves 15 unpaid -> blocks common dividends.
    let mut blocked_div = clean_proposal();
    blocked_div.preferred_dividends_paid = nn_usd(10);
    blocked_div.common_dividends_paid = nn_usd(5);
    assert_eq!(
        cov.apply_transition(&start, fy(2026), blocked_div),
        Err(
            PreferredCovenantError::CommonDistributionBlockedByPreferredArrears {
                unpaid_arrears: nn_usd(15),
            }
        )
    );

    // Share repurchases (negative net_common_equity_issuance) are also blocked.
    let mut blocked_repurchase = clean_proposal();
    blocked_repurchase.preferred_dividends_paid = nn_usd(10);
    blocked_repurchase.common_dividends_paid = nn_usd(0);
    blocked_repurchase.net_common_equity_issuance = usd(-20);
    assert_eq!(
        cov.apply_transition(&start, fy(2026), blocked_repurchase),
        Err(
            PreferredCovenantError::CommonDistributionBlockedByPreferredArrears {
                unpaid_arrears: nn_usd(15),
            }
        )
    );

    // Common equity issuance (+50 rescue capital) IS permitted while arrears accrue.
    let mut rescue = clean_proposal();
    rescue.preferred_dividends_paid = nn_usd(10);
    rescue.common_dividends_paid = nn_usd(0);
    rescue.net_common_equity_issuance = usd(50);
    let rescued = cov.apply_transition(&start, fy(2026), rescue).unwrap();
    assert_eq!(rescued.ending_covenant().accrued_arrears(), nn_usd(15));

    // Paying more than 25 due fails with PreferredOverpayment.
    let mut overpay = clean_proposal();
    overpay.preferred_dividends_paid = nn_usd(30);
    assert_eq!(
        cov.apply_transition(&start, fy(2026), overpay),
        Err(PreferredCovenantError::PreferredOverpayment {
            paid: nn_usd(30),
            due: nn_usd(25),
        })
    );

    // Curing full 25 due clears arrears and permits common dividends.
    let mut cure = clean_proposal();
    cure.preferred_dividends_paid = nn_usd(25);
    cure.common_dividends_paid = nn_usd(20);
    let cured = cov.apply_transition(&start, fy(2026), cure).unwrap();
    assert_eq!(cured.ending_covenant().accrued_arrears(), nn_usd(0));
}

#[test]
fn enterprise_appraisal_enforces_zero_debt_equivalence_agency_haircut_and_verdad_deleveraging() {
    // 1. Zero cash, zero debt, zero prior claims -> equity == EV * 1.0 + PV(dist).
    let unlevered = base_state(0, 0, 0, 0);
    let mut p_unlev = clean_proposal();
    p_unlev.fixed_interest_expense = nn_usd(0);
    p_unlev.lease_equivalent_charges = nn_usd(0);
    p_unlev.preferred_dividends_paid = nn_usd(0);
    p_unlev.net_long_term_debt_change = usd(0);
    p_unlev.common_dividends_paid = nn_usd(240); // sweeps exact ending cash back to 0
    let traj_unlev =
        FundamentalTrajectory::try_from_proposals(cutoff(), unlevered, [(fy(2026), p_unlev)])
            .unwrap();
    assert_eq!(traj_unlev.terminal_state().cash_assets(), nn_usd(0));
    let lens_ebit = sample_ev_lens(
        OperatingEarningPowerMetric::RecurringEbit,
        Decimal::ZERO,
        Decimal::ONE,
        Decimal::ONE,
        TerminalFloorPolicy::EarningPowerOnly,
    );
    let val_unlev = EnterpriseTrajectoryValuation::evaluate(&traj_unlev, lens_ebit, None).unwrap();
    // Average recurring EBIT = 300 -> EV = 3000; PV(dist) = 240 -> Total = 3240.
    assert_eq!(val_unlev.operating_enterprise_value(), Some(nn_usd(3_000)));
    assert_eq!(
        val_unlev.enterprise_implied_terminal_equity(),
        Some(nn_usd(3_000))
    );
    assert_eq!(val_unlev.intrinsic_equity_value(), nn_usd(3_240));

    // When dividends sweep cash below required_operating_cash (0 < 50), surplus cash
    // clamps to 0 without penalizing enterprise_implied_terminal_equity below EV.
    let lens_till = sample_ev_lens(
        OperatingEarningPowerMetric::RecurringEbit,
        Decimal::new(5, 2),
        Decimal::ONE,
        Decimal::ONE,
        TerminalFloorPolicy::EarningPowerOnly,
    );
    let val_till = EnterpriseTrajectoryValuation::evaluate(&traj_unlev, lens_till, None).unwrap();
    assert_eq!(val_till.required_operating_cash(), nn_usd(50));
    assert_eq!(val_till.surplus_unrestricted_cash(), nn_usd(0));
    assert_eq!(val_till.realized_surplus_cash(), nn_usd(0));
    assert_eq!(
        val_till.enterprise_implied_terminal_equity(),
        Some(nn_usd(3_000))
    );

    // 2. Non-operating windfall of +500 does NOT inflate operating EV; it enters
    //    surplus cash only (after required till cash and agency haircut).
    let mut p_windfall = p_unlev;
    p_windfall.non_operating_cash_items = usd(500);
    let traj_windfall = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        base_state(0, 0, 0, 0),
        [(fy(2026), p_windfall)],
    )
    .unwrap();
    // 5% till cash on 1000 revenue = 50; surplus cash = 450; 50% agency haircut = 225.
    let lens_agency = sample_ev_lens(
        OperatingEarningPowerMetric::PreTaxOwnerEarnings,
        Decimal::new(5, 2),
        Decimal::new(50, 2),
        Decimal::ONE,
        TerminalFloorPolicy::EarningPowerOnly,
    );
    let val_wf =
        EnterpriseTrajectoryValuation::evaluate(&traj_windfall, lens_agency, None).unwrap();
    assert_eq!(val_wf.average_operating_earning_power(), Some(usd(290)));
    assert_eq!(val_wf.operating_enterprise_value(), Some(nn_usd(2_900)));
    assert_eq!(val_wf.required_operating_cash(), nn_usd(50));
    assert_eq!(val_wf.surplus_unrestricted_cash(), nn_usd(450));
    assert_eq!(val_wf.realized_surplus_cash(), nn_usd(225));
    assert_eq!(
        val_wf.enterprise_implied_terminal_equity(),
        Some(nn_usd(3_125))
    );

    // 3. Verdad leveraged-value law: paying down $100 debt out of excess cash
    //    increases terminal equity dollar-for-dollar vs holding $100 surplus cash
    //    at a 50% agency haircut (net gain = +$50), and by full +$100 vs debt retained
    //    with zero surplus-cash change.
    let start_lev = base_state(200, 0, 300, 0);
    let mut p_hold_cash = clean_proposal();
    p_hold_cash.preferred_dividends_paid = nn_usd(0);
    p_hold_cash.net_long_term_debt_change = usd(0);
    let mut p_paydown = p_hold_cash;
    p_paydown.net_long_term_debt_change = usd(-100);
    let t_hold = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        start_lev.clone(),
        [(fy(2026), p_hold_cash)],
    )
    .unwrap();
    let t_pay =
        FundamentalTrajectory::try_from_proposals(cutoff(), start_lev, [(fy(2026), p_paydown)])
            .unwrap();
    let v_hold = EnterpriseTrajectoryValuation::evaluate(&t_hold, lens_agency, None).unwrap();
    let v_pay = EnterpriseTrajectoryValuation::evaluate(&t_pay, lens_agency, None).unwrap();
    assert_eq!(
        v_hold.operating_enterprise_value(),
        v_pay.operating_enterprise_value()
    );
    assert_eq!(
        v_pay.enterprise_implied_terminal_equity().unwrap().amount()
            - v_hold
                .enterprise_implied_terminal_equity()
                .unwrap()
                .amount(),
        Decimal::from(50)
    );
}

#[test]
fn corporate_structure_layer_maps_off_balance_and_capitalized_leases() {
    let layer = CorporateStructureLayer::try_new(CorporateStructureLayerInput {
        unrestricted_cash: nn_usd(100),
        restricted_cash: nn_usd(40),
        cross_shareholdings_and_investments: nn_usd(80),
        equity_method_investments: nn_usd(20),
        non_depreciable_land: nn_usd(0),
        lifo_reserve: nn_usd(0),
        right_of_use_assets: nn_usd(0),
        lease_liabilities: nn_usd(60),
        lease_regime: LeaseAccountingRegime::PreCapitalizationOffBalanceSheet,
        subsidiary_debt: nn_usd(100),
        parent_debt: nn_usd(100),
        underfunded_pension_liability: nn_usd(30),
        non_controlling_interest: nn_usd(20),
        preferred_equity_effective_par: nn_usd(30),
        cumulative_preferred_arrears: nn_usd(10),
    })
    .unwrap();
    let adj = TerminalStructureAdjustments::from_corporate_structure_layer(
        &layer,
        RestrictedCashConvention::IncludedInCashAssets,
        CapitalizedLeaseBalanceSheetPlacement::IncludedInFinancialDebt,
        PensionLiabilityBalanceSheetPlacement::OffBalanceSheetIncremental,
    )
    .unwrap();
    assert_eq!(adj.non_operating_investments(), nn_usd(100));
    assert_eq!(adj.covered_financial_debt(), nn_usd(200));
    assert_eq!(adj.covered_prior_equity_claims(), nn_usd(50));
    assert_eq!(adj.off_balance_sheet_lease_liabilities(), nn_usd(60));
    assert_eq!(adj.other_non_current_lease_liabilities(), nn_usd(0));
    assert_eq!(adj.off_balance_sheet_pension_liability(), nn_usd(30));
    assert_eq!(adj.other_non_current_pension_liability(), nn_usd(0));
    assert_eq!(adj.restricted_cash_encumbrance(), nn_usd(40));

    // Capitalized ASC 842 leases already inside financial debt retain their amount for validation.
    let layer_cap = CorporateStructureLayer::try_new(CorporateStructureLayerInput {
        lease_regime: LeaseAccountingRegime::CapitalizedAsc842Ifrs16,
        unrestricted_cash: nn_usd(100),
        restricted_cash: nn_usd(0),
        cross_shareholdings_and_investments: nn_usd(0),
        equity_method_investments: nn_usd(0),
        non_depreciable_land: nn_usd(0),
        lifo_reserve: nn_usd(0),
        right_of_use_assets: nn_usd(60),
        lease_liabilities: nn_usd(60),
        subsidiary_debt: nn_usd(100),
        parent_debt: nn_usd(100),
        underfunded_pension_liability: nn_usd(0),
        non_controlling_interest: nn_usd(0),
        preferred_equity_effective_par: nn_usd(0),
        cumulative_preferred_arrears: nn_usd(0),
    })
    .unwrap();
    let adj_cap = TerminalStructureAdjustments::from_corporate_structure_layer(
        &layer_cap,
        RestrictedCashConvention::ExcludedFromCashAssets,
        CapitalizedLeaseBalanceSheetPlacement::IncludedInFinancialDebt,
        PensionLiabilityBalanceSheetPlacement::OffBalanceSheetIncremental,
    )
    .unwrap();
    assert_eq!(adj_cap.covered_financial_debt(), nn_usd(200));
    assert_eq!(adj_cap.financial_debt_lease_liabilities(), nn_usd(60));
    assert_eq!(adj_cap.off_balance_sheet_lease_liabilities(), nn_usd(0));
    assert_eq!(adj_cap.other_non_current_lease_liabilities(), nn_usd(0));
}

#[test]
fn enterprise_appraisal_handles_corporate_layer_restricted_cash_and_insolvency() {
    let layer = CorporateStructureLayer::try_new(CorporateStructureLayerInput {
        unrestricted_cash: nn_usd(100),
        restricted_cash: nn_usd(40),
        cross_shareholdings_and_investments: nn_usd(80),
        equity_method_investments: nn_usd(20),
        non_depreciable_land: nn_usd(0),
        lifo_reserve: nn_usd(0),
        right_of_use_assets: nn_usd(0),
        lease_liabilities: nn_usd(60),
        lease_regime: LeaseAccountingRegime::PreCapitalizationOffBalanceSheet,
        subsidiary_debt: nn_usd(100),
        parent_debt: nn_usd(100),
        underfunded_pension_liability: nn_usd(30),
        non_controlling_interest: nn_usd(20),
        preferred_equity_effective_par: nn_usd(30),
        cumulative_preferred_arrears: nn_usd(10),
    })
    .unwrap();
    let adj = TerminalStructureAdjustments::from_corporate_structure_layer(
        &layer,
        RestrictedCashConvention::IncludedInCashAssets,
        CapitalizedLeaseBalanceSheetPlacement::IncludedInFinancialDebt,
        PensionLiabilityBalanceSheetPlacement::OffBalanceSheetIncremental,
    )
    .unwrap();

    // Going-concern path fails closed if restricted_cash_encumbrance > terminal cash
    // (terminal debt 200 and prior equity 50 satisfy layer coverage checks).
    let lens = sample_ev_lens(
        OperatingEarningPowerMetric::EbitdaLessCapex,
        Decimal::ZERO,
        Decimal::ONE,
        Decimal::new(70, 2),
        TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    );
    let low_cash_traj =
        FundamentalTrajectory::try_from_proposals(cutoff(), base_state(10, 50, 150, 50), [])
            .unwrap();
    assert_eq!(
        EnterpriseTrajectoryValuation::evaluate(&low_cash_traj, lens, Some(adj)),
        Err(EnterpriseValuationError::RestrictedCashExceedsTotalCash {
            restricted: nn_usd(40),
            total_cash: nn_usd(10),
        })
    );

    // Insolvent path with matching pre-settlement financial debt (200) and prior
    // equity (50): nonzero IncludedInCashAssets encumbrance fails closed because
    // settlement exhausts cash_assets uniformly.
    let mut insolv_prop = clean_proposal();
    insolv_prop.net_long_term_debt_change = usd(-300);
    let insolv_traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        base_state(10, 200, 300, 50),
        [(fy(2026), insolv_prop)],
    )
    .unwrap();
    assert!(matches!(
        insolv_traj.status(),
        TrajectoryStatus::LiquidityInsolvency { .. }
    ));
    assert_eq!(
        EnterpriseTrajectoryValuation::evaluate(&insolv_traj, lens, Some(adj)),
        Err(
            EnterpriseValuationError::RestrictedCashIncompatibleWithInsolvencySettlement {
                restricted: nn_usd(40),
            }
        )
    );

    // Under ExcludedFromCashAssets (canonical hydrated cash_assets already excludes
    // restricted cash), insolvent settlement applies mochiai (+70) and incremental
    // claims (-100) and matches an unrestricted-only layer identically.
    let adj_excl = TerminalStructureAdjustments::from_corporate_structure_layer(
        &layer,
        RestrictedCashConvention::ExcludedFromCashAssets,
        CapitalizedLeaseBalanceSheetPlacement::IncludedInFinancialDebt,
        PensionLiabilityBalanceSheetPlacement::OffBalanceSheetIncremental,
    )
    .unwrap();
    let val_insolv =
        EnterpriseTrajectoryValuation::evaluate(&insolv_traj, lens, Some(adj_excl)).unwrap();
    assert_eq!(val_insolv.realized_non_operating_investments(), nn_usd(70));
    let base_liq = insolv_traj
        .terminal_state()
        .asset_floors()
        .estimated_liquidating_value(lens.liquidation_schedule())
        .unwrap();
    assert_eq!(
        val_insolv.adjusted_terminal_liquidating_value().amount(),
        base_liq.amount() + Decimal::from(70) - Decimal::from(100)
    );
}

#[test]
fn deleveraging_summary_and_ensemble_discipline_track_streaks_gaps_and_zombies() {
    let thresh = ZombieStreakThreshold::try_new(2).unwrap();

    // Path 1: 2 contiguous deleveraging years (2026, 2027), gap in 2028, 1 deleveraging year (2029).
    let p_delev = clean_proposal();
    let t_delev = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        base_state(200, 50, 300, 50),
        [
            (fy(2026), p_delev),
            (fy(2027), p_delev),
            (fy(2029), p_delev),
        ],
    )
    .unwrap();
    let sum_delev = TrajectoryDeleveragingSummary::from_trajectory(&t_delev, thresh).unwrap();
    assert_eq!(sum_delev.deleveraging_periods(), 3);
    assert_eq!(sum_delev.max_consecutive_deleveraging_periods(), 2);
    assert_eq!(sum_delev.terminal_consecutive_deleveraging_periods(), 1);
    assert!(sum_delev.net_deleveraged());
    assert!(!sum_delev.entered_zombie_regime());

    // Path 2: 2 contiguous sub-1x interest coverage years burning cash -> zombie + releveraging.
    let mut p_zombie = clean_proposal();
    p_zombie.revenue = nn_usd(700); // EBITDA 100, EBIT 0 < fixed_interest 30
    p_zombie.income_tax_expense = usd(0);
    p_zombie.capital_expenditures = nn_usd(100);
    p_zombie.net_long_term_debt_change = usd(20);
    p_zombie.preferred_dividends_paid = nn_usd(0);
    p_zombie.common_dividends_paid = nn_usd(0);
    let t_zombie = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        base_state(200, 50, 300, 50),
        [(fy(2026), p_zombie), (fy(2027), p_zombie)],
    )
    .unwrap();
    let sum_zombie = TrajectoryDeleveragingSummary::from_trajectory(&t_zombie, thresh).unwrap();
    assert_eq!(sum_zombie.max_consecutive_sub_1x_interest_periods(), 2);
    assert!(sum_zombie.entered_zombie_regime());
    assert!(!sum_zombie.net_deleveraged());

    // Ensemble summarizes both enterprise intrinsic value and capital discipline.
    let ensemble = TrajectoryEnsemble::try_new([t_delev, t_zombie]).unwrap();
    let discipline = ensemble.capital_discipline_distribution(thresh).unwrap();
    assert_eq!(discipline.sample_count(), 2);
    assert_eq!(discipline.going_concern_count(), 2);
    assert_eq!(discipline.net_deleveraged_count(), 1);
    assert_eq!(discipline.zombie_path_count(), 1);

    let lens = sample_ev_lens(
        OperatingEarningPowerMetric::EbitdaLessCapex,
        Decimal::new(5, 2),
        Decimal::new(80, 2),
        Decimal::new(75, 2),
        TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    );
    let lens_json = serde_json::to_string(&lens).unwrap();
    assert_eq!(
        serde_json::from_str::<EnterpriseValuationLens>(&lens_json).unwrap(),
        lens
    );
    let ev_dist = ensemble
        .enterprise_intrinsic_value_distribution(lens, None)
        .unwrap();
    assert_eq!(ev_dist.sample_count(), 2);
    assert!(ev_dist.maximum().amount() > ev_dist.minimum().amount());
}

#[test]
fn enterprise_appraisal_handles_repeating_average_with_surplus_cash() {
    // 3 periods with recurring EBIT [1, 0, 0] -> average 1/3 at scale 28 + $100 surplus cash.
    let start = base_state(100, 0, 0, 0);
    let mut p0 = clean_proposal();
    p0.revenue = nn_usd(100);
    p0.cash_operating_expenses = nn_usd(100);
    p0.depreciation_and_amortization_ppe = nn_usd(0);
    p0.intangible_amortization = nn_usd(0);
    p0.fixed_interest_expense = nn_usd(0);
    p0.lease_equivalent_charges = nn_usd(0);
    p0.income_tax_expense = usd(0);
    p0.delta_receivables = usd(0);
    p0.delta_inventories = usd(0);
    p0.delta_trade_and_accrued_current_liabilities = usd(0);
    p0.capital_expenditures = nn_usd(0);
    p0.net_long_term_debt_change = usd(0);
    p0.preferred_dividends_paid = nn_usd(0);
    p0.common_dividends_paid = nn_usd(0);
    let mut p1 = p0;
    p1.revenue = nn_usd(101); // EBIT = 1; sweep $1 dividend to keep ending cash exactly $100
    p1.common_dividends_paid = nn_usd(1);

    let traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        start,
        [(fy(2026), p1), (fy(2027), p0), (fy(2028), p0)],
    )
    .unwrap();
    let lens = EnterpriseValuationLens::try_new(EnterpriseValuationLensSpec {
        operating_metric: OperatingEarningPowerMetric::RecurringEbit,
        enterprise_multiplier: Decimal::ONE,
        discount_factor_per_period: Decimal::ONE,
        operating_cash_to_revenue_ratio: RealizationFactor::ZERO,
        surplus_cash_agency_haircut: RealizationFactor::ONE,
        non_operating_investment_realization: RealizationFactor::ONE,
        liquidation_schedule: sample_ev_lens(
            OperatingEarningPowerMetric::RecurringEbit,
            Decimal::ZERO,
            Decimal::ONE,
            Decimal::ONE,
            TerminalFloorPolicy::EarningPowerOnly,
        )
        .liquidation_schedule(),
        terminal_floor_policy: TerminalFloorPolicy::EarningPowerOnly,
    })
    .unwrap();
    let val = EnterpriseTrajectoryValuation::evaluate(&traj, lens, None).unwrap();
    assert_eq!(val.surplus_unrestricted_cash(), nn_usd(100));
    assert!(val.enterprise_implied_terminal_equity().unwrap().amount() > Decimal::from(100));
    assert!(val.enterprise_implied_terminal_equity().unwrap().amount() < Decimal::from(101));
    let ensemble = TrajectoryEnsemble::try_new([traj]).unwrap();
    assert!(
        ensemble
            .enterprise_intrinsic_value_distribution(lens, None)
            .is_ok()
    );
}

#[test]
fn enterprise_appraisal_separates_hydrated_cash_and_other_non_current_leases() {
    // Canonical hydrated balance: CashAssets = 120 (already unrestricted),
    // RestrictedCash = 30 (separate), LeaseLiabilities = 60 in other_non_current_liabilities.
    let hydrated_like = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-hyd").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(120),
        receivables: nn_usd(100),
        inventories: nn_usd(100),
        other_current_assets: nn_usd(0),
        net_fixed_assets: nn_usd(200),
        intangible_assets: nn_usd(50),
        trade_and_accrued_current_liabilities: nn_usd(50),
        short_term_debt: nn_usd(60),
        long_term_debt: nn_usd(170),
        other_non_current_liabilities: nn_usd(90),
        prior_equity_claims: nn_usd(0),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(100)).unwrap()),
    })
    .unwrap();
    let layer = CorporateStructureLayer::try_new(CorporateStructureLayerInput {
        unrestricted_cash: nn_usd(120),
        restricted_cash: nn_usd(30),
        cross_shareholdings_and_investments: nn_usd(0),
        equity_method_investments: nn_usd(0),
        non_depreciable_land: nn_usd(0),
        lifo_reserve: nn_usd(0),
        right_of_use_assets: nn_usd(60),
        lease_liabilities: nn_usd(60),
        lease_regime: LeaseAccountingRegime::CapitalizedAsc842Ifrs16,
        subsidiary_debt: nn_usd(60),
        parent_debt: nn_usd(60),
        underfunded_pension_liability: nn_usd(30),
        non_controlling_interest: nn_usd(0),
        preferred_equity_effective_par: nn_usd(0),
        cumulative_preferred_arrears: nn_usd(0),
    })
    .unwrap();
    let adj_other = TerminalStructureAdjustments::from_corporate_structure_layer(
        &layer,
        RestrictedCashConvention::ExcludedFromCashAssets,
        CapitalizedLeaseBalanceSheetPlacement::RecordedInOtherNonCurrentLiabilities,
        PensionLiabilityBalanceSheetPlacement::RecordedInOtherNonCurrentLiabilities,
    )
    .unwrap();
    let adj_debt_inc = TerminalStructureAdjustments::from_corporate_structure_layer(
        &layer,
        RestrictedCashConvention::ExcludedFromCashAssets,
        CapitalizedLeaseBalanceSheetPlacement::IncludedInFinancialDebt,
        PensionLiabilityBalanceSheetPlacement::OffBalanceSheetIncremental,
    )
    .unwrap();
    let traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        hydrated_like,
        [(fy(2026), clean_proposal())],
    )
    .unwrap();
    // Terminal financial debt = 60 + 120 = 180 (>= 120 debt + 60 lease); other_non_current = 90.
    let lens = sample_ev_lens(
        OperatingEarningPowerMetric::RecurringEbit,
        Decimal::ZERO,
        Decimal::ONE,
        Decimal::ONE,
        TerminalFloorPolicy::EarningPowerOnly,
    );
    let v_other = EnterpriseTrajectoryValuation::evaluate(&traj, lens, Some(adj_other)).unwrap();
    let v_debt_inc =
        EnterpriseTrajectoryValuation::evaluate(&traj, lens, Some(adj_debt_inc)).unwrap();
    assert_eq!(
        v_other.surplus_unrestricted_cash(),
        traj.terminal_state().cash_assets()
    );
    // RecordedInOtherNonCurrentLiabilities deducts lease (60) + pension (30) from EV
    // WITHOUT double-deducting either from liquidation; OffBalanceSheetIncremental
    // deducts pension (30) from liquidation as well.
    assert_eq!(
        v_debt_inc
            .enterprise_implied_terminal_equity()
            .unwrap()
            .amount()
            - v_other
                .enterprise_implied_terminal_equity()
                .unwrap()
                .amount(),
        Decimal::from(60)
    );
    assert_eq!(
        v_other.adjusted_terminal_liquidating_value().amount()
            - v_debt_inc.adjusted_terminal_liquidating_value().amount(),
        Decimal::from(30)
    );
}

#[test]
fn enterprise_appraisal_validates_lease_and_pension_placements_on_going_concern_and_insolvency() {
    let lens = sample_ev_lens(
        OperatingEarningPowerMetric::RecurringEbit,
        Decimal::ZERO,
        Decimal::ONE,
        Decimal::ONE,
        TerminalFloorPolicy::EarningPowerOnly,
    );
    // Going-concern: terminal financial debt = 50 (< 60 lease) fails closed.
    let traj_gc = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        base_state(200, 20, 80, 0),
        [(fy(2026), clean_proposal())],
    )
    .unwrap();
    let bad_fin_lease = TerminalStructureAdjustments::try_new(TerminalStructureAdjustmentsSpec {
        non_operating_investments: nn_usd(0),
        covered_financial_debt: nn_usd(0),
        covered_prior_equity_claims: nn_usd(0),
        financial_debt_lease_liabilities: nn_usd(60),
        off_balance_sheet_lease_liabilities: nn_usd(0),
        other_non_current_lease_liabilities: nn_usd(0),
        off_balance_sheet_pension_liability: nn_usd(0),
        other_non_current_pension_liability: nn_usd(0),
        cumulative_preferred_arrears: nn_usd(0),
        restricted_cash_encumbrance: nn_usd(0),
    })
    .unwrap();
    assert_eq!(
        EnterpriseTrajectoryValuation::evaluate(&traj_gc, lens, Some(bad_fin_lease)),
        Err(EnterpriseValuationError::FinancialDebtClaimsExceedBalance {
            claimed: nn_usd(60),
            financial_debt: nn_usd(50),
        })
    );

    // Insolvent path also validates other-non-current claims (50 balance < 60 claimed).
    let mut insolv_prop = clean_proposal();
    insolv_prop.net_long_term_debt_change = usd(-300);
    let traj_insolv = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        base_state(10, 50, 300, 50),
        [(fy(2026), insolv_prop)],
    )
    .unwrap();
    let bad_oncl = TerminalStructureAdjustments::try_new(TerminalStructureAdjustmentsSpec {
        non_operating_investments: nn_usd(0),
        covered_financial_debt: nn_usd(0),
        covered_prior_equity_claims: nn_usd(0),
        financial_debt_lease_liabilities: nn_usd(0),
        off_balance_sheet_lease_liabilities: nn_usd(0),
        other_non_current_lease_liabilities: nn_usd(40),
        off_balance_sheet_pension_liability: nn_usd(0),
        other_non_current_pension_liability: nn_usd(20),
        cumulative_preferred_arrears: nn_usd(0),
        restricted_cash_encumbrance: nn_usd(0),
    })
    .unwrap();
    assert_eq!(
        EnterpriseTrajectoryValuation::evaluate(&traj_insolv, lens, Some(bad_oncl)),
        Err(
            EnterpriseValuationError::OtherNonCurrentClaimsExceedBalance {
                claimed: nn_usd(60),
                other_non_current_liabilities: nn_usd(50),
            }
        )
    );
}

#[test]
fn capital_discipline_rejects_quarterly_and_short_non_annual_periods() {
    let thresh = ZombieStreakThreshold::try_new(2).unwrap();
    let q1 = FiscalPeriod::new(date(2026, 1, 1), date(2026, 3, 31), Month::DECEMBER).unwrap();
    let q2 = FiscalPeriod::new(date(2026, 4, 1), date(2026, 6, 30), Month::DECEMBER).unwrap();
    let one_day = FiscalPeriod::new(date(2026, 1, 1), date(2026, 1, 1), Month::DECEMBER).unwrap();

    let mut loss_prop = clean_proposal();
    loss_prop.revenue = nn_usd(650);
    loss_prop.income_tax_expense = usd(0);
    loss_prop.net_long_term_debt_change = usd(0);
    loss_prop.preferred_dividends_paid = nn_usd(0);
    loss_prop.common_dividends_paid = nn_usd(0);

    let q_traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        base_state(500, 50, 300, 50),
        [(q1, loss_prop), (q2, loss_prop)],
    )
    .unwrap();
    assert!(matches!(
        TrajectoryDeleveragingSummary::from_trajectory(&q_traj, thresh),
        Err(CapitalDisciplineError::NonAnnualPeriod {
            duration_days: 90,
            ..
        })
    ));

    let short_traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        base_state(500, 50, 300, 50),
        [(one_day, loss_prop)],
    )
    .unwrap();
    assert!(matches!(
        TrajectoryDeleveragingSummary::from_trajectory(&short_traj, thresh),
        Err(CapitalDisciplineError::NonAnnualPeriod {
            duration_days: 1,
            ..
        })
    ));
}

#[test]
fn transition_checked_sum_distinguishes_inexact_overflow_and_canceling_extremes() {
    let start = base_state(500, 50, 300, 50);

    // 10 - 1e-28 is within Decimal::MAX magnitude but requires 29 digits -> Inexact!
    let mut inexact_prop = clean_proposal();
    inexact_prop.revenue = nn_usd(10);
    inexact_prop.cash_operating_expenses = NonNegativeMoney::try_from(Money::new(
        Decimal::from_str_exact("0.0000000000000000000000000001").unwrap(),
        USD,
    ))
    .unwrap();
    assert_eq!(
        AdmissiblePeriodTransition::try_apply(&start, fy(2026), inexact_prop),
        Err(InadmissibleTransition::Arithmetic(MoneyError::Inexact {
            currency: USD
        }))
    );

    // Exceeding Decimal::MAX in magnitude -> Overflow!
    let mut overflow_prop = clean_proposal();
    overflow_prop.revenue = nn_usd(0);
    overflow_prop.cash_operating_expenses =
        NonNegativeMoney::try_from(Money::new(Decimal::MAX, USD)).unwrap();
    overflow_prop.depreciation_and_amortization_ppe = nn_usd(1);
    assert_eq!(
        AdmissiblePeriodTransition::try_apply(&start, fy(2026), overflow_prop),
        Err(InadmissibleTransition::Arithmetic(MoneyError::Overflow {
            currency: USD
        }))
    );

    // True intermediate-overflow cancellation in checked_sum:
    // operating_cash_flow = net_income (Decimal::MAX) + depreciation (100) - delta_receivables (200)
    // overflows Decimal::MAX on the first partial sum before canceling to Decimal::MAX - 100,
    // while distributing Decimal::MAX - 100 keeps the ending balance sheet representable.
    let cancel_prop = PeriodFlowProposal {
        revenue: NonNegativeMoney::try_from(Money::new(Decimal::MAX, USD)).unwrap(),
        cash_operating_expenses: nn_usd(0),
        depreciation_and_amortization_ppe: nn_usd(100),
        intangible_amortization: nn_usd(0),
        fixed_interest_expense: nn_usd(0),
        lease_equivalent_charges: nn_usd(0),
        income_tax_expense: usd(0),
        non_operating_cash_items: usd(100),
        delta_receivables: usd(200),
        delta_inventories: usd(0),
        delta_other_current_assets: usd(0),
        delta_trade_and_accrued_current_liabilities: usd(0),
        delta_other_non_current_liabilities: usd(0),
        capital_expenditures: nn_usd(0),
        ppe_disposals_book_value: nn_usd(0),
        intangible_additions: nn_usd(0),
        intangible_impairments: nn_usd(0),
        net_short_term_debt_change: usd(0),
        net_long_term_debt_change: usd(0),
        net_prior_equity_change: usd(0),
        preferred_dividends_paid: nn_usd(0),
        common_dividends_paid: NonNegativeMoney::try_from(Money::new(
            Decimal::MAX - Decimal::from(100),
            USD,
        ))
        .unwrap(),
        net_common_equity_issuance: usd(0),
        ppe_revaluations_and_impairments: usd(0),
        fx_cash_translation: usd(0),
        net_share_count_change: Decimal::ZERO,
    };
    let start_cancel = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-cancel").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(500),
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_assets: nn_usd(100),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: nn_usd(0),
        long_term_debt: nn_usd(0),
        other_non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(100)).unwrap()),
    })
    .unwrap();
    let tr = AdmissiblePeriodTransition::try_apply(&start_cancel, fy(2026), cancel_prop).unwrap();
    assert_eq!(
        tr.cash_bridge().operating(),
        Money::new(Decimal::MAX - Decimal::from(100), USD)
    );
    assert_eq!(
        tr.owner_earnings().unwrap().working_capital_investment(),
        usd(200)
    );
}

#[test]
fn deferred_owner_earnings_preserves_extreme_insolvency_and_wide_mean_handles_max_ebit() {
    // 1. Extreme representable insolvency: start cash = Decimal::MAX, OpEx = 1,
    //    CapEx = Decimal::MAX -> shortfall = 1, ending PP&E = Decimal::MAX.
    let extreme_start = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-ext").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: NonNegativeMoney::try_from(Money::new(Decimal::MAX, USD)).unwrap(),
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_assets: nn_usd(0),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: nn_usd(0),
        long_term_debt: nn_usd(0),
        other_non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(100)).unwrap()),
    })
    .unwrap();
    let mut insolv_p = PeriodFlowProposal {
        revenue: nn_usd(0),
        cash_operating_expenses: nn_usd(1),
        depreciation_and_amortization_ppe: nn_usd(0),
        intangible_amortization: nn_usd(0),
        fixed_interest_expense: nn_usd(0),
        lease_equivalent_charges: nn_usd(0),
        income_tax_expense: usd(0),
        non_operating_cash_items: usd(0),
        delta_receivables: usd(0),
        delta_inventories: usd(0),
        delta_other_current_assets: usd(0),
        delta_trade_and_accrued_current_liabilities: usd(0),
        delta_other_non_current_liabilities: usd(0),
        capital_expenditures: NonNegativeMoney::try_from(Money::new(Decimal::MAX, USD)).unwrap(),
        ppe_disposals_book_value: nn_usd(0),
        intangible_additions: nn_usd(0),
        ppe_revaluations_and_impairments: usd(0),
        intangible_impairments: nn_usd(0),
        net_short_term_debt_change: usd(0),
        net_long_term_debt_change: usd(0),
        net_prior_equity_change: usd(0),
        preferred_dividends_paid: nn_usd(0),
        common_dividends_paid: nn_usd(0),
        net_common_equity_issuance: usd(0),
        fx_cash_translation: usd(0),
        net_share_count_change: Decimal::ZERO,
    };
    let insolv_traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        extreme_start.clone(),
        [(fy(2026), insolv_p)],
    )
    .unwrap();
    assert!(matches!(
        insolv_traj.status(),
        TrajectoryStatus::LiquidityInsolvency { cash_shortfall, .. }
            if cash_shortfall == nn_usd(1)
    ));
    assert_eq!(
        insolv_traj.terminal_state().net_fixed_assets().amount(),
        Decimal::MAX
    );

    // 2. Two periods with recurring EBIT = Decimal::MAX and matching tax = Decimal::MAX
    //    have representable average EBIT = Decimal::MAX despite intermediate sum 2 * Decimal::MAX.
    insolv_p.revenue = NonNegativeMoney::try_from(Money::new(Decimal::MAX, USD)).unwrap();
    insolv_p.cash_operating_expenses = nn_usd(0);
    insolv_p.income_tax_expense = Money::new(Decimal::MAX, USD);
    insolv_p.capital_expenditures = nn_usd(0);
    let max_traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        base_state(0, 0, 0, 0),
        [(fy(2026), insolv_p), (fy(2027), insolv_p)],
    )
    .unwrap();
    let lens_1x = EnterpriseValuationLens::try_new(EnterpriseValuationLensSpec {
        operating_metric: OperatingEarningPowerMetric::RecurringEbit,
        enterprise_multiplier: Decimal::ONE,
        discount_factor_per_period: Decimal::ONE,
        operating_cash_to_revenue_ratio: RealizationFactor::ZERO,
        surplus_cash_agency_haircut: RealizationFactor::ONE,
        non_operating_investment_realization: RealizationFactor::ONE,
        liquidation_schedule: sample_ev_lens(
            OperatingEarningPowerMetric::RecurringEbit,
            Decimal::ZERO,
            Decimal::ONE,
            Decimal::ONE,
            TerminalFloorPolicy::EarningPowerOnly,
        )
        .liquidation_schedule(),
        terminal_floor_policy: TerminalFloorPolicy::EarningPowerOnly,
    })
    .unwrap();
    let val = EnterpriseTrajectoryValuation::evaluate(&max_traj, lens_1x, None).unwrap();
    assert_eq!(
        val.average_operating_earning_power().unwrap().amount(),
        Decimal::MAX
    );
    assert_eq!(
        val.operating_enterprise_value().unwrap().amount(),
        Decimal::MAX
    );
}

#[test]
fn rounded_sum_rejects_magnitude_overflow_even_when_fraction_rounds_down() {
    use crate::exact_decimal::rounded_sum_decimals_iter;
    let p_tenth = Decimal::new(1, 1);
    let p_half = Decimal::new(5, 1);
    assert_eq!(rounded_sum_decimals_iter([Decimal::MAX, p_tenth]), None);
    assert_eq!(rounded_sum_decimals_iter([Decimal::MAX, p_half]), None);
    assert_eq!(rounded_sum_decimals_iter([-Decimal::MAX, -p_tenth]), None);
    assert_eq!(rounded_sum_decimals_iter([-Decimal::MAX, -p_half]), None);
    assert_eq!(
        rounded_sum_decimals_iter([Decimal::MAX, Decimal::ZERO]),
        Some(Decimal::MAX)
    );
    assert_eq!(
        rounded_sum_decimals_iter([-Decimal::MAX, Decimal::ZERO]),
        Some(-Decimal::MAX)
    );
}

fn zero_state() -> FirmFundamentalState {
    FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-zero").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(0),
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_assets: nn_usd(0),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: nn_usd(0),
        long_term_debt: nn_usd(0),
        other_non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(100)).unwrap()),
    })
    .unwrap()
}

fn zero_proposal() -> PeriodFlowProposal {
    PeriodFlowProposal {
        revenue: nn_usd(0),
        cash_operating_expenses: nn_usd(0),
        depreciation_and_amortization_ppe: nn_usd(0),
        intangible_amortization: nn_usd(0),
        fixed_interest_expense: nn_usd(0),
        lease_equivalent_charges: nn_usd(0),
        income_tax_expense: usd(0),
        non_operating_cash_items: usd(0),
        delta_receivables: usd(0),
        delta_inventories: usd(0),
        delta_other_current_assets: usd(0),
        delta_trade_and_accrued_current_liabilities: usd(0),
        delta_other_non_current_liabilities: usd(0),
        capital_expenditures: nn_usd(0),
        ppe_disposals_book_value: nn_usd(0),
        intangible_additions: nn_usd(0),
        ppe_revaluations_and_impairments: usd(0),
        intangible_impairments: nn_usd(0),
        net_short_term_debt_change: usd(0),
        net_long_term_debt_change: usd(0),
        net_prior_equity_change: usd(0),
        preferred_dividends_paid: nn_usd(0),
        common_dividends_paid: nn_usd(0),
        net_common_equity_issuance: usd(0),
        fx_cash_translation: usd(0),
        net_share_count_change: Decimal::ZERO,
    }
}

#[test]
fn insolvency_shortfall_cannot_cover_financial_debt_leases_or_contradictory_layer_claims() {
    let lens = sample_ev_lens(
        OperatingEarningPowerMetric::RecurringEbit,
        Decimal::ZERO,
        Decimal::ONE,
        Decimal::ONE,
        TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    );

    // Zero pre-existing financial debt + $60 operating shortfall -> settlement
    // short_term_debt is $60, but pre-settlement financial debt is $0.
    let mut shortfall_p = zero_proposal();
    shortfall_p.cash_operating_expenses = nn_usd(60);
    let traj_shortfall = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        zero_state(),
        [(fy(2026), shortfall_p)],
    )
    .unwrap();
    assert!(matches!(
        traj_shortfall.status(),
        TrajectoryStatus::LiquidityInsolvency { cash_shortfall, .. } if cash_shortfall == nn_usd(60)
    ));
    let lease_in_debt = TerminalStructureAdjustments::try_new(TerminalStructureAdjustmentsSpec {
        non_operating_investments: nn_usd(0),
        covered_financial_debt: nn_usd(0),
        covered_prior_equity_claims: nn_usd(0),
        financial_debt_lease_liabilities: nn_usd(60),
        off_balance_sheet_lease_liabilities: nn_usd(0),
        other_non_current_lease_liabilities: nn_usd(0),
        off_balance_sheet_pension_liability: nn_usd(0),
        other_non_current_pension_liability: nn_usd(0),
        cumulative_preferred_arrears: nn_usd(0),
        restricted_cash_encumbrance: nn_usd(0),
    })
    .unwrap();
    assert_eq!(
        EnterpriseTrajectoryValuation::evaluate(&traj_shortfall, lens, Some(lease_in_debt)),
        Err(EnterpriseValuationError::FinancialDebtClaimsExceedBalance {
            claimed: nn_usd(60),
            financial_debt: nn_usd(0),
        })
    );

    // Contradictory layer with $100 preferred par and zero arrears fails closed
    // when terminal prior_equity_claims is $0 (on both going-concern and insolvency).
    let pref_layer = CorporateStructureLayer::try_new(CorporateStructureLayerInput {
        unrestricted_cash: nn_usd(0),
        restricted_cash: nn_usd(0),
        cross_shareholdings_and_investments: nn_usd(0),
        equity_method_investments: nn_usd(0),
        non_depreciable_land: nn_usd(0),
        lifo_reserve: nn_usd(0),
        right_of_use_assets: nn_usd(0),
        lease_liabilities: nn_usd(0),
        lease_regime: LeaseAccountingRegime::CapitalizedAsc842Ifrs16,
        subsidiary_debt: nn_usd(0),
        parent_debt: nn_usd(0),
        underfunded_pension_liability: nn_usd(0),
        non_controlling_interest: nn_usd(0),
        preferred_equity_effective_par: nn_usd(100),
        cumulative_preferred_arrears: nn_usd(0),
    })
    .unwrap();
    let pref_adj = TerminalStructureAdjustments::from_corporate_structure_layer(
        &pref_layer,
        RestrictedCashConvention::ExcludedFromCashAssets,
        CapitalizedLeaseBalanceSheetPlacement::IncludedInFinancialDebt,
        PensionLiabilityBalanceSheetPlacement::OffBalanceSheetIncremental,
    )
    .unwrap();
    let gc_zero = FundamentalTrajectory::try_from_proposals(cutoff(), zero_state(), []).unwrap();
    assert_eq!(
        EnterpriseTrajectoryValuation::evaluate(&gc_zero, lens, Some(pref_adj)),
        Err(EnterpriseValuationError::PriorEquityClaimsExceedBalance {
            claimed: nn_usd(100),
            prior_equity_claims: nn_usd(0),
        })
    );
    assert_eq!(
        EnterpriseTrajectoryValuation::evaluate(&traj_shortfall, lens, Some(pref_adj)),
        Err(EnterpriseValuationError::PriorEquityClaimsExceedBalance {
            claimed: nn_usd(100),
            prior_equity_claims: nn_usd(0),
        })
    );
}

#[test]
fn fallible_diagnostics_preserve_admissible_extreme_completed_transition() {
    // Empty balance sheet with revenue = Decimal::MAX, non_operating = -1,
    // tax benefit = -1 -> ending cash = Decimal::MAX, ending equity = Decimal::MAX,
    // while recurring_balance_for_common = Decimal::MAX - (-1) overflows.
    let mut extreme_p = zero_proposal();
    extreme_p.revenue = NonNegativeMoney::try_from(Money::new(Decimal::MAX, USD)).unwrap();
    extreme_p.non_operating_cash_items = usd(-1);
    extreme_p.income_tax_expense = usd(-1);

    let tr = AdmissiblePeriodTransition::try_apply(&zero_state(), fy(2026), extreme_p).unwrap();
    assert_eq!(tr.ending().cash_assets().amount(), Decimal::MAX);
    assert_eq!(tr.ending().total_equity().amount(), Decimal::MAX);
    assert_eq!(
        tr.recurring_balance_for_common(),
        Err(MoneyError::Overflow { currency: USD })
    );
    assert_eq!(
        tr.owner_earnings(),
        Err(MoneyError::Overflow { currency: USD })
    );

    // Capital-discipline diagnostics only consume net_debt_paydown, ebitda_less_capex,
    // and pre_tax_owner_earnings (all equal to Decimal::MAX here), so both trajectory
    // and ensemble summaries succeed even though unused after_tax_owner_earnings overflows.
    let extreme_traj =
        FundamentalTrajectory::try_from_proposals(cutoff(), zero_state(), [(fy(2026), extreme_p)])
            .unwrap();
    let thresh = ZombieStreakThreshold::try_new(2).unwrap();
    let summary = TrajectoryDeleveragingSummary::from_trajectory(&extreme_traj, thresh).unwrap();
    assert_eq!(summary.cumulative_net_debt_paydown().amount(), Decimal::MAX);
    assert_eq!(
        summary.cumulative_ebitda_less_capex().amount(),
        Decimal::MAX
    );
    assert_eq!(
        summary.cumulative_pre_tax_owner_earnings().amount(),
        Decimal::MAX
    );
    let ensemble = TrajectoryEnsemble::try_new([extreme_traj]).unwrap();
    let dist = ensemble.capital_discipline_distribution(thresh).unwrap();
    assert_eq!(
        dist.median_cumulative_net_debt_paydown().amount(),
        Decimal::MAX
    );
    assert_eq!(
        dist.median_cumulative_ebitda_less_capex().amount(),
        Decimal::MAX
    );
    assert_eq!(
        dist.median_cumulative_pre_tax_owner_earnings().amount(),
        Decimal::MAX
    );
}

#[test]
fn enterprise_appraisal_wide_sums_offsetting_distributions_and_issuance() {
    // 3 admissible periods with discount = 1:
    // +10^28 distribution, +0.1 distribution, -10^28 equity issuance -> PV = 0.1.
    let ten_28 = Decimal::from_str_exact("10000000000000000000000000000").unwrap();
    let tenth = Decimal::new(1, 1);

    let mut p1 = zero_proposal();
    p1.revenue = NonNegativeMoney::try_from(Money::new(ten_28, USD)).unwrap();
    p1.common_dividends_paid = NonNegativeMoney::try_from(Money::new(ten_28, USD)).unwrap();

    let mut p2 = zero_proposal();
    p2.revenue = NonNegativeMoney::try_from(Money::new(tenth, USD)).unwrap();
    p2.common_dividends_paid = NonNegativeMoney::try_from(Money::new(tenth, USD)).unwrap();

    let mut p3 = zero_proposal();
    p3.cash_operating_expenses = NonNegativeMoney::try_from(Money::new(ten_28, USD)).unwrap();
    p3.net_common_equity_issuance = Money::new(ten_28, USD);

    let traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        zero_state(),
        [(fy(2026), p1), (fy(2027), p2), (fy(2028), p3)],
    )
    .unwrap();
    let lens = EnterpriseValuationLens::try_new(EnterpriseValuationLensSpec {
        operating_metric: OperatingEarningPowerMetric::RecurringEbit,
        enterprise_multiplier: Decimal::ONE,
        discount_factor_per_period: Decimal::ONE,
        operating_cash_to_revenue_ratio: RealizationFactor::ZERO,
        surplus_cash_agency_haircut: RealizationFactor::ONE,
        non_operating_investment_realization: RealizationFactor::ONE,
        liquidation_schedule: sample_ev_lens(
            OperatingEarningPowerMetric::RecurringEbit,
            Decimal::ZERO,
            Decimal::ONE,
            Decimal::ONE,
            TerminalFloorPolicy::LiquidationFloorOnly,
        )
        .liquidation_schedule(),
        terminal_floor_policy: TerminalFloorPolicy::LiquidationFloorOnly,
    })
    .unwrap();
    let val = EnterpriseTrajectoryValuation::evaluate(&traj, lens, None).unwrap();
    assert_eq!(val.pv_common_cash_distributions().amount(), tenth);
    assert_eq!(val.intrinsic_equity_value().amount(), tenth);
}

#[test]
fn enterprise_appraisal_skips_earning_power_on_liquidation_only_and_insolvency() {
    let mut p_ebit_2 = zero_proposal();
    p_ebit_2.revenue = nn_usd(2);
    let gc_traj =
        FundamentalTrajectory::try_from_proposals(cutoff(), zero_state(), [(fy(2026), p_ebit_2)])
            .unwrap();

    let base_sched = sample_ev_lens(
        OperatingEarningPowerMetric::RecurringEbit,
        Decimal::ZERO,
        Decimal::ONE,
        Decimal::ONE,
        TerminalFloorPolicy::LiquidationFloorOnly,
    )
    .liquidation_schedule();

    // Multiplier Decimal::MAX overflows 2 * Decimal::MAX under EarningPowerOnly...
    let ep_overflow_lens = EnterpriseValuationLens::try_new(EnterpriseValuationLensSpec {
        operating_metric: OperatingEarningPowerMetric::RecurringEbit,
        enterprise_multiplier: Decimal::MAX,
        discount_factor_per_period: Decimal::ONE,
        operating_cash_to_revenue_ratio: RealizationFactor::ZERO,
        surplus_cash_agency_haircut: RealizationFactor::ONE,
        non_operating_investment_realization: RealizationFactor::ONE,
        liquidation_schedule: base_sched,
        terminal_floor_policy: TerminalFloorPolicy::EarningPowerOnly,
    })
    .unwrap();
    assert!(matches!(
        EnterpriseTrajectoryValuation::evaluate(&gc_traj, ep_overflow_lens, None),
        Err(EnterpriseValuationError::Money(MoneyError::Overflow { .. }))
    ));

    // ...but succeeds under LiquidationFloorOnly without computing operating EV.
    let liq_only_lens = EnterpriseValuationLens::try_new(EnterpriseValuationLensSpec {
        operating_metric: OperatingEarningPowerMetric::RecurringEbit,
        enterprise_multiplier: Decimal::MAX,
        discount_factor_per_period: Decimal::ONE,
        operating_cash_to_revenue_ratio: RealizationFactor::ZERO,
        surplus_cash_agency_haircut: RealizationFactor::ONE,
        non_operating_investment_realization: RealizationFactor::ONE,
        liquidation_schedule: base_sched,
        terminal_floor_policy: TerminalFloorPolicy::LiquidationFloorOnly,
    })
    .unwrap();
    let val_liq = EnterpriseTrajectoryValuation::evaluate(&gc_traj, liq_only_lens, None).unwrap();
    assert_eq!(val_liq.average_operating_earning_power(), None);
    assert_eq!(val_liq.operating_enterprise_value(), None);
    assert_eq!(val_liq.total_prior_claims(), None);
    assert_eq!(val_liq.enterprise_implied_terminal_equity(), None);
    assert_eq!(val_liq.intrinsic_equity_value(), nn_usd(2));

    // Also succeeds on an insolvent path under EarningPowerOnly despite overflowing
    // multiplier after a completed period with EBIT = 2.
    let mut p_fail = zero_proposal();
    p_fail.cash_operating_expenses = nn_usd(10);
    let insolv_traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        zero_state(),
        [(fy(2026), p_ebit_2), (fy(2027), p_fail)],
    )
    .unwrap();
    let val_insolv =
        EnterpriseTrajectoryValuation::evaluate(&insolv_traj, ep_overflow_lens, None).unwrap();
    assert_eq!(val_insolv.average_operating_earning_power(), None);
    assert_eq!(val_insolv.operating_enterprise_value(), None);
    assert_eq!(val_insolv.enterprise_implied_terminal_equity(), None);
    assert_eq!(val_insolv.intrinsic_equity_value(), nn_usd(0));

    let ens = TrajectoryEnsemble::try_new([insolv_traj]).unwrap();
    let dist = ens
        .enterprise_intrinsic_value_distribution(ep_overflow_lens, None)
        .unwrap();
    assert_eq!(dist.operating_ev_median(), None);
}

#[test]
fn insolvent_settlement_conserves_value_under_canceling_ten_to_28_dividend() {
    let lens = sample_ev_lens(
        OperatingEarningPowerMetric::RecurringEbit,
        Decimal::ZERO,
        Decimal::ONE,
        Decimal::ONE,
        TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    );
    let non_op_1_10 = TerminalStructureAdjustments::try_new(TerminalStructureAdjustmentsSpec {
        non_operating_investments: NonNegativeMoney::try_from(Money::new(
            Decimal::new(110, 2),
            USD,
        ))
        .unwrap(),
        covered_financial_debt: nn_usd(0),
        covered_prior_equity_claims: nn_usd(0),
        financial_debt_lease_liabilities: nn_usd(0),
        off_balance_sheet_lease_liabilities: nn_usd(0),
        other_non_current_lease_liabilities: nn_usd(0),
        off_balance_sheet_pension_liability: nn_usd(0),
        other_non_current_pension_liability: nn_usd(0),
        cumulative_preferred_arrears: nn_usd(0),
        restricted_cash_encumbrance: nn_usd(0),
    })
    .unwrap();

    let mut p_no_div = zero_proposal();
    p_no_div.cash_operating_expenses = nn_usd(1);
    let t_no_div =
        FundamentalTrajectory::try_from_proposals(cutoff(), zero_state(), [(fy(2026), p_no_div)])
            .unwrap();
    let v_no_div =
        EnterpriseTrajectoryValuation::evaluate(&t_no_div, lens, Some(non_op_1_10)).unwrap();
    assert_eq!(
        v_no_div.intrinsic_equity_value().amount(),
        Decimal::new(10, 2)
    );

    let mut p_huge_div = p_no_div;
    p_huge_div.common_dividends_paid = NonNegativeMoney::try_from(Money::new(
        Decimal::from_str_exact("10000000000000000000000000000").unwrap(),
        USD,
    ))
    .unwrap();
    let t_huge_div =
        FundamentalTrajectory::try_from_proposals(cutoff(), zero_state(), [(fy(2026), p_huge_div)])
            .unwrap();
    let v_huge_div =
        EnterpriseTrajectoryValuation::evaluate(&t_huge_div, lens, Some(non_op_1_10)).unwrap();
    assert_eq!(
        v_huge_div.intrinsic_equity_value(),
        v_no_div.intrinsic_equity_value()
    );
}

#[test]
fn capital_discipline_rejects_non_annual_insolvency_failed_period() {
    let thresh = ZombieStreakThreshold::try_new(2).unwrap();
    let q1_2026 = FiscalPeriod::new(date(2026, 1, 1), date(2026, 3, 31), Month::DECEMBER).unwrap();
    let q1_2027 = FiscalPeriod::new(date(2027, 1, 1), date(2027, 3, 31), Month::DECEMBER).unwrap();

    let mut insolv_p = zero_proposal();
    insolv_p.cash_operating_expenses = nn_usd(500);

    // 1. First-period quarterly insolvency (0 completed periods, 90-day failed_period).
    let first_q_insolv =
        FundamentalTrajectory::try_from_proposals(cutoff(), zero_state(), [(q1_2026, insolv_p)])
            .unwrap();
    assert!(matches!(
        TrajectoryDeleveragingSummary::from_trajectory(&first_q_insolv, thresh),
        Err(CapitalDisciplineError::NonAnnualPeriod {
            duration_days: 90,
            ..
        })
    ));
    let ens_first = TrajectoryEnsemble::try_new([first_q_insolv]).unwrap();
    assert!(matches!(
        ens_first.capital_discipline_distribution(thresh),
        Err(CapitalDisciplineError::NonAnnualPeriod {
            duration_days: 90,
            ..
        })
    ));

    // 2. Annual FY2026 completed transition followed by a 90-day Q1 2027 failed_period.
    let annual_then_q_insolv = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        base_state(100, 0, 0, 0),
        [(fy(2026), zero_proposal()), (q1_2027, insolv_p)],
    )
    .unwrap();
    assert!(matches!(
        TrajectoryDeleveragingSummary::from_trajectory(&annual_then_q_insolv, thresh),
        Err(CapitalDisciplineError::NonAnnualPeriod {
            duration_days: 90,
            ..
        })
    ));
    let ens_second = TrajectoryEnsemble::try_new([annual_then_q_insolv]).unwrap();
    assert!(matches!(
        ens_second.capital_discipline_distribution(thresh),
        Err(CapitalDisciplineError::NonAnnualPeriod {
            duration_days: 90,
            ..
        })
    ));
}

#[test]
fn enterprise_appraisal_discounts_multi_period_distributions_terminal_and_insolvency() {
    let lens = EnterpriseValuationLens::try_new(EnterpriseValuationLensSpec {
        operating_metric: OperatingEarningPowerMetric::RecurringEbit,
        enterprise_multiplier: Decimal::from(10),
        discount_factor_per_period: Decimal::new(8, 1),
        operating_cash_to_revenue_ratio: RealizationFactor::ZERO,
        surplus_cash_agency_haircut: RealizationFactor::ONE,
        non_operating_investment_realization: RealizationFactor::ONE,
        liquidation_schedule: LiquidationRealizationSchedule {
            cash_assets: RealizationFactor::ONE,
            receivables: RealizationFactor::ONE,
            inventories: RealizationFactor::ONE,
            other_current_assets: RealizationFactor::ZERO,
            net_fixed_and_misc_tangible_assets: RealizationFactor::ONE,
            intangible_assets: RealizationFactor::ZERO,
        },
        terminal_floor_policy: TerminalFloorPolicy::EarningPowerOnly,
    })
    .unwrap();

    // 2-period going concern: EBIT = 100 each year, common dividends = 100 each year,
    // zero cash/debt -> PV(dist) = 100*0.8 + 100*0.64 = 144, terminal EV = 1000*0.64 = 640.
    let mut p_dist = zero_proposal();
    p_dist.revenue = nn_usd(100);
    p_dist.common_dividends_paid = nn_usd(100);
    let traj_gc = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        zero_state(),
        [(fy(2026), p_dist), (fy(2027), p_dist)],
    )
    .unwrap();
    let val_gc = EnterpriseTrajectoryValuation::evaluate(&traj_gc, lens, None).unwrap();
    assert_eq!(
        val_gc.pv_common_cash_distributions().amount(),
        Decimal::from(144)
    );
    assert_eq!(
        val_gc.intrinsic_equity_value().amount(),
        Decimal::from(144 + 640)
    );

    // 1 completed period (dividend = 100 at d^1 = 0.8 -> 80) + period-2 insolvency
    // starting from receivables = 200 and failing with $100 operating shortfall ->
    // settlement equity = 100 discounted at d^2 = 0.64 -> 64; total = 144.
    let base_zero = zero_state();
    let start_rec = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        receivables: nn_usd(200),
        firm: base_zero.firm().clone(),
        as_of: base_zero.as_of(),
        known_at: base_zero.known_at(),
        basis: base_zero.basis(),
        cash_assets: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_assets: nn_usd(0),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: nn_usd(0),
        long_term_debt: nn_usd(0),
        other_non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
        outstanding_shares: base_zero.outstanding_shares(),
    })
    .unwrap();
    let mut p_fail = zero_proposal();
    p_fail.cash_operating_expenses = nn_usd(100);
    let traj_insolv = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        start_rec,
        [(fy(2026), p_dist), (fy(2027), p_fail)],
    )
    .unwrap();
    let val_insolv = EnterpriseTrajectoryValuation::evaluate(&traj_insolv, lens, None).unwrap();
    assert_eq!(
        val_insolv.pv_common_cash_distributions().amount(),
        Decimal::from(80)
    );
    assert_eq!(
        val_insolv.intrinsic_equity_value().amount(),
        Decimal::from(80 + 64)
    );
}

proptest! {
    #[test]
    fn owner_earnings_double_entry_identity_holds_for_arbitrary_admissible_flows(
        rev in 500_i64..2_000,
        opex in 100_i64..450,
        dep in 0_i64..100,
        amort in 0_i64..50,
        interest in 0_i64..40,
        lease in 0_i64..20,
        tax in -20_i64..100,
        non_op in -100_i64..300,
        d_rec in -50_i64..50,
        d_inv in -50_i64..50,
        d_ap in -50_i64..50,
        capex in 0_i64..150,
        pref_div in 0_i64..20,
        lt_delta in -100_i64..100,
    ) {
        // Worst-case cash outflow over these bounds is -630, so starting cash
        // of 1000 guarantees strictly positive ending cash across the whole box.
        let start = base_state(1_000, 100, 300, 50);
        let mut prop = clean_proposal();
        prop.revenue = nn_usd(rev);
        prop.cash_operating_expenses = nn_usd(opex);
        prop.depreciation_and_amortization_ppe = nn_usd(dep);
        prop.intangible_amortization = nn_usd(amort);
        prop.fixed_interest_expense = nn_usd(interest);
        prop.lease_equivalent_charges = nn_usd(lease);
        prop.income_tax_expense = usd(tax);
        prop.non_operating_cash_items = usd(non_op);
        prop.delta_receivables = usd(d_rec);
        prop.delta_inventories = usd(d_inv);
        prop.delta_other_current_assets = usd(0);
        prop.delta_trade_and_accrued_current_liabilities = usd(d_ap);
        prop.delta_other_non_current_liabilities = usd(0);
        prop.capital_expenditures = nn_usd(capex);
        prop.preferred_dividends_paid = nn_usd(pref_div);
        prop.common_dividends_paid = nn_usd(0);
        prop.net_long_term_debt_change = usd(lt_delta);

        let tr = AdmissiblePeriodTransition::try_apply(&start, fy(2026), prop).unwrap();
        let oe = tr.owner_earnings().unwrap();
        // Exact reconciliation: after_tax_oe + non_op == OCF - CapEx - pref_div.
        let lhs = oe.after_tax_owner_earnings().amount() + prop.non_operating_cash_items.amount();
        let rhs = tr.cash_bridge().operating().amount()
            - prop.capital_expenditures.amount()
            - prop.preferred_dividends_paid.amount();
        prop_assert_eq!(lhs, rhs);
        // Pre-tax owner earnings equals EBITDA - CapEx - working capital investment.
        prop_assert_eq!(
            oe.pre_tax_owner_earnings().amount(),
            oe.ebitda_less_capex().amount() - oe.working_capital_investment().amount()
        );
    }
}
