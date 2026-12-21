use proptest::prelude::*;
use scuro::{
    BankBalanceSheetEarningBase, BankFundamentalSnapshot, BankFundamentalSnapshotInput,
    BankRateRegimeSpec, Basis, CivilDate, Currency, Decimal, FirmId, FiscalPeriod,
    InsurerFundamentalSnapshot, InsurerFundamentalSnapshotInput, InsurerTwoBucketSpec,
    InvalidBankNormalizedEarningPower, InvalidInsurerNormalizedEarningPower, KnowledgeTime,
    LiquidationRealizationSchedule, Money, MoneyError, Month, NetNetBurnRunway, NonNegativeMoney,
    OutstandingShares, RealizationFactor, ShareQuantity, StatutoryTaxRate,
};

use super::*;
use crate::corporate::{CapitalDisciplineError, TerminalStructureAdjustmentsSpec};
use crate::{
    FirmFundamentalState, FirmFundamentalStateInput, FundamentalTrajectory, InvalidValuationLens,
    PeriodFlowProposal, TrajectoryEnsemble,
};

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

fn q1(year: u16) -> FiscalPeriod {
    FiscalPeriod::new(date(year, 1, 1), date(year, 3, 31), Month::DECEMBER).unwrap()
}

fn rf(numerator: i64, scale: u32) -> RealizationFactor {
    RealizationFactor::try_new(Decimal::new(numerator, scale)).unwrap()
}

fn base_state(cash: i64, st_debt: i64, lt_debt: i64, shares: i64) -> FirmFundamentalState {
    FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-gannon").unwrap(),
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
        prior_equity_claims: nn_usd(0),
        outstanding_shares: OutstandingShares::new(
            ShareQuantity::new(Decimal::from(shares)).unwrap(),
        ),
    })
    .unwrap()
}

fn proposal_with_ebit_margin(
    revenue: i64,
    ebit: i64,
    capex: i64,
    common_div: i64,
    net_issuance: i64,
    share_delta: i64,
) -> PeriodFlowProposal {
    // EBIT = revenue - cash_opex - 80 - 20 => cash_opex = revenue - ebit - 100.
    let cash_opex = revenue - ebit - 100;
    PeriodFlowProposal {
        revenue: nn_usd(revenue),
        cash_operating_expenses: nn_usd(cash_opex),
        depreciation_and_amortization_ppe: nn_usd(80),
        intangible_amortization: nn_usd(20),
        fixed_interest_expense: nn_usd(20),
        lease_equivalent_charges: nn_usd(0),
        income_tax_expense: usd(30),
        non_operating_cash_items: usd(0),
        delta_receivables: usd(0),
        delta_inventories: usd(0),
        delta_other_current_assets: usd(0),
        delta_trade_and_accrued_current_liabilities: usd(0),
        delta_other_non_current_liabilities: usd(0),
        capital_expenditures: nn_usd(capex),
        ppe_disposals_book_value: nn_usd(0),
        intangible_additions: nn_usd(0),
        ppe_revaluations_and_impairments: usd(0),
        intangible_impairments: nn_usd(0),
        net_short_term_debt_change: usd(0),
        net_long_term_debt_change: usd(0),
        net_prior_equity_change: usd(0),
        preferred_dividends_paid: nn_usd(0),
        common_dividends_paid: nn_usd(common_div),
        net_common_equity_issuance: usd(net_issuance),
        fx_cash_translation: usd(0),
        net_share_count_change: Decimal::from(share_delta),
    }
}

fn default_liq_schedule() -> LiquidationRealizationSchedule {
    LiquidationRealizationSchedule {
        cash_assets: RealizationFactor::ONE,
        receivables: rf(80, 2),
        inventories: rf(60, 2),
        other_current_assets: RealizationFactor::ZERO,
        net_fixed_and_misc_tangible_assets: rf(50, 2),
        intangible_assets: RealizationFactor::ZERO,
    }
}

fn default_norm_lens(
    margin_source: NormalizedMarginSource,
    terminal_comparison_metric: Option<OperatingEarningPowerMetric>,
    multiplier: Decimal,
    floor: TerminalFloorPolicy,
) -> NormalizedMarginEnterpriseLens {
    NormalizedMarginEnterpriseLens::try_new(NormalizedMarginEnterpriseLensSpec {
        margin_source,
        terminal_comparison_metric,
        enterprise_multiplier: multiplier,
        discount_factor_per_period: Decimal::ONE,
        operating_cash_to_revenue_ratio: rf(10, 2),
        surplus_cash_agency_haircut: RealizationFactor::ONE,
        non_operating_investment_realization: RealizationFactor::ONE,
        liquidation_schedule: default_liq_schedule(),
        terminal_floor_policy: floor,
    })
    .unwrap()
}

fn build_trajectory(
    start: FirmFundamentalState,
    steps: Vec<(FiscalPeriod, PeriodFlowProposal)>,
) -> FundamentalTrajectory {
    FundamentalTrajectory::try_from_proposals(cutoff(), start, steps).unwrap()
}

fn sample_bank_snapshot(
    tce: i64,
    tangible_assets: i64,
    non_interest_expense: i64,
) -> BankFundamentalSnapshot {
    BankFundamentalSnapshot::try_new(BankFundamentalSnapshotInput {
        total_deposits: nn_usd(8_000),
        core_deposits: nn_usd(7_200),
        net_interest_income: usd(300),
        non_interest_income: usd(100),
        non_interest_expense: nn_usd(non_interest_expense),
        loan_loss_provision: usd(20),
        loan_loss_allowance: nn_usd(100),
        non_performing_loans: nn_usd(50),
        tangible_common_equity: usd(tce),
        tangible_assets: nn_usd(tangible_assets),
    })
    .unwrap()
}

fn sample_bank_earning_base() -> BankBalanceSheetEarningBase {
    BankBalanceSheetEarningBase {
        earning_assets: nn_usd(8_000),
        gross_loans: nn_usd(4_000),
    }
}

fn sample_bank_regime() -> BankRateRegimeSpec {
    BankRateRegimeSpec::try_new(
        Decimal::new(3, 2), // 3% policy rate
        rf(30, 2),          // 30% deposit beta -> 0.9% deposit rate
        Decimal::new(1, 3), // 0.1% deposit floor
        Decimal::new(5, 2), // 5% earning-asset yield
        rf(25, 4),          // 0.25% credit loss rate
    )
    .unwrap()
}

fn sample_insurer_snapshot(prior_year_dev: i64) -> InsurerFundamentalSnapshot {
    InsurerFundamentalSnapshot::try_new(InsurerFundamentalSnapshotInput {
        earned_premiums: nn_usd(1_000),
        incurred_losses_and_lae: nn_usd(650),
        underwriting_expenses: nn_usd(280),
        unearned_premiums: nn_usd(600),
        loss_reserves: nn_usd(1_000),
        prior_year_reserve_development: usd(prior_year_dev),
        investment_income: usd(90),
    })
    .unwrap()
}

#[test]
fn normalized_margin_lens_protects_against_peak_cycle_overearning() {
    // Years 1 and 2 have 10% EBIT margin; Year 3 peaks at 30% on 1000 revenue.
    let start = base_state(400, 50, 200, 100);
    let traj = build_trajectory(
        start,
        vec![
            (
                fy(2026),
                proposal_with_ebit_margin(1_000, 100, 80, 20, 0, 0),
            ),
            (
                fy(2027),
                proposal_with_ebit_margin(1_000, 100, 80, 20, 0, 0),
            ),
            (
                fy(2028),
                proposal_with_ebit_margin(1_000, 300, 80, 20, 0, 0),
            ),
        ],
    );
    let lens = default_norm_lens(
        NormalizedMarginSource::TrajectoryMedianMargin {
            metric: OperatingEarningPowerMetric::RecurringEbit,
        },
        None,
        Decimal::from(10),
        TerminalFloorPolicy::EarningPowerOnly,
    );

    let val = NormalizedMarginTrajectoryValuation::evaluate(&traj, lens, None, None).unwrap();
    assert_eq!(val.normalized_operating_margin(), Some(Decimal::new(1, 1)));
    // Peak 30% / normalized 10% = 3.0x overearning signal.
    assert_eq!(
        val.terminal_to_normalized_margin_ratio(),
        Some(Decimal::from(3))
    );
    // Normalized EBIT = 10% * 1000 = 100; operating EV = 100 * 10 = 1000.
    assert_eq!(val.normalized_operating_earning_power(), Some(usd(100)));
    assert_eq!(val.post_rent_operating_earning_power(), Some(usd(100)));
    assert_eq!(val.operating_enterprise_value(), Some(nn_usd(1_000)));
    assert_eq!(val.pv_common_cash_distributions(), usd(60));
}

#[test]
fn explicit_normalized_margin_canonicalizes_and_computes_overearning_ratio() {
    let start = base_state(300, 50, 150, 100);
    let traj = build_trajectory(
        start,
        vec![(fy(2026), proposal_with_ebit_margin(1_000, 240, 80, 0, 0, 0))],
    );
    let lens = default_norm_lens(
        NormalizedMarginSource::ExplicitNormalizedMargin {
            margin: Decimal::new(1200, 4), // 0.1200 -> normalizes to 0.12
        },
        Some(OperatingEarningPowerMetric::RecurringEbit),
        Decimal::from(8),
        TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    );
    assert_eq!(
        lens.margin_source(),
        NormalizedMarginSource::ExplicitNormalizedMargin {
            margin: Decimal::new(12, 2),
        }
    );
    assert_eq!(
        lens.terminal_comparison_metric(),
        Some(OperatingEarningPowerMetric::RecurringEbit)
    );

    let val = NormalizedMarginTrajectoryValuation::evaluate(&traj, lens, None, None).unwrap();
    assert_eq!(val.normalized_operating_margin(), Some(Decimal::new(12, 2)));
    assert_eq!(
        val.terminal_to_normalized_margin_ratio(),
        Some(Decimal::from(2))
    );
    assert_eq!(val.normalized_operating_earning_power(), Some(usd(120)));
    assert_eq!(val.operating_enterprise_value(), Some(nn_usd(960)));
}

#[test]
fn owned_real_estate_separation_deducts_imputed_rent_and_displaces_book_ppe() {
    let start = base_state(300, 50, 150, 100);
    let traj = build_trajectory(
        start,
        vec![(fy(2026), proposal_with_ebit_margin(1_000, 200, 80, 0, 0, 0))],
    );
    let lens = default_norm_lens(
        NormalizedMarginSource::ExplicitNormalizedMargin {
            margin: Decimal::new(20, 2),
        },
        None,
        Decimal::from(10),
        TerminalFloorPolicy::EarningPowerOnly,
    );

    let re = OwnedRealEstateSeparation::try_new(OwnedRealEstateSeparationSpec {
        appraised_real_estate_value: nn_usd(1_000),
        book_carrying_value_in_net_fixed_assets: nn_usd(400),
        imputed_annual_rent: nn_usd(60),
        real_estate_realization: rf(80, 2), // 800 realized
    })
    .unwrap();

    let base = NormalizedMarginTrajectoryValuation::evaluate(&traj, lens, None, None).unwrap();
    let separated =
        NormalizedMarginTrajectoryValuation::evaluate(&traj, lens, None, Some(re)).unwrap();

    // Normalized EBIT 200 - imputed rent 60 = 140 post-rent; EV drops from 2000 to 1400.
    assert_eq!(
        separated.post_rent_operating_earning_power(),
        Some(usd(140))
    );
    assert_eq!(separated.operating_enterprise_value(), Some(nn_usd(1_400)));
    assert_eq!(separated.realized_owned_real_estate(), nn_usd(800));
    // Terminal equity rises by +800 real estate - 600 operating EV = +200.
    assert_eq!(
        separated
            .enterprise_implied_terminal_equity()
            .unwrap()
            .amount()
            - base.enterprise_implied_terminal_equity().unwrap().amount(),
        Decimal::from(200)
    );
    // Liquidation displaces 400 book PP&E * 0.50 = 200 and adds +800 realized = +600 net uplift.
    assert_eq!(
        separated.adjusted_terminal_liquidating_value().amount()
            - base.adjusted_terminal_liquidating_value().amount(),
        Decimal::from(600)
    );

    // Reject book carrying value exceeding terminal net_fixed_assets (600).
    let bad_re = OwnedRealEstateSeparation::try_new(OwnedRealEstateSeparationSpec {
        appraised_real_estate_value: nn_usd(1_000),
        book_carrying_value_in_net_fixed_assets: nn_usd(601),
        imputed_annual_rent: nn_usd(10),
        real_estate_realization: RealizationFactor::ONE,
    })
    .unwrap();
    assert!(matches!(
        NormalizedMarginTrajectoryValuation::evaluate(&traj, lens, None, Some(bad_re)),
        Err(GannonValuationError::RealEstateBookValueExceedsNetFixedAssets { .. })
    ));

    // Reject currency mismatch in OwnedRealEstateSeparation::try_new.
    assert!(matches!(
        OwnedRealEstateSeparation::try_new(OwnedRealEstateSeparationSpec {
            appraised_real_estate_value: nn_usd(100),
            book_carrying_value_in_net_fixed_assets: nn_eur(50),
            imputed_annual_rent: nn_usd(10),
            real_estate_realization: RealizationFactor::ONE,
        }),
        Err(MoneyError::CurrencyMismatch(_))
    ));
}

#[test]
fn liquidation_floor_only_and_insolvency_skip_earning_power_and_displace_book_ppe() {
    let start = base_state(300, 50, 150, 100);
    let traj = build_trajectory(
        start.clone(),
        vec![(fy(2026), proposal_with_ebit_margin(1_000, 200, 80, 0, 0, 0))],
    );
    // Overflowing multiplier would fail if earning power were erroneously evaluated.
    let liq_lens = default_norm_lens(
        NormalizedMarginSource::TrajectoryMedianMargin {
            metric: OperatingEarningPowerMetric::RecurringEbit,
        },
        None,
        Decimal::MAX,
        TerminalFloorPolicy::LiquidationFloorOnly,
    );
    let val = NormalizedMarginTrajectoryValuation::evaluate(&traj, liq_lens, None, None).unwrap();
    assert!(val.normalized_operating_margin().is_none());
    assert!(val.normalized_operating_earning_power().is_none());
    assert!(val.post_rent_operating_earning_power().is_none());
    assert!(val.operating_enterprise_value().is_none());
    assert!(val.total_prior_claims().is_none());
    assert!(val.enterprise_implied_terminal_equity().is_none());
    assert_eq!(
        val.intrinsic_equity_value().money(),
        val.adjusted_terminal_liquidating_value()
    );

    // Insolvent trajectory triggered by cash shortfall during FY2026 skips earning power
    // and displaces book PP&E in the single-sum settlement.
    let insolv_prop = proposal_with_ebit_margin(200, -500, 80, 0, 0, 0);
    let insolvent = build_trajectory(start, vec![(fy(2026), insolv_prop)]);
    assert!(matches!(
        insolvent.status(),
        TrajectoryStatus::LiquidityInsolvency { .. }
    ));

    let re = OwnedRealEstateSeparation::try_new(OwnedRealEstateSeparationSpec {
        appraised_real_estate_value: nn_usd(500),
        book_carrying_value_in_net_fixed_assets: nn_usd(200),
        imputed_annual_rent: nn_usd(25),
        real_estate_realization: RealizationFactor::ONE,
    })
    .unwrap();
    let ep_lens = default_norm_lens(
        NormalizedMarginSource::TrajectoryMedianMargin {
            metric: OperatingEarningPowerMetric::RecurringEbit,
        },
        None,
        Decimal::MAX,
        TerminalFloorPolicy::EarningPowerOnly,
    );
    let ins_base =
        NormalizedMarginTrajectoryValuation::evaluate(&insolvent, ep_lens, None, None).unwrap();
    let ins_re =
        NormalizedMarginTrajectoryValuation::evaluate(&insolvent, ep_lens, None, Some(re)).unwrap();
    assert!(ins_re.operating_enterprise_value().is_none());
    // Base settlement is -50 (clamped to 0); +500 real estate - (200 * 0.50 book PP&E) = +400
    // exact liquidation uplift, lifting intrinsic equity from 0 to 350.
    assert_eq!(ins_base.adjusted_terminal_liquidating_value(), usd(-50));
    assert_eq!(ins_base.intrinsic_equity_value(), nn_usd(0));
    assert_eq!(
        ins_re.adjusted_terminal_liquidating_value().amount()
            - ins_base.adjusted_terminal_liquidating_value().amount(),
        Decimal::from(400)
    );
    assert_eq!(ins_re.intrinsic_equity_value(), nn_usd(350));
}

#[test]
fn bank_franchise_lens_separates_excess_capital_haircut_and_deficit_deduction() {
    let regime = sample_bank_regime();
    let lens = BankFranchiseValuationLens::try_new(BankFranchiseValuationLensSpec {
        rate_regime: regime,
        effective_tax_rate: StatutoryTaxRate::try_new(Decimal::new(20, 2)).unwrap(),
        franchise_earnings_multiple: Decimal::from(10),
        target_tce_to_tangible_assets: rf(8, 2), // 8% of 10,000 = 800 required TCE
        excess_capital_realization: rf(75, 2),   // 75% credit on excess capital
    })
    .unwrap();
    let earning_base = sample_bank_earning_base();

    // Well-capitalized Frost-style bank: TCE 1200 vs 800 required = +400 excess -> +300 credit.
    let strong = sample_bank_snapshot(1_200, 10_000, 220);
    let strong_val = BankFranchiseValuation::evaluate(&strong, earning_base, lens).unwrap();
    assert_eq!(strong_val.required_tangible_equity(), nn_usd(800));
    assert_eq!(strong_val.capital_surplus_or_deficit(), usd(400));
    assert_eq!(strong_val.capital_adjustment(), usd(300));
    assert_eq!(
        strong_val.intrinsic_equity_value().amount(),
        strong_val.franchise_earning_power_value().amount() + Decimal::from(300)
    );

    // Undercapitalized bank: TCE 500 vs 800 required = -300 deficit -> 100% (-300) deduction.
    let weak = sample_bank_snapshot(500, 10_000, 220);
    let weak_val = BankFranchiseValuation::evaluate(&weak, earning_base, lens).unwrap();
    assert_eq!(weak_val.capital_surplus_or_deficit(), usd(-300));
    assert_eq!(weak_val.capital_adjustment(), usd(-300));
    assert_eq!(
        weak_val.intrinsic_equity_value().amount(),
        weak_val.franchise_earning_power_value().amount() - Decimal::from(300)
    );

    // Loss-making bank (huge non-interest expense) gets zero franchise value and no phantom tax credit.
    let loss_bank = sample_bank_snapshot(1_000, 10_000, 900);
    let loss_val = BankFranchiseValuation::evaluate(&loss_bank, earning_base, lens).unwrap();
    assert_eq!(
        loss_val.normalized_after_tax_earnings(),
        loss_val
            .normalized_earning_power()
            .normalized_pre_tax_earnings()
    );
    assert_eq!(loss_val.franchise_earning_power_value(), nn_usd(0));
    // Still gets 75% * (1000 - 800) = 150 excess capital credit.
    assert_eq!(loss_val.intrinsic_equity_value(), nn_usd(150));
}

#[test]
fn insurer_two_bucket_lens_surfaces_reserve_release_illusion_and_respects_floor_policy() {
    // Calendar incurred losses = 650, expenses = 280 -> calendar combined = 93%.
    // Prior-year reserve release = -80 -> accident-year incurred losses = 730 -> accident combined = 101%.
    let snap = sample_insurer_snapshot(-80);
    let two_bucket =
        InsurerTwoBucketSpec::try_new(Decimal::new(98, 2), Decimal::new(4, 2)).unwrap();

    let ep_lens = InsurerTwoBucketValuationLens::try_new(InsurerTwoBucketValuationLensSpec {
        two_bucket,
        effective_tax_rate: StatutoryTaxRate::try_new(Decimal::new(20, 2)).unwrap(),
        earnings_multiple: Decimal::from(10),
        tangible_equity_floor_weight: rf(90, 2),
        terminal_floor_policy: TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    })
    .unwrap();

    let val = InsurerTwoBucketValuation::evaluate(&snap, usd(1_000), ep_lens).unwrap();
    assert_eq!(val.calendar_combined_ratio(), Some(Decimal::new(93, 2)));
    assert_eq!(
        val.accident_year_combined_ratio(),
        Some(Decimal::new(101, 2))
    );
    assert_eq!(val.tangible_equity_floor(), nn_usd(900));
    // Float = 600 + 1000 = 1600; investable = 1600 + 1000 = 2600;
    // investment yield = 4% * 2600 = 104; underwriting = (1 - 0.98) * 1000 = 20;
    // pre-tax = 124; after-tax (80%) = 99.2; 10x = 992 > 900 floor.
    assert_eq!(
        val.normalized_after_tax_earnings(),
        Some(Money::new(Decimal::new(992, 1), USD))
    );
    assert_eq!(val.earning_power_equity_value(), Some(nn_usd(992)));
    assert_eq!(val.intrinsic_equity_value(), nn_usd(992));

    // LiquidationFloorOnly skips earning power even with overflowing multiple.
    let liq_lens = InsurerTwoBucketValuationLens::try_new(InsurerTwoBucketValuationLensSpec {
        two_bucket,
        effective_tax_rate: StatutoryTaxRate::try_new(Decimal::new(20, 2)).unwrap(),
        earnings_multiple: Decimal::MAX,
        tangible_equity_floor_weight: rf(90, 2),
        terminal_floor_policy: TerminalFloorPolicy::LiquidationFloorOnly,
    })
    .unwrap();
    let liq_val = InsurerTwoBucketValuation::evaluate(&snap, usd(1_000), liq_lens).unwrap();
    assert!(liq_val.normalized_earning_power().is_none());
    assert!(liq_val.earning_power_equity_value().is_none());
    assert_eq!(liq_val.intrinsic_equity_value(), nn_usd(900));

    // Currency mismatch fails cleanly.
    assert!(matches!(
        InsurerTwoBucketValuation::evaluate(&snap, Money::new(Decimal::from(1_000), EUR), ep_lens),
        Err(InvalidInsurerNormalizedEarningPower::Arithmetic(
            MoneyError::CurrencyMismatch(_)
        ))
    ));
}

#[test]
fn capital_allocation_diagnostics_distinguish_cannibal_from_dilutive_eroding_net_net() {
    // Path 1: Consistent cannibal shrinking shares from 100 -> 90 -> 80 while self-funding.
    let start = base_state(400, 50, 100, 100);
    let cannibal = build_trajectory(
        start.clone(),
        vec![
            (
                fy(2026),
                proposal_with_ebit_margin(1_000, 200, 80, 20, -60, -10),
            ),
            (
                fy(2027),
                proposal_with_ebit_margin(1_000, 200, 80, 20, -60, -10),
            ),
        ],
    );
    let c_sum = TrajectoryCapitalAllocationSummary::from_trajectory(&cannibal).unwrap();
    assert!(c_sum.is_net_cannibal());
    assert_eq!(c_sum.share_shrinking_periods(), 2);
    assert_eq!(c_sum.share_shrinking_consistency(), Some(Decimal::ONE));
    assert_eq!(
        c_sum.cumulative_share_count_change_ratio(),
        Some(Decimal::new(-2, 1))
    );
    assert_eq!(c_sum.cumulative_recurring_ebit(), usd(400));
    // Each year: EBIT 200 - interest 20 - tax 30 = NI 150; + D&A 100 = OCF 250; - CapEx 80 = FCF 170.
    assert_eq!(c_sum.cumulative_organic_fcf(), usd(340));
    // Capital returned = (20 + 60) * 2 = 160.
    assert_eq!(c_sum.cumulative_common_capital_returned(), usd(160));
    assert_eq!(
        c_sum.organic_fcf_to_ebit().unwrap(),
        Some(Decimal::new(85, 2))
    );
    assert!(matches!(
        c_sum.terminal_burn_runway(),
        Some(NetNetBurnRunway::SelfFunding { .. })
    ));

    // Path 2: Dilutive cash-burning net-net (positive NCAV, negative FCF) on the same anchor.
    let eroding = build_trajectory(
        start,
        vec![
            (
                fy(2026),
                proposal_with_ebit_margin(400, -150, 80, 0, 100, 10),
            ),
            (
                fy(2027),
                proposal_with_ebit_margin(400, -150, 80, 0, 100, 10),
            ),
        ],
    );
    let e_sum = TrajectoryCapitalAllocationSummary::from_trajectory(&eroding).unwrap();
    assert!(!e_sum.is_net_cannibal());
    assert_eq!(e_sum.share_shrinking_periods(), 0);
    assert_eq!(e_sum.organic_fcf_to_ebit().unwrap(), None);
    assert_eq!(e_sum.capital_return_to_fcf().unwrap(), None);
    assert!(matches!(
        e_sum.terminal_burn_runway(),
        Some(NetNetBurnRunway::Eroding { .. })
    ));

    let ensemble = TrajectoryEnsemble::try_new(vec![cannibal, eroding]).unwrap();
    let dist = ensemble.capital_allocation_distribution().unwrap();
    assert_eq!(dist.sample_count(), 2);
    assert_eq!(dist.net_cannibal_count(), 1);
    assert_eq!(dist.consistent_cannibal_count(), 1);
    assert_eq!(dist.self_funding_net_net_count(), 1);
    assert_eq!(dist.eroding_net_net_count(), 1);
}

#[test]
fn capital_allocation_rejects_non_contiguous_and_non_annual_periods_and_clears_insolvent_runway() {
    let start = base_state(400, 50, 100, 100);
    // Gap between FY2026 and FY2028 must be rejected.
    let gapped = build_trajectory(
        start.clone(),
        vec![
            (fy(2026), proposal_with_ebit_margin(1_000, 200, 80, 0, 0, 0)),
            (fy(2028), proposal_with_ebit_margin(1_000, 200, 80, 0, 0, 0)),
        ],
    );
    assert!(matches!(
        TrajectoryCapitalAllocationSummary::from_trajectory(&gapped),
        Err(CapitalAllocationError::NonContiguousPeriods { .. })
    ));

    // Non-annual quarterly transition must be rejected.
    let quarterly = build_trajectory(
        start.clone(),
        vec![(q1(2026), proposal_with_ebit_margin(300, 50, 20, 0, 0, 0))],
    );
    assert!(matches!(
        TrajectoryCapitalAllocationSummary::from_trajectory(&quarterly),
        Err(CapitalAllocationError::Discipline(
            CapitalDisciplineError::NonAnnualPeriod { .. }
        ))
    ));

    // Insolvent path with non-annual failed_period is rejected.
    let bad_insolvent = build_trajectory(
        start.clone(),
        vec![(q1(2026), proposal_with_ebit_margin(200, -700, 80, 0, 0, 0))],
    );
    assert!(matches!(
        bad_insolvent.status(),
        TrajectoryStatus::LiquidityInsolvency { .. }
    ));
    assert!(matches!(
        TrajectoryCapitalAllocationSummary::from_trajectory(&bad_insolvent),
        Err(CapitalAllocationError::Discipline(
            CapitalDisciplineError::NonAnnualPeriod { .. }
        ))
    ));

    // Valid annual insolvent path after a completed FY2026 returns terminal_burn_runway == None.
    let valid_insolvent = build_trajectory(
        start,
        vec![
            (fy(2026), proposal_with_ebit_margin(1_000, 200, 80, 0, 0, 0)),
            (
                fy(2027),
                proposal_with_ebit_margin(200, -1_200, 80, 0, 0, 0),
            ),
        ],
    );
    assert!(matches!(
        valid_insolvent.status(),
        TrajectoryStatus::LiquidityInsolvency { .. }
    ));
    let ins_sum = TrajectoryCapitalAllocationSummary::from_trajectory(&valid_insolvent).unwrap();
    assert_eq!(ins_sum.completed_periods(), 1);
    assert_eq!(ins_sum.terminal_burn_runway(), None);
}

#[test]
fn serde_round_trips_and_enforces_exact_64_byte_decimal_bounds() {
    let norm_lens = default_norm_lens(
        NormalizedMarginSource::ExplicitNormalizedMargin {
            margin: Decimal::new(15, 2),
        },
        Some(OperatingEarningPowerMetric::RecurringEbit),
        Decimal::from(10),
        TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    );
    let norm_json = serde_json::to_string(&norm_lens).unwrap();
    assert_eq!(
        serde_json::from_str::<NormalizedMarginEnterpriseLens>(&norm_json).unwrap(),
        norm_lens
    );
    // Reject >64-byte decimal string in enterprise_multiplier.
    let long_num = format!("{}10", "0".repeat(65));
    let oversized_norm = norm_json.replace("\"10\"", &format!("\"{long_num}\""));
    assert!(serde_json::from_str::<NormalizedMarginEnterpriseLens>(&oversized_norm).is_err());

    // Reject unknown field on NormalizedMarginSource.
    let unknown_field =
        r#"{"kind":"trajectory_median_margin","metric":"recurring_ebit","extra":1}"#;
    assert!(serde_json::from_str::<NormalizedMarginSource>(unknown_field).is_err());

    // Reject non-positive multiplier / invalid discount factor.
    assert!(matches!(
        NormalizedMarginEnterpriseLens::try_new(NormalizedMarginEnterpriseLensSpec {
            margin_source: NormalizedMarginSource::TrajectoryMedianMargin {
                metric: OperatingEarningPowerMetric::RecurringEbit,
            },
            terminal_comparison_metric: None,
            enterprise_multiplier: Decimal::ZERO,
            discount_factor_per_period: Decimal::ONE,
            operating_cash_to_revenue_ratio: RealizationFactor::ZERO,
            surplus_cash_agency_haircut: RealizationFactor::ONE,
            non_operating_investment_realization: RealizationFactor::ONE,
            liquidation_schedule: default_liq_schedule(),
            terminal_floor_policy: TerminalFloorPolicy::EarningPowerOnly,
        }),
        Err(InvalidValuationLens::NonPositiveMultiplier)
    ));

    // Bank lens round-trip + >64-byte tax rate rejection.
    let bank_lens = BankFranchiseValuationLens::try_new(BankFranchiseValuationLensSpec {
        rate_regime: sample_bank_regime(),
        effective_tax_rate: StatutoryTaxRate::try_new(Decimal::new(21, 2)).unwrap(),
        franchise_earnings_multiple: Decimal::from(12),
        target_tce_to_tangible_assets: rf(8, 2),
        excess_capital_realization: rf(80, 2),
    })
    .unwrap();
    let bank_json = serde_json::to_string(&bank_lens).unwrap();
    assert_eq!(
        serde_json::from_str::<BankFranchiseValuationLens>(&bank_json).unwrap(),
        bank_lens
    );
    let long_tax = format!("{}0.21", "0".repeat(65));
    let oversized_bank = bank_json.replace("\"0.21\"", &format!("\"{long_tax}\""));
    assert!(serde_json::from_str::<BankFranchiseValuationLens>(&oversized_bank).is_err());

    // Insurer lens round-trip + OwnedRealEstateSeparation round-trip.
    let ins_lens = InsurerTwoBucketValuationLens::try_new(InsurerTwoBucketValuationLensSpec {
        two_bucket: InsurerTwoBucketSpec::try_new(Decimal::new(97, 2), Decimal::new(4, 2)).unwrap(),
        effective_tax_rate: StatutoryTaxRate::try_new(Decimal::new(21, 2)).unwrap(),
        earnings_multiple: Decimal::from(10),
        tangible_equity_floor_weight: rf(85, 2),
        terminal_floor_policy: TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    })
    .unwrap();
    let ins_json = serde_json::to_string(&ins_lens).unwrap();
    assert_eq!(
        serde_json::from_str::<InsurerTwoBucketValuationLens>(&ins_json).unwrap(),
        ins_lens
    );

    let re = OwnedRealEstateSeparation::try_new(OwnedRealEstateSeparationSpec {
        appraised_real_estate_value: nn_usd(500),
        book_carrying_value_in_net_fixed_assets: nn_usd(150),
        imputed_annual_rent: nn_usd(25),
        real_estate_realization: rf(90, 2),
    })
    .unwrap();
    let re_json = serde_json::to_string(&re).unwrap();
    assert_eq!(
        serde_json::from_str::<OwnedRealEstateSeparation>(&re_json).unwrap(),
        re
    );
}

#[test]
fn normalized_margin_lens_handles_terminal_structure_adjustments_and_bank_currency_mismatch() {
    let start = base_state(400, 50, 150, 100);
    let traj = build_trajectory(
        start,
        vec![(fy(2026), proposal_with_ebit_margin(1_000, 200, 80, 0, 0, 0))],
    );
    let adj = TerminalStructureAdjustments::try_new(TerminalStructureAdjustmentsSpec {
        non_operating_investments: nn_usd(250),
        covered_financial_debt: nn_usd(0),
        covered_prior_equity_claims: nn_usd(0),
        financial_debt_lease_liabilities: nn_usd(0),
        off_balance_sheet_lease_liabilities: nn_usd(80),
        other_non_current_lease_liabilities: nn_usd(0),
        off_balance_sheet_pension_liability: nn_usd(40),
        other_non_current_pension_liability: nn_usd(0),
        cumulative_preferred_arrears: nn_usd(30),
        restricted_cash_encumbrance: nn_usd(100),
    })
    .unwrap();
    let lens = default_norm_lens(
        NormalizedMarginSource::TrajectoryMedianMargin {
            metric: OperatingEarningPowerMetric::RecurringEbit,
        },
        None,
        Decimal::from(10),
        TerminalFloorPolicy::EarningPowerOnly,
    );
    let val = NormalizedMarginTrajectoryValuation::evaluate(&traj, lens, Some(adj), None).unwrap();
    assert_eq!(val.realized_non_operating_investments(), nn_usd(250));
    // Total prior claims = ST 50 + LT 150 + other_nc 0 + leases 80 + pension 40 + arrears 30 = 350.
    // (other_non_current_liabilities is only counted via other_non_current_lease/pension overlays.)
    assert_eq!(val.total_prior_claims(), Some(nn_usd(350)));

    // Bank earning base with currency mismatch surfaces InvalidBankNormalizedEarningPower.
    let bank = sample_bank_snapshot(1_200, 10_000, 220);
    let eur_base = BankBalanceSheetEarningBase {
        earning_assets: nn_eur(1_000),
        gross_loans: nn_eur(500),
    };
    let bank_lens = BankFranchiseValuationLens::try_new(BankFranchiseValuationLensSpec {
        rate_regime: sample_bank_regime(),
        effective_tax_rate: StatutoryTaxRate::try_new(Decimal::new(20, 2)).unwrap(),
        franchise_earnings_multiple: Decimal::from(10),
        target_tce_to_tangible_assets: rf(8, 2),
        excess_capital_realization: RealizationFactor::ONE,
    })
    .unwrap();
    assert!(matches!(
        BankFranchiseValuation::evaluate(&bank, eur_base, bank_lens),
        Err(InvalidBankNormalizedEarningPower::Arithmetic(
            MoneyError::CurrencyMismatch(_)
        ))
    ));
}

#[test]
fn imputed_annual_rent_requires_annual_terminal_period_on_earning_power_paths() {
    let start = base_state(300, 50, 150, 100);
    let quarterly = build_trajectory(
        start.clone(),
        vec![(q1(2026), proposal_with_ebit_margin(250, 50, 20, 0, 0, 0))],
    );
    let empty = build_trajectory(start, vec![]);
    let re = OwnedRealEstateSeparation::try_new(OwnedRealEstateSeparationSpec {
        appraised_real_estate_value: nn_usd(500),
        book_carrying_value_in_net_fixed_assets: nn_usd(200),
        imputed_annual_rent: nn_usd(60),
        real_estate_realization: RealizationFactor::ONE,
    })
    .unwrap();
    let ep_lens = default_norm_lens(
        NormalizedMarginSource::TrajectoryMedianMargin {
            metric: OperatingEarningPowerMetric::RecurringEbit,
        },
        None,
        Decimal::from(10),
        TerminalFloorPolicy::EarningPowerOnly,
    );
    assert!(matches!(
        NormalizedMarginTrajectoryValuation::evaluate(&quarterly, ep_lens, None, Some(re)),
        Err(GannonValuationError::NonAnnualPeriodForImputedRent { .. })
    ));
    assert!(matches!(
        NormalizedMarginTrajectoryValuation::evaluate(&empty, ep_lens, None, Some(re)),
        Err(GannonValuationError::MissingAnnualPeriodForImputedRent)
    ));
    // LiquidationFloorOnly skips earning power so quarterly/empty paths still succeed.
    let liq_lens = default_norm_lens(
        NormalizedMarginSource::TrajectoryMedianMargin {
            metric: OperatingEarningPowerMetric::RecurringEbit,
        },
        None,
        Decimal::from(10),
        TerminalFloorPolicy::LiquidationFloorOnly,
    );
    assert!(
        NormalizedMarginTrajectoryValuation::evaluate(&quarterly, liq_lens, None, Some(re)).is_ok()
    );
}

#[test]
fn trajectory_median_margin_honors_explicit_terminal_comparison_metric() {
    let start = base_state(400, 50, 150, 100);
    // EBIT = 200 (20% margin), D&A = 100, CapEx = 200 -> PreTaxOwnerEarnings = 100 (10% margin).
    let mut p = proposal_with_ebit_margin(1_000, 200, 200, 0, 0, 0);
    p.delta_receivables = usd(0);
    let traj = build_trajectory(start, vec![(fy(2026), p)]);
    let lens = default_norm_lens(
        NormalizedMarginSource::TrajectoryMedianMargin {
            metric: OperatingEarningPowerMetric::RecurringEbit,
        },
        Some(OperatingEarningPowerMetric::PreTaxOwnerEarnings),
        Decimal::from(10),
        TerminalFloorPolicy::EarningPowerOnly,
    );
    let val = NormalizedMarginTrajectoryValuation::evaluate(&traj, lens, None, None).unwrap();
    assert_eq!(val.normalized_operating_margin(), Some(Decimal::new(2, 1)));
    // Terminal PreTaxOwnerEarnings margin (10%) / median RecurringEbit margin (20%) = 0.5.
    assert_eq!(
        val.terminal_to_normalized_margin_ratio(),
        Some(Decimal::new(5, 1))
    );
}

#[test]
fn mixed_precision_ppe_displacement_and_tiny_discount_factor_avoid_intermediate_loss() {
    // 1. Mixed-precision PP&E cancellation: net_fixed_assets = 2e28, book = 2e28 - 1,
    // ppe_factor = 0.5, appraised = 0 -> exact residual liquidation value is 0.5.
    let huge_ppe: Decimal = "20000000000000000000000000000".parse().unwrap();
    let huge_book: Decimal = "19999999999999999999999999999".parse().unwrap();
    let ppe_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-ppe-exact").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(0),
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_assets: NonNegativeMoney::try_from(Money::new(huge_ppe, USD)).unwrap(),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: nn_usd(0),
        long_term_debt: nn_usd(0),
        other_non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(1)).unwrap()),
    })
    .unwrap();
    let empty_ppe = build_trajectory(ppe_state, vec![]);
    let re = OwnedRealEstateSeparation::try_new(OwnedRealEstateSeparationSpec {
        appraised_real_estate_value: nn_usd(0),
        book_carrying_value_in_net_fixed_assets: NonNegativeMoney::try_from(Money::new(
            huge_book, USD,
        ))
        .unwrap(),
        imputed_annual_rent: nn_usd(0),
        real_estate_realization: RealizationFactor::ONE,
    })
    .unwrap();
    let liq_lens = default_norm_lens(
        NormalizedMarginSource::ExplicitNormalizedMargin {
            margin: Decimal::ZERO,
        },
        None,
        Decimal::ONE,
        TerminalFloorPolicy::LiquidationFloorOnly,
    );
    let val = NormalizedMarginTrajectoryValuation::evaluate(&empty_ppe, liq_lens, None, Some(re))
        .unwrap();
    assert_eq!(
        val.adjusted_terminal_liquidating_value(),
        Money::new(Decimal::new(5, 1), USD)
    );
}

#[test]
fn tiny_discount_factor_avoids_intermediate_decimal_underflow() {
    // Tiny discount factor (1e-15)^2 = 1e-30 underflows Decimal alone,
    // but 1e28 * 1e-30 = 0.01 must be preserved exactly.
    let huge_cash: Decimal = "10000000000000000000000000000".parse().unwrap();
    let cash_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-disc-exact").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: NonNegativeMoney::try_from(Money::new(huge_cash, USD)).unwrap(),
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
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(1)).unwrap()),
    })
    .unwrap();
    let zero_prop = PeriodFlowProposal {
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
    };
    let two_yr = build_trajectory(
        cash_state,
        vec![(fy(2026), zero_prop), (fy(2027), zero_prop)],
    );
    let tiny_disc_lens =
        NormalizedMarginEnterpriseLens::try_new(NormalizedMarginEnterpriseLensSpec {
            margin_source: NormalizedMarginSource::ExplicitNormalizedMargin {
                margin: Decimal::ZERO,
            },
            terminal_comparison_metric: None,
            enterprise_multiplier: Decimal::ONE,
            discount_factor_per_period: "0.000000000000001".parse().unwrap(),
            operating_cash_to_revenue_ratio: RealizationFactor::ZERO,
            surplus_cash_agency_haircut: RealizationFactor::ONE,
            non_operating_investment_realization: RealizationFactor::ONE,
            liquidation_schedule: default_liq_schedule(),
            terminal_floor_policy: TerminalFloorPolicy::LiquidationFloorOnly,
        })
        .unwrap();
    let pv =
        NormalizedMarginTrajectoryValuation::evaluate(&two_yr, tiny_disc_lens, None, None).unwrap();
    assert_eq!(
        pv.intrinsic_equity_value(),
        NonNegativeMoney::try_from(Money::new(Decimal::new(1, 2), USD)).unwrap()
    );
}

#[test]
fn capital_allocation_tracks_insolvency_share_reversal_and_rejects_initial_state_gaps() {
    let start = base_state(400, 50, 100, 100);
    // FY2026 shrinks shares 100 -> 90; FY2027 enters insolvency while issuing +20 rescue shares -> 110.
    let mut insolv_issue = proposal_with_ebit_margin(200, -1_200, 80, 0, 50, 20);
    insolv_issue.net_share_count_change = Decimal::from(20);
    let reversing = build_trajectory(
        start.clone(),
        vec![
            (
                fy(2026),
                proposal_with_ebit_margin(1_000, 200, 80, 0, -40, -10),
            ),
            (fy(2027), insolv_issue),
        ],
    );
    assert!(matches!(
        reversing.status(),
        TrajectoryStatus::LiquidityInsolvency { .. }
    ));
    let sum = TrajectoryCapitalAllocationSummary::from_trajectory(&reversing).unwrap();
    assert!(!sum.is_net_cannibal());
    assert_eq!(sum.completed_periods(), 1);
    assert_eq!(sum.share_observation_periods(), 2);
    assert_eq!(sum.share_shrinking_periods(), 1);
    assert_eq!(sum.share_shrinking_consistency(), Some(Decimal::new(5, 1)));
    // FY2026 repurchased +40; insolvent FY2027 issued 50 rescue equity (-50 distribution) => net -10.
    assert_eq!(sum.cumulative_common_capital_returned(), usd(-10));
    let ens = TrajectoryEnsemble::try_new(vec![reversing]).unwrap();
    let dist = ens.capital_allocation_distribution().unwrap();
    assert_eq!(dist.net_cannibal_count(), 0);
    assert_eq!(dist.consistent_cannibal_count(), 0);
    assert_eq!(dist.median_cumulative_common_capital_returned(), usd(-10));
    assert!(dist.consistent_cannibal_count() <= dist.net_cannibal_count());

    // Initial state gap: initial_state as_of 2025-12-31 followed directly by FY2028 (going-concern).
    let gapped_gc = build_trajectory(
        start.clone(),
        vec![(fy(2028), proposal_with_ebit_margin(1_000, 200, 80, 0, 0, 0))],
    );
    assert!(matches!(
        TrajectoryCapitalAllocationSummary::from_trajectory(&gapped_gc),
        Err(CapitalAllocationError::InitialStateGap { .. })
    ));

    // Initial state gap on first-period insolvency (as_of 2025-12-31 -> failed FY2028).
    let gapped_insolv = build_trajectory(
        start,
        vec![(
            fy(2028),
            proposal_with_ebit_margin(200, -1_000, 80, 0, 0, 0),
        )],
    );
    assert!(matches!(
        gapped_insolv.status(),
        TrajectoryStatus::LiquidityInsolvency { .. }
    ));
    assert!(matches!(
        TrajectoryCapitalAllocationSummary::from_trajectory(&gapped_insolv),
        Err(CapitalAllocationError::InitialStateGap { .. })
    ));
}

#[test]
fn even_margin_median_zero_revenue_exclusion_non_unit_discount_and_strict_nested_schedule() {
    let start = base_state(400, 50, 150, 100);
    let mut zero_rev = proposal_with_ebit_margin(100, 0, 80, 0, 0, 0);
    zero_rev.revenue = nn_usd(0);
    zero_rev.cash_operating_expenses = nn_usd(0);
    // 5 transitions: zero-revenue year (excluded) + 4 positive-revenue years with
    // margins 10%, 12%, 18%, 30% -> exact even-sized median = (12% + 18%) / 2 = 15%.
    let traj = build_trajectory(
        start,
        vec![
            (fy(2026), zero_rev),
            (
                fy(2027),
                proposal_with_ebit_margin(1_000, 100, 80, 10, 0, 0),
            ),
            (
                fy(2028),
                proposal_with_ebit_margin(1_000, 120, 80, 10, 0, 0),
            ),
            (
                fy(2029),
                proposal_with_ebit_margin(1_000, 180, 80, 10, 0, 0),
            ),
            (
                fy(2030),
                proposal_with_ebit_margin(1_000, 300, 80, 10, 0, 0),
            ),
        ],
    );
    let lens = NormalizedMarginEnterpriseLens::try_new(NormalizedMarginEnterpriseLensSpec {
        margin_source: NormalizedMarginSource::TrajectoryMedianMargin {
            metric: OperatingEarningPowerMetric::RecurringEbit,
        },
        terminal_comparison_metric: None,
        enterprise_multiplier: Decimal::from(10),
        discount_factor_per_period: Decimal::new(9, 1),
        operating_cash_to_revenue_ratio: rf(10, 2),
        surplus_cash_agency_haircut: RealizationFactor::ONE,
        non_operating_investment_realization: RealizationFactor::ONE,
        liquidation_schedule: default_liq_schedule(),
        terminal_floor_policy: TerminalFloorPolicy::EarningPowerOnly,
    })
    .unwrap();
    let val = NormalizedMarginTrajectoryValuation::evaluate(&traj, lens, None, None).unwrap();
    assert_eq!(val.normalized_operating_margin(), Some(Decimal::new(15, 2)));
    assert_eq!(val.normalized_operating_earning_power(), Some(usd(150)));
    // Non-unit discounted dividends: 10*(0.9^2 + 0.9^3 + 0.9^4 + 0.9^5) = 27.8559.
    assert_eq!(
        val.pv_common_cash_distributions(),
        Money::new("27.8559".parse().unwrap(), USD)
    );

    // Nested liquidation_schedule rejects unknown fields and >64-byte decimal strings.
    let lens_json = serde_json::to_string(&lens).unwrap();
    let nested_unknown = lens_json.replace(
        "\"intangible_assets\":\"0\"",
        "\"intangible_assets\":\"0\",\"bogus\":\"0\"",
    );
    assert_ne!(nested_unknown, lens_json);
    assert!(serde_json::from_str::<NormalizedMarginEnterpriseLens>(&nested_unknown).is_err());
    let long_rf = format!("{}0.50", "0".repeat(65));
    let nested_oversized = lens_json.replace("\"0.50\"", &format!("\"{long_rf}\""));
    assert_ne!(nested_oversized, lens_json);
    assert!(serde_json::from_str::<NormalizedMarginEnterpriseLens>(&nested_oversized).is_err());
}

#[test]
fn mixed_scale_restricted_cash_and_scale_boundary_insurer_combined_ratio_are_exact() {
    // 1. Mixed-scale restricted cash: cash = 100, restricted = 1e-28, required_op_cash = 100,
    // prior claims = 99 -> surplus cash is 0 and full-realization liquidation is 1 - 1e-28.
    let tiny: Decimal = "0.0000000000000000000000000001".parse().unwrap();
    let state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-mixed-restricted").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(100),
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_assets: nn_usd(0),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(99),
        short_term_debt: nn_usd(0),
        long_term_debt: nn_usd(0),
        other_non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(1)).unwrap()),
    })
    .unwrap();
    let mut flat_prop = proposal_with_ebit_margin(1_000, 100, 0, 50, 0, 0);
    flat_prop.cash_operating_expenses = nn_usd(900);
    flat_prop.depreciation_and_amortization_ppe = nn_usd(0);
    flat_prop.intangible_amortization = nn_usd(0);
    flat_prop.fixed_interest_expense = nn_usd(20);
    flat_prop.income_tax_expense = usd(30);
    // EBIT = 100 - int 20 - tax 30 = OCF 50; CapEx = 0; Div = 50 -> ending cash stays 100!
    let traj = build_trajectory(state, vec![(fy(2026), flat_prop)]);
    let adj = TerminalStructureAdjustments::try_new(TerminalStructureAdjustmentsSpec {
        non_operating_investments: nn_usd(0),
        covered_financial_debt: nn_usd(0),
        covered_prior_equity_claims: nn_usd(0),
        financial_debt_lease_liabilities: nn_usd(0),
        off_balance_sheet_lease_liabilities: nn_usd(0),
        other_non_current_lease_liabilities: nn_usd(0),
        off_balance_sheet_pension_liability: nn_usd(0),
        other_non_current_pension_liability: nn_usd(0),
        cumulative_preferred_arrears: nn_usd(0),
        restricted_cash_encumbrance: NonNegativeMoney::try_from(Money::new(tiny, USD)).unwrap(),
    })
    .unwrap();
    let lens = default_norm_lens(
        NormalizedMarginSource::ExplicitNormalizedMargin {
            margin: Decimal::new(1, 1),
        },
        None,
        Decimal::from(10),
        TerminalFloorPolicy::LiquidationFloorOnly,
    );
    let val = NormalizedMarginTrajectoryValuation::evaluate(&traj, lens, Some(adj), None).unwrap();
    assert_eq!(val.surplus_unrestricted_cash(), nn_usd(0));
    assert_eq!(
        val.adjusted_terminal_liquidating_value(),
        Money::new(Decimal::ONE - tiny, USD)
    );

    // 2. Insurer calendar vs. accident-year combined ratio equality at scale boundary
    // when prior_year_reserve_development == 0.
    let earned = NonNegativeMoney::try_from(Money::new(Decimal::new(5, 1), USD)).unwrap();
    let outflow: Decimal = "3.9614081257132168796771975168".parse().unwrap();
    let boundary_snap = InsurerFundamentalSnapshot::try_new(InsurerFundamentalSnapshotInput {
        earned_premiums: earned,
        incurred_losses_and_lae: NonNegativeMoney::try_from(Money::new(outflow, USD)).unwrap(),
        underwriting_expenses: nn_usd(0),
        unearned_premiums: nn_usd(0),
        loss_reserves: nn_usd(0),
        prior_year_reserve_development: usd(0),
        investment_income: usd(0),
    })
    .unwrap();
    let ins_lens = InsurerTwoBucketValuationLens::try_new(InsurerTwoBucketValuationLensSpec {
        two_bucket: InsurerTwoBucketSpec::try_new(Decimal::ONE, Decimal::ZERO).unwrap(),
        effective_tax_rate: StatutoryTaxRate::try_new(Decimal::new(20, 2)).unwrap(),
        earnings_multiple: Decimal::ONE,
        tangible_equity_floor_weight: RealizationFactor::ONE,
        terminal_floor_policy: TerminalFloorPolicy::LiquidationFloorOnly,
    })
    .unwrap();
    let ins_val = InsurerTwoBucketValuation::evaluate(&boundary_snap, usd(10), ins_lens).unwrap();
    assert_eq!(
        ins_val.calendar_combined_ratio(),
        ins_val.accident_year_combined_ratio()
    );
    assert_eq!(
        ins_val.calendar_combined_ratio(),
        Some("7.9228162514264337593543950335".parse().unwrap())
    );
}

proptest! {
    #[test]
    fn prop_bank_franchise_value_is_monotone_in_multiple_and_excess_capital_realization(
        tce in 0_i64..=2_000_i64,
        mult_lo in 1_i64..=15_i64,
        mult_delta in 0_i64..=10_i64,
        real_lo in 0_i64..=50_i64,
        real_delta in 0_i64..=50_i64,
    ) {
        let bank = sample_bank_snapshot(tce, 10_000, 220);
        let base = sample_bank_earning_base();
        let regime = sample_bank_regime();
        let tax = StatutoryTaxRate::try_new(Decimal::new(20, 2)).unwrap();

        let lens_lo = BankFranchiseValuationLens::try_new(BankFranchiseValuationLensSpec {
            rate_regime: regime,
            effective_tax_rate: tax,
            franchise_earnings_multiple: Decimal::from(mult_lo),
            target_tce_to_tangible_assets: rf(8, 2),
            excess_capital_realization: rf(real_lo, 2),
        }).unwrap();
        let lens_hi = BankFranchiseValuationLens::try_new(BankFranchiseValuationLensSpec {
            rate_regime: regime,
            effective_tax_rate: tax,
            franchise_earnings_multiple: Decimal::from(mult_lo + mult_delta),
            target_tce_to_tangible_assets: rf(8, 2),
            excess_capital_realization: rf(real_lo + real_delta, 2),
        }).unwrap();

        let v_lo = BankFranchiseValuation::evaluate(&bank, base, lens_lo).unwrap();
        let v_hi = BankFranchiseValuation::evaluate(&bank, base, lens_hi).unwrap();
        prop_assert!(v_hi.intrinsic_equity_value().amount() >= v_lo.intrinsic_equity_value().amount());
    }

    #[test]
    fn prop_real_estate_separation_preserves_exact_liquidation_displacement(
        appraised in 0_i64..=2_000_i64,
        book in 0_i64..=600_i64,
        real_pct in 0_i64..=100_i64,
        ppe_pct in 0_i64..=100_i64,
    ) {
        let start = base_state(300, 50, 150, 100);
        let traj = build_trajectory(
            start,
            vec![(fy(2026), proposal_with_ebit_margin(1_000, 200, 80, 0, 0, 0))],
        );
        let mut sched = default_liq_schedule();
        sched.net_fixed_and_misc_tangible_assets = rf(ppe_pct, 2);
        let lens = NormalizedMarginEnterpriseLens::try_new(NormalizedMarginEnterpriseLensSpec {
            margin_source: NormalizedMarginSource::ExplicitNormalizedMargin {
                margin: Decimal::new(20, 2),
            },
            terminal_comparison_metric: None,
            enterprise_multiplier: Decimal::from(10),
            discount_factor_per_period: Decimal::ONE,
            operating_cash_to_revenue_ratio: rf(10, 2),
            surplus_cash_agency_haircut: RealizationFactor::ONE,
            non_operating_investment_realization: RealizationFactor::ONE,
            liquidation_schedule: sched,
            terminal_floor_policy: TerminalFloorPolicy::LiquidationFloorOnly,
        }).unwrap();
        let re = OwnedRealEstateSeparation::try_new(OwnedRealEstateSeparationSpec {
            appraised_real_estate_value: nn_usd(appraised),
            book_carrying_value_in_net_fixed_assets: nn_usd(book),
            imputed_annual_rent: nn_usd(10),
            real_estate_realization: rf(real_pct, 2),
        }).unwrap();

        let base = NormalizedMarginTrajectoryValuation::evaluate(&traj, lens, None, None).unwrap();
        let sep = NormalizedMarginTrajectoryValuation::evaluate(&traj, lens, None, Some(re)).unwrap();
        let expected_delta = Decimal::from(appraised) * Decimal::new(real_pct, 2)
            - Decimal::from(book) * Decimal::new(ppe_pct, 2);
        prop_assert_eq!(
            sep.adjusted_terminal_liquidating_value().amount()
                - base.adjusted_terminal_liquidating_value().amount(),
            expected_delta
        );
    }
}

#[test]
fn compounding_audit_decomposes_cannibalism_tailwind_dilution_drag_retained_yield_and_drawdown() {
    // Cannibal path (3 years):
    // Y1: Rev 1000, EBIT 100, shares 100 -> 100 (EBIT/sh = 1.00)
    // Y2: Rev  800 (-20% drawdown!), EBIT 110, shares 100 -> 90 (buyback 10 shares for 20)
    // Y3: Rev 1200, EBIT 120 (+20% agg EBIT), shares 90 -> 80 (EBIT/sh = 1.50 -> +50% -> +0.30 tailwind!)
    let start = base_state(400, 50, 150, 100);
    let cannibal = build_trajectory(
        start.clone(),
        vec![
            (
                fy(2026),
                proposal_with_ebit_margin(1_000, 100, 80, 10, 0, 0),
            ),
            (
                fy(2027),
                proposal_with_ebit_margin(800, 110, 80, 10, -20, -10),
            ),
            (
                fy(2028),
                proposal_with_ebit_margin(1_200, 120, 80, 10, -20, -10),
            ),
        ],
    );
    let c_audit = cannibal.compounding_audit().unwrap();
    assert_eq!(c_audit.completed_periods(), 3);
    assert_eq!(c_audit.operating_profitable_periods(), 3);
    assert!(c_audit.unbroken_operating_profitability());
    assert_eq!(
        c_audit.max_peak_to_trough_revenue_drawdown(),
        Decimal::new(-2, 1)
    );
    assert_eq!(c_audit.first_period_ebit_per_share(), Some(Decimal::ONE));
    assert_eq!(
        c_audit.last_period_ebit_per_share(),
        Some(Decimal::new(15, 1))
    );
    assert_eq!(
        c_audit.aggregate_ebit_change_ratio(),
        Some(Decimal::new(2, 1))
    );
    assert_eq!(
        c_audit.ebit_per_share_change_ratio(),
        Some(Decimal::new(5, 1))
    );
    assert_eq!(
        c_audit.share_count_tailwind_on_ebit_growth(),
        Some(Decimal::new(3, 1))
    );
    assert_eq!(c_audit.delta_recurring_ebit(), Some(usd(20)));
    // Each period in proposal_with_ebit_margin has interest + tax = 50 -> NI = EBIT - 50.
    // Y1 NI=50, Y2 NI=60, Y3 NI=70 -> cum NI = 180; common div = 30 -> retained = 150; yield = 20/150.
    assert_eq!(c_audit.cumulative_net_income(), usd(180));
    assert_eq!(c_audit.cumulative_retained_earnings(), usd(150));
    let expected_yield = (Decimal::from(20) / Decimal::from(150)).normalize();
    assert_eq!(
        c_audit.ebit_yield_on_retained_earnings(),
        Some(expected_yield)
    );
    // Opening tangible book = 1050 / 100 shares = 10.5; terminal > 10.5 via retained earnings + buybacks.
    assert_eq!(
        c_audit.opening_tangible_book_per_share(),
        Some(Decimal::new(105, 1))
    );
    assert!(c_audit.terminal_tangible_book_per_share().unwrap() > Decimal::new(105, 1));
    assert!(c_audit.tangible_book_per_share_change_ratio().unwrap() > Decimal::ZERO);
    assert_eq!(
        c_audit.cumulative_common_distributions_per_opening_share(),
        Some(Decimal::new(7, 1))
    );
    assert_eq!(c_audit.cumulative_growth_customer_acquisition_opex(), None);
    assert_eq!(c_audit.cumulative_steady_state_ebit(), None);

    // Diluter path (2 years): EBIT 100 -> 120 (+20%), shares 100 -> 150 (EBIT/sh 1.00 -> 0.80 = -20%)
    // -> share_count_tailwind_on_ebit_growth = -0.20 - 0.20 = -0.40!
    let diluter = build_trajectory(
        start,
        vec![
            (fy(2026), proposal_with_ebit_margin(1_000, 100, 80, 0, 0, 0)),
            (
                fy(2027),
                proposal_with_ebit_margin(1_200, 120, 80, 0, 50, 50),
            ),
        ],
    );
    let d_audit = diluter.compounding_audit().unwrap();
    assert_eq!(
        d_audit.aggregate_ebit_change_ratio(),
        Some(Decimal::new(2, 1))
    );
    assert_eq!(
        d_audit.ebit_per_share_change_ratio(),
        Some(Decimal::new(-2, 1))
    );
    assert_eq!(
        d_audit.share_count_tailwind_on_ebit_growth(),
        Some(Decimal::new(-4, 1))
    );
    assert_eq!(d_audit.max_peak_to_trough_revenue_drawdown(), Decimal::ZERO);

    let ensemble = TrajectoryEnsemble::try_new(vec![cannibal, diluter]).unwrap();
    let dist = ensemble.compounding_distribution().unwrap();
    assert_eq!(dist.sample_count(), 2);
    assert_eq!(dist.unbroken_operating_profitability_count(), 2);
    assert_eq!(
        dist.unbroken_operating_profitability_fraction(),
        Decimal::ONE
    );
    assert_eq!(dist.positive_cannibalism_tailwind_count(), 1);
    assert_eq!(dist.dilutive_share_drag_count(), 1);
    assert!(dist.median_ebit_per_share_change_ratio().is_some());
    assert!(dist.median_share_count_tailwind().is_some());
    assert!(dist.median_ebit_yield_on_retained_earnings().is_some());
}

#[test]
fn compounding_audit_tracks_dynamics_steady_state_ebit_and_insolvency_durability() {
    use crate::{
        CorporateDynamicsModel, CorporateDynamicsParameters, CorporateDynamicsParametersInput,
        CustomerAcquisitionOpexPolicy, CustomerAcquisitionOpexPolicyInput,
        DeterministicUnitSampler, MacroCreditRegime, MacroRegimeSpec, MacroRegimeSpecInput,
    };

    struct Mid;
    impl DeterministicUnitSampler for Mid {
        fn next_unit(&mut self) -> f64 {
            0.5
        }
    }

    let params = CorporateDynamicsParameters::try_new(CorporateDynamicsParametersInput {
        initial_revenue: nn_usd(100),
        initial_fixed_operating_costs: nn_usd(20),
        initial_nol_carryforward: nn_usd(0),
        initial_preferred_arrears: nn_usd(0),
        revenue_growth_drift: Decimal::new(2, 1),
        revenue_growth_volatility: Decimal::ZERO,
        initial_variable_cost_ratio: Decimal::new(5, 1),
        equilibrium_variable_cost_ratio: Decimal::new(5, 1),
        variable_cost_reversion_speed: Decimal::ZERO,
        variable_cost_volatility: Decimal::ZERO,
        fixed_cost_upward_scaling: Decimal::ZERO,
        fixed_cost_downward_stickiness: Decimal::ZERO,
        target_receivables_to_revenue: Decimal::ZERO,
        target_inventories_to_revenue: Decimal::ZERO,
        target_payables_to_revenue: Decimal::ZERO,
        working_capital_adjustment_speed: Decimal::ZERO,
        depreciation_rate_on_ppe: Decimal::ZERO,
        maintenance_capex_to_depreciation: Decimal::ZERO,
        growth_capex_to_revenue_increment: Decimal::ZERO,
        base_debt_interest_rate: Decimal::ZERO,
        distress_interest_coverage_threshold: Decimal::from(2),
        distress_credit_spread_addon: Decimal::ZERO,
        annual_lt_debt_maturity_fraction: Decimal::ZERO,
        short_term_debt_paydown_fraction: Decimal::ZERO,
        allow_debt_refinancing_when_distressed: true,
        statutory_tax_rate: StatutoryTaxRate::try_new(Decimal::new(25, 2)).unwrap(),
        nol_utilization_cap: RealizationFactor::ONE,
        target_operating_cash_to_revenue: Decimal::ZERO,
        excess_cash_debt_sweep_fraction: Decimal::ZERO,
        preferred_dividend_rate: Decimal::ZERO,
        common_dividend_payout_ratio: Decimal::ZERO,
        macro_regime: MacroRegimeSpec::try_new(MacroRegimeSpecInput {
            initial_regime: MacroCreditRegime::Expansion,
            p_stay_expansion: Decimal::ONE,
            p_stay_recession: Decimal::ONE,
            recession_revenue_growth_shift: Decimal::ZERO,
            recession_variable_cost_ratio_shift: Decimal::ZERO,
            recession_credit_spread_addon: Decimal::ZERO,
            allow_debt_refinancing_in_recession: true,
        })
        .unwrap(),
    })
    .unwrap();
    let model = CorporateDynamicsModel::new(params).with_customer_acquisition_opex(
        CustomerAcquisitionOpexPolicy::try_new(CustomerAcquisitionOpexPolicyInput {
            growth_acquisition_opex_to_revenue_increment: Decimal::new(5, 1),
        })
        .unwrap(),
    );
    let dyn_traj = model
        .rollout(
            cutoff(),
            base_state(200, 0, 0, 100),
            vec![fy(2026), fy(2027)],
            &mut Mid,
        )
        .unwrap();
    let audit = dyn_traj.compounding_audit().unwrap();
    // Y1: 100->120 (+20, acq=10, EBIT=30, steady=40); Y2: 120->144 (+24, acq=12, EBIT=40, steady=52).
    assert_eq!(
        audit.cumulative_growth_customer_acquisition_opex(),
        Some(nn_usd(22))
    );
    assert_eq!(audit.cumulative_steady_state_ebit(), Some(usd(92)));

    // Zero-period and insolvent trajectories never claim unbroken operating profitability.
    let zero_traj = build_trajectory(base_state(100, 0, 0, 100), vec![]);
    let zero_audit = zero_traj.compounding_audit().unwrap();
    assert!(!zero_audit.unbroken_operating_profitability());
    assert_eq!(zero_audit.first_period_ebit_per_share(), None);
    assert_eq!(zero_audit.ebit_per_share_change_ratio(), None);

    let insolvent_traj = build_trajectory(
        base_state(10, 0, 0, 100),
        vec![(fy(2026), proposal_with_ebit_margin(100, -100, 0, 0, 0, 0))],
    );
    let ins_audit = insolvent_traj.compounding_audit().unwrap();
    assert!(!ins_audit.unbroken_operating_profitability());
}

#[test]
fn compounding_distribution_never_misattributes_loss_period_dilution_or_retirement() {
    let start = base_state(600, 0, 0, 100);
    // Path A: EBIT flips 100 -> -100 (-200% agg) while shares double 100 -> 200 (-150% per-share).
    // Signed tailwind is +0.50 (loss spread across more shares), NOT cannibalism!
    let dilutive_loss = build_trajectory(
        start.clone(),
        vec![
            (fy(2026), proposal_with_ebit_margin(1_000, 100, 80, 0, 0, 0)),
            (
                fy(2027),
                proposal_with_ebit_margin(1_000, -100, 80, 0, 100, 100),
            ),
        ],
    );
    let a_audit = dilutive_loss.compounding_audit().unwrap();
    assert_eq!(
        a_audit.share_count_tailwind_on_ebit_growth(),
        Some(Decimal::new(5, 1))
    );

    // Path B: EBIT flips 100 -> -100 (-200% agg) while shares shrink 100 -> 80 (-225% per-share).
    // Signed tailwind is -0.25 (loss magnified per share), NOT dilutive drag!
    let retiring_loss = build_trajectory(
        start,
        vec![
            (fy(2026), proposal_with_ebit_margin(1_000, 100, 80, 0, 0, 0)),
            (
                fy(2027),
                proposal_with_ebit_margin(1_000, -100, 80, 0, -20, -20),
            ),
        ],
    );
    let b_audit = retiring_loss.compounding_audit().unwrap();
    assert_eq!(
        b_audit.share_count_tailwind_on_ebit_growth(),
        Some(Decimal::new(-25, 2))
    );

    let ensemble = TrajectoryEnsemble::try_new(vec![dilutive_loss, retiring_loss]).unwrap();
    let dist = ensemble.compounding_distribution().unwrap();
    assert_eq!(dist.positive_cannibalism_tailwind_count(), 0);
    assert_eq!(dist.dilutive_share_drag_count(), 0);
    // Signed tailwinds remain preserved for percentile reporting (nearest-rank p50 of [-0.25, +0.50] = -0.25).
    assert_eq!(
        dist.median_share_count_tailwind(),
        Some(Decimal::new(-25, 2))
    );
}
