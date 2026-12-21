use std::convert::Infallible;

use proptest::prelude::*;
use scuro::{
    Basis, CivilDate, Currency, Decimal, FirmId, FiscalPeriod, KnowledgeTime,
    LiquidationRealizationSchedule, Money, Month, NonNegativeMoney, OutstandingShares,
    RealizationFactor, ShareQuantity,
};

use crate::{
    AdmissiblePeriodTransition, DeterministicUnitSampler, FirmFundamentalState,
    FirmFundamentalStateInput, FundamentalTrajectory, FundamentalTransitionModel,
    InadmissibleTransition, InvalidFirmFundamentalState, InvalidReversionParameters,
    InvalidReversionTarget, InvalidTrajectory, InvalidTrajectoryEnsemble, InvalidValuationLens,
    PeriodFlowProposal, ReversionTarget, RolloutError, StockFloorKind, StructuralReversionError,
    StructuralReversionModel, StructuralReversionParameters, StructuralReversionParametersInput,
    TerminalFloorPolicy, TrajectoryEnsemble, TrajectoryStatus, TrajectoryValuation, ValuationLens,
};

const USD: Currency = Currency::USD;
const EUR: Currency = Currency::EUR;

fn usd(amount: i64) -> Money {
    Money::new(Decimal::from(amount), USD)
}

fn nn_usd(amount: i64) -> NonNegativeMoney {
    NonNegativeMoney::try_from(usd(amount)).unwrap()
}

fn date(year: u16, month: u8, day: u8) -> CivilDate {
    CivilDate::new(year, Month::new(month).unwrap(), day).unwrap()
}

fn cutoff() -> KnowledgeTime {
    "2026-03-01T00:00:00Z".parse().unwrap()
}

fn fy(year: u16) -> FiscalPeriod {
    FiscalPeriod::new(date(year, 1, 1), date(year, 12, 31), Month::DECEMBER).unwrap()
}

fn sample_state(cash: i64) -> FirmFundamentalState {
    FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-alpha").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(cash),
        receivables: nn_usd(300),
        inventories: nn_usd(400),
        other_current_assets: nn_usd(50),
        net_fixed_assets: nn_usd(1_000),
        intangible_assets: nn_usd(200),
        trade_and_accrued_current_liabilities: nn_usd(250),
        short_term_debt: nn_usd(100),
        long_term_debt: nn_usd(500),
        other_non_current_liabilities: nn_usd(50),
        prior_equity_claims: nn_usd(100),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(100)).unwrap()),
    })
    .unwrap()
}

fn steady_proposal() -> PeriodFlowProposal {
    PeriodFlowProposal {
        revenue: nn_usd(1_200),
        cash_operating_expenses: nn_usd(800),
        depreciation_and_amortization_ppe: nn_usd(100),
        intangible_amortization: nn_usd(20),
        fixed_interest_expense: nn_usd(30),
        lease_equivalent_charges: nn_usd(10),
        income_tax_expense: usd(60),
        non_operating_cash_items: usd(0),
        delta_receivables: usd(20),
        delta_inventories: usd(10),
        delta_other_current_assets: usd(0),
        delta_trade_and_accrued_current_liabilities: usd(15),
        delta_other_non_current_liabilities: usd(5),
        capital_expenditures: nn_usd(120),
        ppe_disposals_book_value: nn_usd(0),
        intangible_additions: nn_usd(0),
        ppe_revaluations_and_impairments: usd(0),
        intangible_impairments: nn_usd(0),
        net_short_term_debt_change: usd(0),
        net_long_term_debt_change: usd(-50),
        net_prior_equity_change: usd(0),
        preferred_dividends_paid: nn_usd(10),
        common_dividends_paid: nn_usd(50),
        net_common_equity_issuance: usd(0),
        fx_cash_translation: usd(0),
        net_share_count_change: Decimal::ZERO,
    }
}

fn sample_lens(policy: TerminalFloorPolicy) -> ValuationLens {
    ValuationLens::try_new(
        Decimal::from(12),
        Decimal::new(92, 2),
        LiquidationRealizationSchedule {
            cash_assets: RealizationFactor::ONE,
            receivables: RealizationFactor::try_new(Decimal::new(80, 2)).unwrap(),
            inventories: RealizationFactor::try_new(Decimal::new(65, 2)).unwrap(),
            other_current_assets: RealizationFactor::ZERO,
            net_fixed_and_misc_tangible_assets: RealizationFactor::try_new(Decimal::new(15, 2))
                .unwrap(),
            intangible_assets: RealizationFactor::ZERO,
        },
        policy,
    )
    .unwrap()
}

struct XorShiftSampler(u64);

impl DeterministicUnitSampler for XorShiftSampler {
    fn next_unit(&mut self) -> f64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        // Map top 53 bits uniformly into [0.0, 1.0).
        let mantissa = x >> 11;
        #[allow(clippy::cast_precision_loss)]
        let unit = (mantissa as f64) / ((1_u64 << 53) as f64);
        unit
    }
}

struct ToyReversionModel;

impl FundamentalTransitionModel for ToyReversionModel {
    type Error = Infallible;

    fn propose_period<S: DeterministicUnitSampler>(
        &self,
        _current_state: &FirmFundamentalState,
        _history: &[AdmissiblePeriodTransition],
        _period: FiscalPeriod,
        sampler: &mut S,
    ) -> Result<PeriodFlowProposal, Self::Error> {
        let u = sampler.next_unit();
        #[allow(clippy::cast_possible_truncation)]
        let rev_shift = ((u - 0.5) * 400.0) as i64;
        let mut proposal = steady_proposal();
        proposal.revenue = nn_usd((1_200 + rev_shift).max(400));
        Ok(proposal)
    }
}

#[test]
fn transition_articulates_balance_sheet_cash_equity_and_fixed_assets_without_plug() {
    let state = sample_state(500);
    let fy26 = fy(2026);
    let transition =
        AdmissiblePeriodTransition::try_apply(&state, fy26, steady_proposal()).unwrap();

    // EBIT = 1200 - 800 - 100 - 20 = 280
    // Pre-tax = 280 - 30 - 10 = 240; Net income = 240 - 60 = 180
    assert_eq!(transition.recurring_ebit(), usd(280));
    assert_eq!(transition.net_income(), usd(180));
    assert_eq!(transition.balance_for_common(), usd(170));
    assert_eq!(transition.net_common_cash_distribution(), usd(50));

    // Exact balance-sheet and equity-bridge articulation.
    assert_eq!(
        transition.ending().total_equity(),
        transition.equity_bridge().ending_equity()
    );
    assert_eq!(
        transition.ending().balance_sheet().assets(),
        transition.ending().asset_floors().total_assets().money()
    );
    assert_eq!(
        transition.ending().cash_assets(),
        transition.cash_bridge().ending_cash()
    );
    assert_eq!(
        transition.ending().net_fixed_assets(),
        transition.fixed_asset_roll_forward().ending_net_ppe()
    );
    // Overall-basis coverage waterfall: 280 / (30 + 10 + 10) = 5.6x
    assert!(
        transition
            .senior_waterfall()
            .overall_coverage()
            .is_fully_covered()
    );
}

#[test]
fn liquidity_insolvency_terminates_trajectory_explicitly() {
    let thin_cash = sample_state(20);
    let fy26 = fy(2026);
    let fy27 = fy(2027);

    let mut debt_cliff = steady_proposal();
    debt_cliff.net_short_term_debt_change = usd(-100);
    debt_cliff.revenue = nn_usd(600); // Operating loss + debt maturity exhausts cash.

    let err = AdmissiblePeriodTransition::try_apply(&thin_cash, fy26, debt_cliff).unwrap_err();
    assert!(matches!(
        err,
        InadmissibleTransition::LiquidityInsolvency { currency: USD, .. }
    ));

    let trajectory = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        thin_cash,
        [(fy26, debt_cliff), (fy27, steady_proposal())],
    )
    .unwrap();
    assert!(!trajectory.is_going_concern());
    assert_eq!(trajectory.transitions(), []);
    assert!(matches!(
        trajectory.status(),
        TrajectoryStatus::LiquidityInsolvency { failed_period, .. } if failed_period == fy26
    ));
}

#[test]
fn negative_inventory_or_overlapping_periods_fail_closed() {
    let state = sample_state(500);
    let fy26 = fy(2026);

    let mut bad_inv = steady_proposal();
    bad_inv.delta_inventories = usd(-401);
    assert_eq!(
        AdmissiblePeriodTransition::try_apply(&state, fy26, bad_inv),
        Err(InadmissibleTransition::NegativeEndingStock {
            stock: StockFloorKind::Inventories,
            currency: USD,
        })
    );

    let overlap = FiscalPeriod::new(date(2026, 6, 1), date(2027, 5, 31), Month::MAY).unwrap();
    assert_eq!(
        FundamentalTrajectory::try_from_proposals(
            cutoff(),
            state,
            [(fy26, steady_proposal()), (overlap, steady_proposal())],
        ),
        Err(InvalidTrajectory::OverlappingPeriods {
            previous: fy26,
            next: overlap,
        })
    );
}

#[test]
fn rollout_is_deterministic_given_identical_seed_and_produces_monotone_distribution() {
    let state = sample_state(500);
    let periods = [fy(2026), fy(2027), fy(2028)];

    let path_a = FundamentalTrajectory::rollout(
        cutoff(),
        state.clone(),
        periods,
        &ToyReversionModel,
        &mut XorShiftSampler(42),
    )
    .unwrap();
    let path_b = FundamentalTrajectory::rollout(
        cutoff(),
        state.clone(),
        periods,
        &ToyReversionModel,
        &mut XorShiftSampler(42),
    )
    .unwrap();
    assert_eq!(path_a, path_b);
    assert_eq!(path_a.transitions().len(), 3);
    assert_eq!(path_a.clean_surplus().unwrap().period_count(), 3);

    let trajectories: Vec<_> = (1_u64..=25)
        .map(|seed| {
            FundamentalTrajectory::rollout(
                cutoff(),
                state.clone(),
                periods,
                &ToyReversionModel,
                &mut XorShiftSampler(seed * 997),
            )
            .unwrap()
        })
        .collect();
    let ensemble = TrajectoryEnsemble::try_new(trajectories).unwrap();
    let dist = ensemble
        .intrinsic_value_distribution(sample_lens(
            TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
        ))
        .unwrap();

    assert_eq!(dist.sample_count(), 25);
    assert_eq!(dist.going_concern_count() + dist.insolvent_count(), 25);
    assert!(dist.minimum().amount() <= dist.p10().amount());
    assert!(dist.p10().amount() <= dist.p25().amount());
    assert!(dist.p25().amount() <= dist.median().amount());
    assert!(dist.median().amount() <= dist.p75().amount());
    assert!(dist.p75().amount() <= dist.p90().amount());
    assert!(dist.p90().amount() <= dist.maximum().amount());
    assert_eq!(
        dist.interquartile_range().money(),
        dist.p75().money().checked_sub(dist.p25().money()).unwrap()
    );
    assert_eq!(
        dist.full_range().money(),
        dist.maximum()
            .money()
            .checked_sub(dist.minimum().money())
            .unwrap()
    );
}

#[test]
fn ensemble_and_valuation_lens_enforce_construction_and_serde_invariants() {
    assert_eq!(
        TrajectoryEnsemble::try_new(std::iter::empty()),
        Err(InvalidTrajectoryEnsemble::Empty)
    );

    let eur_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-alpha").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: NonNegativeMoney::zero(EUR),
        receivables: NonNegativeMoney::zero(EUR),
        inventories: NonNegativeMoney::zero(EUR),
        other_current_assets: NonNegativeMoney::zero(EUR),
        net_fixed_assets: NonNegativeMoney::zero(EUR),
        intangible_assets: NonNegativeMoney::zero(EUR),
        trade_and_accrued_current_liabilities: NonNegativeMoney::zero(EUR),
        short_term_debt: NonNegativeMoney::zero(EUR),
        long_term_debt: NonNegativeMoney::zero(EUR),
        other_non_current_liabilities: NonNegativeMoney::zero(EUR),
        prior_equity_claims: NonNegativeMoney::zero(EUR),
        outstanding_shares: OutstandingShares::new(ShareQuantity::zero()),
    })
    .unwrap();
    let t1 = FundamentalTrajectory::try_from_proposals(cutoff(), sample_state(100), []).unwrap();
    let t2 = FundamentalTrajectory::try_from_proposals(cutoff(), eur_state, []).unwrap();
    assert_eq!(
        TrajectoryEnsemble::try_new([t1, t2]),
        Err(InvalidTrajectoryEnsemble::IncoherentEnsemble)
    );

    let schedule = sample_lens(TerminalFloorPolicy::EarningPowerOnly).liquidation_schedule();
    assert_eq!(
        ValuationLens::try_new(
            Decimal::ZERO,
            Decimal::ONE,
            schedule,
            TerminalFloorPolicy::EarningPowerOnly,
        ),
        Err(InvalidValuationLens::NonPositiveMultiplier)
    );
    assert_eq!(
        ValuationLens::try_new(
            Decimal::from(10),
            Decimal::new(105, 2),
            schedule,
            TerminalFloorPolicy::EarningPowerOnly,
        ),
        Err(InvalidValuationLens::InvalidDiscountFactor)
    );

    let lens = sample_lens(TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation);
    let json = serde_json::to_string(&lens).unwrap();
    assert_eq!(serde_json::from_str::<ValuationLens>(&json).unwrap(), lens);
    assert!(serde_json::from_str::<ValuationLens>(&json.replace("\"12\"", "\"0\"")).is_err());
}

proptest! {
    #[test]
    fn double_entry_articulation_holds_exactly_for_every_admissible_proposal(
        revenue in 0i64..=5_000,
        opex in 0i64..=5_000,
        dep in 0i64..=500,
        int_amort in 0i64..=100,
        interest in 0i64..=300,
        tax in -200i64..=500,
        non_op in -300i64..=300,
        d_rec in -200i64..=200,
        d_inv in -200i64..=200,
        d_ap in -200i64..=200,
        capex in 0i64..=500,
        ppe_rev in -300i64..=300,
        int_imp in 0i64..=100,
        d_ltd in -300i64..=300,
        com_div in 0i64..=200,
        com_iss in -200i64..=200,
        fx in -100i64..=100,
    ) {
        let state = sample_state(2_000);
        let fy26 = fy(2026);
        let proposal = PeriodFlowProposal {
            revenue: nn_usd(revenue),
            cash_operating_expenses: nn_usd(opex),
            depreciation_and_amortization_ppe: nn_usd(dep),
            intangible_amortization: nn_usd(int_amort),
            fixed_interest_expense: nn_usd(interest),
            lease_equivalent_charges: nn_usd(0),
            income_tax_expense: usd(tax),
            non_operating_cash_items: usd(non_op),
            delta_receivables: usd(d_rec),
            delta_inventories: usd(d_inv),
            delta_other_current_assets: usd(0),
            delta_trade_and_accrued_current_liabilities: usd(d_ap),
            delta_other_non_current_liabilities: usd(0),
            capital_expenditures: nn_usd(capex),
            ppe_disposals_book_value: nn_usd(0),
            intangible_additions: nn_usd(0),
            ppe_revaluations_and_impairments: usd(ppe_rev),
            intangible_impairments: nn_usd(int_imp),
            net_short_term_debt_change: usd(0),
            net_long_term_debt_change: usd(d_ltd),
            net_prior_equity_change: usd(0),
            preferred_dividends_paid: nn_usd(0),
            common_dividends_paid: nn_usd(com_div),
            net_common_equity_issuance: usd(com_iss),
            fx_cash_translation: usd(fx),
            net_share_count_change: Decimal::ZERO,
        };

        if let Ok(transition) = AdmissiblePeriodTransition::try_apply(&state, fy26, proposal) {
            // Core double-entry theorem: ending total equity derived from the
            // balance sheet equals ending equity derived from the equity bridge.
            prop_assert_eq!(
                transition.ending().total_equity(),
                transition.equity_bridge().ending_equity()
            );
            // Balance sheet reconciles identically.
            prop_assert_eq!(
                transition.ending().balance_sheet().assets(),
                transition.ending().balance_sheet().liabilities()
                    .checked_add(transition.ending().balance_sheet().equity())
                    .unwrap()
            );
            // Clean-surplus bypass discrepancy equals exact sum of OCI + impairments.
            let trajectory = FundamentalTrajectory::try_from_proposals(
                cutoff(),
                state,
                [(fy26, proposal)],
            ).unwrap();
            let cs = trajectory.clean_surplus().unwrap();
            prop_assert_eq!(
                cs.bypass_surplus_discrepancy(),
                usd(fx + ppe_rev - int_imp)
            );
        }
    }
}

#[test]
fn honored_firm_reverts_downward_and_reversion_parameters_revalidate_on_serde() {
    assert_eq!(
        ReversionTarget::try_new(Decimal::new(20, 2), Decimal::new(10, 2)),
        Err(InvalidReversionTarget::InvertedBand)
    );

    let input = StructuralReversionParametersInput {
        initial_revenue: nn_usd(2_000),
        initial_operating_margin: Decimal::new(30, 2), // Abnormally honored 30% margin.
        equilibrium_operating_margin: Decimal::new(14, 2),
        margin_reversion_speed: Decimal::new(40, 2),
        revenue_growth_drift: Decimal::new(2, 2),
        revenue_growth_volatility: Decimal::new(3, 2),
        margin_volatility: Decimal::new(1, 2),
        depreciation_rate_on_ppe: Decimal::new(8, 2),
        capex_to_depreciation_ratio: Decimal::ONE,
        effective_debt_interest_rate: Decimal::new(4, 2),
        preferred_dividend_rate: Decimal::new(5, 2),
        effective_tax_rate: Decimal::new(25, 2),
        common_dividend_payout_ratio: Decimal::new(30, 2),
        short_term_debt_paydown_fraction: Decimal::ZERO,
    };
    let params = StructuralReversionParameters::try_new(input).unwrap();
    let json = serde_json::to_string(&params).unwrap();
    assert_eq!(
        serde_json::from_str::<StructuralReversionParameters>(&json).unwrap(),
        params
    );
    assert!(
        serde_json::from_str::<StructuralReversionParameters>(
            &json.replace("\"0.40\"", "\"1.50\"")
        )
        .is_err()
    );

    let mut bad = input;
    bad.margin_reversion_speed = Decimal::new(12, 1);
    assert_eq!(
        StructuralReversionParameters::try_new(bad),
        Err(InvalidReversionParameters::OutOfUnitInterval(
            "margin_reversion_speed"
        ))
    );

    let model = StructuralReversionModel::new(params);
    let periods = [fy(2026), fy(2027), fy(2028), fy(2029), fy(2030), fy(2031)];
    let paths: Vec<_> = (1_u64..=20)
        .map(|seed| {
            FundamentalTrajectory::rollout(
                cutoff(),
                sample_state(600),
                periods,
                &model,
                &mut XorShiftSampler(seed * 7919),
            )
            .unwrap()
        })
        .collect();
    let ensemble = TrajectoryEnsemble::try_new(paths).unwrap();
    let target = ReversionTarget::try_new(Decimal::new(11, 2), Decimal::new(18, 2)).unwrap();
    let rev = ensemble.reversion_horizon_distribution(target);
    assert_eq!(rev.sample_count(), 20);
    assert!(rev.reverted_count() >= 18);
    assert!(rev.median_periods().unwrap() <= 5);
}

struct ConstantSampler(f64);

impl DeterministicUnitSampler for ConstantSampler {
    fn next_unit(&mut self) -> f64 {
        self.0
    }
}

#[allow(clippy::too_many_lines)]
#[test]
fn reversion_model_fails_closed_on_currency_mismatch_non_finite_draws_and_subcent_stocks() {
    let base_input = StructuralReversionParametersInput {
        initial_revenue: nn_usd(1_000),
        initial_operating_margin: Decimal::new(15, 2),
        equilibrium_operating_margin: Decimal::new(15, 2),
        margin_reversion_speed: Decimal::new(30, 2),
        revenue_growth_drift: Decimal::ZERO,
        revenue_growth_volatility: Decimal::ZERO,
        margin_volatility: Decimal::ZERO,
        depreciation_rate_on_ppe: Decimal::ONE,
        capex_to_depreciation_ratio: Decimal::ZERO,
        effective_debt_interest_rate: Decimal::ZERO,
        preferred_dividend_rate: Decimal::ZERO,
        effective_tax_rate: Decimal::ZERO,
        common_dividend_payout_ratio: Decimal::ZERO,
        short_term_debt_paydown_fraction: Decimal::ONE,
    };

    // Out-of-range equilibrium margin rejected.
    let mut bad_eq = base_input;
    bad_eq.equilibrium_operating_margin = Decimal::new(95, 2);
    assert_eq!(
        StructuralReversionParameters::try_new(bad_eq),
        Err(InvalidReversionParameters::OutOfMarginRange(
            "equilibrium_operating_margin"
        ))
    );

    // Over-precision decimal JSON string rejected without silent rounding.
    let params = StructuralReversionParameters::try_new(base_input).unwrap();
    let json = serde_json::to_string(&params).unwrap();
    assert!(
        serde_json::from_str::<StructuralReversionParameters>(
            &json.replace("\"0.30\"", "\"0.12345678901234567890123456789\"")
        )
        .is_err()
    );

    let model = StructuralReversionModel::new(params);

    // Non-finite and out-of-range sampler draws fail closed instead of clamping silently.
    for invalid_draw in [f64::NAN, f64::INFINITY, -0.1, 1.0, 1.5] {
        assert_eq!(
            FundamentalTrajectory::rollout(
                cutoff(),
                sample_state(500),
                [fy(2026)],
                &model,
                &mut ConstantSampler(invalid_draw),
            ),
            Err(RolloutError::Model(
                StructuralReversionError::InvalidSamplerDraw
            ))
        );
    }

    // Currency mismatch between model parameters and firm state fails closed.
    let eur_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-eur").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::IFRS,
        cash_assets: NonNegativeMoney::zero(EUR),
        receivables: NonNegativeMoney::zero(EUR),
        inventories: NonNegativeMoney::zero(EUR),
        other_current_assets: NonNegativeMoney::zero(EUR),
        net_fixed_assets: NonNegativeMoney::zero(EUR),
        intangible_assets: NonNegativeMoney::zero(EUR),
        trade_and_accrued_current_liabilities: NonNegativeMoney::zero(EUR),
        short_term_debt: NonNegativeMoney::zero(EUR),
        long_term_debt: NonNegativeMoney::zero(EUR),
        other_non_current_liabilities: NonNegativeMoney::zero(EUR),
        prior_equity_claims: NonNegativeMoney::zero(EUR),
        outstanding_shares: OutstandingShares::new(ShareQuantity::zero()),
    })
    .unwrap();
    assert_eq!(
        FundamentalTrajectory::rollout(
            cutoff(),
            eur_state,
            [fy(2026)],
            &model,
            &mut ConstantSampler(0.5),
        ),
        Err(RolloutError::Model(
            StructuralReversionError::CurrencyMismatch {
                expected: USD,
                actual: EUR,
            }
        ))
    );

    // Sub-cent stocks on both sides of the half-cent boundary ($0.004 and $0.006)
    // fully depreciate and retire to zero at rate 1.0, and clamp safely at fractional rates.
    for millis in [4_i64, 6_i64] {
        let subcent = NonNegativeMoney::new(Decimal::new(millis, 3), USD).unwrap();
        let subcent_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
            firm: FirmId::new("firm-subcent").unwrap(),
            as_of: date(2025, 12, 31),
            known_at: cutoff(),
            basis: Basis::US_GAAP,
            cash_assets: nn_usd(500),
            receivables: nn_usd(0),
            inventories: nn_usd(0),
            other_current_assets: nn_usd(0),
            net_fixed_assets: subcent,
            intangible_assets: nn_usd(0),
            trade_and_accrued_current_liabilities: nn_usd(0),
            short_term_debt: subcent,
            long_term_debt: nn_usd(0),
            other_non_current_liabilities: nn_usd(0),
            prior_equity_claims: nn_usd(0),
            outstanding_shares: OutstandingShares::new(
                ShareQuantity::new(Decimal::from(10)).unwrap(),
            ),
        })
        .unwrap();
        let traj = FundamentalTrajectory::rollout(
            cutoff(),
            subcent_state,
            [fy(2026)],
            &model,
            &mut ConstantSampler(0.5),
        )
        .unwrap();
        assert!(traj.is_going_concern());
        assert_eq!(
            traj.terminal_state().net_fixed_assets(),
            NonNegativeMoney::zero(USD)
        );
        assert_eq!(
            traj.terminal_state().short_term_debt(),
            NonNegativeMoney::zero(USD)
        );
    }

    let mut half_rate_input = base_input;
    half_rate_input.depreciation_rate_on_ppe = Decimal::new(5, 1);
    half_rate_input.short_term_debt_paydown_fraction = Decimal::new(5, 1);
    let half_model = StructuralReversionModel::new(
        StructuralReversionParameters::try_new(half_rate_input).unwrap(),
    );
    let twelve_millis = NonNegativeMoney::new(Decimal::new(12, 3), USD).unwrap();
    let six_millis = NonNegativeMoney::new(Decimal::new(6, 3), USD).unwrap();
    let frac_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-frac-subcent").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(500),
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_assets: twelve_millis,
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: six_millis,
        long_term_debt: nn_usd(0),
        other_non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(10)).unwrap()),
    })
    .unwrap();
    let frac_traj = FundamentalTrajectory::rollout(
        cutoff(),
        frac_state,
        [fy(2026)],
        &half_model,
        &mut ConstantSampler(0.5),
    )
    .unwrap();
    // 0.012 * 0.5 = 0.006 -> rounds to 0.01 -> ending PP&E = 0.002.
    assert_eq!(
        frac_traj.terminal_state().net_fixed_assets().amount(),
        Decimal::new(2, 3)
    );
    // 0.006 * 0.5 = 0.003 -> rounds to 0.00 -> subcent residual carries forward.
    assert_eq!(
        frac_traj.terminal_state().short_term_debt().amount(),
        Decimal::new(6, 3)
    );
}

#[test]
fn reversion_target_contains_ratio_and_serde_are_exact() {
    let target = ReversionTarget::try_new(
        Decimal::from_str_exact("0.3333333333333333333333333333").unwrap(),
        Decimal::from_str_exact("0.3333333333333333333333333334").unwrap(),
    )
    .unwrap();
    // Exact 1/3 lies strictly between 0.333...3333 and 0.333...3334.
    assert!(target.contains_ratio(Decimal::ONE, Decimal::from(3)));
    // Exact 1/3 is strictly above 0.333...3333.
    let below = ReversionTarget::try_new(
        Decimal::ZERO,
        Decimal::from_str_exact("0.3333333333333333333333333333").unwrap(),
    )
    .unwrap();
    assert!(!below.contains_ratio(Decimal::ONE, Decimal::from(3)));
    // Zero denominator never matches.
    assert!(!target.contains_ratio(Decimal::ONE, Decimal::ZERO));
    // ReversionTarget revalidates and rejects over-precision strings on serde.
    let json = serde_json::to_string(&target).unwrap();
    assert_eq!(
        serde_json::from_str::<ReversionTarget>(&json).unwrap(),
        target
    );
    assert!(
        serde_json::from_str::<ReversionTarget>(
            r#"{"lower_operating_margin":"0.5","upper_operating_margin":"0.1"}"#
        )
        .is_err()
    );
    assert!(
        serde_json::from_str::<ReversionTarget>(
            r#"{"lower_operating_margin":"0.12345678901234567890123456789","upper_operating_margin":"0.5"}"#
        )
        .is_err()
    );

    // Malformed oversized string with control characters produces a bounded, redacted diagnostic.
    let mut payload = String::from("bad\u{001b}\n");
    payload.push_str(&"9".repeat(10_000));
    let raw_json = serde_json::json!({
        "lower_operating_margin": payload,
        "upper_operating_margin": "0.5"
    })
    .to_string();
    let err = serde_json::from_str::<ReversionTarget>(&raw_json)
        .unwrap_err()
        .to_string();
    assert!(err.len() < 256, "diagnostic too large: {}", err.len());
    assert!(!err.bytes().any(|b| b.is_ascii_control()));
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
fn insolvent_settlement_exhausts_cash_deducts_shortfall_and_discounts_at_failure_period() {
    let lens = sample_lens(TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation);

    // 1. Cash-only firm ($100 cash, $0 other assets/liabilities) with a $150 period-1 loss:
    // cash is exhausted, $50 shortfall becomes unpaid obligation, intrinsic value is $0.
    let cash_only = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-cash-only").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(100),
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
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(10)).unwrap()),
    })
    .unwrap();
    let mut loss_150 = zero_proposal();
    loss_150.cash_operating_expenses = nn_usd(150);

    let traj1 =
        FundamentalTrajectory::try_from_proposals(cutoff(), cash_only, [(fy(2026), loss_150)])
            .unwrap();
    assert!(matches!(
        traj1.status(),
        TrajectoryStatus::LiquidityInsolvency {
            failed_period,
            cash_shortfall,
            ..
        } if failed_period == fy(2026) && cash_shortfall == nn_usd(50)
    ));
    assert_eq!(traj1.terminal_state().cash_assets(), nn_usd(0));
    assert_eq!(traj1.terminal_state().short_term_debt(), nn_usd(50));
    let val1 = TrajectoryValuation::evaluate(&traj1, lens).unwrap();
    assert_eq!(val1.terminal_ncav(), usd(-50));
    assert_eq!(val1.terminal_liquidating_value(), usd(-50));
    assert_eq!(val1.intrinsic_equity_value(), nn_usd(0));

    // 2. Period-1 $40 dividend (PV = 40 * 0.92 = 36.80) followed by period-2 insolvency
    // with $50 shortfall and $500 PP&E (15% realization = $75 -> $25 net liquidation
    // discounted at period 2 by 0.92^2 = 0.8464 -> PV = 21.16; total = 57.96).
    let with_ppe = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-ppe").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(140),
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_assets: nn_usd(500),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: nn_usd(0),
        long_term_debt: nn_usd(0),
        other_non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(10)).unwrap()),
    })
    .unwrap();
    let mut div_40 = zero_proposal();
    div_40.common_dividends_paid = nn_usd(40);
    let traj2 = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        with_ppe,
        [(fy(2026), div_40), (fy(2027), loss_150)],
    )
    .unwrap();
    let val2 = TrajectoryValuation::evaluate(&traj2, lens).unwrap();
    assert_eq!(
        val2.pv_common_cash_distributions(),
        Money::new(Decimal::new(3680, 2), USD)
    );
    assert_eq!(val2.terminal_liquidating_value(), usd(25));
    assert_eq!(
        val2.intrinsic_equity_value().amount(),
        Decimal::new(5796, 2)
    );
}

struct FixedProposalModel(PeriodFlowProposal);

impl FundamentalTransitionModel for FixedProposalModel {
    type Error = Infallible;

    fn propose_period<S: DeterministicUnitSampler>(
        &self,
        _current_state: &FirmFundamentalState,
        _history: &[AdmissiblePeriodTransition],
        _period: FiscalPeriod,
        _sampler: &mut S,
    ) -> Result<PeriodFlowProposal, Self::Error> {
        Ok(self.0)
    }
}

#[test]
fn simultaneous_cash_exhaustion_and_non_cash_violation_rejects_rather_than_becoming_insolvency() {
    let state = sample_state(20);

    // 1. Exhausts cash AND retires more shares than exist (-1000 vs 100 outstanding).
    let mut bad_shares = zero_proposal();
    bad_shares.cash_operating_expenses = nn_usd(500);
    bad_shares.net_share_count_change = Decimal::from(-1_000);
    assert!(matches!(
        FundamentalTrajectory::try_from_proposals(
            cutoff(),
            state.clone(),
            [(fy(2026), bad_shares)]
        ),
        Err(InvalidTrajectory::Transition(
            InadmissibleTransition::Shares(_)
        ))
    ));
    assert!(matches!(
        FundamentalTrajectory::rollout(
            cutoff(),
            state.clone(),
            [fy(2026)],
            &FixedProposalModel(bad_shares),
            &mut ConstantSampler(0.5),
        ),
        Err(RolloutError::Trajectory(InvalidTrajectory::Transition(
            InadmissibleTransition::Shares(_)
        )))
    ));

    // 2. Exhausts cash AND supplies EUR PP&E revaluation against a USD state.
    let mut bad_currency = zero_proposal();
    bad_currency.cash_operating_expenses = nn_usd(500);
    bad_currency.ppe_revaluations_and_impairments = Money::new(Decimal::from(10), EUR);
    assert!(matches!(
        FundamentalTrajectory::try_from_proposals(
            cutoff(),
            state.clone(),
            [(fy(2026), bad_currency)]
        ),
        Err(InvalidTrajectory::Transition(
            InadmissibleTransition::FixedAssets(_)
        ))
    ));
    assert!(matches!(
        FundamentalTrajectory::rollout(
            cutoff(),
            state,
            [fy(2026)],
            &FixedProposalModel(bad_currency),
            &mut ConstantSampler(0.5),
        ),
        Err(RolloutError::Trajectory(InvalidTrajectory::Transition(
            InadmissibleTransition::FixedAssets(_)
        )))
    ));
}

#[test]
fn causality_rejects_future_economic_date_and_backdated_trajectory_cutoffs() {
    let march: KnowledgeTime = "2026-03-01T00:00:00Z".parse().unwrap();
    let january: KnowledgeTime = "2026-01-15T00:00:00Z".parse().unwrap();

    // Observed state cannot have economic instant after its knowledge cutoff.
    assert_eq!(
        FirmFundamentalState::try_new(FirmFundamentalStateInput {
            firm: FirmId::new("firm-future").unwrap(),
            as_of: date(2026, 6, 30),
            known_at: march,
            basis: Basis::US_GAAP,
            cash_assets: nn_usd(100),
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
            outstanding_shares: OutstandingShares::new(
                ShareQuantity::new(Decimal::from(10)).unwrap()
            ),
        }),
        Err(
            InvalidFirmFundamentalState::EconomicDateAfterKnowledgeTime {
                as_of: date(2026, 6, 30),
                known_at: march,
            }
        )
    );

    // State known at March cannot be backdated to a January trajectory cutoff.
    let march_state = sample_state(500);
    assert_eq!(
        FundamentalTrajectory::try_from_proposals(january, march_state.clone(), []),
        Err(InvalidTrajectory::CutoffPrecedesStateKnowledge {
            state_known_at: march,
            trajectory_cutoff: january,
        })
    );
    assert_eq!(
        FundamentalTrajectory::rollout(
            january,
            march_state.clone(),
            [fy(2026)],
            &FixedProposalModel(steady_proposal()),
            &mut ConstantSampler(0.5),
        ),
        Err(RolloutError::Trajectory(
            InvalidTrajectory::CutoffPrecedesStateKnowledge {
                state_known_at: march,
                trajectory_cutoff: january,
            }
        ))
    );

    // A projected future state (as_of = 2026-12-31, known_at = 2026-03-01) cannot
    // seed a new trajectory labeled at the earlier 2026-03-01 cutoff.
    let projected =
        AdmissiblePeriodTransition::try_apply(&march_state, fy(2026), steady_proposal())
            .unwrap()
            .ending()
            .clone();
    assert_eq!(
        FundamentalTrajectory::try_from_proposals(march, projected.clone(), []),
        Err(InvalidTrajectory::InitialStateAfterCutoff {
            initial_as_of: date(2026, 12, 31),
            trajectory_cutoff: march,
        })
    );
    assert_eq!(
        FundamentalTrajectory::rollout(
            march,
            projected,
            [fy(2027)],
            &FixedProposalModel(steady_proposal()),
            &mut ConstantSampler(0.5),
        ),
        Err(RolloutError::Trajectory(
            InvalidTrajectory::InitialStateAfterCutoff {
                initial_as_of: date(2026, 12, 31),
                trajectory_cutoff: march,
            }
        ))
    );
}

#[test]
fn long_horizon_pv_liquidation_only_and_non_operating_earnings_policies_hold() {
    // 1. 20 successive $2 distributions at 0.92 discount factor succeed past the
    // 14-period scale-28 boundary without MoneyError::Inexact.
    let mut dist_2 = zero_proposal();
    dist_2.revenue = nn_usd(10);
    dist_2.common_dividends_paid = nn_usd(2);
    let proposals: Vec<_> = (2026_u16..2046_u16).map(|y| (fy(y), dist_2)).collect();
    let long_traj =
        FundamentalTrajectory::try_from_proposals(cutoff(), sample_state(500), proposals).unwrap();
    let lens = sample_lens(TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation);
    let long_val = TrajectoryValuation::evaluate(&long_traj, lens).unwrap();
    // 2 * 0.92 * (1 - 0.92^20) / (1 - 0.92) ≈ 18.65997
    assert!(long_val.pv_common_cash_distributions().amount() > Decimal::new(1865, 2));
    assert!(long_val.pv_common_cash_distributions().amount() < Decimal::new(1867, 2));

    // 2. LiquidationFloorOnly skips earning-power multiplication even with Decimal::MAX multiplier.
    let liq_lens = ValuationLens::try_new(
        Decimal::MAX,
        Decimal::new(92, 2),
        lens.liquidation_schedule(),
        TerminalFloorPolicy::LiquidationFloorOnly,
    )
    .unwrap();
    let liq_val = TrajectoryValuation::evaluate(&long_traj, liq_lens).unwrap();
    assert!(liq_val.intrinsic_equity_value().amount() > Decimal::ZERO);

    // 3. average_common_earning_power reflects balance_for_common including non_operating_cash_items.
    let mut with_non_op = zero_proposal();
    with_non_op.revenue = nn_usd(100);
    with_non_op.non_operating_cash_items = usd(50);
    let non_op_traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        sample_state(500),
        [(fy(2026), with_non_op)],
    )
    .unwrap();
    let non_op_val = TrajectoryValuation::evaluate(&non_op_traj, lens).unwrap();
    assert_eq!(non_op_val.average_common_earning_power(), usd(150));
}

#[test]
fn trajectory_cutoff_propagates_to_projected_and_settlement_states() {
    let jan1: KnowledgeTime = "2026-01-01T00:00:00Z".parse().unwrap();
    let feb1: KnowledgeTime = "2026-02-01T00:00:00Z".parse().unwrap();
    let mar1: KnowledgeTime = "2026-03-01T00:00:00Z".parse().unwrap();
    let jan_period =
        FiscalPeriod::new(date(2026, 1, 1), date(2026, 1, 31), Month::JANUARY).unwrap();
    let feb_period =
        FiscalPeriod::new(date(2026, 2, 1), date(2026, 2, 28), Month::FEBRUARY).unwrap();

    let jan_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-prop").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: jan1,
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(500),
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
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(10)).unwrap()),
    })
    .unwrap();

    // A trajectory built under March 1 cutoff stamps its projected ending state with March 1.
    let mar_traj = FundamentalTrajectory::try_from_proposals(
        mar1,
        jan_state.clone(),
        [(jan_period, zero_proposal())],
    )
    .unwrap();
    let projected = mar_traj.terminal_state().clone();
    assert_eq!(projected.as_of(), date(2026, 1, 31));
    assert_eq!(projected.known_at(), mar1);

    // Reusing that projected state under an intermediate February 1 cutoff must fail closed.
    assert_eq!(
        FundamentalTrajectory::try_from_proposals(feb1, projected.clone(), []),
        Err(InvalidTrajectory::CutoffPrecedesStateKnowledge {
            state_known_at: mar1,
            trajectory_cutoff: feb1,
        })
    );
    assert_eq!(
        FundamentalTrajectory::rollout(
            feb1,
            projected,
            [feb_period],
            &FixedProposalModel(zero_proposal()),
            &mut ConstantSampler(0.5),
        ),
        Err(RolloutError::Trajectory(
            InvalidTrajectory::CutoffPrecedesStateKnowledge {
                state_known_at: mar1,
                trajectory_cutoff: feb1,
            }
        ))
    );

    // Settlement state from an insolvent March 1 rollout also carries March 1 provenance.
    let mut insolv = zero_proposal();
    insolv.cash_operating_expenses = nn_usd(600);
    let mar_insolv = FundamentalTrajectory::rollout(
        mar1,
        jan_state,
        [jan_period],
        &FixedProposalModel(insolv),
        &mut ConstantSampler(0.5),
    )
    .unwrap();
    assert_eq!(mar_insolv.terminal_state().known_at(), mar1);
    assert_eq!(
        FundamentalTrajectory::try_from_proposals(feb1, mar_insolv.terminal_state().clone(), []),
        Err(InvalidTrajectory::CutoffPrecedesStateKnowledge {
            state_known_at: mar1,
            trajectory_cutoff: feb1,
        })
    );
}

#[allow(clippy::too_many_lines)]
#[test]
fn failed_period_common_issuance_and_dividends_conserve_valuation_consistently() {
    let full_recv_lens = ValuationLens::try_new(
        Decimal::from(10),
        Decimal::ONE,
        LiquidationRealizationSchedule {
            cash_assets: RealizationFactor::ONE,
            receivables: RealizationFactor::ONE,
            inventories: RealizationFactor::ZERO,
            other_current_assets: RealizationFactor::ZERO,
            net_fixed_and_misc_tangible_assets: RealizationFactor::ZERO,
            intangible_assets: RealizationFactor::ZERO,
        },
        TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    )
    .unwrap();

    let state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-owner-flow").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(0),
        receivables: nn_usd(100),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_assets: nn_usd(0),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: nn_usd(0),
        long_term_debt: nn_usd(0),
        other_non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(10)).unwrap()),
    })
    .unwrap();

    // 1. Baseline: $40 operating loss -> $40 shortfall, $60 liquidation, $60 equity value.
    let mut base_loss = zero_proposal();
    base_loss.cash_operating_expenses = nn_usd(40);
    let base_traj =
        FundamentalTrajectory::try_from_proposals(cutoff(), state.clone(), [(fy(2026), base_loss)])
            .unwrap();
    let base_val = TrajectoryValuation::evaluate(&base_traj, full_recv_lens).unwrap();
    assert_eq!(base_val.terminal_liquidating_value(), usd(60));
    assert_eq!(base_val.pv_common_cash_distributions(), usd(0));
    assert_eq!(base_val.intrinsic_equity_value(), nn_usd(60));

    // 2. With $20 common issuance: shortfall drops to $20, liquidation rises to $80,
    // reconciled against -$20 issuance before flooring -> equity value remains $60.
    let mut with_issuance = base_loss;
    with_issuance.net_common_equity_issuance = usd(20);
    let iss_traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        state.clone(),
        [(fy(2026), with_issuance)],
    )
    .unwrap();
    let iss_val = TrajectoryValuation::evaluate(&iss_traj, full_recv_lens).unwrap();
    assert_eq!(iss_val.terminal_liquidating_value(), usd(80));
    assert_eq!(iss_val.pv_common_cash_distributions(), usd(0));
    assert_eq!(iss_val.intrinsic_equity_value(), nn_usd(60));

    // 3. With $15 common dividend: shortfall rises to $55, liquidation drops to $45,
    // reconciled against +$15 distribution before flooring -> equity value remains $60.
    let mut with_div = base_loss;
    with_div.common_dividends_paid = nn_usd(15);
    let div_traj =
        FundamentalTrajectory::try_from_proposals(cutoff(), state.clone(), [(fy(2026), with_div)])
            .unwrap();
    let div_val = TrajectoryValuation::evaluate(&div_traj, full_recv_lens).unwrap();
    assert_eq!(div_val.terminal_liquidating_value(), usd(45));
    assert_eq!(div_val.pv_common_cash_distributions(), usd(0));
    assert_eq!(div_val.intrinsic_equity_value(), nn_usd(60));

    // 4. Distribution exceeding residual liquidation value ($80 dividend > $60 residual):
    // terminal_liquidating_value = -$20, reconciled with +$80 -> equity value remains $60.
    let mut excess_div = base_loss;
    excess_div.common_dividends_paid = nn_usd(80);
    let excess_traj =
        FundamentalTrajectory::try_from_proposals(cutoff(), state, [(fy(2026), excess_div)])
            .unwrap();
    let excess_val = TrajectoryValuation::evaluate(&excess_traj, full_recv_lens).unwrap();
    assert_eq!(excess_val.terminal_liquidating_value(), usd(-20));
    assert_eq!(excess_val.intrinsic_equity_value(), nn_usd(60));

    // 5. Zero-asset, zero-liability firm proposing a $100 unfunded common dividend:
    // shortfall = $100, liquidating value = -$100, reconciled with +$100 -> $0 equity value.
    let empty_state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-empty").unwrap(),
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
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(10)).unwrap()),
    })
    .unwrap();
    let mut unfunded_div = zero_proposal();
    unfunded_div.common_dividends_paid = nn_usd(100);
    let empty_traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        empty_state,
        [(fy(2026), unfunded_div)],
    )
    .unwrap();
    let empty_val = TrajectoryValuation::evaluate(&empty_traj, full_recv_lens).unwrap();
    assert_eq!(empty_val.terminal_liquidating_value(), usd(-100));
    assert_eq!(empty_val.intrinsic_equity_value(), nn_usd(0));
}

#[test]
fn period_flow_proposal_net_share_count_change_enforces_exact_decimal_serde() {
    let prop = steady_proposal();
    let json = serde_json::to_string(&prop).unwrap();
    assert_eq!(
        serde_json::from_str::<PeriodFlowProposal>(&json).unwrap(),
        prop
    );

    // Numeric JSON value (not a quoted exact decimal string) must be rejected.
    let numeric_json = json.replace(
        "\"net_share_count_change\":\"0\"",
        "\"net_share_count_change\":-100.0",
    );
    assert!(serde_json::from_str::<PeriodFlowProposal>(&numeric_json).is_err());

    // Over-precision retirement string must fail closed instead of silently rounding.
    let over_prec_json = json.replace(
        "\"net_share_count_change\":\"0\"",
        "\"net_share_count_change\":\"-100.00000000000000000000000000001\"",
    );
    assert!(serde_json::from_str::<PeriodFlowProposal>(&over_prec_json).is_err());
}

#[test]
fn cash_shortfall_handles_canceling_overflowing_intermediate_sums() {
    let max_cash = NonNegativeMoney::new(Decimal::MAX, USD).unwrap();
    let state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-max-cash").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: max_cash,
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_assets: nn_usd(0),
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: nn_usd(0),
        long_term_debt: nn_usd(2),
        other_non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(10)).unwrap()),
    })
    .unwrap();

    // Beginning cash = MAX, OCF = +1, CapEx = -MAX, LTD repayment = -2 -> exact ending cash = -1.
    let mut proposal = zero_proposal();
    proposal.revenue = nn_usd(1);
    proposal.capital_expenditures = max_cash;
    proposal.net_long_term_debt_change = usd(-2);

    assert_eq!(
        AdmissiblePeriodTransition::try_apply(&state, fy(2026), proposal),
        Err(InadmissibleTransition::LiquidityInsolvency {
            currency: USD,
            cash_shortfall: nn_usd(1),
        })
    );
}

#[test]
fn subcent_earnings_cap_tax_and_dividend_payout_at_positive_base() {
    let four_millis = NonNegativeMoney::new(Decimal::new(4, 3), USD).unwrap();
    let state = FirmFundamentalState::try_new(FirmFundamentalStateInput {
        firm: FirmId::new("firm-subcent-earn").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(0),
        receivables: nn_usd(0),
        inventories: nn_usd(0),
        other_current_assets: nn_usd(0),
        net_fixed_assets: four_millis,
        intangible_assets: nn_usd(0),
        trade_and_accrued_current_liabilities: nn_usd(0),
        short_term_debt: four_millis,
        long_term_debt: nn_usd(0),
        other_non_current_liabilities: nn_usd(0),
        prior_equity_claims: nn_usd(0),
        outstanding_shares: OutstandingShares::new(ShareQuantity::new(Decimal::from(10)).unwrap()),
    })
    .unwrap();

    let make_params = |tax_rate: Decimal, payout_rate: Decimal| {
        StructuralReversionParameters::try_new(StructuralReversionParametersInput {
            initial_revenue: NonNegativeMoney::new(Decimal::new(1, 2), USD).unwrap(), // $0.01
            initial_operating_margin: Decimal::new(6, 1),
            equilibrium_operating_margin: Decimal::new(6, 1),
            margin_reversion_speed: Decimal::ZERO,
            revenue_growth_drift: Decimal::ZERO,
            revenue_growth_volatility: Decimal::ZERO,
            margin_volatility: Decimal::ZERO,
            depreciation_rate_on_ppe: Decimal::ONE,
            capex_to_depreciation_ratio: Decimal::ZERO,
            effective_debt_interest_rate: Decimal::ZERO,
            preferred_dividend_rate: Decimal::ZERO,
            effective_tax_rate: tax_rate,
            common_dividend_payout_ratio: payout_rate,
            short_term_debt_paydown_fraction: Decimal::ONE,
        })
        .unwrap()
    };

    // 100% common payout on $0.006 earnings pays exact $0.006 (not $0.01), leaving $0 cash.
    let full_payout = StructuralReversionModel::new(make_params(Decimal::ZERO, Decimal::ONE));
    let traj_payout = FundamentalTrajectory::rollout(
        cutoff(),
        state.clone(),
        [fy(2026)],
        &full_payout,
        &mut ConstantSampler(0.5),
    )
    .unwrap();
    assert!(traj_payout.is_going_concern());
    assert_eq!(traj_payout.terminal_state().cash_assets(), nn_usd(0));
    assert_eq!(
        traj_payout.transitions()[0]
            .proposal()
            .common_dividends_paid
            .amount(),
        Decimal::new(6, 3)
    );

    // 100% tax and 90% fractional tax on $0.006 earnings cap at exact $0.006 (never $0.01).
    for tax_rate in [Decimal::ONE, Decimal::new(9, 1)] {
        let tax_model = StructuralReversionModel::new(make_params(tax_rate, Decimal::ZERO));
        let traj_tax = FundamentalTrajectory::rollout(
            cutoff(),
            state.clone(),
            [fy(2026)],
            &tax_model,
            &mut ConstantSampler(0.5),
        )
        .unwrap();
        assert!(traj_tax.is_going_concern());
        assert_eq!(traj_tax.terminal_state().cash_assets(), nn_usd(0));
        assert_eq!(
            traj_tax.transitions()[0]
                .proposal()
                .income_tax_expense
                .amount(),
            Decimal::new(6, 3)
        );
    }
}

#[test]
fn ensemble_dispersion_handles_mixed_magnitude_repeating_decimal_valuations() {
    let mut earn_1 = zero_proposal();
    earn_1.revenue = nn_usd(1);
    let mut earn_100 = zero_proposal();
    earn_100.revenue = nn_usd(100);

    // 3-period paths with total common earnings $1 (avg 1/3) and $300 (avg $100).
    let low_traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        sample_state(100),
        [
            (fy(2026), earn_1),
            (fy(2027), zero_proposal()),
            (fy(2028), zero_proposal()),
        ],
    )
    .unwrap();
    let high_traj = FundamentalTrajectory::try_from_proposals(
        cutoff(),
        sample_state(100),
        [
            (fy(2026), earn_100),
            (fy(2027), earn_100),
            (fy(2028), earn_100),
        ],
    )
    .unwrap();

    let lens = ValuationLens::try_new(
        Decimal::ONE,
        Decimal::ONE,
        sample_lens(TerminalFloorPolicy::EarningPowerOnly).liquidation_schedule(),
        TerminalFloorPolicy::EarningPowerOnly,
    )
    .unwrap();
    let ensemble = TrajectoryEnsemble::try_new([low_traj, high_traj]).unwrap();
    let dist = ensemble.intrinsic_value_distribution(lens).unwrap();
    assert!(dist.full_range().amount() > Decimal::new(9966, 2));
    assert!(dist.full_range().amount() < Decimal::new(9967, 2));
}

#[test]
fn overprecision_serde_rejected_across_monetary_stocks_flows_revenue_and_shares() {
    let over_prec = "1.00000000000000000000000000001";

    // 1. PeriodFlowProposal NonNegativeMoney & Money fields.
    let prop_json = serde_json::to_string(&steady_proposal()).unwrap();
    let bad_opex = prop_json.replace(
        "\"cash_operating_expenses\":{\"amount\":\"800\"",
        &format!("\"cash_operating_expenses\":{{\"amount\":\"{over_prec}\""),
    );
    assert!(serde_json::from_str::<PeriodFlowProposal>(&bad_opex).is_err());
    let bad_tax = prop_json.replace(
        "\"income_tax_expense\":{\"amount\":\"60\"",
        &format!("\"income_tax_expense\":{{\"amount\":\"{over_prec}\""),
    );
    assert!(serde_json::from_str::<PeriodFlowProposal>(&bad_tax).is_err());

    // 2. FirmFundamentalStateInput stocks and outstanding_shares.
    let state_input = FirmFundamentalStateInput {
        firm: FirmId::new("firm-serde").unwrap(),
        as_of: date(2025, 12, 31),
        known_at: cutoff(),
        basis: Basis::US_GAAP,
        cash_assets: nn_usd(500),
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
    };
    let state_json = serde_json::to_string(&state_input).unwrap();
    assert_eq!(
        serde_json::from_str::<FirmFundamentalStateInput>(&state_json).unwrap(),
        state_input
    );
    let bad_cash = state_json.replace(
        "\"cash_assets\":{\"amount\":\"500\"",
        &format!("\"cash_assets\":{{\"amount\":\"{over_prec}\""),
    );
    assert!(serde_json::from_str::<FirmFundamentalStateInput>(&bad_cash).is_err());
    let bad_shares = state_json.replace(
        "\"outstanding_shares\":\"100\"",
        &format!("\"outstanding_shares\":\"{over_prec}\""),
    );
    assert!(serde_json::from_str::<FirmFundamentalStateInput>(&bad_shares).is_err());

    // 3. StructuralReversionParameters initial_revenue.
    let params = StructuralReversionParameters::try_new(StructuralReversionParametersInput {
        initial_revenue: nn_usd(1_000),
        initial_operating_margin: Decimal::new(15, 2),
        equilibrium_operating_margin: Decimal::new(15, 2),
        margin_reversion_speed: Decimal::new(30, 2),
        revenue_growth_drift: Decimal::ZERO,
        revenue_growth_volatility: Decimal::ZERO,
        margin_volatility: Decimal::ZERO,
        depreciation_rate_on_ppe: Decimal::ZERO,
        capex_to_depreciation_ratio: Decimal::ZERO,
        effective_debt_interest_rate: Decimal::ZERO,
        preferred_dividend_rate: Decimal::ZERO,
        effective_tax_rate: Decimal::ZERO,
        common_dividend_payout_ratio: Decimal::ZERO,
        short_term_debt_paydown_fraction: Decimal::ZERO,
    })
    .unwrap();
    let params_json = serde_json::to_string(&params).unwrap();
    let bad_rev = params_json.replace(
        "\"initial_revenue\":{\"amount\":\"1000\"",
        &format!("\"initial_revenue\":{{\"amount\":\"{over_prec}\""),
    );
    assert!(serde_json::from_str::<StructuralReversionParameters>(&bad_rev).is_err());

    // 4. Rollout validates first-period chronology before invoking the model or sampler.
    let model = StructuralReversionModel::new(params);
    assert!(matches!(
        FundamentalTrajectory::rollout(
            cutoff(),
            sample_state(500),
            [fy(2025)],
            &model,
            &mut ConstantSampler(f64::NAN),
        ),
        Err(RolloutError::Trajectory(InvalidTrajectory::Transition(
            InadmissibleTransition::NonAdvancingPeriod { .. }
        )))
    ));
}
