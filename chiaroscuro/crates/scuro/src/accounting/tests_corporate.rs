use proptest::prelude::*;
use rust_decimal::Decimal;

use crate::{
    AnnualCapitalDisciplineObservation, ArchetypeEvidence, BankFundamentalSnapshot,
    BankFundamentalSnapshotInput, CapitalDisciplineRegime, CivilDate, CorporateStructureError,
    CorporateStructureLayer, CorporateStructureLayerInput, CoverageOutcome, Currency,
    DeleveragingTrajectory, EconomicPeriod, FirmAccountingArchetype, FirmArchetypeRegistry,
    FirmArchetypeRevision, FirmId, GrossProfitDecomposition, GrossProfitDecompositionInput,
    InsurerFundamentalSnapshot, InsurerFundamentalSnapshotInput, InvalidArchetypeEvidence,
    InvalidArchetypeRegistry, InvalidBankSnapshot, InvalidDeleveragingTrajectory,
    InvalidStatutoryTaxRate, InvalidZombieStreakThreshold, KnowledgeTime, LeaseAccountingRegime,
    LeverageRegime, MAX_ARCHETYPE_TOTAL_REVISIONS, Money, MoneyError, Month, NonNegativeMoney,
    OperatingCapitalEfficiency, OperatingCapitalInput, OperatingCapitalRegime,
    OperatingLeverageOutcome, SelfFundedGrowthCheck, SeniorClaimKind, SeniorClaimTier,
    SeniorClaimWaterfall, StatutoryTaxRate, TaxReconciliation, TaxReconciliationInput,
    UnderwritingOutcome, UnknownArchetypePolicy, ZombieStreakThreshold,
};

fn usd(v: i64) -> Money {
    Money::new(Decimal::from(v), Currency::USD)
}

fn usd_nn(v: u64) -> NonNegativeMoney {
    NonNegativeMoney::try_from(Money::new(Decimal::from(v), Currency::USD)).unwrap()
}

fn eur_nn(v: u64) -> NonNegativeMoney {
    NonNegativeMoney::try_from(Money::new(Decimal::from(v), Currency::EUR)).unwrap()
}

fn year_period(year: u16) -> EconomicPeriod {
    EconomicPeriod::new(
        CivilDate::new(year, Month::new(1).unwrap(), 1).unwrap(),
        CivilDate::new(year, Month::new(12).unwrap(), 31).unwrap(),
    )
    .unwrap()
}

#[test]
fn corporate_structure_layer_enforces_subordination_dividend_stopper_and_land_lifo() {
    let layer = CorporateStructureLayer::try_new(CorporateStructureLayerInput {
        unrestricted_cash: usd_nn(120),
        restricted_cash: usd_nn(30),
        cross_shareholdings_and_investments: usd_nn(80),
        equity_method_investments: usd_nn(40),
        non_depreciable_land: usd_nn(50),
        lifo_reserve: usd_nn(25),
        right_of_use_assets: usd_nn(60),
        lease_liabilities: usd_nn(70),
        lease_regime: LeaseAccountingRegime::CapitalizedAsc842Ifrs16,
        subsidiary_debt: usd_nn(150),
        parent_debt: usd_nn(100),
        underfunded_pension_liability: usd_nn(30),
        non_controlling_interest: usd_nn(50),
        preferred_equity_effective_par: usd_nn(100),
        cumulative_preferred_arrears: usd_nn(15),
    })
    .unwrap();

    assert_eq!(layer.total_cash_and_restricted(), usd_nn(150));
    assert_eq!(layer.total_non_operating_investments(), usd_nn(120));
    assert_eq!(layer.total_financial_debt(), usd_nn(250));
    assert_eq!(layer.total_debt_and_debt_like_claims(), usd_nn(350));
    assert_eq!(layer.total_prior_equity_claims(), usd_nn(165));
    // Restricted cash is deliberately excluded from net debt.
    assert_eq!(layer.net_debt(), usd(230));
    assert_eq!(layer.net_debt_ex_cross_shareholdings(), usd(150));
    assert!(!layer.common_dividend_permitted());
    assert_eq!(
        layer.structural_subordination_share().unwrap(),
        Some(Decimal::from(200) / Decimal::from(415))
    );
    assert_eq!(
        layer.non_operating_asset_share(usd_nn(600)).unwrap(),
        Some(Decimal::new(4, 1))
    );
    assert_eq!(layer.depreciable_net_ppe(usd_nn(200)).unwrap(), usd_nn(150));
    assert_eq!(
        layer.depreciable_net_ppe(usd_nn(40)),
        Err(CorporateStructureError::LandExceedsNetPpe)
    );
    assert_eq!(
        layer.fifo_restored_inventory(usd_nn(90)).unwrap(),
        usd_nn(115)
    );

    let json = serde_json::to_string(&layer).unwrap();
    let round_tripped: CorporateStructureLayer = serde_json::from_str(&json).unwrap();
    assert_eq!(round_tripped, layer);
}

#[test]
fn corporate_structure_layer_rejects_currency_mismatch_and_supports_pyramid_waterfall() {
    let err = CorporateStructureLayer::try_new(CorporateStructureLayerInput {
        unrestricted_cash: usd_nn(10),
        restricted_cash: eur_nn(1),
        cross_shareholdings_and_investments: usd_nn(0),
        equity_method_investments: usd_nn(0),
        non_depreciable_land: usd_nn(0),
        lifo_reserve: usd_nn(0),
        right_of_use_assets: usd_nn(0),
        lease_liabilities: usd_nn(0),
        lease_regime: LeaseAccountingRegime::PreCapitalizationOffBalanceSheet,
        subsidiary_debt: usd_nn(0),
        parent_debt: usd_nn(0),
        underfunded_pension_liability: usd_nn(0),
        non_controlling_interest: usd_nn(0),
        preferred_equity_effective_par: usd_nn(0),
        cumulative_preferred_arrears: usd_nn(0),
    })
    .unwrap_err();
    assert!(matches!(err, CorporateStructureError::Arithmetic(_)));

    let waterfall = SeniorClaimWaterfall::try_new(
        usd(100),
        [
            SeniorClaimTier {
                kind: SeniorClaimKind::SubsidiaryFixedInterest,
                periodic_charge: usd_nn(20),
            },
            SeniorClaimTier {
                kind: SeniorClaimKind::FixedInterest,
                periodic_charge: usd_nn(20),
            },
            SeniorClaimTier {
                kind: SeniorClaimKind::UnderfundedPensionCharge,
                periodic_charge: usd_nn(10),
            },
            SeniorClaimTier {
                kind: SeniorClaimKind::CumulativePreferredArrears,
                periodic_charge: usd_nn(10),
            },
        ],
    )
    .unwrap();
    assert_eq!(waterfall.total_prior_charges(), usd_nn(60));
    assert_eq!(waterfall.balance_for_common(), usd(40));
}

#[test]
fn verdads_deleveraging_harvester_classifies_cleanly() {
    let threshold = ZombieStreakThreshold::try_new(2).unwrap();
    assert_eq!(
        ZombieStreakThreshold::try_new(0),
        Err(InvalidZombieStreakThreshold { max: 64 })
    );

    let harvester = DeleveragingTrajectory::try_new([
        AnnualCapitalDisciplineObservation {
            period: year_period(2023),
            beginning_total_assets: usd_nn(1_000),
            ending_total_assets: usd_nn(980),
            beginning_net_debt: usd(400),
            ending_net_debt: usd(320),
            ending_gross_debt: usd_nn(400),
            ebitda: usd(160),
            recurring_ebit: usd(120),
            capital_expenditures: usd_nn(40),
            cash_interest_paid: usd_nn(25),
            free_cash_flow_before_financing: usd(80),
        },
        AnnualCapitalDisciplineObservation {
            period: year_period(2024),
            beginning_total_assets: usd_nn(980),
            ending_total_assets: usd_nn(960),
            beginning_net_debt: usd(320),
            ending_net_debt: usd(220),
            ending_gross_debt: usd_nn(320),
            ebitda: usd(180),
            recurring_ebit: usd(140),
            capital_expenditures: usd_nn(40),
            cash_interest_paid: usd_nn(20),
            free_cash_flow_before_financing: usd(100),
        },
    ])
    .unwrap();

    assert_eq!(harvester.latest_net_debt_paydown(), usd(100));
    assert_eq!(harvester.cumulative_net_debt_paydown(), usd(180));
    assert_eq!(harvester.consecutive_deleveraging_years(), 2);
    assert_eq!(harvester.latest_ebitda_less_capex(), usd(140));
    assert_eq!(
        harvester.classify_discipline(threshold),
        CapitalDisciplineRegime::DeleveragingCashHarvester
    );
    assert!(matches!(
        harvester.leverage_regime(),
        LeverageRegime::LeveragedCovered { .. }
    ));
    assert!(matches!(
        harvester.latest_cash_flow_coverage(),
        CoverageOutcome::NonNegativeEarnings(ratio) if ratio.approximate_multiple() == Some(Decimal::from(7))
    ));
}

#[test]
fn verdads_zombie_regime_and_net_debt_bounds_fail_closed() {
    let threshold = ZombieStreakThreshold::try_new(2).unwrap();
    let zombie = DeleveragingTrajectory::try_new([
        AnnualCapitalDisciplineObservation {
            period: year_period(2023),
            beginning_total_assets: usd_nn(500),
            ending_total_assets: usd_nn(520),
            beginning_net_debt: usd(300),
            ending_net_debt: usd(330),
            ending_gross_debt: usd_nn(350),
            ebitda: usd(30),
            recurring_ebit: usd(15),
            capital_expenditures: usd_nn(20),
            cash_interest_paid: usd_nn(25),
            free_cash_flow_before_financing: usd(-15),
        },
        AnnualCapitalDisciplineObservation {
            period: year_period(2024),
            beginning_total_assets: usd_nn(520),
            ending_total_assets: usd_nn(540),
            beginning_net_debt: usd(330),
            ending_net_debt: usd(360),
            ending_gross_debt: usd_nn(380),
            ebitda: usd(-10),
            recurring_ebit: usd(-20),
            capital_expenditures: usd_nn(15),
            cash_interest_paid: usd_nn(28),
            free_cash_flow_before_financing: usd(-40),
        },
    ])
    .unwrap();
    assert_eq!(
        zombie.classify_discipline(threshold),
        CapitalDisciplineRegime::InterestCoverageZombie {
            consecutive_sub_1x_years: 2
        }
    );
    assert!(matches!(
        zombie.leverage_regime(),
        LeverageRegime::LeveragedNonPositiveEbitda { .. }
    ));
    assert!(matches!(
        zombie.latest_cash_flow_coverage(),
        CoverageOutcome::OperatingDeficit { .. }
    ));

    assert_eq!(
        DeleveragingTrajectory::try_new([]),
        Err(InvalidDeleveragingTrajectory::EmptyHistory)
    );
    assert_eq!(
        DeleveragingTrajectory::try_new([AnnualCapitalDisciplineObservation {
            period: year_period(2024),
            beginning_total_assets: usd_nn(100),
            ending_total_assets: usd_nn(100),
            beginning_net_debt: usd(50),
            ending_net_debt: usd(120),
            ending_gross_debt: usd_nn(100),
            ebitda: usd(20),
            recurring_ebit: usd(15),
            capital_expenditures: usd_nn(5),
            cash_interest_paid: usd_nn(3),
            free_cash_flow_before_financing: usd(10),
        }]),
        Err(InvalidDeleveragingTrajectory::NetDebtExceedsGrossDebt {
            period: year_period(2024),
        })
    );
}

#[test]
fn deleveraging_trajectory_resets_streaks_on_missing_years_and_preserves_exact_invariants() {
    let threshold = ZombieStreakThreshold::try_new(2).unwrap();
    // Missing 2023 breaks both zombie and deleveraging streaks.
    let gapped_zombie = DeleveragingTrajectory::try_new([
        AnnualCapitalDisciplineObservation {
            period: year_period(2022),
            beginning_total_assets: usd_nn(500),
            ending_total_assets: usd_nn(500),
            beginning_net_debt: usd(300),
            ending_net_debt: usd(290),
            ending_gross_debt: usd_nn(300),
            ebitda: usd(20),
            recurring_ebit: usd(10),
            capital_expenditures: usd_nn(5),
            cash_interest_paid: usd_nn(25),
            free_cash_flow_before_financing: usd(-5),
        },
        AnnualCapitalDisciplineObservation {
            period: year_period(2024),
            beginning_total_assets: usd_nn(500),
            ending_total_assets: usd_nn(500),
            beginning_net_debt: usd(290),
            ending_net_debt: usd(280),
            ending_gross_debt: usd_nn(290),
            ebitda: usd(20),
            recurring_ebit: usd(10),
            capital_expenditures: usd_nn(5),
            cash_interest_paid: usd_nn(25),
            free_cash_flow_before_financing: usd(-5),
        },
    ])
    .unwrap();
    assert_eq!(gapped_zombie.consecutive_sub_1x_interest_years(), 1);
    assert_eq!(gapped_zombie.consecutive_deleveraging_years(), 1);
    assert_ne!(
        gapped_zombie.classify_discipline(threshold),
        CapitalDisciplineRegime::InterestCoverageZombie {
            consecutive_sub_1x_years: 2
        }
    );

    // Waterfall precision loss preserves MoneyError::Inexact instead of Overflow.
    let ebitda_huge = Money::new(
        Decimal::from_i128_with_scale(100_000_000_000_000_000_000, 0),
        Currency::USD,
    );
    let tiny_interest =
        NonNegativeMoney::new(Decimal::from_i128_with_scale(1, 28), Currency::USD).unwrap();
    let inexact = DeleveragingTrajectory::try_new([AnnualCapitalDisciplineObservation {
        period: year_period(2024),
        beginning_total_assets: usd_nn(100),
        ending_total_assets: usd_nn(100),
        beginning_net_debt: usd(50),
        ending_net_debt: usd(40),
        ending_gross_debt: usd_nn(50),
        ebitda: ebitda_huge,
        recurring_ebit: ebitda_huge,
        capital_expenditures: usd_nn(0),
        cash_interest_paid: tiny_interest,
        free_cash_flow_before_financing: usd(10),
    }]);
    assert_eq!(
        inexact,
        Err(InvalidDeleveragingTrajectory::Arithmetic(
            MoneyError::Inexact {
                currency: Currency::USD,
            }
        ))
    );

    // Exact asset expansion classifies LeveragedCapitalExpander even when rounded growth is 0.
    let huge_base = Decimal::from_i128_with_scale(30_000_000_000_000_000_000_000_000_000, 0);
    let huge_plus_one = huge_base + Decimal::ONE;
    let expander = DeleveragingTrajectory::try_new([AnnualCapitalDisciplineObservation {
        period: year_period(2024),
        beginning_total_assets: NonNegativeMoney::new(huge_base, Currency::USD).unwrap(),
        ending_total_assets: NonNegativeMoney::new(huge_plus_one, Currency::USD).unwrap(),
        beginning_net_debt: usd(100),
        ending_net_debt: usd(120),
        ending_gross_debt: usd_nn(150),
        ebitda: usd(50),
        recurring_ebit: usd(40),
        capital_expenditures: usd_nn(10),
        cash_interest_paid: usd_nn(5),
        free_cash_flow_before_financing: usd(20),
    }])
    .unwrap();
    assert_eq!(expander.latest_asset_growth(), Some(Decimal::ZERO));
    assert_eq!(
        expander.classify_discipline(threshold),
        CapitalDisciplineRegime::LeveragedCapitalExpander
    );
}

#[test]
fn deleveraging_trajectory_rejects_discontinuous_adjacent_balances() {
    let base_2023 = AnnualCapitalDisciplineObservation {
        period: year_period(2023),
        beginning_total_assets: usd_nn(500),
        ending_total_assets: usd_nn(520),
        beginning_net_debt: usd(100),
        ending_net_debt: usd(90),
        ending_gross_debt: usd_nn(100),
        ebitda: usd(50),
        recurring_ebit: usd(40),
        capital_expenditures: usd_nn(10),
        cash_interest_paid: usd_nn(5),
        free_cash_flow_before_financing: usd(20),
    };
    let bad_debt_2024 = AnnualCapitalDisciplineObservation {
        period: year_period(2024),
        beginning_total_assets: usd_nn(520),
        ending_total_assets: usd_nn(540),
        beginning_net_debt: usd(200),
        ending_net_debt: usd(150),
        ending_gross_debt: usd_nn(200),
        ..base_2023
    };
    assert_eq!(
        DeleveragingTrajectory::try_new([base_2023, bad_debt_2024]),
        Err(InvalidDeleveragingTrajectory::DiscontinuousNetDebt {
            previous: year_period(2023),
            next: year_period(2024),
        })
    );

    let bad_assets_2024 = AnnualCapitalDisciplineObservation {
        period: year_period(2024),
        beginning_total_assets: usd_nn(600),
        ending_total_assets: usd_nn(610),
        beginning_net_debt: usd(90),
        ending_net_debt: usd(80),
        ending_gross_debt: usd_nn(100),
        ..base_2023
    };
    assert_eq!(
        DeleveragingTrajectory::try_new([base_2023, bad_assets_2024]),
        Err(InvalidDeleveragingTrajectory::DiscontinuousTotalAssets {
            previous: year_period(2023),
            next: year_period(2024),
        })
    );
}

#[test]
fn operating_capital_and_bank_ppnr_handle_canceling_decimal_max_terms() {
    let max_nn = NonNegativeMoney::new(Decimal::MAX, Currency::USD).unwrap();
    let cap = OperatingCapitalEfficiency::try_new(OperatingCapitalInput {
        receivables: max_nn,
        inventories: usd_nn(1),
        net_operating_ppe: usd_nn(0),
        trade_payables_and_accruals: max_nn,
        deferred_revenue: usd_nn(0),
        revenue: usd_nn(10),
        recurring_ebit: usd(2),
    })
    .unwrap();
    assert_eq!(cap.operating_working_capital(), usd(1));
    assert_eq!(cap.net_tangible_operating_assets(), usd(1));
    assert_eq!(cap.pre_tax_ronta(), Some(Decimal::from(2)));

    let bank = BankFundamentalSnapshot::try_new(BankFundamentalSnapshotInput {
        total_deposits: usd_nn(1_000),
        core_deposits: usd_nn(800),
        net_interest_income: Money::new(Decimal::MAX, Currency::USD),
        non_interest_income: usd(1),
        non_interest_expense: max_nn,
        loan_loss_provision: usd(0),
        loan_loss_allowance: usd_nn(10),
        non_performing_loans: usd_nn(5),
        tangible_common_equity: usd(100),
        tangible_assets: usd_nn(1_000),
    })
    .unwrap();
    assert_eq!(bank.pre_provision_net_revenue(), usd(1));
}

#[test]
fn mixed_scale_sums_preserve_representable_totals() {
    // Mixed-scale GrossProfitDecomposition: 10^28 - 0.5 - 0.5 == 10^28 - 1 exactly.
    let e28 = Decimal::from_i128_with_scale(10_000_000_000_000_000_000_000_000_000, 0);
    let half = NonNegativeMoney::new(Decimal::new(5, 1), Currency::USD).unwrap();
    let gp = GrossProfitDecomposition::try_new(GrossProfitDecompositionInput {
        revenue: NonNegativeMoney::new(e28, Currency::USD).unwrap(),
        cost_of_goods_sold: usd_nn(0),
        operating_overhead_expenses: usd_nn(0),
        depreciation_ppe: half,
        intangible_amortization: half,
        stock_based_compensation: usd_nn(0),
    })
    .unwrap();
    assert_eq!(gp.recurring_ebit().amount(), e28 - Decimal::ONE);
    assert_eq!(gp.recurring_ebitda().amount(), e28);

    // Mixed-scale 3-component claim sum: 10^28 + 0.5 + 0.5 == 10^28 + 1 exactly.
    let layer = CorporateStructureLayer::try_new(CorporateStructureLayerInput {
        unrestricted_cash: usd_nn(0),
        restricted_cash: usd_nn(0),
        cross_shareholdings_and_investments: usd_nn(0),
        equity_method_investments: usd_nn(0),
        non_depreciable_land: usd_nn(0),
        lifo_reserve: usd_nn(0),
        right_of_use_assets: usd_nn(0),
        lease_liabilities: half,
        lease_regime: LeaseAccountingRegime::CapitalizedAsc842Ifrs16,
        subsidiary_debt: NonNegativeMoney::new(e28, Currency::USD).unwrap(),
        parent_debt: usd_nn(0),
        underfunded_pension_liability: half,
        non_controlling_interest: usd_nn(0),
        preferred_equity_effective_par: usd_nn(0),
        cumulative_preferred_arrears: usd_nn(0),
    })
    .unwrap();
    assert_eq!(
        layer.total_debt_and_debt_like_claims().amount(),
        e28 + Decimal::ONE
    );

    // Mixed-scale cumulative net-debt paydown across two contiguous years:
    // 10^28 -> 0.5 -> 0 has exact cumulative paydown 10^28 and latest 0.5
    // without failing on intermediate 10^28 - 0.5 precision loss.
    let traj = DeleveragingTrajectory::try_new([
        AnnualCapitalDisciplineObservation {
            period: year_period(2023),
            beginning_total_assets: usd_nn(100),
            ending_total_assets: usd_nn(100),
            beginning_net_debt: Money::new(e28, Currency::USD),
            ending_net_debt: half.money(),
            ending_gross_debt: half,
            ebitda: usd(10),
            recurring_ebit: usd(10),
            capital_expenditures: usd_nn(0),
            cash_interest_paid: usd_nn(0),
            free_cash_flow_before_financing: usd(10),
        },
        AnnualCapitalDisciplineObservation {
            period: year_period(2024),
            beginning_total_assets: usd_nn(100),
            ending_total_assets: usd_nn(100),
            beginning_net_debt: half.money(),
            ending_net_debt: usd(0),
            ending_gross_debt: usd_nn(0),
            ebitda: usd(10),
            recurring_ebit: usd(10),
            capital_expenditures: usd_nn(0),
            cash_interest_paid: usd_nn(0),
            free_cash_flow_before_financing: usd(10),
        },
    ])
    .unwrap();
    assert_eq!(traj.cumulative_net_debt_paydown().amount(), e28);
    assert_eq!(traj.latest_net_debt_paydown(), half.money());
    assert_eq!(traj.consecutive_deleveraging_years(), 2);
}

#[test]
fn extreme_scale_ratios_return_overflow_instead_of_none() {
    let tiny = NonNegativeMoney::new(Decimal::from_i128_with_scale(1, 28), Currency::USD).unwrap();
    let y1 = OperatingCapitalEfficiency::try_new(OperatingCapitalInput {
        receivables: usd_nn(10),
        inventories: usd_nn(0),
        net_operating_ppe: usd_nn(0),
        trade_payables_and_accruals: usd_nn(0),
        deferred_revenue: usd_nn(0),
        revenue: usd_nn(0),
        recurring_ebit: usd(1),
    })
    .unwrap();
    let y2 = OperatingCapitalEfficiency::try_new(OperatingCapitalInput {
        receivables: usd_nn(20),
        inventories: usd_nn(0),
        net_operating_ppe: usd_nn(0),
        trade_payables_and_accruals: usd_nn(0),
        deferred_revenue: usd_nn(0),
        revenue: tiny,
        recurring_ebit: usd(1),
    })
    .unwrap();
    assert_eq!(
        SelfFundedGrowthCheck::try_new(&y1, &y2, usd(10)),
        Err(MoneyError::Overflow {
            currency: Currency::USD,
        })
    );

    let fcf_overflow = DeleveragingTrajectory::try_new([AnnualCapitalDisciplineObservation {
        period: year_period(2024),
        beginning_total_assets: usd_nn(100),
        ending_total_assets: usd_nn(100),
        beginning_net_debt: usd(0),
        ending_net_debt: usd(0),
        ending_gross_debt: tiny,
        ebitda: usd(20),
        recurring_ebit: usd(15),
        capital_expenditures: usd_nn(5),
        cash_interest_paid: usd_nn(0),
        free_cash_flow_before_financing: usd(10),
    }]);
    assert_eq!(
        fcf_overflow,
        Err(InvalidDeleveragingTrajectory::Arithmetic(
            MoneyError::Overflow {
                currency: Currency::USD,
            }
        ))
    );

    let asset_growth_overflow =
        DeleveragingTrajectory::try_new([AnnualCapitalDisciplineObservation {
            period: year_period(2024),
            beginning_total_assets: tiny,
            ending_total_assets: usd_nn(10),
            beginning_net_debt: usd(0),
            ending_net_debt: usd(0),
            ending_gross_debt: usd_nn(0),
            ebitda: usd(20),
            recurring_ebit: usd(15),
            capital_expenditures: usd_nn(5),
            cash_interest_paid: usd_nn(0),
            free_cash_flow_before_financing: usd(10),
        }]);
    assert_eq!(
        asset_growth_overflow,
        Err(InvalidDeleveragingTrajectory::Arithmetic(
            MoneyError::Inexact {
                currency: Currency::USD,
            }
        ))
    );
}

#[test]
fn archetype_registry_isolates_same_effective_date_corrections_by_observation_time() {
    let firm = FirmId::new("firm:reclass").unwrap();
    let eff = CivilDate::new(2024, Month::new(1).unwrap(), 1).unwrap();
    let t1: KnowledgeTime = "2024-02-01T00:00:00Z".parse().unwrap();
    let t2: KnowledgeTime = "2024-06-01T00:00:00Z".parse().unwrap();

    let mut reg = FirmArchetypeRegistry::new();
    reg.insert(
        FirmArchetypeRevision::try_new(
            firm.clone(),
            eff,
            t1,
            FirmAccountingArchetype::IndustrialCommercial,
            ArchetypeEvidence::try_new("sic:initial").unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    reg.insert(
        FirmArchetypeRevision::try_new(
            firm.clone(),
            eff,
            t2,
            FirmAccountingArchetype::Bank,
            ArchetypeEvidence::try_new("sic:corrected").unwrap(),
        )
        .unwrap(),
    )
    .unwrap();

    assert_eq!(
        reg.archetype_at(&firm, eff, t1),
        Some(FirmAccountingArchetype::IndustrialCommercial)
    );
    assert_eq!(
        reg.archetype_at(&firm, eff, t2),
        Some(FirmAccountingArchetype::Bank)
    );
}

#[test]
fn operating_capital_separates_customer_funded_float_and_self_funded_growth() {
    let float_firm = OperatingCapitalEfficiency::try_new(OperatingCapitalInput {
        receivables: usd_nn(40),
        inventories: usd_nn(10),
        net_operating_ppe: usd_nn(30),
        trade_payables_and_accruals: usd_nn(60),
        deferred_revenue: usd_nn(70),
        revenue: usd_nn(400),
        recurring_ebit: usd(80),
    })
    .unwrap();
    assert!(float_firm.is_customer_funded_float());
    assert_eq!(float_firm.pre_tax_ronta(), None);
    assert_eq!(float_firm.net_tangible_operating_assets(), usd(-50));
    assert_eq!(
        float_firm.regime(),
        OperatingCapitalRegime::CustomerFundedFloat {
            net_float_surplus: usd_nn(50),
            deferred_revenue: usd_nn(70),
            recurring_ebit: usd(80),
        }
    );

    let y1 = OperatingCapitalEfficiency::try_new(OperatingCapitalInput {
        receivables: usd_nn(60),
        inventories: usd_nn(40),
        net_operating_ppe: usd_nn(100),
        trade_payables_and_accruals: usd_nn(50),
        deferred_revenue: usd_nn(0),
        revenue: usd_nn(300),
        recurring_ebit: usd(60),
    })
    .unwrap();
    let y2 = OperatingCapitalEfficiency::try_new(OperatingCapitalInput {
        receivables: usd_nn(80),
        inventories: usd_nn(50),
        net_operating_ppe: usd_nn(120),
        trade_payables_and_accruals: usd_nn(60),
        deferred_revenue: usd_nn(0),
        revenue: usd_nn(380),
        recurring_ebit: usd(76),
    })
    .unwrap();
    assert_eq!(y1.pre_tax_ronta(), Some(Decimal::new(4, 1)));
    let growth = SelfFundedGrowthCheck::try_new(&y1, &y2, usd(55)).unwrap();
    assert_eq!(growth.delta_net_tangible_operating_assets(), usd(40));
    assert_eq!(growth.delta_revenue(), usd(80));
    assert_eq!(
        growth.incremental_capital_intensity(),
        Some(Decimal::new(5, 1))
    );
    assert_eq!(growth.organic_self_funding_surplus(), usd(15));
    assert!(growth.is_self_funded());
}

#[test]
fn gross_profit_and_tax_reconciliation_enforce_exact_identities() {
    let gp = GrossProfitDecomposition::try_new(GrossProfitDecompositionInput {
        revenue: usd_nn(500),
        cost_of_goods_sold: usd_nn(200),
        operating_overhead_expenses: usd_nn(150),
        depreciation_ppe: usd_nn(30),
        intangible_amortization: usd_nn(10),
        stock_based_compensation: usd_nn(10),
    })
    .unwrap();
    assert_eq!(gp.gross_profit(), usd(300));
    assert_eq!(gp.recurring_ebit(), usd(100));
    assert_eq!(gp.recurring_ebit_before_sbc(), usd(110));
    assert_eq!(gp.recurring_ebitda(), usd(140));
    assert_eq!(gp.gross_margin(), Some(Decimal::new(6, 1)));
    assert_eq!(gp.operating_margin(), Some(Decimal::new(2, 1)));
    assert_eq!(gp.sbc_to_revenue(), Some(Decimal::new(2, 2)));
    assert_eq!(
        gp.novy_marx_gross_profitability(usd_nn(600)).unwrap(),
        Some(Decimal::new(5, 1))
    );
    assert_eq!(
        gp.operating_leverage(),
        OperatingLeverageOutcome::Covered {
            gross_profit: usd(300),
            recurring_ebit: usd_nn(100),
            gross_profit_to_ebit: Decimal::from(3),
        }
    );

    let rate = StatutoryTaxRate::try_new(Decimal::new(25, 2)).unwrap();
    assert_eq!(
        StatutoryTaxRate::try_new(Decimal::ZERO),
        Err(InvalidStatutoryTaxRate)
    );
    assert!(
        serde_json::from_str::<StatutoryTaxRate>("\"0.12345678901234567890123456789\"").is_err()
    );

    let tax = TaxReconciliation::try_new(TaxReconciliationInput {
        pre_tax_income: usd(200),
        current_income_tax_expense: usd(25),
        deferred_income_tax_expense: usd(25),
        deferred_tax_assets: usd_nn(40),
        deferred_tax_liabilities: usd_nn(90),
        nol_carryforward: usd_nn(100),
    })
    .unwrap();
    assert_eq!(tax.total_income_tax_expense(), usd(50));
    assert_eq!(tax.net_deferred_tax_position(), usd(-50));
    assert_eq!(tax.implied_taxable_income(rate).unwrap(), usd(100));
    assert_eq!(tax.book_vs_tax_income_divergence(rate).unwrap(), usd(100));
    assert_eq!(tax.effective_total_tax_rate(), Some(Decimal::new(25, 2)));
    assert_eq!(tax.effective_current_tax_rate(), Some(Decimal::new(125, 3)));

    // Non-terminating quotient fails closed with MoneyError::Inexact.
    let rate_30 = StatutoryTaxRate::try_new(Decimal::new(30, 2)).unwrap();
    let repeating_tax = TaxReconciliation::try_new(TaxReconciliationInput {
        pre_tax_income: usd(10),
        current_income_tax_expense: usd(1),
        deferred_income_tax_expense: usd(0),
        deferred_tax_assets: usd_nn(0),
        deferred_tax_liabilities: usd_nn(0),
        nol_carryforward: usd_nn(0),
    })
    .unwrap();
    assert_eq!(
        repeating_tax.implied_taxable_income(rate_30),
        Err(MoneyError::Inexact {
            currency: Currency::USD,
        })
    );
    assert_eq!(
        repeating_tax.book_vs_tax_income_divergence(rate_30),
        Err(MoneyError::Inexact {
            currency: Currency::USD,
        })
    );
}

#[test]
fn bank_and_insurer_snapshots_enforce_financial_archetype_invariants() {
    let bank = BankFundamentalSnapshot::try_new(BankFundamentalSnapshotInput {
        total_deposits: usd_nn(1_000),
        core_deposits: usd_nn(850),
        net_interest_income: usd(40),
        non_interest_income: usd(10),
        non_interest_expense: usd_nn(20),
        loan_loss_provision: usd(5),
        loan_loss_allowance: usd_nn(18),
        non_performing_loans: usd_nn(12),
        tangible_common_equity: usd(110),
        tangible_assets: usd_nn(1_100),
    })
    .unwrap();
    assert_eq!(bank.pre_provision_net_revenue(), usd(30));
    assert_eq!(bank.expense_to_deposits(), Some(Decimal::new(2, 2)));
    assert_eq!(bank.core_deposit_share(), Some(Decimal::new(85, 2)));
    assert_eq!(
        bank.tangible_equity_to_tangible_assets(),
        Some(Decimal::new(1, 1))
    );
    assert_eq!(
        bank.allowance_to_non_performing_loans(),
        Some(Decimal::new(15, 1))
    );

    let invalid_bank = BankFundamentalSnapshot::try_new(BankFundamentalSnapshotInput {
        total_deposits: usd_nn(500),
        core_deposits: usd_nn(600),
        net_interest_income: usd(10),
        non_interest_income: usd(0),
        non_interest_expense: usd_nn(5),
        loan_loss_provision: usd(0),
        loan_loss_allowance: usd_nn(0),
        non_performing_loans: usd_nn(0),
        tangible_common_equity: usd(50),
        tangible_assets: usd_nn(500),
    });
    assert_eq!(
        invalid_bank,
        Err(InvalidBankSnapshot::CoreDepositsExceedTotalDeposits)
    );

    let insurer = InsurerFundamentalSnapshot::try_new(InsurerFundamentalSnapshotInput {
        earned_premiums: usd_nn(200),
        incurred_losses_and_lae: usd_nn(120),
        underwriting_expenses: usd_nn(60),
        unearned_premiums: usd_nn(100),
        loss_reserves: usd_nn(300),
        prior_year_reserve_development: usd(-15),
        investment_income: usd(25),
    })
    .unwrap();
    assert_eq!(insurer.policy_float(), usd_nn(400));
    assert_eq!(insurer.underwriting_profit(), usd(20));
    assert_eq!(
        insurer.underwriting_outcome(),
        UnderwritingOutcome::Profit(usd_nn(20))
    );
    assert_eq!(insurer.total_underwriting_outflow(), usd_nn(180));
    assert!(insurer.is_underwriting_profitable());
    assert_eq!(insurer.combined_ratio(), Some(Decimal::new(9, 1)));
    assert_eq!(insurer.cost_of_float(), Some(Decimal::new(-5, 2)));
    assert_eq!(
        insurer.reserve_development_to_loss_reserves(),
        Some(Decimal::new(-5, 2))
    );
}

#[test]
fn archetype_registry_enforces_bitemporal_bounds_and_redaction() {
    let evidence = ArchetypeEvidence::try_new("sic:6021-filing-2024").unwrap();
    assert_eq!(format!("{evidence:?}"), "ArchetypeEvidence(<redacted>)");
    assert_eq!(
        ArchetypeEvidence::try_new(""),
        Err(InvalidArchetypeEvidence::Empty)
    );

    let firm = FirmId::new("firm:bank-1").unwrap();
    let eff_2023 = CivilDate::new(2023, Month::new(1).unwrap(), 1).unwrap();
    let eff_2024 = CivilDate::new(2024, Month::new(1).unwrap(), 1).unwrap();
    let eff_future = CivilDate::new(2024, Month::new(4).unwrap(), 1).unwrap();
    let t1: KnowledgeTime = "2024-03-01T00:00:00Z".parse().unwrap();
    let t2: KnowledgeTime = "2025-03-01T00:00:00Z".parse().unwrap();

    assert!(matches!(
        FirmArchetypeRevision::try_new(
            firm.clone(),
            eff_future,
            t1,
            FirmAccountingArchetype::Bank,
            evidence.clone(),
        ),
        Err(InvalidArchetypeRegistry::EffectiveDateAfterObservedAt { .. })
    ));

    let rev = FirmArchetypeRevision::try_new(
        firm.clone(),
        eff_2024,
        t1,
        FirmAccountingArchetype::Bank,
        evidence.clone(),
    )
    .unwrap();

    let mut reg = FirmArchetypeRegistry::new();
    reg.insert(rev.clone()).unwrap();
    reg.insert(rev).unwrap();
    let conflict = reg.insert(
        FirmArchetypeRevision::try_new(
            firm.clone(),
            eff_2024,
            t1,
            FirmAccountingArchetype::Insurer,
            ArchetypeEvidence::try_new("sic:6331").unwrap(),
        )
        .unwrap(),
    );
    assert!(matches!(
        conflict,
        Err(InvalidArchetypeRegistry::ConflictingRevision { .. })
    ));
    // Effective-date filtering respects bitemporal chronology.
    assert_eq!(reg.archetype_at(&firm, eff_2023, t2), None);
    assert_eq!(
        reg.archetype_at(&firm, eff_2024, t2),
        Some(FirmAccountingArchetype::Bank)
    );
    assert_eq!(
        reg.archetype_at_cutoff(&firm, t2),
        Some(FirmAccountingArchetype::Bank)
    );
    assert!(
        !UnknownArchetypePolicy::Reject.permits_industrial_floors(None)
            && UnknownArchetypePolicy::TreatAsIndustrial.permits_industrial_floors(None)
            && !UnknownArchetypePolicy::TreatAsIndustrial
                .permits_industrial_floors(Some(FirmAccountingArchetype::Bank))
    );
    let json = serde_json::to_string(&reg).unwrap();
    let round_tripped: FirmArchetypeRegistry = serde_json::from_str(&json).unwrap();
    assert_eq!(round_tripped, reg);
}

#[test]
fn archetype_registry_deserialization_rejects_oversized_duplicate_stream() {
    use serde::de::value::Error as DeError;
    use serde::de::{DeserializeSeed, Deserializer, SeqAccess, Visitor};

    struct RepeatedRevisionSeq<'de> {
        remaining: usize,
        item_json: &'de str,
    }

    impl<'de> SeqAccess<'de> for RepeatedRevisionSeq<'de> {
        type Error = DeError;

        fn next_element_seed<T>(&mut self, seed: T) -> Result<Option<T::Value>, Self::Error>
        where
            T: DeserializeSeed<'de>,
        {
            if self.remaining == 0 {
                return Ok(None);
            }
            self.remaining -= 1;
            let mut de = serde_json::Deserializer::from_str(self.item_json);
            seed.deserialize(&mut de)
                .map(Some)
                .map_err(serde::de::Error::custom)
        }
    }

    struct RepeatedSeqDeserializer<'de> {
        remaining: usize,
        item_json: &'de str,
    }

    impl<'de> Deserializer<'de> for RepeatedSeqDeserializer<'de> {
        type Error = DeError;

        fn deserialize_any<V>(self, visitor: V) -> Result<V::Value, Self::Error>
        where
            V: Visitor<'de>,
        {
            self.deserialize_seq(visitor)
        }

        fn deserialize_seq<V>(self, visitor: V) -> Result<V::Value, Self::Error>
        where
            V: Visitor<'de>,
        {
            visitor.visit_seq(RepeatedRevisionSeq {
                remaining: self.remaining,
                item_json: self.item_json,
            })
        }

        serde::forward_to_deserialize_any! {
            bool i8 i16 i32 i64 i128 u8 u16 u32 u64 u128 f32 f64 char str string
            bytes byte_buf option unit unit_struct newtype_struct tuple
            tuple_struct map struct enum identifier ignored_any
        }
    }

    let item = FirmArchetypeRevision::try_new(
        FirmId::new("firm:dup-bank").unwrap(),
        CivilDate::new(2024, Month::new(1).unwrap(), 1).unwrap(),
        "2024-03-01T00:00:00Z".parse().unwrap(),
        FirmAccountingArchetype::Bank,
        ArchetypeEvidence::try_new("sic:6021").unwrap(),
    )
    .unwrap();
    let item_json = serde_json::to_string(&item).unwrap();

    let oversized = RepeatedSeqDeserializer {
        remaining: MAX_ARCHETYPE_TOTAL_REVISIONS + 1,
        item_json: &item_json,
    };
    let err = <FirmArchetypeRegistry as serde::Deserialize>::deserialize(oversized).unwrap_err();
    assert!(
        err.to_string().contains("exceeds the maximum"),
        "unexpected error: {err}"
    );
}

proptest! {
    #[test]
    fn operating_capital_regime_never_produces_negative_nta_ratio(
        recv in 0_u64..10_000,
        inv in 0_u64..10_000,
        ppe in 0_u64..10_000,
        ap in 0_u64..15_000,
        def_rev in 0_u64..15_000,
        ebit in -5_000_i64..5_000,
    ) {
        let cap = OperatingCapitalEfficiency::try_new(OperatingCapitalInput {
            receivables: usd_nn(recv),
            inventories: usd_nn(inv),
            net_operating_ppe: usd_nn(ppe),
            trade_payables_and_accruals: usd_nn(ap),
            deferred_revenue: usd_nn(def_rev),
            revenue: usd_nn(20_000),
            recurring_ebit: usd(ebit),
        }).unwrap();
        if cap.net_tangible_operating_assets().amount() <= Decimal::ZERO {
            prop_assert!(cap.is_customer_funded_float());
            prop_assert!(cap.pre_tax_ronta().is_none());
        } else {
            prop_assert!(!cap.is_customer_funded_float());
            prop_assert!(cap.pre_tax_ronta().is_some());
        }
    }

    #[test]
    fn gross_profit_identities_hold_for_arbitrary_non_negative_costs(
        rev in 0_u64..50_000,
        cogs in 0_u64..50_000,
        overhead in 0_u64..20_000,
        dep in 0_u64..10_000,
        amort in 0_u64..10_000,
        sbc in 0_u64..10_000,
    ) {
        let gp = GrossProfitDecomposition::try_new(GrossProfitDecompositionInput {
            revenue: usd_nn(rev),
            cost_of_goods_sold: usd_nn(cogs),
            operating_overhead_expenses: usd_nn(overhead),
            depreciation_ppe: usd_nn(dep),
            intangible_amortization: usd_nn(amort),
            stock_based_compensation: usd_nn(sbc),
        }).unwrap();
        let expected_gp = Decimal::from(rev) - Decimal::from(cogs);
        let expected_ebit = expected_gp - Decimal::from(overhead) - Decimal::from(dep) - Decimal::from(amort) - Decimal::from(sbc);
        prop_assert_eq!(gp.gross_profit().amount(), expected_gp);
        prop_assert_eq!(gp.recurring_ebit().amount(), expected_ebit);
        prop_assert_eq!(
            gp.recurring_ebitda().amount(),
            expected_ebit + Decimal::from(dep) + Decimal::from(amort)
        );
        match gp.operating_leverage() {
            OperatingLeverageOutcome::Covered { .. } => prop_assert!(expected_ebit > Decimal::ZERO),
            OperatingLeverageOutcome::OperatingDeficit { .. } => prop_assert!(expected_ebit <= Decimal::ZERO),
        }
    }
}
