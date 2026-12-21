use std::collections::BTreeMap;

use scuro::{
    AnalyticalPolarity, ArchetypeEvidence, BalanceSheetSection, Basis, CanonicalFundamentalMetric,
    CivilDate, Currency, CurrencyResolutionCoordinate, CurrencyResolutionEvidence,
    CurrencyResolutionRevision, CurrencyResolutionStream, CurrencyResolutions, Decimal,
    EconomicTime, EconomicTimeCoordinate, EconomicTimeEvidence, EconomicTimeRevision,
    EconomicTimeStream, EconomicTimes, EconomicValidity, EntityBindingEvidence, EntityBindingId,
    EntityBindingRevision, EntityBindingStream, EntityBindings, FirmAccountingArchetype,
    FirmArchetypeRegistry, FirmArchetypeRevision, FirmId, FiscalPeriod, IncomeStatementSection,
    InitialUsdNormalizationProfile, KnowledgeTime, LiquidationRealizationSchedule,
    MetricDisposition, MetricDispositionEntry, MetricDispositionKey, MetricDispositions,
    MetricMapping, MetricMeasurement, MetricTemporalShape, MonetaryTranslation, MonetaryUnitFamily,
    Month, NonNegativeMoney, NormalizationProfileVersion, NormalizedPanel, OutstandingShares,
    PanelCollisionPolicies, PeriodRatePolicyId, RealizationFactor, ShareQuantity, StatutoryTaxRate,
    UnknownArchetypePolicy, VendorDatasetId, VendorDecimal, VendorEntityKey,
    VendorFundamentalsHistory, VendorFundamentalsSelection, VendorId, VendorMetric, VendorMetricId,
    VendorMetricRole, VendorMetricSchemaId, VendorNumericContext, VendorNumericGrammar,
    VendorObservation, VendorPeriod, VendorPeriodId, VendorPeriodicity, VendorSource,
    VendorStatement, VendorStatementSection, VendorValueKind,
};

use super::*;
use crate::{
    BookMultipleBuybackPolicy, BookMultipleBuybackPolicyInput, EnterpriseValuationLens,
    EnterpriseValuationLensSpec, FundamentalStressScenario, FundamentalStressSuite,
    MacroCreditRegime, MacroRegimeSpec, MacroRegimeSpecInput, OperatingEarningPowerMetric,
    SplitMixUnitSampler, StressScenarioLabel, TerminalFloorPolicy,
};

macro_rules! dec {
    ($lit:expr) => {
        Decimal::from_str_exact(&stringify!($lit).replace(' ', "")).expect("valid decimal")
    };
}

fn kt(value: &str) -> KnowledgeTime {
    value.parse().unwrap()
}

fn date(y: u16, m: u8, d: u8) -> CivilDate {
    CivilDate::new(y, Month::new(m).unwrap(), d).unwrap()
}

fn fy(y: u16) -> FiscalPeriod {
    FiscalPeriod::new(date(y, 1, 1), date(y, 12, 31), Month::DECEMBER).unwrap()
}

fn usd_nn(amount: Decimal) -> NonNegativeMoney {
    NonNegativeMoney::new(amount, Currency::USD).unwrap()
}

fn shares_100() -> OutstandingShares {
    OutstandingShares::new(ShareQuantity::new(dec!(100)).unwrap())
}

fn build_statement(
    entity: &str,
    dataset: &str,
    observed_at: KnowledgeTime,
    title: &str,
    section: VendorStatementSection,
    rows: &[(CanonicalFundamentalMetric, u16, &str)],
) -> VendorStatement {
    let mut years: Vec<u16> = rows.iter().map(|(_, y, _)| *y).collect();
    years.sort_unstable();
    years.dedup();
    let periods: Vec<_> = years
        .iter()
        .map(|&y| {
            VendorPeriod::annual(
                VendorPeriodId::new(&format!("fy-{y}")).unwrap(),
                date(y, 12, 31),
            )
        })
        .collect();

    let mut by_metric: BTreeMap<CanonicalFundamentalMetric, Vec<(u16, &str)>> = BTreeMap::new();
    for &(metric, year, raw) in rows {
        by_metric.entry(metric).or_default().push((year, raw));
    }

    let mut metrics = Vec::new();
    let mut observations = Vec::new();
    for (metric, vals) in by_metric {
        let vm_id = VendorMetricId::new(metric.as_str()).unwrap();
        metrics.push(
            VendorMetric::primary(
                vm_id.clone(),
                metric.as_str(),
                title,
                section,
                VendorValueKind::Amount,
            )
            .unwrap(),
        );
        for &y in &years {
            let pid = VendorPeriodId::new(&format!("fy-{y}")).unwrap();
            if let Some((_, raw)) = vals.iter().find(|(yr, _)| *yr == y) {
                let lexeme = if let Some(rest) = raw.strip_prefix('-') {
                    format!("-${rest}")
                } else {
                    format!("${raw}")
                };
                observations.push(VendorObservation::numeric(
                    vm_id.clone(),
                    pid,
                    VendorDecimal::parse(
                        &lexeme,
                        VendorNumericGrammar::ChiaroV1,
                        VendorNumericContext::Lexeme,
                    )
                    .unwrap(),
                ));
            }
        }
    }

    VendorStatement::try_new(
        VendorSource::new(
            VendorId::new("chiaro").unwrap(),
            VendorEntityKey::new(entity).unwrap(),
            VendorDatasetId::new(dataset).unwrap(),
            observed_at,
        ),
        VendorMetricSchemaId::new("hyd-v1").unwrap(),
        title,
        VendorPeriodicity::Annual,
        metrics,
        periods,
        observations,
    )
    .unwrap()
}

fn register_statement_metadata(
    stmt: &VendorStatement,
    custom_period_starts: &[(&str, CivilDate)],
    dispositions: &mut BTreeMap<MetricDispositionKey, MetricDispositionEntry>,
    times: &mut Vec<EconomicTimeStream>,
    currencies: &mut Vec<CurrencyResolutionStream>,
) {
    for bound in stmt.bound_observations() {
        let metric =
            CanonicalFundamentalMetric::from_canonical_str(bound.observation().metric().as_str())
                .unwrap();
        let key = MetricDispositionKey::new(
            stmt.source().vendor().clone(),
            stmt.metric_schema().clone(),
            stmt.kind(),
            bound.observation().metric().clone(),
        );
        let translation = match metric.temporal_shape() {
            MetricTemporalShape::Instant => MonetaryTranslation::InstantClosing,
            MetricTemporalShape::Duration => MonetaryTranslation::Duration {
                rate_policy: PeriodRatePolicyId::new("annual-mean-v1").unwrap(),
            },
        };
        dispositions.entry(key.clone()).or_insert_with(|| {
            MetricDispositionEntry::new(
                key,
                MetricDisposition::Map(
                    MetricMapping::try_new(
                        metric.analytical_metric_id(),
                        VendorMetricRole::Primary {
                            value_kind: VendorValueKind::Amount,
                        },
                        MetricMeasurement::Monetary {
                            unit: MonetaryUnitFamily::Amount,
                            translation,
                        },
                        AnalyticalPolarity::Preserve,
                    )
                    .unwrap(),
                ),
            )
        });

        let end = bound.period().period_end().unwrap();
        let econ_time = match metric.temporal_shape() {
            MetricTemporalShape::Instant => EconomicTime::instant(end),
            MetricTemporalShape::Duration => {
                let start = custom_period_starts
                    .iter()
                    .find(|&&(ds, _)| ds == stmt.source().dataset().as_str())
                    .map_or_else(|| date(end.year(), 1, 1), |&(_, s)| s);
                EconomicTime::duration(start, end).unwrap()
            }
        };
        times.push(
            EconomicTimeStream::try_new(
                EconomicTimeCoordinate::for_observation(bound),
                [EconomicTimeRevision::set(
                    stmt.source().observed_at(),
                    EconomicTimeEvidence::new("cal:v1").unwrap(),
                    econ_time,
                )],
            )
            .unwrap(),
        );
        if let Ok(curr_coord) = CurrencyResolutionCoordinate::for_observation(bound) {
            currencies.push(
                CurrencyResolutionStream::try_new(
                    curr_coord,
                    [CurrencyResolutionRevision::resolve(
                        stmt.source().observed_at(),
                        CurrencyResolutionEvidence::new("fx:usd").unwrap(),
                        Currency::USD,
                        EconomicValidity::unbounded(),
                    )],
                )
                .unwrap(),
            );
        }
    }
}

fn normalize_firm_entities(
    cutoff: KnowledgeTime,
    firm: &str,
    entity_stmts: &[(&str, Vec<VendorStatement>)],
    custom_period_starts: &[(&str, CivilDate)],
) -> NormalizedPanel {
    let mut bindings = Vec::new();
    let mut dispositions: BTreeMap<MetricDispositionKey, MetricDispositionEntry> = BTreeMap::new();
    let mut times = Vec::new();
    let mut currencies = Vec::new();
    let mut histories = Vec::new();

    for (entity, stmts) in entity_stmts {
        bindings.push(
            EntityBindingStream::try_new(
                VendorId::new("chiaro").unwrap(),
                VendorEntityKey::new(entity).unwrap(),
                EntityBindingId::new("primary").unwrap(),
                [EntityBindingRevision::bind(
                    kt("2020-01-01T00:00:00Z"),
                    EntityBindingEvidence::new("reg:v1").unwrap(),
                    FirmId::new(firm).unwrap(),
                    EconomicValidity::unbounded(),
                )],
            )
            .unwrap(),
        );
        for stmt in stmts {
            register_statement_metadata(
                stmt,
                custom_period_starts,
                &mut dispositions,
                &mut times,
                &mut currencies,
            );
        }
        histories.push(VendorFundamentalsHistory::try_new(stmts.clone()).unwrap());
    }

    let profile = InitialUsdNormalizationProfile::try_new(
        NormalizationProfileVersion::new("hyd-test-v1").unwrap(),
        EntityBindings::try_new(bindings).unwrap(),
        MetricDispositions::try_new(dispositions.into_values()).unwrap(),
        EconomicTimes::try_new(times).unwrap(),
        CurrencyResolutions::try_new(currencies).unwrap(),
        PanelCollisionPolicies::default(),
    )
    .unwrap();
    let views: Vec<_> = histories
        .iter()
        .map(|h| match h.latest_known_at(cutoff) {
            VendorFundamentalsSelection::Available(v) => v,
            VendorFundamentalsSelection::Unavailable { .. } => panic!("view must exist"),
        })
        .collect();
    NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), views.iter()).unwrap()
}

fn normalize_single_firm(
    cutoff: KnowledgeTime,
    firm: &str,
    entity: &str,
    stmts: Vec<VendorStatement>,
) -> NormalizedPanel {
    normalize_firm_entities(cutoff, firm, &[(entity, stmts)], &[])
}

fn normalize_single_firm_with_custom_periods(
    cutoff: KnowledgeTime,
    firm: &str,
    entity: &str,
    stmts: Vec<VendorStatement>,
    custom_period_starts: &[(&str, CivilDate)],
) -> NormalizedPanel {
    normalize_firm_entities(cutoff, firm, &[(entity, stmts)], custom_period_starts)
}

fn full_industrial_statements(observed_2024: KnowledgeTime) -> Vec<VendorStatement> {
    use CanonicalFundamentalMetric as M;
    let bs = build_statement(
        "ENT-ACME",
        "bs-2024",
        observed_2024,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2023, "100"),
            (M::Receivables, 2023, "80"),
            (M::Inventories, 2023, "60"),
            (M::OtherCurrentAssets, 2023, "10"),
            (M::NetFixedAssets, 2023, "500"),
            (M::IntangibleAssets, 2023, "200"),
            (M::TradeAndAccruedCurrentLiabilities, 2023, "50"),
            (M::ShortTermDebt, 2023, "40"),
            (M::LongTermDebt, 2023, "160"),
            (M::OtherNonCurrentLiabilities, 2023, "100"),
            (M::PriorEquityClaims, 2023, "0"),
            (M::NolCarryforward, 2023, "60"),
            (M::CumulativePreferredArrears, 2023, "0"),
            (M::DeferredRevenue, 2023, "25"),
            (M::LeaseLiabilities, 2023, "70"),
            (M::CashAssets, 2024, "120"),
            (M::Receivables, 2024, "120"),
            (M::Inventories, 2024, "90"),
            (M::OtherCurrentAssets, 2024, "15"),
            (M::NetFixedAssets, 2024, "600"),
            (M::IntangibleAssets, 2024, "180"),
            (M::TradeAndAccruedCurrentLiabilities, 2024, "60"),
            (M::ShortTermDebt, 2024, "20"),
            (M::LongTermDebt, 2024, "180"),
            (M::OtherNonCurrentLiabilities, 2024, "120"),
            (M::PriorEquityClaims, 2024, "50"),
            (M::NolCarryforward, 2024, "45"),
            (M::CumulativePreferredArrears, 2024, "5"),
            (M::DeferredRevenue, 2024, "30"),
            (M::LeaseLiabilities, 2024, "80"),
        ],
    );
    let is = build_statement(
        "ENT-ACME",
        "is-2024",
        observed_2024,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2023, "500"),
            (M::CostOfGoodsSold, 2023, "300"),
            (M::OperatingOverheadExpenses, 2023, "80"),
            (M::DepreciationAndAmortizationPpe, 2023, "45"),
            (M::IntangibleAmortization, 2023, "20"),
            (M::OperatingIncome, 2023, "55"),
            (M::FixedInterestExpense, 2023, "12"),
            (M::LeaseEquivalentCharges, 2023, "8"),
            (M::IncomeTaxExpense, 2023, "10"),
            (M::NetIncome, 2023, "25"),
            (M::CapitalExpenditures, 2023, "50"),
            (M::Revenue, 2024, "600"),
            (M::CostOfGoodsSold, 2024, "360"),
            (M::OperatingOverheadExpenses, 2024, "90"),
            (M::DepreciationAndAmortizationPpe, 2024, "50"),
            (M::IntangibleAmortization, 2024, "20"),
            (M::OperatingIncome, 2024, "80"),
            (M::FixedInterestExpense, 2024, "12"),
            (M::LeaseEquivalentCharges, 2024, "8"),
            (M::IncomeTaxExpense, 2024, "15"),
            (M::NetIncome, 2024, "45"),
            (M::CapitalExpenditures, 2024, "60"),
        ],
    );
    vec![bs, is]
}

fn observed_only_overlay() -> CorporateDynamicsCalibrationOverlay {
    CorporateDynamicsCalibrationOverlay {
        initial_revenue: PanelParameterSource::ObservedOnly,
        initial_fixed_operating_costs: PanelParameterSource::ObservedOnly,
        initial_nol_carryforward: PanelParameterSource::ObservedOnly,
        initial_preferred_arrears: PanelParameterSource::ObservedOnly,
        revenue_growth_drift: PanelParameterSource::ObservedOnly,
        revenue_growth_volatility: dec!(0.08),
        initial_variable_cost_ratio: PanelParameterSource::ObservedOnly,
        equilibrium_variable_cost_ratio: PanelParameterSource::ObservedOnly,
        variable_cost_reversion_speed: dec!(0.25),
        variable_cost_volatility: dec!(0.02),
        fixed_cost_upward_scaling: dec!(0.50),
        fixed_cost_downward_stickiness: dec!(0.80),
        target_receivables_to_revenue: PanelParameterSource::ObservedOnly,
        target_inventories_to_revenue: PanelParameterSource::ObservedOnly,
        target_payables_to_revenue: PanelParameterSource::ObservedOnly,
        working_capital_adjustment_speed: dec!(0.50),
        depreciation_rate_on_ppe: PanelParameterSource::ObservedOnly,
        maintenance_capex_to_depreciation: PanelParameterSource::ObservedOnly,
        growth_capex_to_revenue_increment: dec!(0.20),
        base_debt_interest_rate: PanelParameterSource::ObservedOnly,
        distress_interest_coverage_threshold: dec!(2),
        distress_credit_spread_addon: dec!(0.04),
        annual_lt_debt_maturity_fraction: dec!(0.20),
        short_term_debt_paydown_fraction: dec!(0.50),
        allow_debt_refinancing_when_distressed: false,
        statutory_tax_rate: StatutoryTaxRate::try_new(dec!(0.25)).unwrap(),
        nol_utilization_cap: RealizationFactor::try_new(dec!(0.80)).unwrap(),
        target_operating_cash_to_revenue: PanelParameterSource::ObservedOnly,
        excess_cash_debt_sweep_fraction: dec!(0.75),
        preferred_dividend_rate: dec!(0.06),
        common_dividend_payout_ratio: dec!(0.25),
        macro_regime: MacroRegimeSpec::try_new(MacroRegimeSpecInput {
            initial_regime: MacroCreditRegime::Expansion,
            p_stay_expansion: dec!(0.85),
            p_stay_recession: dec!(0.40),
            recession_revenue_growth_shift: dec!(-0.10),
            recession_variable_cost_ratio_shift: dec!(0.03),
            recession_credit_spread_addon: dec!(0.02),
            allow_debt_refinancing_in_recession: true,
        })
        .unwrap(),
        intangible_amortization_rate: PanelParameterSource::ObservedOnly,
        lease_charge_rate_on_other_non_current_liabilities: PanelParameterSource::ObservedOnly,
        buyback_policy: Some(
            BookMultipleBuybackPolicy::try_new(BookMultipleBuybackPolicyInput {
                excess_cash_buyback_fraction: dec!(0.50),
                buyback_book_multiple: dec!(1.20),
                max_annual_share_retirement_fraction: dec!(0.10),
                require_zero_debt_before_buybacks: true,
            })
            .unwrap(),
        ),
    }
}

fn archetype_registry(firm: &str, archetype: FirmAccountingArchetype) -> FirmArchetypeRegistry {
    let mut reg = FirmArchetypeRegistry::new();
    reg.insert(
        FirmArchetypeRevision::try_new(
            FirmId::new(firm).unwrap(),
            date(2020, 1, 1),
            kt("2020-01-01T00:00:00Z"),
            archetype,
            ArchetypeEvidence::try_new("sector:v1").unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    reg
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

#[test]
fn full_pipeline_panel_to_dynamics_model_and_stress_suite_uses_opening_and_ending_alignment() {
    let cutoff = kt("2025-03-15T00:00:00Z");
    let stmts = full_industrial_statements(kt("2025-02-20T00:00:00Z"));
    let panel = normalize_single_firm(cutoff, "ACME", "ENT-ACME", stmts);
    let registry = archetype_registry("ACME", FirmAccountingArchetype::IndustrialCommercial);

    let baseline = hydrate_corporate_dynamics_from_panel_guarded(
        &panel,
        &FirmId::new("ACME").unwrap(),
        Basis::US_GAAP,
        shares_100(),
        &registry,
        UnknownArchetypePolicy::Reject,
    )
    .unwrap();

    assert_eq!(baseline.state().as_of(), date(2024, 12, 31));
    assert_eq!(baseline.observed_nol_carryforward(), Some(usd_nn(dec!(45))));
    assert_eq!(baseline.observed_preferred_arrears(), Some(usd_nn(dec!(5))));
    assert_eq!(baseline.observed_deferred_revenue(), Some(usd_nn(dec!(30))));
    assert_eq!(
        baseline.observed_lease_liabilities(),
        Some(usd_nn(dec!(80)))
    );
    assert_eq!(baseline.latest_revenue(), Some(usd_nn(dec!(600))));
    assert_eq!(baseline.observed_variable_cost_ratio(), Some(dec!(0.6)));
    assert_eq!(
        baseline.observed_fixed_operating_costs(),
        Some(usd_nn(dec!(90)))
    );
    // Ending balance sheet (2024-12-31) / FY2024 revenue (600).
    assert_eq!(baseline.observed_receivables_to_revenue(), Some(dec!(0.2)));
    assert_eq!(baseline.observed_inventories_to_revenue(), Some(dec!(0.15)));
    assert_eq!(baseline.observed_payables_to_revenue(), Some(dec!(0.1)));
    assert_eq!(
        baseline.observed_deferred_revenue_to_revenue(),
        Some(dec!(0.05))
    );
    assert_eq!(baseline.observed_cash_to_revenue(), Some(dec!(0.2)));
    // Opening balance sheet (2023-12-31) denominators for flow-to-stock rates:
    // dep=50 / open_ppe=500 = 0.10, int=12 / open_debt=200 = 0.06,
    // amort=20 / open_intang=200 = 0.10, lease=8 / open_other_ncl=100 = 0.08.
    assert_eq!(
        baseline.observed_depreciation_rate_on_ppe(),
        Some(dec!(0.1))
    );
    assert_eq!(baseline.observed_capex_to_depreciation(), Some(dec!(1.2)));
    assert_eq!(
        baseline.observed_effective_interest_rate(),
        Some(dec!(0.06))
    );
    assert_eq!(
        baseline.observed_intangible_amortization_rate(),
        Some(dec!(0.1))
    );
    assert_eq!(baseline.observed_lease_charge_rate(), Some(dec!(0.08)));
    assert_eq!(baseline.observed_effective_tax_rate(), Some(dec!(0.25)));
    assert_eq!(baseline.mean_observed_revenue_growth(), Some(dec!(0.2)));

    let overlay = observed_only_overlay();
    let model = baseline.build_model(&overlay).unwrap();
    let mut sampler = SplitMixUnitSampler::new(42);
    let traj = model
        .rollout(
            cutoff,
            baseline.state().clone(),
            [fy(2025), fy(2026)],
            &mut sampler,
        )
        .unwrap();
    assert_eq!(traj.step_diagnostics().len(), 2);

    // Feed hydrated parameters directly into FundamentalStressSuite.
    let mut shock_overlay = overlay.clone();
    shock_overlay.revenue_growth_drift = PanelParameterSource::ExplicitOverride(dec!(-0.15));
    let shock_params = baseline.build_parameters(&shock_overlay).unwrap();

    let suite = FundamentalStressSuite::run(
        cutoff,
        baseline.state(),
        &[fy(2025), fy(2026)],
        *model.parameters(),
        &[FundamentalStressScenario::new(
            StressScenarioLabel::try_new("revenue_shock").unwrap(),
            shock_params,
        )],
        valuation_lens(),
        None,
        99,
        4,
    )
    .unwrap();
    assert_eq!(suite.outcomes().len(), 1);
}

#[test]
fn causal_leakage_law_excludes_post_cutoff_restatements() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2025-03-15T00:00:00Z");
    let clean_stmts = full_industrial_statements(kt("2025-02-20T00:00:00Z"));
    let clean_panel = normalize_single_firm(cutoff, "ACME", "ENT-ACME", clean_stmts.clone());

    let mut restated_stmts = clean_stmts;
    restated_stmts.push(build_statement(
        "ENT-ACME",
        "is-2024-restated",
        kt("2025-06-01T00:00:00Z"),
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[(M::Revenue, 2024, "9999")],
    ));
    let restated_panel = normalize_single_firm(cutoff, "ACME", "ENT-ACME", restated_stmts);
    let clean = hydrate_corporate_dynamics_from_panel(
        &clean_panel,
        &FirmId::new("ACME").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();
    let restated = hydrate_corporate_dynamics_from_panel(
        &restated_panel,
        &FirmId::new("ACME").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();
    assert_eq!(clean, restated);
}

#[test]
fn realized_provenance_excludes_pre_date_instant_and_duration_estimates_after_economic_end() {
    use CanonicalFundamentalMetric as M;
    // Cutoff 2026-03-15 is strictly AFTER 2025-12-31, isolating
    // `all_provenance_at_or_after` for both a pre-date balance-sheet instant
    // and a pre-period-end annual duration observed on 2025-06-01.
    let later_cutoff = kt("2026-03-15T00:00:00Z");
    let clean_stmts = full_industrial_statements(kt("2025-02-20T00:00:00Z"));
    let clean_later_panel =
        normalize_single_firm(later_cutoff, "ACME", "ENT-ACME", clean_stmts.clone());
    let clean_later = hydrate_corporate_dynamics_from_panel(
        &clean_later_panel,
        &FirmId::new("ACME").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();
    let forecast_balance_2025 =
        minimal_bs_for_year("ENT-ACME-EST", 2025, kt("2025-06-01T00:00:00Z"));
    let forecast_income_2025 = build_statement(
        "ENT-ACME-EST",
        "is-2025-est",
        kt("2025-06-01T00:00:00Z"),
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[(M::Revenue, 2025, "8888")],
    );
    let est_panel = normalize_firm_entities(
        later_cutoff,
        "ACME",
        &[
            ("ENT-ACME", clean_stmts),
            (
                "ENT-ACME-EST",
                vec![forecast_balance_2025, forecast_income_2025],
            ),
        ],
        &[],
    );
    let with_est = hydrate_corporate_dynamics_from_panel(
        &est_panel,
        &FirmId::new("ACME").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();
    assert_eq!(clean_later.state(), with_est.state());
    assert_eq!(with_est.state().as_of(), date(2024, 12, 31));
    assert_eq!(
        clean_later.latest_annual_period(),
        with_est.latest_annual_period()
    );
    assert_eq!(clean_later.latest_revenue(), with_est.latest_revenue());
    assert_eq!(
        clean_later.observed_annual_revenue_growths(),
        with_est.observed_annual_revenue_growths()
    );
    let overlay = observed_only_overlay();
    let t_clean = clean_later
        .build_model(&overlay)
        .unwrap()
        .rollout(
            later_cutoff,
            clean_later.state().clone(),
            [fy(2025), fy(2026)],
            &mut SplitMixUnitSampler::new(7),
        )
        .unwrap();
    let t_est = with_est
        .build_model(&overlay)
        .unwrap()
        .rollout(
            later_cutoff,
            with_est.state().clone(),
            [fy(2025), fy(2026)],
            &mut SplitMixUnitSampler::new(7),
        )
        .unwrap();
    assert_eq!(t_clean, t_est);
}

#[test]
fn realized_provenance_excludes_pre_period_end_duration_even_with_realized_balance_sheet() {
    use CanonicalFundamentalMetric as M;
    // Realized 2025-12-31 balance sheet (observed 2026-02-20) sets state.as_of() = 2025-12-31
    // under cutoff 2026-03-15, so ONLY `all_provenance_at_or_after(obs, period.end())` can
    // exclude the FY2025 revenue estimate observed on 2025-06-01.
    let later_cutoff = kt("2026-03-15T00:00:00Z");
    let realized_2024 = full_industrial_statements(kt("2025-02-20T00:00:00Z"));
    let realized_bs_2025 = minimal_bs_for_year("ENT-ACME-2025", 2025, kt("2026-02-20T00:00:00Z"));
    let forecast_is_2025 = build_statement(
        "ENT-ACME-EST",
        "is-2025-est",
        kt("2025-06-01T00:00:00Z"),
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[(M::Revenue, 2025, "8888")],
    );
    let panel = normalize_firm_entities(
        later_cutoff,
        "ACME",
        &[
            ("ENT-ACME", realized_2024),
            ("ENT-ACME-2025", vec![realized_bs_2025]),
            ("ENT-ACME-EST", vec![forecast_is_2025]),
        ],
        &[],
    );
    let base = hydrate_corporate_dynamics_from_panel(
        &panel,
        &FirmId::new("ACME").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();
    assert_eq!(base.state().as_of(), date(2025, 12, 31));
    assert_eq!(
        base.latest_annual_period(),
        Some(EconomicPeriod::new(date(2024, 1, 1), date(2024, 12, 31)).unwrap())
    );
    assert_eq!(base.latest_revenue(), Some(usd_nn(dec!(600))));
    assert_eq!(base.observed_annual_revenue_growths().len(), 1);
    assert_eq!(base.mean_observed_revenue_growth(), Some(dec!(0.2)));
}

#[test]
fn guarded_hydration_rejects_bank_insurer_and_unknown_under_strict_policy() {
    let cutoff = kt("2025-03-15T00:00:00Z");
    let stmts = full_industrial_statements(kt("2025-02-20T00:00:00Z"));
    let panel = normalize_single_firm(cutoff, "ACME", "ENT-ACME", stmts);

    for bad in [
        FirmAccountingArchetype::Bank,
        FirmAccountingArchetype::Insurer,
    ] {
        let reg = archetype_registry("ACME", bad);
        let err = hydrate_corporate_dynamics_from_panel_guarded(
            &panel,
            &FirmId::new("ACME").unwrap(),
            Basis::US_GAAP,
            shares_100(),
            &reg,
            UnknownArchetypePolicy::Reject,
        )
        .unwrap_err();
        assert_eq!(
            err,
            DynamicsHydrationError::NonIndustrialArchetype { archetype: bad }
        );
    }

    let empty_reg = FirmArchetypeRegistry::new();
    let err = hydrate_corporate_dynamics_from_panel_guarded(
        &panel,
        &FirmId::new("ACME").unwrap(),
        Basis::US_GAAP,
        shares_100(),
        &empty_reg,
        UnknownArchetypePolicy::Reject,
    )
    .unwrap_err();
    assert_eq!(err, DynamicsHydrationError::UnknownArchetype);
}

#[test]
fn missing_optional_metrics_never_fabricate_zero_and_overlay_sources_enforce_contracts() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2025-03-15T00:00:00Z");
    // Single-year minimal v1 panel without v2 stocks or COGS/Overhead split.
    let bs_2024 = build_statement(
        "ENT-MIN",
        "bs-2024",
        kt("2025-02-20T00:00:00Z"),
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2024, "100"),
            (M::Receivables, 2024, "50"),
            (M::Inventories, 2024, "25"),
            (M::OtherCurrentAssets, 2024, "0"),
            (M::NetFixedAssets, 2024, "200"),
            (M::IntangibleAssets, 2024, "0"),
            (M::TradeAndAccruedCurrentLiabilities, 2024, "40"),
            (M::ShortTermDebt, 2024, "0"),
            (M::LongTermDebt, 2024, "0"),
            (M::OtherNonCurrentLiabilities, 2024, "0"),
            (M::PriorEquityClaims, 2024, "0"),
        ],
    );
    let is_2024 = build_statement(
        "ENT-MIN",
        "is-2024",
        kt("2025-02-20T00:00:00Z"),
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2024, "500"),
            (M::CashOperatingExpenses, 2024, "350"),
            (M::DepreciationAndAmortizationPpe, 2024, "20"),
            (M::CapitalExpenditures, 2024, "25"),
        ],
    );
    let panel = normalize_single_firm(cutoff, "MINFIRM", "ENT-MIN", vec![bs_2024, is_2024]);
    let baseline = hydrate_corporate_dynamics_from_panel(
        &panel,
        &FirmId::new("MINFIRM").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();

    // Missing v2 stocks and unsplit opex remain None (zero fabrication forbidden).
    assert_eq!(baseline.observed_nol_carryforward(), None);
    assert_eq!(baseline.observed_preferred_arrears(), None);
    assert_eq!(baseline.observed_variable_cost_ratio(), None);
    assert_eq!(baseline.observed_fixed_operating_costs(), None);
    assert_eq!(baseline.observed_effective_interest_rate(), None);
    assert_eq!(baseline.observed_intangible_amortization_rate(), None);
    assert_eq!(baseline.observed_lease_charge_rate(), None);
    assert_eq!(baseline.mean_observed_revenue_growth(), None);
    // Single-year fallback uses ending PPE (200): 20/200 = 0.10.
    assert_eq!(
        baseline.observed_depreciation_rate_on_ppe(),
        Some(dec!(0.1))
    );

    // ObservedOnly fails closed on missing observed fixed operating costs.
    let mut overlay = observed_only_overlay();
    assert_eq!(
        baseline.build_parameters(&overlay).unwrap_err(),
        DynamicsHydrationError::MissingObservedParameter {
            field: "initial_fixed_operating_costs"
        }
    );

    // Explicit fallbacks and overrides allow clean model construction.
    overlay.initial_fixed_operating_costs =
        PanelParameterSource::ObservedOrFallback(usd_nn(dec!(100)));
    overlay.initial_nol_carryforward = PanelParameterSource::ObservedOrFallback(usd_nn(dec!(0)));
    overlay.initial_preferred_arrears = PanelParameterSource::ObservedOrFallback(usd_nn(dec!(0)));
    overlay.revenue_growth_drift = PanelParameterSource::ObservedOrFallback(dec!(0.05));
    overlay.initial_variable_cost_ratio = PanelParameterSource::ObservedOrFallback(dec!(0.50));
    overlay.equilibrium_variable_cost_ratio = PanelParameterSource::ExplicitOverride(dec!(0.52));
    overlay.base_debt_interest_rate = PanelParameterSource::ObservedOrFallback(dec!(0.06));
    overlay.intangible_amortization_rate = PanelParameterSource::ObservedOrFallback(dec!(0));
    overlay.lease_charge_rate_on_other_non_current_liabilities =
        PanelParameterSource::ObservedOrFallback(dec!(0));

    let model = baseline.build_model(&overlay).unwrap();
    assert_eq!(model.parameters().initial_revenue(), usd_nn(dec!(500)));
    assert_eq!(
        model.parameters().initial_fixed_operating_costs(),
        usd_nn(dec!(100))
    );
    assert_eq!(model.extensions().intangible_amortization_rate(), dec!(0));

    // Currency mismatch in overlay fails closed, even on ObservedOrFallback when observed is present.
    let mut fallback_mismatch = overlay.clone();
    fallback_mismatch.initial_revenue = PanelParameterSource::ObservedOrFallback(
        NonNegativeMoney::new(dec!(10), Currency::EUR).unwrap(),
    );
    assert_eq!(
        baseline.build_parameters(&fallback_mismatch).unwrap_err(),
        DynamicsHydrationError::CurrencyMismatch
    );
    overlay.initial_nol_carryforward = PanelParameterSource::ExplicitOverride(
        NonNegativeMoney::new(dec!(10), Currency::EUR).unwrap(),
    );
    assert_eq!(
        baseline.build_parameters(&overlay).unwrap_err(),
        DynamicsHydrationError::CurrencyMismatch
    );
}

#[test]
fn ambiguous_annual_end_date_and_negative_v2_stock_fail_safely() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2025-03-15T00:00:00Z");

    // 1) Negative v2 stock at as_of fails closed with NegativeStock.
    let neg_bs = build_statement(
        "ENT-ACME",
        "bs-2024-neg",
        kt("2025-02-20T00:00:00Z"),
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2024, "120"),
            (M::Receivables, 2024, "120"),
            (M::Inventories, 2024, "90"),
            (M::OtherCurrentAssets, 2024, "15"),
            (M::NetFixedAssets, 2024, "600"),
            (M::IntangibleAssets, 2024, "180"),
            (M::TradeAndAccruedCurrentLiabilities, 2024, "60"),
            (M::ShortTermDebt, 2024, "20"),
            (M::LongTermDebt, 2024, "180"),
            (M::OtherNonCurrentLiabilities, 2024, "120"),
            (M::PriorEquityClaims, 2024, "50"),
            (M::NolCarryforward, 2024, "-5"),
        ],
    );
    let neg_panel = normalize_single_firm(cutoff, "ACME", "ENT-ACME", vec![neg_bs]);
    assert_eq!(
        hydrate_corporate_dynamics_from_panel(
            &neg_panel,
            &FirmId::new("ACME").unwrap(),
            Basis::US_GAAP,
            shares_100(),
        )
        .unwrap_err(),
        DynamicsHydrationError::NegativeStock {
            metric: M::NolCarryforward
        }
    );

    // 2) Ambiguous overlapping annual periods sharing 2024-12-31 end date
    // clear latest_annual_period and skip ambiguous growth.
    let mut amb_stmts = full_industrial_statements(kt("2025-02-20T00:00:00Z"));
    amb_stmts.push(build_statement(
        "ENT-ACME",
        "cf-2024-alt",
        kt("2025-02-20T00:00:00Z"),
        "Cash Flow Statement",
        VendorStatementSection::CashFlowStatement(
            scuro::CashFlowStatementSection::OperatingActivities,
        ),
        &[(M::OperatingCashFlow, 2024, "110")],
    ));
    let amb_panel = normalize_single_firm_with_custom_periods(
        cutoff,
        "ACME",
        "ENT-ACME",
        amb_stmts,
        &[("cf-2024-alt", date(2024, 1, 2))],
    );
    let amb_base = hydrate_corporate_dynamics_from_panel(
        &amb_panel,
        &FirmId::new("ACME").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();
    assert_eq!(amb_base.latest_annual_period(), None);
    assert_eq!(amb_base.observed_annual_revenue_growths().len(), 0);
}

#[test]
fn growth_series_skips_gaps_and_newer_v2_only_rows_never_displace_v1_anchor() {
    use CanonicalFundamentalMetric as M;
    let balance_sheet = build_statement(
        "ENT-ACME",
        "bs-2024-v1",
        kt("2025-02-20T00:00:00Z"),
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2024, "120"),
            (M::Receivables, 2024, "120"),
            (M::Inventories, 2024, "90"),
            (M::OtherCurrentAssets, 2024, "15"),
            (M::NetFixedAssets, 2024, "600"),
            (M::IntangibleAssets, 2024, "180"),
            (M::TradeAndAccruedCurrentLiabilities, 2024, "60"),
            (M::ShortTermDebt, 2024, "20"),
            (M::LongTermDebt, 2024, "180"),
            (M::OtherNonCurrentLiabilities, 2024, "120"),
            (M::PriorEquityClaims, 2024, "50"),
        ],
    );
    let income_stmt = build_statement(
        "ENT-ACME",
        "is-gap",
        kt("2025-02-20T00:00:00Z"),
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2020, "400"),
            (M::Revenue, 2021, "440"),
            (M::Revenue, 2023, "500"),
            (M::Revenue, 2024, "600"),
            (M::CashOperatingExpenses, 2020, "300"),
            (M::CashOperatingExpenses, 2021, "330"),
            (M::CashOperatingExpenses, 2023, "375"),
            (M::CashOperatingExpenses, 2024, "450"),
            (M::OperatingOverheadExpenses, 2020, "60"),
            (M::OperatingOverheadExpenses, 2021, "66"),
            (M::OperatingOverheadExpenses, 2023, "75"),
            (M::OperatingOverheadExpenses, 2024, "90"),
        ],
    );
    let v2_balance_2025 = build_statement(
        "ENT-ACME-V2",
        "bs-2025-v2only",
        kt("2026-02-20T00:00:00Z"),
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::NonCurrentLiabilities),
        &[(M::NolCarryforward, 2025, "999")],
    );
    let v2_income_2025 = build_statement(
        "ENT-ACME-V2",
        "is-2025-v2only",
        kt("2026-02-20T00:00:00Z"),
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[(M::StockBasedCompensation, 2025, "15")],
    );
    let gap_panel = normalize_firm_entities(
        kt("2026-03-15T00:00:00Z"),
        "ACME",
        &[
            ("ENT-ACME", vec![balance_sheet, income_stmt]),
            ("ENT-ACME-V2", vec![v2_balance_2025, v2_income_2025]),
        ],
        &[],
    );
    let gap_base = hydrate_corporate_dynamics_from_panel(
        &gap_panel,
        &FirmId::new("ACME").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();
    // FY2020->2021 (+10%) and FY2023->2024 (+20%), skipping 2021->2023 gap -> mean = +15%.
    assert_eq!(gap_base.state().as_of(), date(2024, 12, 31));
    assert_eq!(
        gap_base.latest_annual_period(),
        Some(EconomicPeriod::new(date(2024, 1, 1), date(2024, 12, 31)).unwrap())
    );
    assert_eq!(gap_base.observed_annual_revenue_growths().len(), 2);
    assert_eq!(
        gap_base.observed_annual_revenue_growths()[0].growth_rate(),
        dec!(0.1)
    );
    assert_eq!(
        gap_base.observed_annual_revenue_growths()[1].growth_rate(),
        dec!(0.2)
    );
    assert_eq!(gap_base.mean_observed_revenue_growth(), Some(dec!(0.15)));
    // Implied variable cost ratio derived from (CashOperatingExpenses 450 - Overhead 90) / Rev 600 = 0.60.
    assert_eq!(gap_base.observed_variable_cost_ratio(), Some(dec!(0.6)));
    assert_eq!(
        gap_base.observed_fixed_operating_costs(),
        Some(usd_nn(dec!(90)))
    );
}

#[test]
fn calibration_overlay_serde_round_trips_and_rejects_unknown_fields_and_unbounded_decimals() {
    let mut overlay = observed_only_overlay();
    overlay.initial_revenue = PanelParameterSource::ObservedOrFallback(usd_nn(dec!(500)));
    overlay.initial_nol_carryforward = PanelParameterSource::ExplicitOverride(usd_nn(dec!(12.50)));
    overlay.revenue_growth_drift = PanelParameterSource::ObservedOrFallback(dec!(0.04));
    overlay.base_debt_interest_rate = PanelParameterSource::ExplicitOverride(dec!(0.065));
    overlay.buyback_policy = None;

    let json = serde_json::to_string(&overlay).unwrap();
    let decoded: CorporateDynamicsCalibrationOverlay = serde_json::from_str(&json).unwrap();
    assert_eq!(decoded, overlay);
    assert_eq!(decoded.buyback_policy, None);

    // Omitting `buyback_policy` (rather than passing explicit `null`) fails closed.
    let without_buyback = json.replace(",\"buyback_policy\":null", "");
    assert_ne!(without_buyback, json);
    assert!(serde_json::from_str::<CorporateDynamicsCalibrationOverlay>(&without_buyback).is_err());

    // Scientific notation rejected.
    let sci = json.replace("\"0.08\"", "\"8e-2\"");
    assert!(serde_json::from_str::<CorporateDynamicsCalibrationOverlay>(&sci).is_err());

    // Overlong decimal string (>64 bytes) rejected.
    let huge = format!("\"0.{}\"", "0".repeat(70));
    let overlong = json.replace("\"0.08\"", &huge);
    assert!(serde_json::from_str::<CorporateDynamicsCalibrationOverlay>(&overlong).is_err());

    // Unknown field inside PanelParameterSource rejected.
    let bad_source = json.replacen(
        "\"mode\":\"observed_only\"",
        "\"mode\":\"observed_only\",\"extra\":1",
        1,
    );
    assert!(serde_json::from_str::<CorporateDynamicsCalibrationOverlay>(&bad_source).is_err());
}

fn minimal_bs_for_year(entity: &str, year: u16, observed_at: KnowledgeTime) -> VendorStatement {
    use CanonicalFundamentalMetric as M;
    build_statement(
        entity,
        &format!("bs-{year}"),
        observed_at,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, year, "100"),
            (M::Receivables, year, "50"),
            (M::Inventories, year, "25"),
            (M::OtherCurrentAssets, year, "0"),
            (M::NetFixedAssets, year, "200"),
            (M::IntangibleAssets, year, "0"),
            (M::TradeAndAccruedCurrentLiabilities, year, "40"),
            (M::ShortTermDebt, year, "0"),
            (M::LongTermDebt, year, "0"),
            (M::OtherNonCurrentLiabilities, year, "0"),
            (M::PriorEquityClaims, year, "0"),
        ],
    )
}

#[test]
fn newer_income_statement_after_balance_sheet_date_never_leaks_into_anchor() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2025-03-15T00:00:00Z");
    let bs_2023 = minimal_bs_for_year("ENT-LAG", 2023, kt("2024-02-20T00:00:00Z"));
    let is_2022_to_2024 = build_statement(
        "ENT-LAG",
        "is-2024",
        kt("2025-02-20T00:00:00Z"),
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2022, "400"),
            (M::Revenue, 2023, "500"),
            (M::Revenue, 2024, "900"),
        ],
    );
    let panel = normalize_single_firm(cutoff, "LAGCO", "ENT-LAG", vec![bs_2023, is_2022_to_2024]);
    let base = hydrate_corporate_dynamics_from_panel(
        &panel,
        &FirmId::new("LAGCO").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();

    // Balance sheet is 2023-12-31, so FY2024 income (ending 2024-12-31 > as_of)
    // must be excluded from both latest_revenue and growth history.
    assert_eq!(base.state().as_of(), date(2023, 12, 31));
    assert_eq!(
        base.latest_annual_period(),
        Some(EconomicPeriod::new(date(2023, 1, 1), date(2023, 12, 31)).unwrap())
    );
    assert_eq!(base.latest_revenue(), Some(usd_nn(dec!(500))));
    assert_eq!(base.observed_annual_revenue_growths().len(), 1);
    assert_eq!(
        base.observed_annual_revenue_growths()[0].growth_rate(),
        dec!(0.25)
    );
    assert_eq!(base.mean_observed_revenue_growth(), Some(dec!(0.25)));
}

#[test]
fn split_cost_operating_margin_accounts_for_sbc_and_never_fabricates_missing_sbc() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2025-03-15T00:00:00Z");
    let filed = kt("2025-02-20T00:00:00Z");

    // With explicit SBC: 100 - 50 - 20 - 5 - 0 - 10 = 15 -> 15% operating margin.
    let bs_with = minimal_bs_for_year("ENT-SBC", 2024, filed);
    let is_with = build_statement(
        "ENT-SBC",
        "is-sbc",
        filed,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2024, "100"),
            (M::CostOfGoodsSold, 2024, "50"),
            (M::OperatingOverheadExpenses, 2024, "20"),
            (M::DepreciationAndAmortizationPpe, 2024, "5"),
            (M::IntangibleAmortization, 2024, "0"),
            (M::StockBasedCompensation, 2024, "10"),
        ],
    );
    let panel_with = normalize_single_firm(cutoff, "SBCCO", "ENT-SBC", vec![bs_with, is_with]);
    let base_with = hydrate_corporate_dynamics_from_panel(
        &panel_with,
        &FirmId::new("SBCCO").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();
    assert_eq!(base_with.latest_operating_margin(), Some(dec!(0.15)));

    // Without OperatingIncome, CashOperatingExpenses, or SBC -> None (never fabricates SBC = 0).
    let bs_no = minimal_bs_for_year("ENT-NOSBC", 2024, filed);
    let is_no = build_statement(
        "ENT-NOSBC",
        "is-nosbc",
        filed,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2024, "100"),
            (M::CostOfGoodsSold, 2024, "50"),
            (M::OperatingOverheadExpenses, 2024, "20"),
            (M::DepreciationAndAmortizationPpe, 2024, "5"),
            (M::IntangibleAmortization, 2024, "0"),
        ],
    );
    let panel_no = normalize_single_firm(cutoff, "NOSBC", "ENT-NOSBC", vec![bs_no, is_no]);
    let base_no = hydrate_corporate_dynamics_from_panel(
        &panel_no,
        &FirmId::new("NOSBC").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();
    assert_eq!(base_no.latest_operating_margin(), None);
}

#[test]
fn growth_extraction_fails_closed_on_overflow_and_excludes_zero_revenue_endpoints() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2025-03-15T00:00:00Z");
    let filed = kt("2025-02-20T00:00:00Z");

    // 1) Extreme growth pair 1e-28 -> 10 -> 11 overflows Decimal and must fail closed
    // rather than silently dropping the overflow pair and returning 10%.
    let bs_ovf = minimal_bs_for_year("ENT-OVF", 2024, filed);
    let is_ovf = build_statement(
        "ENT-OVF",
        "is-ovf",
        filed,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2022, "0.0000000000000000000000000001"),
            (M::Revenue, 2023, "10"),
            (M::Revenue, 2024, "11"),
        ],
    );
    let ovf_panel = normalize_single_firm(cutoff, "OVFCO", "ENT-OVF", vec![bs_ovf, is_ovf]);
    assert_eq!(
        hydrate_corporate_dynamics_from_panel(
            &ovf_panel,
            &FirmId::new("OVFCO").unwrap(),
            Basis::US_GAAP,
            shares_100(),
        )
        .unwrap_err(),
        DynamicsHydrationError::ArithmeticOverflow
    );

    // 2) Zero-ending (100 -> 0) and zero-starting (0 -> 100) pairs are excluded
    // from observed_annual_revenue_growths so ObservedOrFallback supplies fallback drift.
    let bs_zero = minimal_bs_for_year("ENT-ZERO", 2024, filed);
    let is_zero = build_statement(
        "ENT-ZERO",
        "is-zero",
        filed,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2022, "100"),
            (M::Revenue, 2023, "0"),
            (M::Revenue, 2024, "100"),
        ],
    );
    let zero_panel = normalize_single_firm(cutoff, "ZEROCO", "ENT-ZERO", vec![bs_zero, is_zero]);
    let zero_base = hydrate_corporate_dynamics_from_panel(
        &zero_panel,
        &FirmId::new("ZEROCO").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();
    assert_eq!(zero_base.observed_annual_revenue_growths(), []);
    assert_eq!(zero_base.mean_observed_revenue_growth(), None);

    let mut overlay = observed_only_overlay();
    overlay.initial_fixed_operating_costs =
        PanelParameterSource::ObservedOrFallback(usd_nn(dec!(20)));
    overlay.initial_nol_carryforward = PanelParameterSource::ObservedOrFallback(usd_nn(dec!(0)));
    overlay.initial_preferred_arrears = PanelParameterSource::ObservedOrFallback(usd_nn(dec!(0)));
    overlay.revenue_growth_drift = PanelParameterSource::ObservedOrFallback(dec!(0.03));
    overlay.initial_variable_cost_ratio = PanelParameterSource::ObservedOrFallback(dec!(0.50));
    overlay.equilibrium_variable_cost_ratio = PanelParameterSource::ObservedOrFallback(dec!(0.50));
    overlay.depreciation_rate_on_ppe = PanelParameterSource::ObservedOrFallback(dec!(0.10));
    overlay.maintenance_capex_to_depreciation = PanelParameterSource::ObservedOrFallback(dec!(1));
    overlay.base_debt_interest_rate = PanelParameterSource::ObservedOrFallback(dec!(0.05));
    let params = zero_base.build_parameters(&overlay).unwrap();
    let encoded = serde_json::to_value(params).unwrap();
    assert_eq!(encoded["revenue_growth_drift"], "0.03");
}

#[test]
fn separate_deferred_revenue_larger_than_trade_payables_preserves_canonical_ratios() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2025-03-15T00:00:00Z");
    let filed = kt("2025-02-20T00:00:00Z");
    let bs = build_statement(
        "ENT-DEF",
        "bs-def",
        filed,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2024, "100"),
            (M::Receivables, 2024, "50"),
            (M::Inventories, 2024, "0"),
            (M::OtherCurrentAssets, 2024, "0"),
            (M::NetFixedAssets, 2024, "100"),
            (M::IntangibleAssets, 2024, "0"),
            (M::TradeAndAccruedCurrentLiabilities, 2024, "50"),
            (M::ShortTermDebt, 2024, "0"),
            (M::LongTermDebt, 2024, "0"),
            (M::OtherNonCurrentLiabilities, 2024, "120"),
            (M::PriorEquityClaims, 2024, "0"),
            (M::DeferredRevenue, 2024, "120"),
        ],
    );
    let is = build_statement(
        "ENT-DEF",
        "is-def",
        filed,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[(M::Revenue, 2024, "200")],
    );
    let panel = normalize_single_firm(cutoff, "DEFCO", "ENT-DEF", vec![bs, is]);
    let base = hydrate_corporate_dynamics_from_panel(
        &panel,
        &FirmId::new("DEFCO").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();
    // Canonical panel keeps trade payables (50/200 = 0.25) and deferred revenue (120/200 = 0.60) separate.
    assert_eq!(base.observed_payables_to_revenue(), Some(dec!(0.25)));
    assert_eq!(base.observed_deferred_revenue_to_revenue(), Some(dec!(0.6)));
    assert_eq!(base.observed_deferred_revenue(), Some(usd_nn(dec!(120))));
    // When other_ncl == deferred_revenue (120 == 120), non-deferred lease base is zero -> None.
    assert_eq!(base.observed_lease_charge_rate_ex_deferred_revenue(), None);
}

struct MidSampler;
impl crate::DeterministicUnitSampler for MidSampler {
    fn next_unit(&mut self) -> f64 {
        0.5
    }
}

#[test]
fn non_current_deferred_revenue_calibrates_lease_rate_on_non_deferred_base_for_flat_rollout() {
    use crate::{
        DeferredRevenueBalanceSheetPlacement, DeferredRevenueFloatPolicy,
        DeferredRevenueFloatPolicyInput,
    };
    use CanonicalFundamentalMetric as M;

    let cutoff = kt("2025-03-15T00:00:00Z");
    let filed = kt("2025-02-20T00:00:00Z");
    // OtherNonCurrentLiabilities = 170 = 50 lease liabilities + 120 deferred revenue.
    // LeaseEquivalentCharges = 5 -> gross rate = 5/170 = 0.029412, ex-deferred rate = 5/50 = 0.10.
    let bs = build_statement(
        "ENT-NCL",
        "bs-ncl",
        filed,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2024, "100"),
            (M::Receivables, 2024, "0"),
            (M::Inventories, 2024, "0"),
            (M::OtherCurrentAssets, 2024, "0"),
            (M::NetFixedAssets, 2024, "200"),
            (M::IntangibleAssets, 2024, "0"),
            (M::TradeAndAccruedCurrentLiabilities, 2024, "50"),
            (M::ShortTermDebt, 2024, "0"),
            (M::LongTermDebt, 2024, "0"),
            (M::OtherNonCurrentLiabilities, 2024, "170"),
            (M::PriorEquityClaims, 2024, "0"),
            (M::DeferredRevenue, 2024, "120"),
        ],
    );
    let is = build_statement(
        "ENT-NCL",
        "is-ncl",
        filed,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2024, "200"),
            (M::CostOfGoodsSold, 2024, "100"),
            (M::OperatingOverheadExpenses, 2024, "20"),
            (M::LeaseEquivalentCharges, 2024, "5"),
        ],
    );
    let panel = normalize_single_firm(cutoff, "NCLCO", "ENT-NCL", vec![bs, is]);
    let base = hydrate_corporate_dynamics_from_panel(
        &panel,
        &FirmId::new("NCLCO").unwrap(),
        Basis::US_GAAP,
        shares_100(),
    )
    .unwrap();
    assert_eq!(base.observed_lease_charge_rate(), Some(dec!(0.029412)));
    assert_eq!(
        base.observed_lease_charge_rate_ex_deferred_revenue(),
        Some(dec!(0.1))
    );

    let mut overlay = observed_only_overlay();
    overlay.initial_nol_carryforward = PanelParameterSource::ExplicitOverride(usd_nn(dec!(0)));
    overlay.initial_preferred_arrears = PanelParameterSource::ExplicitOverride(usd_nn(dec!(0)));
    overlay.revenue_growth_drift = PanelParameterSource::ExplicitOverride(dec!(0));
    overlay.revenue_growth_volatility = dec!(0);
    overlay.variable_cost_volatility = dec!(0);
    overlay.depreciation_rate_on_ppe = PanelParameterSource::ExplicitOverride(dec!(0));
    overlay.maintenance_capex_to_depreciation = PanelParameterSource::ExplicitOverride(dec!(0));
    overlay.base_debt_interest_rate = PanelParameterSource::ExplicitOverride(dec!(0.05));
    overlay.intangible_amortization_rate = PanelParameterSource::ExplicitOverride(dec!(0));
    overlay.lease_charge_rate_on_other_non_current_liabilities = PanelParameterSource::ObservedOnly;

    let float_policy = DeferredRevenueFloatPolicy::try_new(DeferredRevenueFloatPolicyInput {
        initial_deferred_revenue: base.observed_deferred_revenue().unwrap(),
        placement: DeferredRevenueBalanceSheetPlacement::IncludedInOtherNonCurrentLiabilities,
        target_deferred_revenue_to_revenue: base.observed_deferred_revenue_to_revenue().unwrap(),
        expansion_adjustment_speed: dec!(1),
        contraction_unwind_speed: dec!(1),
    })
    .unwrap();

    // Placement-aware builder calibrates lease rate on the non-deferred 50 base (= 0.10),
    // reproducing exact flat-balance lease charges of 5 (not 1.47).
    let model = base
        .build_model_with_deferred_revenue_float(&overlay, float_policy)
        .unwrap();
    assert_eq!(
        model
            .extensions()
            .lease_charge_rate_on_other_non_current_liabilities(),
        dec!(0.1)
    );
    let out = model
        .rollout(
            cutoff,
            base.state().clone(),
            vec![fy(2025)],
            &mut MidSampler,
        )
        .unwrap();
    assert_eq!(
        out.step_diagnostics()[0].lease_equivalent_charges(),
        usd_nn(dec!(5))
    );
    assert_eq!(
        out.step_diagnostics()[0].delta_deferred_revenue(),
        scuro::Money::zero(Currency::USD)
    );
}

fn eur_industrial_statements(filed: KnowledgeTime) -> Vec<VendorStatement> {
    use CanonicalFundamentalMetric as M;
    let bs = build_statement(
        "ENT-EUR",
        "bs-eur-2024",
        filed,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2023, "100"),
            (M::Receivables, 2023, "100"),
            (M::Inventories, 2023, "50"),
            (M::OtherCurrentAssets, 2023, "0"),
            (M::NetFixedAssets, 2023, "400"),
            (M::IntangibleAssets, 2023, "100"),
            (M::TradeAndAccruedCurrentLiabilities, 2023, "80"),
            (M::ShortTermDebt, 2023, "50"),
            (M::LongTermDebt, 2023, "200"),
            (M::OtherNonCurrentLiabilities, 2023, "150"),
            (M::PriorEquityClaims, 2023, "0"),
            (M::DeferredRevenue, 2023, "100"),
            (M::CashAssets, 2024, "120"),
            (M::Receivables, 2024, "110"),
            (M::Inventories, 2024, "60"),
            (M::OtherCurrentAssets, 2024, "0"),
            (M::NetFixedAssets, 2024, "400"),
            (M::IntangibleAssets, 2024, "90"),
            (M::TradeAndAccruedCurrentLiabilities, 2024, "90"),
            (M::ShortTermDebt, 2024, "50"),
            (M::LongTermDebt, 2024, "200"),
            (M::OtherNonCurrentLiabilities, 2024, "150"),
            (M::PriorEquityClaims, 2024, "0"),
            (M::DeferredRevenue, 2024, "100"),
        ],
    );
    let is = build_statement(
        "ENT-EUR",
        "is-eur-2024",
        filed,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2023, "500"),
            (M::CostOfGoodsSold, 2023, "250"),
            (M::OperatingOverheadExpenses, 2023, "50"),
            (M::DepreciationAndAmortizationPpe, 2023, "40"),
            (M::IntangibleAmortization, 2023, "10"),
            (M::CapitalExpenditures, 2023, "40"),
            (M::FixedInterestExpense, 2023, "12.5"),
            (M::LeaseEquivalentCharges, 2023, "5"),
            (M::Revenue, 2024, "550"),
            (M::CostOfGoodsSold, 2024, "275"),
            (M::OperatingOverheadExpenses, 2024, "55"),
            (M::DepreciationAndAmortizationPpe, 2024, "40"),
            (M::IntangibleAmortization, 2024, "10"),
            (M::CapitalExpenditures, 2024, "40"),
            (M::FixedInterestExpense, 2024, "12.5"),
            (M::LeaseEquivalentCharges, 2024, "5"),
        ],
    );
    vec![bs, is]
}

fn build_eur_usd_fx_rates(
    series: &scuro::FxSeriesId,
    include_post_cutoff_restatement: bool,
) -> scuro::FxRates {
    use scuro::{FxRate, FxRateCoordinate, FxRateEvidence, FxRateRevision, FxRateStream, FxRates};

    let policy = PeriodRatePolicyId::new("annual-mean-v1").unwrap();
    let fx_rev = |ts: &str, rate: Decimal| {
        FxRateRevision::set(
            kt(ts),
            FxRateEvidence::new(&format!("ecb:{ts}")).unwrap(),
            FxRate::new(rate).unwrap(),
        )
    };
    let mut closing_2024_revs = vec![fx_rev("2025-01-02T00:00:00Z", dec!(1.20))];
    if include_post_cutoff_restatement {
        closing_2024_revs.push(fx_rev("2025-04-01T00:00:00Z", dec!(2.50)));
    }
    FxRates::try_new([
        FxRateStream::try_new(
            FxRateCoordinate::instant_closing(
                series.clone(),
                Currency::EUR,
                Currency::USD,
                date(2023, 12, 31),
            )
            .unwrap(),
            [fx_rev("2024-01-02T00:00:00Z", dec!(1.10))],
        )
        .unwrap(),
        FxRateStream::try_new(
            FxRateCoordinate::instant_closing(
                series.clone(),
                Currency::EUR,
                Currency::USD,
                date(2024, 12, 31),
            )
            .unwrap(),
            closing_2024_revs,
        )
        .unwrap(),
        FxRateStream::try_new(
            FxRateCoordinate::exact_period(
                series.clone(),
                Currency::EUR,
                Currency::USD,
                date(2023, 1, 1),
                date(2023, 12, 31),
                policy.clone(),
            )
            .unwrap(),
            [fx_rev("2024-01-02T00:00:00Z", dec!(1.05))],
        )
        .unwrap(),
        FxRateStream::try_new(
            FxRateCoordinate::exact_period(
                series.clone(),
                Currency::EUR,
                Currency::USD,
                date(2024, 1, 1),
                date(2024, 12, 31),
                policy,
            )
            .unwrap(),
            [fx_rev("2025-01-02T00:00:00Z", dec!(1.15))],
        )
        .unwrap(),
    ])
    .unwrap()
}

fn normalize_eur_firm_to_usd(
    cutoff: KnowledgeTime,
    firm: &str,
    stmts: Vec<VendorStatement>,
    include_post_cutoff_fx_restatement: bool,
) -> NormalizedPanel {
    use scuro::{FxNormalizationProfile, FxNormalizationProfileSpec, FxSeriesId};

    let mut dispositions: BTreeMap<MetricDispositionKey, MetricDispositionEntry> = BTreeMap::new();
    let mut times = Vec::new();
    let mut currencies = Vec::new();
    for stmt in &stmts {
        register_statement_metadata(stmt, &[], &mut dispositions, &mut times, &mut currencies);
    }
    let eur_currencies: Vec<CurrencyResolutionStream> = stmts
        .iter()
        .flat_map(VendorStatement::bound_observations)
        .filter_map(|bound| {
            let coord = CurrencyResolutionCoordinate::for_observation(bound).ok()?;
            Some(
                CurrencyResolutionStream::try_new(
                    coord,
                    [CurrencyResolutionRevision::resolve(
                        bound.statement().source().observed_at(),
                        CurrencyResolutionEvidence::new("fx:eur").unwrap(),
                        Currency::EUR,
                        EconomicValidity::unbounded(),
                    )],
                )
                .unwrap(),
            )
        })
        .collect();

    let series = FxSeriesId::new("ecb-ref").unwrap();
    let fx_rates = build_eur_usd_fx_rates(&series, include_post_cutoff_fx_restatement);
    let bindings = EntityBindings::try_new([EntityBindingStream::try_new(
        VendorId::new("chiaro").unwrap(),
        VendorEntityKey::new("ENT-EUR").unwrap(),
        EntityBindingId::new("primary").unwrap(),
        [EntityBindingRevision::bind(
            kt("2020-01-01T00:00:00Z"),
            EntityBindingEvidence::new("reg:v1").unwrap(),
            FirmId::new(firm).unwrap(),
            EconomicValidity::unbounded(),
        )],
    )
    .unwrap()])
    .unwrap();

    let profile = FxNormalizationProfile::try_new(FxNormalizationProfileSpec {
        version: NormalizationProfileVersion::new("hyd-fx-v1").unwrap(),
        canonical_currency: Currency::USD,
        fx_series: series,
        entity_bindings: bindings,
        metric_dispositions: MetricDispositions::try_new(dispositions.into_values()).unwrap(),
        economic_times: EconomicTimes::try_new(times).unwrap(),
        currency_resolutions: CurrencyResolutions::try_new(eur_currencies).unwrap(),
        fx_rates,
        collision_policies: PanelCollisionPolicies::default(),
    })
    .unwrap();
    let history = VendorFundamentalsHistory::try_new(stmts).unwrap();
    let view = match history.latest_known_at(cutoff) {
        VendorFundamentalsSelection::Available(v) => v,
        VendorFundamentalsSelection::Unavailable { .. } => panic!("view must exist"),
    };
    NormalizedPanel::try_new_fx(cutoff, profile.at(cutoff).unwrap(), [view].iter()).unwrap()
}

fn make_usd_debt_schedule(
    as_of: CivilDate,
    rate_type: scuro::DebtRateType,
) -> crate::DebtRolloverSchedule {
    use crate::{DebtRolloverSchedule, DebtRolloverScheduleInput};
    use scuro::{DebtMaturityLadder, DebtSeniority, DebtTranche, DebtTrancheLabel};

    DebtRolloverSchedule::try_new(DebtRolloverScheduleInput {
        ladder: DebtMaturityLadder::try_new(
            as_of,
            Currency::USD,
            vec![
                DebtTranche::try_new(
                    DebtTrancheLabel::try_new("usd_st").unwrap(),
                    usd_nn(dec!(60)),
                    date(2025, 12, 31),
                    DebtSeniority::SeniorUnsecured,
                    rate_type,
                )
                .unwrap(),
                DebtTranche::try_new(
                    DebtTrancheLabel::try_new("usd_lt").unwrap(),
                    usd_nn(dec!(240)),
                    date(2028, 12, 31),
                    DebtSeniority::SeniorUnsecured,
                    rate_type,
                )
                .unwrap(),
            ],
        )
        .unwrap(),
        expansion_benchmark_rate: dec!(0.04),
        recession_benchmark_rate: dec!(0.10),
        refinancing_spread: dec!(0.02),
        rollover_tenor_years: 4,
    })
    .unwrap()
}

fn assert_eur_translated_usd_baseline(base: &HydratedCorporateDynamicsBaseline) {
    // Stocks translated at 2024 closing rate (1.20 USD/EUR); flows at FY2024 average (1.15 USD/EUR).
    assert_eq!(base.state().currency(), Currency::USD);
    assert_eq!(base.state().cash_assets(), usd_nn(dec!(144)));
    assert_eq!(base.state().short_term_debt(), usd_nn(dec!(60)));
    assert_eq!(base.state().long_term_debt(), usd_nn(dec!(240)));
    assert_eq!(
        base.state().other_non_current_liabilities(),
        usd_nn(dec!(180))
    );
    assert_eq!(base.observed_deferred_revenue(), Some(usd_nn(dec!(120))));
    assert_eq!(base.latest_revenue(), Some(usd_nn(dec!(632.5))));
    assert_eq!(base.observed_variable_cost_ratio(), Some(dec!(0.5)));
    assert_eq!(
        base.observed_fixed_operating_costs(),
        Some(usd_nn(dec!(63.25)))
    );
    // Opening 2023 non-deferred other NCL = (150 - 100) * 1.10 = 55 USD; FY2024 lease = 5 * 1.15 = 5.75 USD.
    assert_eq!(
        base.observed_lease_charge_rate_ex_deferred_revenue(),
        Some(dec!(0.104545))
    );
}

#[test]
fn multi_currency_eur_fx_panel_hydrates_models_and_runs_cutoff_pure_crn_stress_suite() {
    use crate::{
        DeferredRevenueBalanceSheetPlacement, DeferredRevenueFloatPolicy,
        DeferredRevenueFloatPolicyInput, FundamentalStressModelScenario,
    };
    use scuro::DebtRateType;

    let cutoff = kt("2025-03-15T00:00:00Z");
    let filed = kt("2025-02-20T00:00:00Z");
    let firm = FirmId::new("EUROIND").unwrap();
    let registry = archetype_registry("EUROIND", FirmAccountingArchetype::IndustrialCommercial);

    let panel_clean =
        normalize_eur_firm_to_usd(cutoff, "EUROIND", eur_industrial_statements(filed), false);
    let panel_with_future_fx =
        normalize_eur_firm_to_usd(cutoff, "EUROIND", eur_industrial_statements(filed), true);

    let base_clean = hydrate_corporate_dynamics_from_panel_guarded(
        &panel_clean,
        &firm,
        Basis::IFRS,
        shares_100(),
        &registry,
        UnknownArchetypePolicy::Reject,
    )
    .unwrap();
    let base_future = hydrate_corporate_dynamics_from_panel_guarded(
        &panel_with_future_fx,
        &firm,
        Basis::IFRS,
        shares_100(),
        &registry,
        UnknownArchetypePolicy::Reject,
    )
    .unwrap();
    // Cutoff purity: post-cutoff FX restatement changes neither profile_id nor hydrated baseline.
    assert_eq!(base_clean, base_future);
    assert_eur_translated_usd_baseline(&base_clean);

    let mut overlay = observed_only_overlay();
    overlay.initial_nol_carryforward = PanelParameterSource::ExplicitOverride(usd_nn(dec!(0)));
    overlay.initial_preferred_arrears = PanelParameterSource::ExplicitOverride(usd_nn(dec!(0)));
    let float_policy = DeferredRevenueFloatPolicy::try_new(DeferredRevenueFloatPolicyInput {
        initial_deferred_revenue: base_clean.observed_deferred_revenue().unwrap(),
        placement: DeferredRevenueBalanceSheetPlacement::IncludedInOtherNonCurrentLiabilities,
        target_deferred_revenue_to_revenue: base_clean
            .observed_deferred_revenue_to_revenue()
            .unwrap(),
        expansion_adjustment_speed: dec!(0.60),
        contraction_unwind_speed: dec!(0.90),
    })
    .unwrap();
    let base_model_no_debt = base_clean
        .build_model_with_deferred_revenue_float(&overlay, float_policy)
        .unwrap();

    let fixed_model = base_model_no_debt
        .clone()
        .try_with_debt_schedule(make_usd_debt_schedule(
            date(2024, 12, 31),
            DebtRateType::try_fixed(dec!(0.05)).unwrap(),
        ))
        .unwrap();
    let floating_model = base_model_no_debt
        .try_with_debt_schedule(make_usd_debt_schedule(
            date(2024, 12, 31),
            DebtRateType::try_floating(dec!(0.03), dec!(0.04)).unwrap(),
        ))
        .unwrap();

    let periods = vec![fy(2025), fy(2026), fy(2027)];
    let suite_clean = FundamentalStressSuite::run_models(
        cutoff,
        base_clean.state(),
        &periods,
        &fixed_model,
        &[FundamentalStressModelScenario::new(
            StressScenarioLabel::try_new("eur_issuer_floating_usd_stress").unwrap(),
            floating_model.clone(),
        )],
        valuation_lens(),
        None,
        31415,
        12,
    )
    .unwrap();
    let suite_future = FundamentalStressSuite::run_models(
        cutoff,
        base_future.state(),
        &periods,
        &fixed_model,
        &[FundamentalStressModelScenario::new(
            StressScenarioLabel::try_new("eur_issuer_floating_usd_stress").unwrap(),
            floating_model,
        )],
        valuation_lens(),
        None,
        31415,
        12,
    )
    .unwrap();
    assert_eq!(suite_clean, suite_future);
    assert!(
        suite_clean.outcomes()[0]
            .paired_median_intrinsic_value_delta()
            .amount()
            < dec!(0)
    );
}
