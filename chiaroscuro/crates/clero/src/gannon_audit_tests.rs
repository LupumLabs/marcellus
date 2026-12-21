use std::collections::BTreeMap;

use proptest::prelude::*;
use scuro::{
    ArchetypeEvidence, BalanceSheetSection, CanonicalFundamentalMetric, EconomicTime,
    FirmAccountingArchetype, FirmArchetypeRegistry, FirmArchetypeRevision, FirmId,
    IncomeStatementSection, PanelCollisionPolicies, PtroncaInput, PtroncaSnapshot,
    UnknownArchetypePolicy, VendorPeriod, VendorPeriodId, VendorPeriodicity,
    VendorStatementSection, VendorValueKind,
};

use super::*;
use crate::heads::tests::{
    MetricEntry, build_custom_panel, build_firm_statements, build_panel, date, entry, kt,
    make_period_statement,
};
use crate::{SixHeadEncoder, SixHeadEncoderV2};

#[allow(clippy::too_many_arguments)]
fn industrial_year(
    year: u16,
    rev: &'static str,
    cogs: &'static str,
    ebit: &'static str,
    ni: &'static str,
    ocf: &'static str,
    capex: &'static str,
    dep: &'static str,
    common_div: &'static str,
    net_issuance: &'static str,
) -> Vec<MetricEntry> {
    use CanonicalFundamentalMetric as M;
    vec![
        entry(M::CashAssets, year, "$100"),
        entry(M::Receivables, year, "$80"),
        entry(M::Inventories, year, "$70"),
        entry(M::OtherCurrentAssets, year, "$10"),
        entry(M::NetFixedAssets, year, "$200"),
        entry(M::IntangibleAssets, year, "$20"),
        entry(M::TradeAndAccruedCurrentLiabilities, year, "$50"),
        entry(M::ShortTermDebt, year, "$20"),
        entry(M::LongTermDebt, year, "$80"),
        entry(M::OtherNonCurrentLiabilities, year, "$10"),
        entry(M::PriorEquityClaims, year, "$0"),
        entry(M::CommonBookEquity, year, "$300"),
        entry(M::Revenue, year, rev),
        entry(M::CostOfGoodsSold, year, cogs),
        entry(M::OperatingIncome, year, ebit),
        entry(M::IncomeTaxExpense, year, "$40"),
        entry(M::NetIncome, year, ni),
        entry(M::OperatingCashFlow, year, ocf),
        entry(M::CapitalExpenditures, year, capex),
        entry(M::DepreciationAndAmortizationPpe, year, dep),
        entry(M::CommonDividendsPaid, year, common_div),
        entry(M::NetCommonEquityIssuance, year, net_issuance),
    ]
}

fn dec(s: &str) -> Decimal {
    s.parse().unwrap()
}

fn scuro_expected_ptronca(total_assets: i64, cash: i64, pre_tax_income: i64) -> Option<Decimal> {
    let nn_usd =
        |v: i64| NonNegativeMoney::try_from(Money::new(Decimal::from(v), Currency::USD)).unwrap();
    PtroncaSnapshot::try_new(PtroncaInput {
        total_assets: nn_usd(total_assets),
        cash_and_equivalents: nn_usd(cash),
        pre_tax_income: Money::new(Decimal::from(pre_tax_income), Currency::USD),
    })
    .unwrap()
    .ptronca()
}

fn registry_with(entries: &[(&str, FirmAccountingArchetype, CivilDate)]) -> FirmArchetypeRegistry {
    let mut reg = FirmArchetypeRegistry::new();
    for &(firm_str, archetype, eff) in entries {
        let obs = kt(&format!("{eff}T00:00:00Z"));
        reg.insert(
            FirmArchetypeRevision::try_new(
                FirmId::new(firm_str).unwrap(),
                eff,
                obs,
                archetype,
                ArchetypeEvidence::try_new("test-archetype").unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
    }
    reg
}

fn assert_compounder_profile(p: &FirmGannonQualityProfile) {
    assert_eq!(p.latest_as_of(), Some(date(2025, 12, 31)));
    assert_eq!(
        p.archetype(),
        Some(FirmAccountingArchetype::IndustrialCommercial)
    );
    assert!(p.industrial_metrics_permitted());
    assert_eq!(p.observed_annual_periods(), 4);
    assert_eq!(p.observed_net_income_years(), 4);
    assert_eq!(p.profitable_net_income_years(), 4);
    assert_eq!(p.net_income_profitability_consistency(), Some(Decimal::ONE));
    assert_eq!(p.observed_ebit_years(), 4);
    assert_eq!(p.profitable_ebit_years(), 4);
    assert_eq!(p.ebit_profitability_consistency(), Some(Decimal::ONE));
    assert_eq!(p.ebit_margin_years(), 4);
    assert_eq!(p.ebit_margin_median(), Some(dec("0.16")));
    assert_eq!(p.ebit_margin_mad(), Some(dec("0.04")));
    assert_eq!(p.ebit_margin_relative_dispersion(), Some(dec("0.25")));
    assert_eq!(p.latest_to_median_ebit_margin(), Some(dec("1.375")));
    assert_eq!(p.gross_margin_median(), Some(dec("0.4")));
    assert_eq!(p.gross_margin_mad(), Some(Decimal::ZERO));
    assert_eq!(p.gross_margin_relative_dispersion(), Some(Decimal::ZERO));
    assert!(p.cash_conversion_complete());
    assert_eq!(p.cumulative_organic_fcf_to_ebit(), Some(dec("0.90625")));
    assert_eq!(
        p.cumulative_capital_return_to_organic_fcf(),
        ExactRational::new_reduced(BigInt::from(300), BigInt::from(580))
            .unwrap()
            .to_rounded_decimal()
    );
    assert_eq!(p.cumulative_capex_to_depreciation(), Some(Decimal::ONE));
    // FY2025: Pre-Tax Income = NI 160 + Tax 40 = 200 (distinct from EBIT 220);
    // Total Assets = 480, Cash = 100 -> Non-Cash Assets = 380 (including 200 PP&E + 20 intangibles).
    assert_eq!(p.latest_ptronca(), scuro_expected_ptronca(480, 100, 200));
    assert_eq!(p.is_negative_working_capital_float(), Some(false));
    assert_eq!(
        p.non_depreciable_land_to_net_fixed_assets(),
        Some(dec("0.25"))
    );
    assert_eq!(p.observed_equity_issuance_years(), 4);
    assert_eq!(p.net_buyback_years(), 4);
    assert_eq!(p.net_buyback_consistency(), Some(Decimal::ONE));
    assert_eq!(p.is_net_repurchaser(), Some(true));
}

#[test]
fn persistent_compounder_audit_computes_exact_margins_overearning_cash_conversion_ptronca_and_buybacks()
 {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");

    let y22 = industrial_year(
        2022, "$1000", "$600", "$100", "$70", "$120", "$20", "$20", "$25", "-$50",
    );
    let y23 = industrial_year(
        2023, "$1000", "$600", "$140", "$100", "$150", "$20", "$20", "$25", "-$50",
    );
    let y24 = industrial_year(
        2024, "$1000", "$600", "$180", "$130", "$180", "$20", "$20", "$25", "-$50",
    );
    let mut y25 = industrial_year(
        2025, "$1000", "$600", "$220", "$160", "$210", "$20", "$20", "$25", "-$50",
    );
    y25.push(entry(M::NonDepreciableLand, 2025, "$50"));

    let norm = build_panel(
        cutoff,
        &[
            (
                "firm-a",
                "ent-a-22",
                vec![build_firm_statements(
                    "ent-a-22",
                    "d22",
                    kt("2023-02-15T00:00:00Z"),
                    &y22,
                )],
            ),
            (
                "firm-a",
                "ent-a-23",
                vec![build_firm_statements(
                    "ent-a-23",
                    "d23",
                    kt("2024-02-15T00:00:00Z"),
                    &y23,
                )],
            ),
            (
                "firm-a",
                "ent-a-24",
                vec![build_firm_statements(
                    "ent-a-24",
                    "d24",
                    kt("2025-02-15T00:00:00Z"),
                    &y24,
                )],
            ),
            (
                "firm-a",
                "ent-a-25",
                vec![build_firm_statements(
                    "ent-a-25",
                    "d25",
                    kt("2026-02-15T00:00:00Z"),
                    &y25,
                )],
            ),
        ],
    );
    let panel = FeaturePanel::extract(&norm);
    let reg = registry_with(&[(
        "firm-a",
        FirmAccountingArchetype::IndustrialCommercial,
        date(2020, 1, 1),
    )]);
    let meta =
        CrossSectionMetadata::new().with_archetype_guard(reg, UnknownArchetypePolicy::Reject);

    // Verify v1 and v2 encoder digests remain unaffected alongside the audit.
    let v1_before = SixHeadEncoder::encode(&panel, &meta);
    let v2_before = SixHeadEncoderV2::encode(&panel, &meta);
    let audit = GannonQualityAudit::evaluate(&panel, &meta);
    let v1_after = SixHeadEncoder::encode(&panel, &meta);
    let v2_after = SixHeadEncoderV2::encode(&panel, &meta);
    assert_eq!(
        v1_before.latent_states()[0].digest(),
        v1_after.latent_states()[0].digest()
    );
    assert_eq!(
        v2_before.latent_states()[0].digest(),
        v2_after.latent_states()[0].digest()
    );

    let p = audit.firm(&FirmId::new("firm-a").unwrap()).unwrap();
    assert_compounder_profile(p);
}

#[test]
fn bank_archetype_and_reclassification_gate_industrial_metrics_while_preserving_universal_signals()
{
    let cutoff = kt("2026-04-01T00:00:00Z");
    let b24 = industrial_year(
        2024, "$1000", "$400", "$200", "$120", "$150", "$10", "$10", "$20", "-$30",
    );
    let b25 = industrial_year(
        2025, "$1000", "$400", "$250", "$150", "$180", "$10", "$10", "$20", "-$40",
    );

    let norm = build_panel(
        cutoff,
        &[
            (
                "bank-a",
                "ent-b-24",
                vec![build_firm_statements(
                    "ent-b-24",
                    "b24",
                    kt("2025-02-15T00:00:00Z"),
                    &b24,
                )],
            ),
            (
                "bank-a",
                "ent-b-25",
                vec![build_firm_statements(
                    "ent-b-25",
                    "b25",
                    kt("2026-02-15T00:00:00Z"),
                    &b25,
                )],
            ),
        ],
    );
    let panel = FeaturePanel::extract(&norm);
    let reg = registry_with(&[("bank-a", FirmAccountingArchetype::Bank, date(2020, 1, 1))]);
    let meta =
        CrossSectionMetadata::new().with_archetype_guard(reg, UnknownArchetypePolicy::Reject);

    let audit = GannonQualityAudit::evaluate(&panel, &meta);
    let p = audit.firm(&FirmId::new("bank-a").unwrap()).unwrap();
    assert_eq!(p.archetype(), Some(FirmAccountingArchetype::Bank));
    assert!(!p.industrial_metrics_permitted());
    assert_eq!(p.observed_ebit_years(), 0);
    assert_eq!(p.ebit_margin_median(), None);
    assert_eq!(p.gross_margin_median(), None);
    assert_eq!(p.cumulative_organic_fcf_to_ebit(), None);
    assert_eq!(p.cumulative_capital_return_to_organic_fcf(), None);
    assert_eq!(p.latest_ptronca(), None);
    assert_eq!(p.is_negative_working_capital_float(), None);
    assert_eq!(p.non_depreciable_land_to_net_fixed_assets(), None);
    assert_eq!(p.observed_net_income_years(), 2);
    assert_eq!(p.profitable_net_income_years(), 2);
    assert_eq!(p.net_income_profitability_consistency(), Some(Decimal::ONE));
    assert_eq!(p.observed_equity_issuance_years(), 2);
    assert_eq!(p.net_buyback_years(), 2);
    assert_eq!(p.net_buyback_consistency(), Some(Decimal::ONE));
    assert_eq!(p.is_net_repurchaser(), Some(true));

    // Reclassification Bank (2020) -> IndustrialCommercial (2025-01-01):
    // Only 2025 industrial period enters industrial metrics; PTRONCA = (150+40) / 380 = 0.5.
    let reclass_reg = registry_with(&[
        ("bank-a", FirmAccountingArchetype::Bank, date(2020, 1, 1)),
        (
            "bank-a",
            FirmAccountingArchetype::IndustrialCommercial,
            date(2025, 1, 1),
        ),
    ]);
    let reclass_meta = CrossSectionMetadata::new()
        .with_archetype_guard(reclass_reg, UnknownArchetypePolicy::Reject);
    let reclass_audit = GannonQualityAudit::evaluate(&panel, &reclass_meta);
    let rp = reclass_audit.firm(&FirmId::new("bank-a").unwrap()).unwrap();
    assert!(rp.industrial_metrics_permitted());
    assert_eq!(rp.observed_ebit_years(), 1);
    assert_eq!(rp.ebit_margin_median(), Some(dec("0.25")));
    assert_eq!(rp.cumulative_organic_fcf_to_ebit(), None);
    assert_eq!(rp.latest_ptronca(), scuro_expected_ptronca(480, 100, 190));
}

#[test]
fn negative_working_capital_float_is_independent_of_ptronca_and_contradictory_land_is_masked() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");

    // Year 2024 missing OperatingCashFlow -> cash conversion incomplete -> None.
    let mut y24 = industrial_year(
        2024, "$1000", "$600", "$150", "$100", "$120", "$20", "$20", "$10", "$50",
    );
    y24.retain(|e| e.metric != M::OperatingCashFlow);
    // Year 2025: DeferredRevenue = 120 makes Rec(80) + Inv(70) - AP(50) - DefRev(120) = -20 <= 0,
    // while non-cash assets remain 380 -> PTRONCA = (140 + 40) / 380 is STILL populated!
    // Contradictory NonDepreciableLand = 250 > NetFixedAssets = 200 -> land ratio masked to None.
    let mut y25 = industrial_year(
        2025, "$1000", "$600", "$200", "$140", "$190", "$20", "$20", "$10", "-$20",
    );
    y25.push(entry(M::DeferredRevenue, 2025, "$120"));
    y25.push(entry(M::NonDepreciableLand, 2025, "$250"));

    let norm = build_panel(
        cutoff,
        &[
            (
                "float-co",
                "ent-f-24",
                vec![build_firm_statements(
                    "ent-f-24",
                    "f24",
                    kt("2025-02-15T00:00:00Z"),
                    &y24,
                )],
            ),
            (
                "float-co",
                "ent-f-25",
                vec![build_firm_statements(
                    "ent-f-25",
                    "f25",
                    kt("2026-02-15T00:00:00Z"),
                    &y25,
                )],
            ),
        ],
    );
    let panel = FeaturePanel::extract(&norm);
    let audit = GannonQualityAudit::evaluate(&panel, &CrossSectionMetadata::new());
    let p = audit.firm(&FirmId::new("float-co").unwrap()).unwrap();

    assert!(!p.cash_conversion_complete());
    assert_eq!(p.cash_conversion_years(), 1);
    assert_eq!(p.cumulative_organic_fcf_to_ebit(), None);
    assert_eq!(p.cumulative_capital_return_to_organic_fcf(), None);
    assert_eq!(p.is_negative_working_capital_float(), Some(true));
    assert_eq!(p.latest_ptronca(), scuro_expected_ptronca(480, 100, 180));
    assert_eq!(p.non_depreciable_land_to_net_fixed_assets(), None);
    assert_eq!(p.net_buyback_consistency(), Some(dec("0.5")));
    assert_eq!(p.is_net_repurchaser(), Some(false));
}

#[test]
fn pre_period_end_estimates_stay_excluded_even_after_cutoff_passes_forecast_period_end() {
    let y24 = industrial_year(
        2024, "$1000", "$600", "$100", "$70", "$100", "$20", "$20", "$10", "-$10",
    );
    let y25 = industrial_year(
        2025, "$1000", "$600", "$100", "$70", "$100", "$20", "$20", "$10", "-$10",
    );
    // FY2026 forecast observed in March 2026 (before 2026-12-31) with no actual published later.
    let y26_forecast = industrial_year(
        2026, "$1000", "$600", "$500", "$400", "$500", "$20", "$20", "$10", "$500",
    );

    let batches = [
        (
            "cut-co",
            "ent-c-24",
            vec![build_firm_statements(
                "ent-c-24",
                "c24",
                kt("2025-02-15T00:00:00Z"),
                &y24,
            )],
        ),
        (
            "cut-co",
            "ent-c-25",
            vec![build_firm_statements(
                "ent-c-25",
                "c25",
                kt("2026-02-15T00:00:00Z"),
                &y25,
            )],
        ),
        (
            "cut-co",
            "ent-c-26",
            vec![build_firm_statements(
                "ent-c-26",
                "c26",
                kt("2026-03-15T00:00:00Z"),
                &y26_forecast,
            )],
        ),
    ];

    // Check BOTH cutoff before period end (2026-04-01) AND cutoff after period end (2027-01-15).
    for cutoff in [kt("2026-04-01T00:00:00Z"), kt("2027-01-15T00:00:00Z")] {
        let norm = build_panel(cutoff, &batches);
        let audit = GannonQualityAudit::evaluate(
            &FeaturePanel::extract(&norm),
            &CrossSectionMetadata::new(),
        );
        let p = audit.firm(&FirmId::new("cut-co").unwrap()).unwrap();
        assert_eq!(p.latest_as_of(), Some(date(2025, 12, 31)));
        assert_eq!(p.observed_annual_periods(), 2);
        assert_eq!(p.ebit_margin_median(), Some(dec("0.1")));
        assert_eq!(p.is_net_repurchaser(), Some(true));
    }
}

fn annual_batch(
    firm: &'static str,
    entity: &'static str,
    dataset: &'static str,
    obs: KnowledgeTime,
    rows: &[MetricEntry],
) -> (&'static str, &'static str, Vec<Vec<scuro::VendorStatement>>) {
    (
        firm,
        entity,
        vec![build_firm_statements(entity, dataset, obs, rows)],
    )
}

#[test]
fn non_contiguous_missing_or_filtered_middle_year_suppresses_cumulative_cash_and_capex_ratios() {
    let cutoff = kt("2026-04-01T00:00:00Z");
    let y23 = industrial_year(
        2023, "$1000", "$600", "$120", "$80", "$140", "$20", "$20", "$20", "-$10",
    );
    let y24 = industrial_year(
        2024, "$1000", "$600", "$140", "$90", "$160", "$20", "$20", "$20", "-$10",
    );
    let y25 = industrial_year(
        2025, "$1000", "$600", "$160", "$100", "$180", "$20", "$20", "$20", "-$10",
    );

    // 1. Missing FY2024 gap: FY2023 and FY2025 are non-contiguous.
    let gap_norm = build_panel(
        cutoff,
        &[
            annual_batch(
                "gap-cc",
                "ent-g-23",
                "g23",
                kt("2024-02-15T00:00:00Z"),
                &y23,
            ),
            annual_batch(
                "gap-cc",
                "ent-g-25",
                "g25",
                kt("2026-02-15T00:00:00Z"),
                &y25,
            ),
        ],
    );
    let gap_audit = GannonQualityAudit::evaluate(
        &FeaturePanel::extract(&gap_norm),
        &CrossSectionMetadata::new(),
    );
    let gp = gap_audit.firm(&FirmId::new("gap-cc").unwrap()).unwrap();
    assert!(!gp.cash_conversion_complete());
    assert_eq!(gp.cumulative_organic_fcf_to_ebit(), None);
    assert_eq!(gp.cumulative_capital_return_to_organic_fcf(), None);
    assert_eq!(gp.cumulative_capex_to_depreciation(), None);

    // 2. Archetype-filtered middle year (2023 Industrial, 2024 Bank, 2025 Industrial):
    let mid_norm = build_panel(
        cutoff,
        &[
            annual_batch(
                "mid-cc",
                "ent-m-23",
                "m23",
                kt("2024-02-15T00:00:00Z"),
                &y23,
            ),
            annual_batch(
                "mid-cc",
                "ent-m-24",
                "m24",
                kt("2025-02-15T00:00:00Z"),
                &y24,
            ),
            annual_batch(
                "mid-cc",
                "ent-m-25",
                "m25",
                kt("2026-02-15T00:00:00Z"),
                &y25,
            ),
        ],
    );
    let reg = registry_with(&[
        (
            "mid-cc",
            FirmAccountingArchetype::IndustrialCommercial,
            date(2020, 1, 1),
        ),
        ("mid-cc", FirmAccountingArchetype::Bank, date(2024, 1, 1)),
        (
            "mid-cc",
            FirmAccountingArchetype::IndustrialCommercial,
            date(2025, 1, 1),
        ),
    ]);
    let meta =
        CrossSectionMetadata::new().with_archetype_guard(reg, UnknownArchetypePolicy::Reject);
    let mid_audit = GannonQualityAudit::evaluate(&FeaturePanel::extract(&mid_norm), &meta);
    let mp = mid_audit.firm(&FirmId::new("mid-cc").unwrap()).unwrap();
    assert!(mp.industrial_metrics_permitted());
    assert!(!mp.cash_conversion_complete());
    assert_eq!(mp.cumulative_organic_fcf_to_ebit(), None);
    assert_eq!(mp.cumulative_capital_return_to_organic_fcf(), None);
    assert_eq!(mp.cumulative_capex_to_depreciation(), None);
}

#[test]
fn wrong_shape_deferred_revenue_masks_float_flag_without_masking_ptronca() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let obs = kt("2026-02-15T00:00:00Z");
    let bs_sec = VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets);
    let is_sec = VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary);
    let a = VendorValueKind::Amount;

    let balance_stmt = make_period_statement(
        "chiaro",
        "ent-bad-bs",
        "d-bad-bs",
        obs,
        VendorPeriodicity::Annual,
        "Balance Sheet",
        bs_sec,
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy25-bs").unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (M::CashAssets, "fy25-bs", "$100", a),
            (M::Receivables, "fy25-bs", "$80", a),
            (M::Inventories, "fy25-bs", "$70", a),
            (M::OtherCurrentAssets, "fy25-bs", "$10", a),
            (M::NetFixedAssets, "fy25-bs", "$200", a),
            (M::IntangibleAssets, "fy25-bs", "$20", a),
            (M::TradeAndAccruedCurrentLiabilities, "fy25-bs", "$50", a),
        ],
    );
    let income_stmt = make_period_statement(
        "chiaro",
        "ent-bad-is",
        "d-bad-is",
        obs,
        VendorPeriodicity::Annual,
        "Income Statement",
        is_sec,
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy25-is").unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (M::Revenue, "fy25-is", "$1000", a),
            (M::OperatingIncome, "fy25-is", "$200", a),
            (M::NetIncome, "fy25-is", "$150", a),
            (M::IncomeTaxExpense, "fy25-is", "$40", a),
            (M::DeferredRevenue, "fy25-is", "$10", a),
        ],
    );
    let times = BTreeMap::from([
        (
            ("d-bad-bs".to_owned(), "fy25-bs".to_owned()),
            EconomicTime::instant(date(2025, 12, 31)),
        ),
        (
            ("d-bad-is".to_owned(), "fy25-is".to_owned()),
            EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap(),
        ),
    ]);
    let norm = build_custom_panel(
        cutoff,
        "bad-shape",
        vec![
            ("chiaro", "ent-bad-bs", vec![balance_stmt]),
            ("chiaro", "ent-bad-is", vec![income_stmt]),
        ],
        &times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let audit =
        GannonQualityAudit::evaluate(&FeaturePanel::extract(&norm), &CrossSectionMetadata::new());
    let p = audit.firm(&FirmId::new("bad-shape").unwrap()).unwrap();
    assert_eq!(p.is_negative_working_capital_float(), None);
    assert_eq!(p.latest_ptronca(), scuro_expected_ptronca(480, 100, 190));
}

fn single_fy25_income_stmt(
    entity: &str,
    dataset: &str,
    pid: &str,
    ebit: &str,
) -> scuro::VendorStatement {
    use CanonicalFundamentalMetric as M;
    make_period_statement(
        "chiaro",
        entity,
        dataset,
        kt("2026-02-15T00:00:00Z"),
        VendorPeriodicity::Annual,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![VendorPeriod::annual(
            VendorPeriodId::new(pid).unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (M::Revenue, pid, "$1000", VendorValueKind::Amount),
            (M::OperatingIncome, pid, ebit, VendorValueKind::Amount),
        ],
    )
}

#[test]
fn ambiguous_latest_annual_period_suppresses_otherwise_populated_overearning_and_ptronca() {
    let cutoff = kt("2026-04-01T00:00:00Z");
    let y23 = industrial_year(
        2023, "$1000", "$600", "$100", "$70", "$100", "$20", "$20", "$10", "$0",
    );
    let y24 = industrial_year(
        2024, "$1000", "$600", "$200", "$150", "$180", "$20", "$20", "$10", "$0",
    );
    let clean_norm = build_panel(
        cutoff,
        &[
            annual_batch(
                "ambig-co",
                "ent-c-23",
                "c23",
                kt("2024-02-15T00:00:00Z"),
                &y23,
            ),
            annual_batch(
                "ambig-co",
                "ent-c-24",
                "c24",
                kt("2025-02-15T00:00:00Z"),
                &y24,
            ),
        ],
    );
    let clean_audit = GannonQualityAudit::evaluate(
        &FeaturePanel::extract(&clean_norm),
        &CrossSectionMetadata::new(),
    );
    let clean_p = clean_audit.firm(&FirmId::new("ambig-co").unwrap()).unwrap();
    assert!(clean_p.latest_to_median_ebit_margin().is_some());
    assert_eq!(
        clean_p.latest_ptronca(),
        scuro_expected_ptronca(480, 100, 190)
    );

    let s23 = build_firm_statements("ent-c-23", "c23", kt("2024-02-15T00:00:00Z"), &y23);
    let s24 = build_firm_statements("ent-c-24", "c24", kt("2025-02-15T00:00:00Z"), &y24);
    let amb_a = single_fy25_income_stmt("ent-amb-a", "d-amb-a", "fy25a", "$200");
    let amb_b = single_fy25_income_stmt("ent-amb-b", "d-amb-b", "fy25b", "$250");
    let mut times_amb = BTreeMap::from([
        (
            ("d-amb-a".to_owned(), "fy25a".to_owned()),
            EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap(),
        ),
        (
            ("d-amb-b".to_owned(), "fy25b".to_owned()),
            EconomicTime::duration(date(2025, 1, 2), date(2025, 12, 31)).unwrap(),
        ),
    ]);
    for (ds, yr) in [("c23", 2023_u16), ("c24", 2024_u16)] {
        times_amb.insert(
            (format!("{ds}-bs"), format!("fy-{yr}")),
            EconomicTime::instant(date(yr, 12, 31)),
        );
        times_amb.insert(
            (format!("{ds}-is"), format!("fy-{yr}")),
            EconomicTime::duration(date(yr, 1, 1), date(yr, 12, 31)).unwrap(),
        );
    }
    let amb_norm = build_custom_panel(
        cutoff,
        "ambig-co",
        vec![
            ("chiaro", "ent-c-23", s23),
            ("chiaro", "ent-c-24", s24),
            ("chiaro", "ent-amb-a", vec![amb_a]),
            ("chiaro", "ent-amb-b", vec![amb_b]),
        ],
        &times_amb,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let amb_audit = GannonQualityAudit::evaluate(
        &FeaturePanel::extract(&amb_norm),
        &CrossSectionMetadata::new(),
    );
    let amb_p = amb_audit.firm(&FirmId::new("ambig-co").unwrap()).unwrap();
    assert_eq!(amb_p.latest_to_median_ebit_margin(), None);
    assert_eq!(amb_p.latest_ptronca(), None);
}

proptest! {
    #[test]
    fn prop_margin_summary_mad_is_non_negative_and_zero_for_constant_series(
        val in -1000_i64..=1000_i64,
        den in 1_i64..=1000_i64,
        len in 2_usize..=8_usize,
    ) {
        let r = ExactRational::new_reduced(BigInt::from(val), BigInt::from(den)).unwrap();
        let series = vec![r.clone(); len];
        let summary = summarize_margin_series(&series, Some(&r));
        prop_assert_eq!(summary.years, len);
        prop_assert_eq!(summary.mad, Some(Decimal::ZERO));
        if val != 0 {
            prop_assert_eq!(summary.relative_dispersion, Some(Decimal::ZERO));
        }
        if val > 0 {
            prop_assert_eq!(summary.latest_to_median, Some(Decimal::ONE));
        }
    }
}
