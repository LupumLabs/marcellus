use std::collections::BTreeMap;

use scuro::{
    AnalyticalPolarity, BalanceSheetSection, CanonicalFundamentalMetric, CivilDate, Currency,
    CurrencyResolutionCoordinate, CurrencyResolutionEvidence, CurrencyResolutionRevision,
    CurrencyResolutionStream, CurrencyResolutions, EconomicTime, EconomicTimeCoordinate,
    EconomicTimeEvidence, EconomicTimeRevision, EconomicTimeStream, EconomicTimes,
    EconomicValidity, EntityBindingEvidence, EntityBindingId, EntityBindingRevision,
    EntityBindingStream, EntityBindings, FirmId, IncomeStatementSection,
    InitialUsdNormalizationProfile, KnowledgeTime, MetricDisposition, MetricDispositionEntry,
    MetricDispositionKey, MetricDispositions, MetricMapping, MetricMeasurement,
    MetricTemporalShape, MonetaryTranslation, MonetaryUnitFamily, Month,
    NormalizationProfileVersion, NormalizedObservationCoordinate, NormalizedPanel,
    PanelCollisionPolicies, PanelCollisionPolicy, PeriodRatePolicyId, VendorDatasetId,
    VendorDecimal, VendorEntityKey, VendorFundamentalsHistory, VendorFundamentalsSelection,
    VendorId, VendorMetric, VendorMetricId, VendorMetricRole, VendorMetricSchemaId,
    VendorNumericContext, VendorNumericGrammar, VendorObservation, VendorPeriod, VendorPeriodId,
    VendorPeriodicity, VendorSource, VendorStatement, VendorStatementSection, VendorValueKind,
};

use super::*;

pub(crate) fn kt(value: &str) -> KnowledgeTime {
    value.parse().unwrap()
}

pub(crate) fn date(y: u16, m: u8, d: u8) -> CivilDate {
    CivilDate::new(y, Month::new(m).unwrap(), d).unwrap()
}

pub(crate) struct MetricEntry {
    pub(crate) metric: CanonicalFundamentalMetric,
    pub(crate) year: u16,
    pub(crate) value: &'static str,
}

pub(crate) fn build_firm_statements(
    entity: &str,
    dataset_prefix: &str,
    observed_at: KnowledgeTime,
    entries: &[MetricEntry],
) -> Vec<VendorStatement> {
    let mut bs_metrics: BTreeMap<CanonicalFundamentalMetric, Vec<(u16, &'static str)>> =
        BTreeMap::new();
    let mut is_metrics: BTreeMap<CanonicalFundamentalMetric, Vec<(u16, &'static str)>> =
        BTreeMap::new();

    for e in entries {
        match e.metric.temporal_shape() {
            MetricTemporalShape::Instant => bs_metrics
                .entry(e.metric)
                .or_default()
                .push((e.year, e.value)),
            MetricTemporalShape::Duration => is_metrics
                .entry(e.metric)
                .or_default()
                .push((e.year, e.value)),
        }
    }

    let mut out = Vec::new();
    if !bs_metrics.is_empty() {
        out.push(make_statement(
            entity,
            &format!("{dataset_prefix}-bs"),
            observed_at,
            "Balance Sheet",
            VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
            &bs_metrics,
        ));
    }
    if !is_metrics.is_empty() {
        out.push(make_statement(
            entity,
            &format!("{dataset_prefix}-is"),
            observed_at,
            "Income Statement",
            VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
            &is_metrics,
        ));
    }
    out
}

fn make_statement(
    entity: &str,
    dataset: &str,
    observed_at: KnowledgeTime,
    title: &str,
    section: VendorStatementSection,
    metrics_map: &BTreeMap<CanonicalFundamentalMetric, Vec<(u16, &'static str)>>,
) -> VendorStatement {
    let mut years: Vec<u16> = metrics_map
        .values()
        .flat_map(|v| v.iter().map(|(y, _)| *y))
        .collect();
    years.sort_unstable();
    years.dedup();

    let periods: Vec<VendorPeriod> = years
        .iter()
        .map(|&y| {
            VendorPeriod::annual(
                VendorPeriodId::new(&format!("fy-{y}")).unwrap(),
                date(y, 12, 31),
            )
        })
        .collect();

    let mut metrics = Vec::new();
    let mut observations = Vec::new();
    for (&canonical, vals) in metrics_map {
        let vm_id = VendorMetricId::new(canonical.as_str()).unwrap();
        metrics.push(
            VendorMetric::primary(
                vm_id.clone(),
                canonical.as_str(),
                title,
                section,
                VendorValueKind::Amount,
            )
            .unwrap(),
        );
        for &y in &years {
            let pid = VendorPeriodId::new(&format!("fy-{y}")).unwrap();
            if let Some((_, raw)) = vals.iter().find(|(yr, _)| *yr == y) {
                observations.push(VendorObservation::numeric(
                    vm_id.clone(),
                    pid,
                    VendorDecimal::parse(
                        raw,
                        VendorNumericGrammar::ChiaroV1,
                        VendorNumericContext::Lexeme,
                    )
                    .unwrap(),
                ));
            } else {
                observations.push(VendorObservation::missing(vm_id.clone(), pid, "-").unwrap());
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
        VendorMetricSchemaId::new("gd-v1").unwrap(),
        title,
        VendorPeriodicity::Annual,
        metrics,
        periods,
        observations,
    )
    .unwrap()
}

#[allow(clippy::too_many_lines)]
pub(crate) fn build_panel(
    cutoff: KnowledgeTime,
    firm_batches: &[(&str, &str, Vec<Vec<VendorStatement>>)],
) -> NormalizedPanel {
    let mut bindings = Vec::new();
    let mut disposition_map: BTreeMap<MetricDispositionKey, MetricDispositionEntry> =
        BTreeMap::new();
    let mut time_streams = Vec::new();
    let mut currency_streams = Vec::new();
    let mut histories = Vec::new();

    for (firm_name, entity_name, captures) in firm_batches {
        bindings.push(
            EntityBindingStream::try_new(
                VendorId::new("chiaro").unwrap(),
                VendorEntityKey::new(entity_name).unwrap(),
                EntityBindingId::new("primary").unwrap(),
                [EntityBindingRevision::bind(
                    kt("2020-01-01T00:00:00Z"),
                    EntityBindingEvidence::new("registry:v1").unwrap(),
                    FirmId::new(firm_name).unwrap(),
                    EconomicValidity::unbounded(),
                )],
            )
            .unwrap(),
        );

        let all_statements: Vec<VendorStatement> = captures.iter().flatten().cloned().collect();
        for stmt in &all_statements {
            for bound in stmt.bound_observations() {
                if bound.observation().numeric_value().is_none() {
                    continue;
                }
                let canonical = CanonicalFundamentalMetric::from_canonical_str(
                    bound.observation().metric().as_str(),
                )
                .unwrap();
                let key = MetricDispositionKey::new(
                    stmt.source().vendor().clone(),
                    stmt.metric_schema().clone(),
                    stmt.kind(),
                    bound.observation().metric().clone(),
                );
                let translation = match canonical.temporal_shape() {
                    MetricTemporalShape::Instant => MonetaryTranslation::InstantClosing,
                    MetricTemporalShape::Duration => MonetaryTranslation::Duration {
                        rate_policy: PeriodRatePolicyId::new("annual-mean-v1").unwrap(),
                    },
                };
                disposition_map.entry(key.clone()).or_insert_with(|| {
                    MetricDispositionEntry::new(
                        key,
                        MetricDisposition::Map(
                            MetricMapping::try_new(
                                canonical.analytical_metric_id(),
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

                let year = bound.period().period_end().unwrap().year();
                let econ_time = match canonical.temporal_shape() {
                    MetricTemporalShape::Instant => EconomicTime::instant(date(year, 12, 31)),
                    MetricTemporalShape::Duration => {
                        EconomicTime::duration(date(year, 1, 1), date(year, 12, 31)).unwrap()
                    }
                };
                time_streams.push(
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
                currency_streams.push(
                    CurrencyResolutionStream::try_new(
                        CurrencyResolutionCoordinate::for_observation(bound).unwrap(),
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

        histories.push(VendorFundamentalsHistory::try_new(all_statements).unwrap());
    }

    let profile = InitialUsdNormalizationProfile::try_new(
        NormalizationProfileVersion::new("heads-test-v1").unwrap(),
        EntityBindings::try_new(bindings).unwrap(),
        MetricDispositions::try_new(disposition_map.into_values()).unwrap(),
        EconomicTimes::try_new(time_streams).unwrap(),
        CurrencyResolutions::try_new(currency_streams).unwrap(),
        PanelCollisionPolicies::default(),
    )
    .unwrap();

    let views: Vec<_> = histories
        .iter()
        .map(|h| match h.latest_known_at(cutoff) {
            VendorFundamentalsSelection::Available(v) => v,
            VendorFundamentalsSelection::Unavailable { .. } => panic!("expected view at cutoff"),
        })
        .collect();

    NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), views.iter()).unwrap()
}

pub(crate) fn entry(
    metric: CanonicalFundamentalMetric,
    year: u16,
    value: &'static str,
) -> MetricEntry {
    MetricEntry {
        metric,
        year,
        value,
    }
}

fn kress_entries() -> Vec<MetricEntry> {
    use CanonicalFundamentalMetric as M;
    vec![
        entry(M::CashAssets, 2024, "$400"),
        entry(M::Receivables, 2024, "$200"),
        entry(M::Inventories, 2024, "$200"),
        entry(M::OtherCurrentAssets, 2024, "$0"),
        entry(M::NetFixedAssets, 2024, "$1000"),
        entry(M::IntangibleAssets, 2024, "$0"),
        entry(M::TradeAndAccruedCurrentLiabilities, 2024, "$200"),
        entry(M::ShortTermDebt, 2024, "$0"),
        entry(M::LongTermDebt, 2024, "$100"),
        entry(M::OtherNonCurrentLiabilities, 2024, "$0"),
        entry(M::PriorEquityClaims, 2024, "$0"),
        entry(M::CommonBookEquity, 2024, "$1500"),
        entry(M::CashAssets, 2025, "$500"),
        entry(M::Receivables, 2025, "$220"),
        entry(M::Inventories, 2025, "$200"),
        entry(M::OtherCurrentAssets, 2025, "$0"),
        entry(M::NetFixedAssets, 2025, "$1080"),
        entry(M::IntangibleAssets, 2025, "$0"),
        entry(M::TradeAndAccruedCurrentLiabilities, 2025, "$200"),
        entry(M::ShortTermDebt, 2025, "$0"),
        entry(M::LongTermDebt, 2025, "$100"),
        entry(M::OtherNonCurrentLiabilities, 2025, "$0"),
        entry(M::PriorEquityClaims, 2025, "$0"),
        entry(M::CommonBookEquity, 2025, "$1700"),
        entry(M::Revenue, 2024, "$2000"),
        entry(M::OperatingIncome, 2024, "$300"),
        entry(M::DepreciationAndAmortizationPpe, 2024, "$80"),
        entry(M::CapitalExpenditures, 2024, "$100"),
        entry(M::FixedInterestExpense, 2024, "$5"),
        entry(M::LeaseEquivalentCharges, 2024, "$0"),
        entry(M::PreferredDividendsPaid, 2024, "$0"),
        entry(M::NetIncome, 2024, "$240"),
        entry(M::OperatingCashFlow, 2024, "$280"),
        entry(M::Revenue, 2025, "$2200"),
        entry(M::OperatingIncome, 2025, "$352"),
        entry(M::DepreciationAndAmortizationPpe, 2025, "$90"),
        entry(M::CapitalExpenditures, 2025, "$110"),
        entry(M::FixedInterestExpense, 2025, "$5"),
        entry(M::LeaseEquivalentCharges, 2025, "$0"),
        entry(M::PreferredDividendsPaid, 2025, "$0"),
        entry(M::NetIncome, 2025, "$280"),
        entry(M::OperatingCashFlow, 2025, "$320"),
    ]
}

fn staley_entries() -> Vec<MetricEntry> {
    use CanonicalFundamentalMetric as M;
    vec![
        entry(M::CashAssets, 2024, "$100"),
        entry(M::Receivables, 2024, "$200"),
        entry(M::Inventories, 2024, "$400"),
        entry(M::OtherCurrentAssets, 2024, "$0"),
        entry(M::NetFixedAssets, 2024, "$1500"),
        entry(M::IntangibleAssets, 2024, "$0"),
        entry(M::TradeAndAccruedCurrentLiabilities, 2024, "$300"),
        entry(M::ShortTermDebt, 2024, "$300"),
        entry(M::LongTermDebt, 2024, "$900"),
        entry(M::OtherNonCurrentLiabilities, 2024, "$0"),
        entry(M::PriorEquityClaims, 2024, "$200"),
        entry(M::CommonBookEquity, 2024, "$500"),
        entry(M::CashAssets, 2025, "$80"),
        entry(M::Receivables, 2025, "$220"),
        entry(M::Inventories, 2025, "$500"),
        entry(M::OtherCurrentAssets, 2025, "$0"),
        entry(M::NetFixedAssets, 2025, "$1450"),
        entry(M::IntangibleAssets, 2025, "$0"),
        entry(M::TradeAndAccruedCurrentLiabilities, 2025, "$350"),
        entry(M::ShortTermDebt, 2025, "$350"),
        entry(M::LongTermDebt, 2025, "$900"),
        entry(M::OtherNonCurrentLiabilities, 2025, "$0"),
        entry(M::PriorEquityClaims, 2025, "$200"),
        entry(M::CommonBookEquity, 2025, "$450"),
        entry(M::Revenue, 2024, "$2000"),
        entry(M::OperatingIncome, 2024, "$160"),
        entry(M::DepreciationAndAmortizationPpe, 2024, "$100"),
        entry(M::FixedInterestExpense, 2024, "$80"),
        entry(M::LeaseEquivalentCharges, 2024, "$0"),
        entry(M::PreferredDividendsPaid, 2024, "$0"),
        entry(M::NetIncome, 2024, "$60"),
        entry(M::Revenue, 2025, "$1800"),
        entry(M::OperatingIncome, 2025, "$-90"),
        entry(M::DepreciationAndAmortizationPpe, 2025, "$100"),
        entry(M::FixedInterestExpense, 2025, "$80"),
        entry(M::LeaseEquivalentCharges, 2025, "$0"),
        entry(M::PreferredDividendsPaid, 2025, "$0"),
        entry(M::NetIncome, 2025, "$-170"),
    ]
}

#[allow(clippy::too_many_lines)]
#[test]
fn six_head_encoder_extracts_structure_flow_cycle_cross_section_and_regime() {
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    let kress_stmts = build_firm_statements("ent-kress", "kress-v1", filed_at, &kress_entries());
    let staley_stmts =
        build_firm_statements("ent-staley", "staley-v1", filed_at, &staley_entries());

    let panel = build_panel(
        cutoff,
        &[
            ("firm-kress", "ent-kress", vec![kress_stmts]),
            ("firm-staley", "ent-staley", vec![staley_stmts]),
        ],
    );
    let features = FeaturePanel::extract(&panel);
    let mut metadata = CrossSectionMetadata::new();
    metadata
        .insert(
            FirmId::new("firm-kress").unwrap(),
            PeerHomogeneityRevision::try_new(filed_at, "sic:5331", PeerHomogeneity::Homogeneous)
                .unwrap(),
        )
        .unwrap();
    metadata
        .insert(
            FirmId::new("firm-staley").unwrap(),
            PeerHomogeneityRevision::try_new(filed_at, "sic:2046", PeerHomogeneity::Homogeneous)
                .unwrap(),
        )
        .unwrap();

    let encoded = SixHeadEncoder::encode(&features, &metadata);
    assert_eq!(encoded.snapshots().len(), 2);

    let kress = encoded
        .snapshot_for(&FirmId::new("firm-kress").unwrap())
        .unwrap();
    let staley = encoded
        .snapshot_for(&FirmId::new("firm-staley").unwrap())
        .unwrap();

    // Structure head: Kress has 4.6x current ratio and positive NCAV; Staley is leveraged.
    assert!(kress.structure().current_ratio().unwrap().get() > 4.0);
    assert!(staley.structure().current_ratio().unwrap().get() < 1.5);
    assert!(
        kress
            .structure()
            .asset_floors()
            .unwrap()
            .net_current_asset_value()
            .amount()
            > scuro::Decimal::ZERO
    );
    assert!(
        staley
            .structure()
            .short_term_debt_to_current_liabilities()
            .unwrap()
            .get()
            > 0.4
    );

    // Flow head: Staley's operating deficit obeys Ch. 37 qualitative semantics and
    // scales shortfall against total capital (1900), not total assets (2250).
    assert_eq!(kress.flow().is_operating_deficit(), Some(false));
    assert!(kress.flow().senior_coverage_multiple().unwrap().get() > 50.0);
    assert_eq!(staley.flow().is_operating_deficit(), Some(true));
    assert_eq!(staley.flow().senior_coverage_multiple(), None);
    let expected_staley_shortfall = 170.0 / 1900.0;
    assert!(
        (staley.flow().senior_shortfall_to_capital().unwrap().get() - expected_staley_shortfall)
            .abs()
            < 1e-12
    );

    // Near horizon: Kress grew revenue +10% while Staley built inventory in a downturn.
    assert!(kress.near_horizon().revenue_growth().unwrap().get() > 0.09);
    assert!(
        staley
            .near_horizon()
            .inventory_to_revenue_change()
            .unwrap()
            .get()
            > 0.05
    );

    // Cycle head: Kress has 0 deficit years and higher return on total capital.
    assert_eq!(kress.cycle().deficit_year_fraction().unwrap().get(), 0.0);
    assert_eq!(staley.cycle().deficit_year_fraction().unwrap().get(), 0.5);
    assert!(
        kress
            .cycle()
            .average_return_on_total_capital()
            .unwrap()
            .get()
            > staley
                .cycle()
                .average_return_on_total_capital()
                .unwrap()
                .get()
    );

    // Cross-section head: Kress ranks 1.0 and Staley ranks 0.0 on margin & ROTC.
    assert_eq!(kress.cross_section().peer_count(), 2);
    assert_eq!(
        kress.cross_section().operating_margin_rank().unwrap().get(),
        1.0
    );
    assert_eq!(
        staley
            .cross_section()
            .operating_margin_rank()
            .unwrap()
            .get(),
        0.0
    );
    assert_eq!(
        kress
            .cross_section()
            .return_on_total_capital_rank()
            .unwrap()
            .get(),
        1.0
    );

    // Regime head: vendor capture age measured cleanly from KnowledgeTime vs EconomicTime.
    assert!(kress.regime().mean_vendor_capture_age_days().unwrap().get() > 45.0);

    // Latent state is deterministic and distinct per firm.
    let z_kress = encoded
        .latent_state_for(&FirmId::new("firm-kress").unwrap())
        .unwrap();
    let z_staley = encoded
        .latent_state_for(&FirmId::new("firm-staley").unwrap())
        .unwrap();
    assert_ne!(z_kress.digest(), z_staley.digest());
    assert!(z_kress.observed_slot_count() > 15);
}

#[test]
fn causal_cutoff_leakage_law_ignores_post_cutoff_restatements() {
    let cutoff = kt("2026-03-01T00:00:00Z");
    let before_cutoff = kt("2026-02-15T00:00:00Z");
    let after_cutoff = kt("2026-06-01T00:00:00Z");

    let base_stmts =
        build_firm_statements("ent-kress", "kress-v1", before_cutoff, &kress_entries());

    // Post-cutoff restatement mutates 2025 revenue and cash drastically.
    let mut restated_entries = kress_entries();
    for entry in &mut restated_entries {
        if entry.year == 2025 && entry.metric == CanonicalFundamentalMetric::Revenue {
            entry.value = "$999999";
        }
        if entry.year == 2025 && entry.metric == CanonicalFundamentalMetric::CashAssets {
            entry.value = "$1";
        }
    }
    let future_stmts = build_firm_statements(
        "ent-kress",
        "kress-v2-restated",
        after_cutoff,
        &restated_entries,
    );

    let panel_clean = build_panel(
        cutoff,
        &[("firm-kress", "ent-kress", vec![base_stmts.clone()])],
    );
    let panel_with_future = build_panel(
        cutoff,
        &[("firm-kress", "ent-kress", vec![base_stmts, future_stmts])],
    );

    let meta = CrossSectionMetadata::new();
    let enc_clean = SixHeadEncoder::encode(&FeaturePanel::extract(&panel_clean), &meta);
    let enc_future = SixHeadEncoder::encode(&FeaturePanel::extract(&panel_with_future), &meta);

    // Law: future restatements cannot alter any head feature, fused scalar, or digest.
    assert_eq!(enc_clean, enc_future);
    assert_eq!(
        enc_clean.latent_states()[0].digest(),
        enc_future.latent_states()[0].digest()
    );
}

#[test]
fn post_cutoff_peer_homogeneity_revision_leaves_historical_encoding_unchanged() {
    let early_cutoff = kt("2026-03-01T00:00:00Z");
    let later_cutoff = kt("2026-09-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");
    let reclassified_at = kt("2026-06-01T00:00:00Z");

    let kress_firm = FirmId::new("firm-kress").unwrap();
    let stmts = build_firm_statements("ent-kress", "kress-v1", filed_at, &kress_entries());
    let panel_early = build_panel(
        early_cutoff,
        &[("firm-kress", "ent-kress", vec![stmts.clone()])],
    );
    let panel_later = build_panel(later_cutoff, &[("firm-kress", "ent-kress", vec![stmts])]);

    let mut meta_before = CrossSectionMetadata::new();
    meta_before
        .insert(
            kress_firm.clone(),
            PeerHomogeneityRevision::try_new(
                filed_at,
                "gics:initial",
                PeerHomogeneity::Homogeneous,
            )
            .unwrap(),
        )
        .unwrap();

    let mut meta_with_future = meta_before.clone();
    meta_with_future
        .insert(
            kress_firm.clone(),
            PeerHomogeneityRevision::try_new(
                reclassified_at,
                "gics:reclassified",
                PeerHomogeneity::Heterogeneous,
            )
            .unwrap(),
        )
        .unwrap();

    let enc_before = SixHeadEncoder::encode(&FeaturePanel::extract(&panel_early), &meta_before);
    let enc_with_future =
        SixHeadEncoder::encode(&FeaturePanel::extract(&panel_early), &meta_with_future);
    assert_eq!(enc_before, enc_with_future);
    assert_eq!(
        enc_before.latent_states()[0].digest(),
        enc_with_future.latent_states()[0].digest()
    );

    // At the later cutoff, the reclassification is knowable and takes effect.
    let enc_later = SixHeadEncoder::encode(&FeaturePanel::extract(&panel_later), &meta_with_future);
    assert_eq!(
        enc_later
            .snapshot_for(&kress_firm)
            .unwrap()
            .cross_section()
            .peer_homogeneity(),
        PeerHomogeneity::Heterogeneous
    );
}

#[allow(clippy::too_many_lines)]
pub(crate) fn build_custom_panel(
    cutoff: KnowledgeTime,
    firm_name: &str,
    entity_batches: Vec<(&str, &str, Vec<VendorStatement>)>,
    period_times: &BTreeMap<(String, String), EconomicTime>,
    unit_overrides: &BTreeMap<CanonicalFundamentalMetric, MonetaryUnitFamily>,
    collisions: PanelCollisionPolicies,
) -> NormalizedPanel {
    let mut bindings = Vec::new();
    let mut disposition_map: BTreeMap<MetricDispositionKey, MetricDispositionEntry> =
        BTreeMap::new();
    let mut time_streams = Vec::new();
    let mut currency_streams = Vec::new();
    let mut histories = Vec::new();

    for (vendor_name, entity_name, batch) in entity_batches {
        bindings.push(
            EntityBindingStream::try_new(
                VendorId::new(vendor_name).unwrap(),
                VendorEntityKey::new(entity_name).unwrap(),
                EntityBindingId::new("primary").unwrap(),
                [EntityBindingRevision::bind(
                    kt("2020-01-01T00:00:00Z"),
                    EntityBindingEvidence::new("registry:v1").unwrap(),
                    FirmId::new(firm_name).unwrap(),
                    EconomicValidity::unbounded(),
                )],
            )
            .unwrap(),
        );
        for stmt in &batch {
            for bound in stmt.bound_observations() {
                let canonical = CanonicalFundamentalMetric::from_canonical_str(
                    bound.observation().metric().as_str(),
                )
                .unwrap();
                let unit = unit_overrides
                    .get(&canonical)
                    .copied()
                    .unwrap_or(MonetaryUnitFamily::Amount);
                let value_kind = match unit {
                    MonetaryUnitFamily::Amount => VendorValueKind::Amount,
                    MonetaryUnitFamily::PerShare => VendorValueKind::PerShare,
                    MonetaryUnitFamily::Price => VendorValueKind::Price,
                };
                let key = MetricDispositionKey::new(
                    stmt.source().vendor().clone(),
                    stmt.metric_schema().clone(),
                    stmt.kind(),
                    bound.observation().metric().clone(),
                );
                let lookup_key = (
                    stmt.source().dataset().as_str().to_owned(),
                    bound.period().id().as_str().to_owned(),
                );
                let econ_time = period_times[&lookup_key];
                let translation = match econ_time {
                    EconomicTime::Instant { .. } => MonetaryTranslation::InstantClosing,
                    EconomicTime::Duration { .. } => MonetaryTranslation::Duration {
                        rate_policy: PeriodRatePolicyId::new("mean-v1").unwrap(),
                    },
                };
                disposition_map.entry(key.clone()).or_insert_with(|| {
                    MetricDispositionEntry::new(
                        key,
                        MetricDisposition::Map(
                            MetricMapping::try_new(
                                canonical.analytical_metric_id(),
                                VendorMetricRole::Primary { value_kind },
                                MetricMeasurement::Monetary { unit, translation },
                                AnalyticalPolarity::Preserve,
                            )
                            .unwrap(),
                        ),
                    )
                });

                time_streams.push(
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
                    currency_streams.push(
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
        histories.push(VendorFundamentalsHistory::try_new(batch).unwrap());
    }

    let profile = InitialUsdNormalizationProfile::try_new(
        NormalizationProfileVersion::new("custom-heads-test-v1").unwrap(),
        EntityBindings::try_new(bindings).unwrap(),
        MetricDispositions::try_new(disposition_map.into_values()).unwrap(),
        EconomicTimes::try_new(time_streams).unwrap(),
        CurrencyResolutions::try_new(currency_streams).unwrap(),
        collisions,
    )
    .unwrap();
    let views: Vec<_> = histories
        .iter()
        .map(|h| match h.latest_known_at(cutoff) {
            VendorFundamentalsSelection::Available(v) => v,
            VendorFundamentalsSelection::Unavailable { .. } => panic!("expected view at cutoff"),
        })
        .collect();
    NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), views.iter()).unwrap()
}

#[allow(clippy::too_many_arguments)]
pub(crate) fn make_period_statement(
    vendor: &str,
    entity: &str,
    dataset: &str,
    observed_at: KnowledgeTime,
    periodicity: VendorPeriodicity,
    title: &str,
    section: VendorStatementSection,
    periods: Vec<VendorPeriod>,
    rows: &[(CanonicalFundamentalMetric, &str, &str, VendorValueKind)],
) -> VendorStatement {
    let mut metrics_by_id: BTreeMap<CanonicalFundamentalMetric, VendorValueKind> = BTreeMap::new();
    for &(metric, _, _, vk) in rows {
        metrics_by_id.insert(metric, vk);
    }

    let mut metrics = Vec::new();
    let mut observations = Vec::new();
    for (metric, vk) in metrics_by_id {
        let vm_id = VendorMetricId::new(metric.as_str()).unwrap();
        metrics.push(
            VendorMetric::primary(vm_id.clone(), metric.as_str(), title, section, vk).unwrap(),
        );
        for period in &periods {
            let pid = period.id();
            if let Some(&(_, _, raw, _)) = rows
                .iter()
                .find(|&&(m, p, _, _)| m == metric && p == pid.as_str())
            {
                observations.push(VendorObservation::numeric(
                    vm_id.clone(),
                    pid.clone(),
                    VendorDecimal::parse(
                        raw,
                        VendorNumericGrammar::ChiaroV1,
                        VendorNumericContext::Lexeme,
                    )
                    .unwrap(),
                ));
            } else {
                observations
                    .push(VendorObservation::missing(vm_id.clone(), pid.clone(), "-").unwrap());
            }
        }
    }

    VendorStatement::try_new(
        VendorSource::new(
            VendorId::new(vendor).unwrap(),
            VendorEntityKey::new(entity).unwrap(),
            VendorDatasetId::new(dataset).unwrap(),
            observed_at,
        ),
        VendorMetricSchemaId::new("gd-v1").unwrap(),
        title,
        periodicity,
        metrics,
        periods,
        observations,
    )
    .unwrap()
}

#[test]
fn missing_and_negative_inputs_are_masked_distinct_from_explicit_zero() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    // 1. Only CashAssets + TradeAndAccruedCurrentLiabilities (debt & other stocks missing):
    // must NOT fabricate zero short-term debt or asset floors.
    let sparse_stmts = build_firm_statements(
        "ent-sparse",
        "sparse-v1",
        filed_at,
        &[
            entry(M::CashAssets, 2025, "$100"),
            entry(M::TradeAndAccruedCurrentLiabilities, 2025, "$50"),
            entry(M::Revenue, 2025, "$500"),
            entry(M::CashOperatingExpenses, 2025, "$300"),
            // Depreciation & IntangibleAmortization absent -> EBIT must not be fabricated.
        ],
    );
    let sparse_panel = build_panel(cutoff, &[("firm-sparse", "ent-sparse", vec![sparse_stmts])]);
    let sparse_enc = SixHeadEncoder::encode(
        &FeaturePanel::extract(&sparse_panel),
        &CrossSectionMetadata::new(),
    );
    let sparse = &sparse_enc.snapshots()[0];
    assert!(sparse.structure().asset_floors().is_none());
    assert!(
        sparse
            .structure()
            .short_term_debt_to_current_liabilities()
            .is_none()
    );
    assert!(sparse.structure().current_ratio().is_none());
    assert!(sparse.structure().total_debt_to_total_capital().is_none());
    assert!(sparse.flow().operating_margin().is_none());

    // 2. Negative ShortTermDebt is invalid for a non-negative metric and must be masked.
    let mut negative_entries = kress_entries();
    for item in &mut negative_entries {
        if item.year == 2025 && item.metric == M::ShortTermDebt {
            item.value = "$-10";
        }
    }
    let neg_stmts = build_firm_statements("ent-neg", "neg-v1", filed_at, &negative_entries);
    let neg_panel = build_panel(cutoff, &[("firm-neg", "ent-neg", vec![neg_stmts])]);
    let neg_enc = SixHeadEncoder::encode(
        &FeaturePanel::extract(&neg_panel),
        &CrossSectionMetadata::new(),
    );
    let neg = &neg_enc.snapshots()[0];
    assert!(neg.structure().asset_floors().is_none());
    assert!(
        neg.structure()
            .short_term_debt_to_current_liabilities()
            .is_none()
    );
    assert!(neg.structure().total_debt_to_total_capital().is_none());

    // 3. Explicit zero ShortTermDebt (Kress) produces observed 0.0 ratio, distinct from absence.
    let zero_stmts = build_firm_statements("ent-kress", "kress-v1", filed_at, &kress_entries());
    let zero_panel = build_panel(cutoff, &[("firm-kress", "ent-kress", vec![zero_stmts])]);
    let zero_enc = SixHeadEncoder::encode(
        &FeaturePanel::extract(&zero_panel),
        &CrossSectionMetadata::new(),
    );
    let zero_snap = &zero_enc.snapshots()[0];
    assert_eq!(
        zero_snap
            .structure()
            .short_term_debt_to_current_liabilities()
            .unwrap()
            .get(),
        0.0
    );
    assert!(zero_enc.latent_states()[0].slots()[2].is_observed());
    assert!(!sparse_enc.latent_states()[0].slots()[2].is_observed());
}

#[test]
fn cycle_head_requires_complete_coherent_inputs_and_excludes_invalid_capital() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    // Two years of operating earnings of 10 + net income of 10, but capital only in year 2.
    // Must NOT substitute 0 capital in year 1 and fabricate 20% ROTC.
    let missing_y1_cap = build_firm_statements(
        "ent-inc",
        "inc-v1",
        filed_at,
        &[
            entry(M::OperatingIncome, 2024, "$10"),
            entry(M::NetIncome, 2024, "$10"),
            entry(M::PreferredDividendsPaid, 2024, "$0"),
            entry(M::OperatingIncome, 2025, "$10"),
            entry(M::NetIncome, 2025, "$10"),
            entry(M::PreferredDividendsPaid, 2025, "$0"),
            entry(M::ShortTermDebt, 2025, "$0"),
            entry(M::LongTermDebt, 2025, "$0"),
            entry(M::PriorEquityClaims, 2025, "$0"),
            entry(M::CommonBookEquity, 2025, "$100"),
        ],
    );
    let panel_missing_cap = build_panel(cutoff, &[("firm-inc", "ent-inc", vec![missing_y1_cap])]);
    let enc = SixHeadEncoder::encode(
        &FeaturePanel::extract(&panel_missing_cap),
        &CrossSectionMetadata::new(),
    );
    assert_eq!(enc.snapshots()[0].cycle().observed_annual_periods(), 2);
    assert!(enc.snapshots()[0].cycle().cycle().is_none());
    assert!(
        enc.snapshots()[0]
            .cycle()
            .average_return_on_total_capital()
            .is_none()
    );

    // Missing NetIncome must NOT fall back to OperatingIncome.
    let missing_ni = build_firm_statements(
        "ent-noni",
        "noni-v1",
        filed_at,
        &[
            entry(M::OperatingIncome, 2024, "$10"),
            entry(M::PreferredDividendsPaid, 2024, "$0"),
            entry(M::OperatingIncome, 2025, "$10"),
            entry(M::PreferredDividendsPaid, 2025, "$0"),
            entry(M::ShortTermDebt, 2024, "$0"),
            entry(M::LongTermDebt, 2024, "$0"),
            entry(M::PriorEquityClaims, 2024, "$0"),
            entry(M::CommonBookEquity, 2024, "$100"),
            entry(M::ShortTermDebt, 2025, "$0"),
            entry(M::LongTermDebt, 2025, "$0"),
            entry(M::PriorEquityClaims, 2025, "$0"),
            entry(M::CommonBookEquity, 2025, "$100"),
        ],
    );
    let panel_no_ni = build_panel(cutoff, &[("firm-noni", "ent-noni", vec![missing_ni])]);
    let enc_no_ni = SixHeadEncoder::encode(
        &FeaturePanel::extract(&panel_no_ni),
        &CrossSectionMetadata::new(),
    );
    assert!(enc_no_ni.snapshots()[0].cycle().cycle().is_none());

    // Negative total capital in year 1 (CommonBookEquity = -500 vs 20 debt) must be excluded,
    // not coerced to zero capital.
    let neg_cap = build_firm_statements(
        "ent-negcap",
        "negcap-v1",
        filed_at,
        &[
            entry(M::OperatingIncome, 2024, "$10"),
            entry(M::NetIncome, 2024, "$10"),
            entry(M::PreferredDividendsPaid, 2024, "$0"),
            entry(M::ShortTermDebt, 2024, "$10"),
            entry(M::LongTermDebt, 2024, "$10"),
            entry(M::PriorEquityClaims, 2024, "$0"),
            entry(M::CommonBookEquity, 2024, "$-500"),
            entry(M::OperatingIncome, 2025, "$10"),
            entry(M::NetIncome, 2025, "$10"),
            entry(M::PreferredDividendsPaid, 2025, "$0"),
            entry(M::ShortTermDebt, 2025, "$0"),
            entry(M::LongTermDebt, 2025, "$0"),
            entry(M::PriorEquityClaims, 2025, "$0"),
            entry(M::CommonBookEquity, 2025, "$100"),
        ],
    );
    let panel_neg_cap = build_panel(cutoff, &[("firm-negcap", "ent-negcap", vec![neg_cap])]);
    let enc_neg_cap = SixHeadEncoder::encode(
        &FeaturePanel::extract(&panel_neg_cap),
        &CrossSectionMetadata::new(),
    );
    assert!(enc_neg_cap.snapshots()[0].cycle().cycle().is_none());
}

#[test]
fn canonical_ingestion_rejects_per_share_unit_mapped_as_revenue() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    let stmt = make_period_statement(
        "chiaro",
        "ent-bad",
        "bad-is",
        filed_at,
        VendorPeriodicity::Annual,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy-2025").unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (M::Revenue, "fy-2025", "$10", VendorValueKind::PerShare),
            (
                M::OperatingIncome,
                "fy-2025",
                "$300",
                VendorValueKind::Amount,
            ),
        ],
    );
    let mut times = BTreeMap::new();
    let fy2025 = EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap();
    times.insert(("bad-is".into(), "fy-2025".into()), fy2025);
    let mut unit_overrides = BTreeMap::new();
    unit_overrides.insert(M::Revenue, MonetaryUnitFamily::PerShare);

    let panel = build_custom_panel(
        cutoff,
        "firm-bad",
        vec![("chiaro", "ent-bad", vec![stmt])],
        &times,
        &unit_overrides,
        PanelCollisionPolicies::default(),
    );
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap = &enc.snapshots()[0];
    assert!(snap.flow().operating_margin().is_none());
    // Only OperatingIncome passed canonical validation; per-share Revenue is excluded.
    let expected_cov =
        1.0 / f64::from(u32::try_from(CanonicalFundamentalMetric::V1_ALL.len()).unwrap());
    assert!((snap.regime().canonical_metric_coverage().get() - expected_cov).abs() < 1e-12);
}

#[allow(clippy::too_many_lines)]
#[test]
fn cadence_separation_quarterly_near_horizon_and_matching_annual_flow_denominators() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-06-01T00:00:00Z");
    let fy_filed = kt("2026-02-15T00:00:00Z");
    let q_filed = kt("2026-05-01T00:00:00Z");

    // Annual 2025 balance sheet (NetFixedAssets = 1000, capital = 1900) and flow (Dep = 100,
    // EBIT = -90, Interest = 80 -> shortfall 170 / 1900).
    let annual_balance = make_period_statement(
        "chiaro",
        "ent-mix",
        "ann-bs",
        fy_filed,
        VendorPeriodicity::Annual,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy-2025").unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (
                M::NetFixedAssets,
                "fy-2025",
                "$1000",
                VendorValueKind::Amount,
            ),
            (M::ShortTermDebt, "fy-2025", "$350", VendorValueKind::Amount),
            (M::LongTermDebt, "fy-2025", "$900", VendorValueKind::Amount),
            (
                M::PriorEquityClaims,
                "fy-2025",
                "$200",
                VendorValueKind::Amount,
            ),
            (
                M::CommonBookEquity,
                "fy-2025",
                "$450",
                VendorValueKind::Amount,
            ),
            (M::Inventories, "fy-2025", "$100", VendorValueKind::Amount),
        ],
    );
    let annual_income = make_period_statement(
        "chiaro",
        "ent-mix",
        "ann-is",
        fy_filed,
        VendorPeriodicity::Annual,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy-2025").unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (M::Revenue, "fy-2025", "$2000", VendorValueKind::Amount),
            (
                M::OperatingIncome,
                "fy-2025",
                "$-90",
                VendorValueKind::Amount,
            ),
            (
                M::DepreciationAndAmortizationPpe,
                "fy-2025",
                "$100",
                VendorValueKind::Amount,
            ),
            (
                M::FixedInterestExpense,
                "fy-2025",
                "$80",
                VendorValueKind::Amount,
            ),
            (
                M::LeaseEquivalentCharges,
                "fy-2025",
                "$0",
                VendorValueKind::Amount,
            ),
            (
                M::PreferredDividendsPaid,
                "fy-2025",
                "$0",
                VendorValueKind::Amount,
            ),
        ],
    );

    // Conflicting quarterly balance sheet AT THE EXACT SAME 2025-12-31 date (NetFixedAssets = 5000)
    // AND a strictly later Q1 2026 balance sheet (NetFixedAssets = 9000, capital = 9000) + two
    // quarterly durations (Q4 2025 rev 400 -> Q1 2026 rev 500, +25% QoQ).
    let quarterly_balance = make_period_statement(
        "chiaro",
        "ent-mix",
        "q-bs",
        q_filed,
        VendorPeriodicity::Quarterly,
        "Quarterly BS",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        vec![
            VendorPeriod::quarterly(VendorPeriodId::new("q4-2025").unwrap(), date(2025, 12, 31)),
            VendorPeriod::quarterly(VendorPeriodId::new("q1-2026").unwrap(), date(2026, 3, 31)),
        ],
        &[
            (
                M::NetFixedAssets,
                "q4-2025",
                "$5000",
                VendorValueKind::Amount,
            ),
            (M::ShortTermDebt, "q4-2025", "$500", VendorValueKind::Amount),
            (M::LongTermDebt, "q4-2025", "$1500", VendorValueKind::Amount),
            (
                M::PriorEquityClaims,
                "q4-2025",
                "$0",
                VendorValueKind::Amount,
            ),
            (
                M::CommonBookEquity,
                "q4-2025",
                "$3000",
                VendorValueKind::Amount,
            ),
            (M::Inventories, "q4-2025", "$80", VendorValueKind::Amount),
            (
                M::NetFixedAssets,
                "q1-2026",
                "$9000",
                VendorValueKind::Amount,
            ),
            (
                M::ShortTermDebt,
                "q1-2026",
                "$1000",
                VendorValueKind::Amount,
            ),
            (M::LongTermDebt, "q1-2026", "$2000", VendorValueKind::Amount),
            (
                M::PriorEquityClaims,
                "q1-2026",
                "$0",
                VendorValueKind::Amount,
            ),
            (
                M::CommonBookEquity,
                "q1-2026",
                "$6000",
                VendorValueKind::Amount,
            ),
            (M::Inventories, "q1-2026", "$150", VendorValueKind::Amount),
        ],
    );
    let quarterly_income = make_period_statement(
        "chiaro",
        "ent-mix",
        "q-is",
        q_filed,
        VendorPeriodicity::Quarterly,
        "Quarterly IS",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![
            VendorPeriod::quarterly(VendorPeriodId::new("q4-2025").unwrap(), date(2025, 12, 31)),
            VendorPeriod::quarterly(VendorPeriodId::new("q1-2026").unwrap(), date(2026, 3, 31)),
        ],
        &[
            (M::Revenue, "q4-2025", "$400", VendorValueKind::Amount),
            (
                M::OperatingIncome,
                "q4-2025",
                "$40",
                VendorValueKind::Amount,
            ),
            (M::Revenue, "q1-2026", "$500", VendorValueKind::Amount),
            (
                M::OperatingIncome,
                "q1-2026",
                "$100",
                VendorValueKind::Amount,
            ),
        ],
    );

    let mut times = BTreeMap::new();
    let d_2025 = EconomicTime::instant(date(2025, 12, 31));
    let d_q1_2026 = EconomicTime::instant(date(2026, 3, 31));
    let fy_2025 = EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap();
    let q4_2025 = EconomicTime::duration(date(2025, 10, 1), date(2025, 12, 31)).unwrap();
    let q1_2026 = EconomicTime::duration(date(2026, 1, 1), date(2026, 3, 31)).unwrap();

    times.insert(("ann-bs".into(), "fy-2025".into()), d_2025);
    times.insert(("ann-is".into(), "fy-2025".into()), fy_2025);
    times.insert(("q-bs".into(), "q4-2025".into()), d_2025);
    times.insert(("q-bs".into(), "q1-2026".into()), d_q1_2026);
    times.insert(("q-is".into(), "q4-2025".into()), q4_2025);
    times.insert(("q-is".into(), "q1-2026".into()), q1_2026);

    let panel = build_custom_panel(
        cutoff,
        "firm-mix",
        vec![(
            "chiaro",
            "ent-mix",
            vec![
                annual_balance,
                annual_income,
                quarterly_balance,
                quarterly_income,
            ],
        )],
        &times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap = &enc.snapshots()[0];

    // Structure advances to the newer Q1 2026 balance sheet.
    assert_eq!(snap.structure().as_of(), Some(date(2026, 3, 31)));

    // Annual flow ratios stay anchored to 2025-12-31 ANNUAL stocks (100/1000 = 0.10 and
    // 170/1900), unaffected by either the 2025-12-31 quarterly balance sheet or Q1 2026.
    assert!((snap.flow().depreciation_to_net_ppe().unwrap().get() - 0.10).abs() < 1e-12);
    assert!(
        (snap.flow().senior_shortfall_to_capital().unwrap().get() - (170.0 / 1900.0)).abs() < 1e-12
    );

    // Near-horizon uses Q4 2025 -> Q1 2026 quarterly durations (+25% rev growth, +10pp margin,
    // quarterly inventory-to-revenue delta 150/500 - 80/400 = +0.10).
    assert!((snap.near_horizon().revenue_growth().unwrap().get() - 0.25).abs() < 1e-12);
    assert!((snap.near_horizon().operating_margin_change().unwrap().get() - 0.10).abs() < 1e-12);
    assert!(
        (snap
            .near_horizon()
            .inventory_to_revenue_change()
            .unwrap()
            .get()
            - 0.10)
            .abs()
            < 1e-12
    );
}

#[test]
fn quarterly_only_history_populates_near_horizon_head() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-06-01T00:00:00Z");
    let q_filed = kt("2026-05-01T00:00:00Z");

    let q_is = make_period_statement(
        "chiaro",
        "ent-qonly",
        "q-is",
        q_filed,
        VendorPeriodicity::Quarterly,
        "Quarterly IS",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![
            VendorPeriod::quarterly(VendorPeriodId::new("q4-2025").unwrap(), date(2025, 12, 31)),
            VendorPeriod::quarterly(VendorPeriodId::new("q1-2026").unwrap(), date(2026, 3, 31)),
        ],
        &[
            (M::Revenue, "q4-2025", "$200", VendorValueKind::Amount),
            (
                M::OperatingIncome,
                "q4-2025",
                "$20",
                VendorValueKind::Amount,
            ),
            (M::NetIncome, "q4-2025", "$15", VendorValueKind::Amount),
            (
                M::NonOperatingCashItems,
                "q4-2025",
                "$0",
                VendorValueKind::Amount,
            ),
            (M::Revenue, "q1-2026", "$240", VendorValueKind::Amount),
            (
                M::OperatingIncome,
                "q1-2026",
                "$36",
                VendorValueKind::Amount,
            ),
            (M::NetIncome, "q1-2026", "$30", VendorValueKind::Amount),
            (
                M::NonOperatingCashItems,
                "q1-2026",
                "$6",
                VendorValueKind::Amount,
            ),
        ],
    );
    let q4 = EconomicTime::duration(date(2025, 10, 1), date(2025, 12, 31)).unwrap();
    let q1 = EconomicTime::duration(date(2026, 1, 1), date(2026, 3, 31)).unwrap();
    let mut times = BTreeMap::new();
    times.insert(("q-is".into(), "q4-2025".into()), q4);
    times.insert(("q-is".into(), "q1-2026".into()), q1);

    let panel = build_custom_panel(
        cutoff,
        "firm-qonly",
        vec![("chiaro", "ent-qonly", vec![q_is])],
        &times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap = &enc.snapshots()[0];
    assert!(snap.flow().period().is_none());
    assert!((snap.near_horizon().revenue_growth().unwrap().get() - 0.20).abs() < 1e-12);
    assert!((snap.near_horizon().operating_margin_change().unwrap().get() - 0.05).abs() < 1e-12);
    assert!(
        (snap
            .near_horizon()
            .non_operating_share_of_net_income()
            .unwrap()
            .get()
            - 0.20)
            .abs()
            < 1e-12
    );
}

#[test]
fn summed_collision_reporting_lag_uses_latest_component_timestamp_regardless_of_source_order() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-04-01T00:00:00Z");
    let earlier = kt("2026-02-01T00:00:00Z");
    let later = kt("2026-03-15T00:00:00Z");
    let expected_lag =
        f64::from(i32::try_from(later.utc_date().days_since(date(2025, 12, 31))).unwrap());

    let run = |first_ts: KnowledgeTime, second_ts: KnowledgeTime| {
        let s1 = make_period_statement(
            "vendor-a",
            "ent-a",
            "src-a",
            first_ts,
            VendorPeriodicity::Annual,
            "IS A",
            VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
            vec![VendorPeriod::annual(
                VendorPeriodId::new("fy-2025").unwrap(),
                date(2025, 12, 31),
            )],
            &[(M::Revenue, "fy-2025", "$100", VendorValueKind::Amount)],
        );
        let s2 = make_period_statement(
            "vendor-b",
            "ent-b",
            "src-b",
            second_ts,
            VendorPeriodicity::Annual,
            "IS B",
            VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
            vec![VendorPeriod::annual(
                VendorPeriodId::new("fy-2025").unwrap(),
                date(2025, 12, 31),
            )],
            &[(M::Revenue, "fy-2025", "$200", VendorValueKind::Amount)],
        );
        let fy = EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap();
        let mut times = BTreeMap::new();
        times.insert(("src-a".into(), "fy-2025".into()), fy);
        times.insert(("src-b".into(), "fy-2025".into()), fy);

        let coord_a =
            EconomicTimeCoordinate::for_observation(s1.bound_observations().next().unwrap());
        let coord_b =
            EconomicTimeCoordinate::for_observation(s2.bound_observations().next().unwrap());
        let obs_coord = NormalizedObservationCoordinate::new(
            FirmId::new("firm-sum").unwrap(),
            M::Revenue.analytical_metric_id(),
            VendorPeriodicity::Annual,
            fy,
        );
        let policies = PanelCollisionPolicies::try_new([PanelCollisionPolicy::sum(
            obs_coord,
            [coord_a, coord_b],
        )
        .unwrap()])
        .unwrap();

        let panel = build_custom_panel(
            cutoff,
            "firm-sum",
            vec![
                ("vendor-a", "ent-a", vec![s1]),
                ("vendor-b", "ent-b", vec![s2]),
            ],
            &times,
            &BTreeMap::new(),
            policies,
        );
        let enc =
            SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
        enc.snapshots()[0]
            .regime()
            .mean_vendor_capture_age_days()
            .unwrap()
            .get()
    };

    let lag_ab = run(earlier, later);
    let lag_ba = run(later, earlier);
    assert!((lag_ab - expected_lag).abs() < 1e-12);
    assert!((lag_ba - expected_lag).abs() < 1e-12);
}

#[test]
fn peer_homogeneity_revision_deserialization_enforces_validation_contract() {
    let valid = PeerHomogeneityRevision::try_new(
        kt("2026-02-15T00:00:00Z"),
        "sic:5331",
        PeerHomogeneity::Homogeneous,
    )
    .unwrap();
    let json = serde_json::to_string(&valid).unwrap();
    assert_eq!(
        serde_json::from_str::<PeerHomogeneityRevision>(&json).unwrap(),
        valid
    );

    // Empty evidence, control characters, oversized evidence, and unknown fields must fail.
    for bad_json in [
        r#"{"observed_at":"2026-02-15T00:00:00Z","evidence":"","homogeneity":"homogeneous"}"#
            .to_owned(),
        r#"{"observed_at":"2026-02-15T00:00:00Z","evidence":"sic\n5331","homogeneity":"homogeneous"}"#
            .to_owned(),
        format!(
            r#"{{"observed_at":"2026-02-15T00:00:00Z","evidence":"{}","homogeneity":"homogeneous"}}"#,
            "a".repeat(MAX_PEER_EVIDENCE_BYTES + 1)
        ),
        r#"{"observed_at":"2026-02-15T00:00:00Z","evidence":"sic:5331","homogeneity":"homogeneous","extra":true}"#
            .to_owned(),
    ] {
        assert!(
            serde_json::from_str::<PeerHomogeneityRevision>(&bad_json).is_err(),
            "expected deserialization failure for {bad_json}"
        );
    }
}

#[test]
fn senior_coverage_masks_missing_charges_distinct_from_explicit_zero() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    // EBIT 100, interest 10, lease & preferred MISSING -> overall coverage must be masked.
    let partial = build_firm_statements(
        "ent-part",
        "part-v1",
        filed_at,
        &[
            entry(M::OperatingIncome, 2025, "$100"),
            entry(M::FixedInterestExpense, 2025, "$10"),
        ],
    );
    let partial_panel = build_panel(cutoff, &[("firm-part", "ent-part", vec![partial])]);
    let partial_enc = SixHeadEncoder::encode(
        &FeaturePanel::extract(&partial_panel),
        &CrossSectionMetadata::new(),
    );
    assert_eq!(
        partial_enc.snapshots()[0].flow().senior_coverage_multiple(),
        None
    );

    // Explicit zeros for lease & preferred -> observed 10.0x coverage.
    let complete = build_firm_statements(
        "ent-comp",
        "comp-v1",
        filed_at,
        &[
            entry(M::OperatingIncome, 2025, "$100"),
            entry(M::FixedInterestExpense, 2025, "$10"),
            entry(M::LeaseEquivalentCharges, 2025, "$0"),
            entry(M::PreferredDividendsPaid, 2025, "$0"),
        ],
    );
    let complete_panel = build_panel(cutoff, &[("firm-comp", "ent-comp", vec![complete])]);
    let complete_enc = SixHeadEncoder::encode(
        &FeaturePanel::extract(&complete_panel),
        &CrossSectionMetadata::new(),
    );
    assert!(
        (complete_enc.snapshots()[0]
            .flow()
            .senior_coverage_multiple()
            .unwrap()
            .get()
            - 10.0)
            .abs()
            < 1e-12
    );
}

#[test]
fn cycle_head_deducts_preferred_dividends_from_net_income_for_common_earnings() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    // Year 1: NetIncome = 5, PreferredDividendsPaid = 8 -> common earnings = -3 (deficit year!).
    // Year 2: NetIncome = 15, PreferredDividendsPaid = 2 -> common earnings = +13.
    let stmts = build_firm_statements(
        "ent-pref",
        "pref-v1",
        filed_at,
        &[
            entry(M::OperatingIncome, 2024, "$10"),
            entry(M::NetIncome, 2024, "$5"),
            entry(M::PreferredDividendsPaid, 2024, "$8"),
            entry(M::ShortTermDebt, 2024, "$0"),
            entry(M::LongTermDebt, 2024, "$0"),
            entry(M::PriorEquityClaims, 2024, "$50"),
            entry(M::CommonBookEquity, 2024, "$50"),
            entry(M::OperatingIncome, 2025, "$20"),
            entry(M::NetIncome, 2025, "$15"),
            entry(M::PreferredDividendsPaid, 2025, "$2"),
            entry(M::ShortTermDebt, 2025, "$0"),
            entry(M::LongTermDebt, 2025, "$0"),
            entry(M::PriorEquityClaims, 2025, "$50"),
            entry(M::CommonBookEquity, 2025, "$60"),
        ],
    );
    let panel = build_panel(cutoff, &[("firm-pref", "ent-pref", vec![stmts])]);
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let cycle = enc.snapshots()[0].cycle();
    assert_eq!(cycle.deficit_year_fraction().unwrap().get(), 0.5);
    let inner = cycle.cycle().unwrap();
    assert_eq!(
        inner.min_common_earnings().amount(),
        scuro::Decimal::from(-3)
    );
    assert_eq!(
        inner.average_common_earnings().amount(),
        scuro::Decimal::from(5)
    );
}

#[test]
fn quarterly_near_horizon_ignores_ltm_and_overlapping_ytd_periods() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-08-01T00:00:00Z");
    let filed_at = kt("2026-07-15T00:00:00Z");

    // 1. Quarterly statement containing Q1, Q2, AND an LTM ending in Q2: LTM must be ignored
    // so near-horizon compares Q1 ($200) -> Q2 ($250) = +25% growth.
    let q_with_ltm = make_period_statement(
        "chiaro",
        "ent-ltm",
        "q-ltm",
        filed_at,
        VendorPeriodicity::Quarterly,
        "Quarterly + LTM",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![
            VendorPeriod::quarterly(VendorPeriodId::new("q1-2026").unwrap(), date(2026, 3, 31)),
            VendorPeriod::quarterly(VendorPeriodId::new("q2-2026").unwrap(), date(2026, 6, 30)),
            VendorPeriod::ltm(VendorPeriodId::new("ltm-q2-2026").unwrap()),
        ],
        &[
            (M::Revenue, "q1-2026", "$200", VendorValueKind::Amount),
            (M::Revenue, "q2-2026", "$250", VendorValueKind::Amount),
            (M::Revenue, "ltm-q2-2026", "$9999", VendorValueKind::Amount),
        ],
    );
    let mut ltm_times = BTreeMap::new();
    ltm_times.insert(
        ("q-ltm".into(), "q1-2026".into()),
        EconomicTime::duration(date(2026, 1, 1), date(2026, 3, 31)).unwrap(),
    );
    ltm_times.insert(
        ("q-ltm".into(), "q2-2026".into()),
        EconomicTime::duration(date(2026, 4, 1), date(2026, 6, 30)).unwrap(),
    );
    ltm_times.insert(
        ("q-ltm".into(), "ltm-q2-2026".into()),
        EconomicTime::duration(date(2025, 7, 1), date(2026, 6, 30)).unwrap(),
    );
    let panel_ltm = build_custom_panel(
        cutoff,
        "firm-ltm",
        vec![("chiaro", "ent-ltm", vec![q_with_ltm])],
        &ltm_times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc_ltm = SixHeadEncoder::encode(
        &FeaturePanel::extract(&panel_ltm),
        &CrossSectionMetadata::new(),
    );
    assert!(
        (enc_ltm.snapshots()[0]
            .near_horizon()
            .revenue_growth()
            .unwrap()
            .get()
            - 0.25)
            .abs()
            < 1e-12
    );
    let ltm_regime = enc_ltm.snapshots()[0].regime();
    assert_eq!(ltm_regime.total_observations(), 3);
    assert_eq!(ltm_regime.quarterly_observations(), 2);
    assert_eq!(ltm_regime.annual_observations(), 0);

    // 2. Overlapping YTD (Jan..Jun, 181 days) + Q1 (Jan..Mar) must NOT fabricate QoQ growth.
    let q_with_ytd = make_period_statement(
        "chiaro",
        "ent-ytd",
        "q-ytd",
        filed_at,
        VendorPeriodicity::Quarterly,
        "Q1 + H1 YTD",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![
            VendorPeriod::quarterly(VendorPeriodId::new("q1-2026").unwrap(), date(2026, 3, 31)),
            VendorPeriod::quarterly(VendorPeriodId::new("h1-2026").unwrap(), date(2026, 6, 30)),
        ],
        &[
            (M::Revenue, "q1-2026", "$200", VendorValueKind::Amount),
            (M::Revenue, "h1-2026", "$450", VendorValueKind::Amount),
        ],
    );
    let mut ytd_times = BTreeMap::new();
    ytd_times.insert(
        ("q-ytd".into(), "q1-2026".into()),
        EconomicTime::duration(date(2026, 1, 1), date(2026, 3, 31)).unwrap(),
    );
    ytd_times.insert(
        ("q-ytd".into(), "h1-2026".into()),
        EconomicTime::duration(date(2026, 1, 1), date(2026, 6, 30)).unwrap(),
    );
    let panel_ytd = build_custom_panel(
        cutoff,
        "firm-ytd",
        vec![("chiaro", "ent-ytd", vec![q_with_ytd])],
        &ytd_times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc_ytd = SixHeadEncoder::encode(
        &FeaturePanel::extract(&panel_ytd),
        &CrossSectionMetadata::new(),
    );
    assert_eq!(enc_ytd.snapshots()[0].near_horizon().revenue_growth(), None);
}

#[test]
fn extreme_decimal_ratios_preserve_binary64_values_masks_and_peer_ranks() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    // Two firms with ratios below Decimal's 1e-28 scale (1e-30 vs 2e-30), plus one firm
    // with a ratio above Decimal::MAX (1e28 / 1e-10 = 1e38) that fits finite binary64.
    let firm_a = build_firm_statements(
        "ent-tiny-a",
        "tiny-a",
        filed_at,
        &[
            entry(M::OperatingIncome, 2025, "$0.00000000000000000001"),
            entry(M::Revenue, 2025, "$10000000000"),
        ],
    );
    let firm_b = build_firm_statements(
        "ent-tiny-b",
        "tiny-b",
        filed_at,
        &[
            entry(M::OperatingIncome, 2025, "$0.00000000000000000002"),
            entry(M::Revenue, 2025, "$10000000000"),
        ],
    );
    let firm_c = build_firm_statements(
        "ent-huge-c",
        "huge-c",
        filed_at,
        &[
            entry(M::OperatingIncome, 2025, "$10000000000000000000000000000"),
            entry(M::Revenue, 2025, "$0.0000000001"),
        ],
    );

    let panel = build_panel(
        cutoff,
        &[
            ("firm-a", "ent-tiny-a", vec![firm_a]),
            ("firm-b", "ent-tiny-b", vec![firm_b]),
            ("firm-c", "ent-huge-c", vec![firm_c]),
        ],
    );
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap_a = enc.snapshot_for(&FirmId::new("firm-a").unwrap()).unwrap();
    let snap_b = enc.snapshot_for(&FirmId::new("firm-b").unwrap()).unwrap();
    let snap_c = enc.snapshot_for(&FirmId::new("firm-c").unwrap()).unwrap();

    let m_a = snap_a.flow().operating_margin().unwrap().get();
    let m_b = snap_b.flow().operating_margin().unwrap().get();
    let m_c = snap_c.flow().operating_margin().unwrap().get();
    assert!((m_a - 1e-30).abs() <= 1e-44);
    assert!((m_b - 2e-30).abs() <= 1e-44);
    assert!((m_c - 1e38).abs() / 1e38 <= 1e-12);
    assert!(m_a > 0.0 && m_a < m_b && m_b < m_c);

    // Distinct peer percentile ranks (0.0, 0.5, 1.0) and observed latent masks.
    assert_eq!(
        snap_a
            .cross_section()
            .operating_margin_rank()
            .unwrap()
            .get(),
        0.0
    );
    assert_eq!(
        snap_b
            .cross_section()
            .operating_margin_rank()
            .unwrap()
            .get(),
        0.5
    );
    assert_eq!(
        snap_c
            .cross_section()
            .operating_margin_rank()
            .unwrap()
            .get(),
        1.0
    );
    for state in enc.latent_states() {
        assert!(state.slots()[6].is_observed());
    }
}

#[test]
fn annual_statement_ltm_column_cannot_replace_fiscal_year_in_flow_near_horizon_or_cycle() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-08-01T00:00:00Z");
    let filed_at = kt("2026-07-15T00:00:00Z");

    let ann_with_ltm = make_period_statement(
        "chiaro",
        "ent-ann-ltm",
        "ann-ltm",
        filed_at,
        VendorPeriodicity::Annual,
        "Annual IS + LTM",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![
            VendorPeriod::annual(VendorPeriodId::new("fy-2024").unwrap(), date(2024, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy-2025").unwrap(), date(2025, 12, 31)),
            VendorPeriod::ltm(VendorPeriodId::new("ltm-2026q2").unwrap()),
        ],
        &[
            (M::Revenue, "fy-2024", "$1000", VendorValueKind::Amount),
            (
                M::OperatingIncome,
                "fy-2024",
                "$100",
                VendorValueKind::Amount,
            ),
            (M::Revenue, "fy-2025", "$1200", VendorValueKind::Amount),
            (
                M::OperatingIncome,
                "fy-2025",
                "$240",
                VendorValueKind::Amount,
            ),
            (M::Revenue, "ltm-2026q2", "$9000", VendorValueKind::Amount),
            (
                M::OperatingIncome,
                "ltm-2026q2",
                "$9000",
                VendorValueKind::Amount,
            ),
        ],
    );

    let fy24 = EconomicTime::duration(date(2024, 1, 1), date(2024, 12, 31)).unwrap();
    let fy25 = EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap();
    let ltm26 = EconomicTime::duration(date(2025, 7, 1), date(2026, 6, 30)).unwrap();
    let mut times = BTreeMap::new();
    times.insert(("ann-ltm".into(), "fy-2024".into()), fy24);
    times.insert(("ann-ltm".into(), "fy-2025".into()), fy25);
    times.insert(("ann-ltm".into(), "ltm-2026q2".into()), ltm26);

    let panel = build_custom_panel(
        cutoff,
        "firm-ann-ltm",
        vec![("chiaro", "ent-ann-ltm", vec![ann_with_ltm])],
        &times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap = &enc.snapshots()[0];

    // Flow selects FY2025 (240 / 1200 = 0.20), never replaced by the overlapping LTM.
    assert_eq!(
        snap.flow().period(),
        Some(EconomicPeriod::new(date(2025, 1, 1), date(2025, 12, 31)).unwrap())
    );
    assert!((snap.flow().operating_margin().unwrap().get() - 0.20).abs() < 1e-12);

    // Near-horizon annual fallback compares FY2024 -> FY2025 (+20% rev growth, +10pp margin),
    // never comparing LTM against FY2024.
    assert!((snap.near_horizon().revenue_growth().unwrap().get() - 0.20).abs() < 1e-12);
    assert!((snap.near_horizon().operating_margin_change().unwrap().get() - 0.10).abs() < 1e-12);
    assert_eq!(snap.cycle().observed_annual_periods(), 2);
    assert_eq!(snap.regime().total_observations(), 6);
    assert_eq!(snap.regime().annual_observations(), 4);
    assert_eq!(snap.regime().quarterly_observations(), 0);
}

#[allow(clippy::too_many_lines)]
#[test]
fn cycle_extreme_ratios_preserve_binary64_returns_peer_ranks_and_independent_features() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    let build_two_year = |entity: &str, ds: &str, op: &'static str, cap: &'static str| {
        build_firm_statements(
            entity,
            ds,
            filed_at,
            &[
                entry(M::OperatingIncome, 2024, op),
                entry(M::NetIncome, 2024, op),
                entry(M::PreferredDividendsPaid, 2024, "$0"),
                entry(M::ShortTermDebt, 2024, "$0"),
                entry(M::LongTermDebt, 2024, "$0"),
                entry(M::PriorEquityClaims, 2024, "$0"),
                entry(M::CommonBookEquity, 2024, cap),
                entry(M::OperatingIncome, 2025, op),
                entry(M::NetIncome, 2025, op),
                entry(M::PreferredDividendsPaid, 2025, "$0"),
                entry(M::ShortTermDebt, 2025, "$0"),
                entry(M::LongTermDebt, 2025, "$0"),
                entry(M::PriorEquityClaims, 2025, "$0"),
                entry(M::CommonBookEquity, 2025, cap),
            ],
        )
    };

    let low = build_two_year(
        "ent-rotc-low",
        "rotc-low",
        "$0.00000000000000000001",
        "$10000000000",
    );
    let mid = build_two_year(
        "ent-rotc-mid",
        "rotc-mid",
        "$0.00000000000000000002",
        "$10000000000",
    );
    // ROTC = 1e28 / 1e-10 = 1e38 exceeds Decimal::MAX, so scuro::EarningPowerCycle overflows,
    // yet binary64 average_return_on_total_capital and deficit_year_fraction remain observed.
    let high = build_two_year(
        "ent-rotc-high",
        "rotc-high",
        "$10000000000000000000000000000",
        "$0.0000000001",
    );

    let panel = build_panel(
        cutoff,
        &[
            ("firm-low", "ent-rotc-low", vec![low]),
            ("firm-mid", "ent-rotc-mid", vec![mid]),
            ("firm-high", "ent-rotc-high", vec![high]),
        ],
    );
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap_low = enc.snapshot_for(&FirmId::new("firm-low").unwrap()).unwrap();
    let snap_mid = enc.snapshot_for(&FirmId::new("firm-mid").unwrap()).unwrap();
    let snap_high = enc
        .snapshot_for(&FirmId::new("firm-high").unwrap())
        .unwrap();

    let r_low = snap_low
        .cycle()
        .average_return_on_total_capital()
        .unwrap()
        .get();
    let r_mid = snap_mid
        .cycle()
        .average_return_on_total_capital()
        .unwrap()
        .get();
    let r_high = snap_high
        .cycle()
        .average_return_on_total_capital()
        .unwrap()
        .get();
    assert!((r_low - 1e-30).abs() <= 1e-44);
    assert!((r_mid - 2e-30).abs() <= 1e-44);
    assert!((r_high - 1e38).abs() / 1e38 <= 1e-12);
    assert_eq!(
        snap_high.cycle().deficit_year_fraction().unwrap().get(),
        0.0
    );
    assert!(snap_high.cycle().cycle().is_none());

    assert_eq!(
        snap_low
            .cross_section()
            .return_on_total_capital_rank()
            .unwrap()
            .get(),
        0.0
    );
    assert_eq!(
        snap_mid
            .cross_section()
            .return_on_total_capital_rank()
            .unwrap()
            .get(),
        0.5
    );
    assert_eq!(
        snap_high
            .cross_section()
            .return_on_total_capital_rank()
            .unwrap()
            .get(),
        1.0
    );
}

#[allow(clippy::too_many_lines)]
#[test]
fn cycle_head_excludes_ambiguous_annual_end_dates_consistently() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    // Conflicting 365-day and 364-day annual durations sharing end date 2025-12-31 from two
    // vendors bound to the same firm, alongside one unambiguous 2024 annual period. The ambiguous
    // 2025 end date must be excluded so neither period wins by key order.
    let annual_income_a = make_period_statement(
        "vendor-a",
        "ent-ambig-a",
        "ambig-is-a",
        filed_at,
        VendorPeriodicity::Annual,
        "Annual IS A",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![
            VendorPeriod::annual(VendorPeriodId::new("fy-2024").unwrap(), date(2024, 12, 31)),
            VendorPeriod::annual(
                VendorPeriodId::new("fy-2025-365").unwrap(),
                date(2025, 12, 31),
            ),
        ],
        &[
            (
                M::OperatingIncome,
                "fy-2024",
                "$100",
                VendorValueKind::Amount,
            ),
            (M::NetIncome, "fy-2024", "$80", VendorValueKind::Amount),
            (
                M::PreferredDividendsPaid,
                "fy-2024",
                "$0",
                VendorValueKind::Amount,
            ),
            (
                M::OperatingIncome,
                "fy-2025-365",
                "$120",
                VendorValueKind::Amount,
            ),
            (M::NetIncome, "fy-2025-365", "$100", VendorValueKind::Amount),
            (
                M::PreferredDividendsPaid,
                "fy-2025-365",
                "$0",
                VendorValueKind::Amount,
            ),
        ],
    );
    let annual_income_b = make_period_statement(
        "vendor-b",
        "ent-ambig-b",
        "ambig-is-b",
        filed_at,
        VendorPeriodicity::Annual,
        "Annual IS B",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy-2025-364").unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (
                M::OperatingIncome,
                "fy-2025-364",
                "$999",
                VendorValueKind::Amount,
            ),
            (M::NetIncome, "fy-2025-364", "$999", VendorValueKind::Amount),
            (
                M::PreferredDividendsPaid,
                "fy-2025-364",
                "$0",
                VendorValueKind::Amount,
            ),
        ],
    );
    let annual_balance = make_period_statement(
        "vendor-a",
        "ent-ambig-a",
        "ambig-bs",
        filed_at,
        VendorPeriodicity::Annual,
        "Annual BS",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        vec![
            VendorPeriod::annual(VendorPeriodId::new("fy-2024").unwrap(), date(2024, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy-2025").unwrap(), date(2025, 12, 31)),
        ],
        &[
            (M::ShortTermDebt, "fy-2024", "$0", VendorValueKind::Amount),
            (M::LongTermDebt, "fy-2024", "$0", VendorValueKind::Amount),
            (
                M::PriorEquityClaims,
                "fy-2024",
                "$0",
                VendorValueKind::Amount,
            ),
            (
                M::CommonBookEquity,
                "fy-2024",
                "$1000",
                VendorValueKind::Amount,
            ),
            (M::ShortTermDebt, "fy-2025", "$0", VendorValueKind::Amount),
            (M::LongTermDebt, "fy-2025", "$0", VendorValueKind::Amount),
            (
                M::PriorEquityClaims,
                "fy-2025",
                "$0",
                VendorValueKind::Amount,
            ),
            (
                M::CommonBookEquity,
                "fy-2025",
                "$1000",
                VendorValueKind::Amount,
            ),
        ],
    );

    let mut times = BTreeMap::new();
    times.insert(
        ("ambig-is-a".into(), "fy-2024".into()),
        EconomicTime::duration(date(2024, 1, 1), date(2024, 12, 31)).unwrap(),
    );
    times.insert(
        ("ambig-is-a".into(), "fy-2025-365".into()),
        EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap(),
    );
    times.insert(
        ("ambig-is-b".into(), "fy-2025-364".into()),
        EconomicTime::duration(date(2025, 1, 2), date(2025, 12, 31)).unwrap(),
    );
    times.insert(
        ("ambig-bs".into(), "fy-2024".into()),
        EconomicTime::instant(date(2024, 12, 31)),
    );
    times.insert(
        ("ambig-bs".into(), "fy-2025".into()),
        EconomicTime::instant(date(2025, 12, 31)),
    );

    let panel = build_custom_panel(
        cutoff,
        "firm-ambig",
        vec![
            (
                "vendor-a",
                "ent-ambig-a",
                vec![annual_income_a, annual_balance],
            ),
            ("vendor-b", "ent-ambig-b", vec![annual_income_b]),
        ],
        &times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap = &enc.snapshots()[0];
    assert!(snap.flow().period().is_none());
    assert!(snap.cycle().cycle().is_none());
    assert!(snap.cycle().average_return_on_total_capital().is_none());
}

#[test]
fn near_horizon_ratio_changes_avoid_binary64_cancellation() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    // Revenue = 1e17 in both years; EBIT rises from 1e16 to 1e16 + 1, Inventories from 1e16
    // to 1e16 + 2, Receivables from 1e16 to 1e16 + 3. All individual ratios round to 0.1 in f64,
    // yet exact cross-product differences yield 1e-17, 2e-17, and 3e-17.
    let stmts = build_firm_statements(
        "ent-cancel",
        "cancel-v1",
        filed_at,
        &[
            entry(M::Revenue, 2024, "$100000000000000000"),
            entry(M::OperatingIncome, 2024, "$10000000000000000"),
            entry(M::Inventories, 2024, "$10000000000000000"),
            entry(M::Receivables, 2024, "$10000000000000000"),
            entry(M::Revenue, 2025, "$100000000000000000"),
            entry(M::OperatingIncome, 2025, "$10000000000000001"),
            entry(M::Inventories, 2025, "$10000000000000002"),
            entry(M::Receivables, 2025, "$10000000000000003"),
        ],
    );
    let panel = build_panel(cutoff, &[("firm-cancel", "ent-cancel", vec![stmts])]);
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let near = enc.snapshots()[0].near_horizon();

    assert!((near.operating_margin_change().unwrap().get() - 1e-17).abs() <= 1e-31);
    assert!((near.inventory_to_revenue_change().unwrap().get() - 2e-17).abs() <= 1e-31);
    assert!((near.receivables_to_revenue_change().unwrap().get() - 3e-17).abs() <= 1e-31);
}

#[allow(clippy::too_many_lines)]
#[test]
fn latent_state_pins_full_slot_order_and_interleaved_mask_layout() {
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");
    let stmts = build_firm_statements("ent-kress", "kress-v1", filed_at, &kress_entries());
    let panel = build_panel(cutoff, &[("firm-kress", "ent-kress", vec![stmts])]);

    let revision = PeerHomogeneityRevision::try_new(
        filed_at,
        "redacted-sic-evidence-5331",
        PeerHomogeneity::Homogeneous,
    )
    .unwrap();
    let rev_debug = format!("{revision:?}");
    assert!(!rev_debug.contains("redacted-sic-evidence-5331"));

    let mut metadata = CrossSectionMetadata::new();
    metadata
        .insert(FirmId::new("firm-kress").unwrap(), revision)
        .unwrap();
    let debug_str = format!("{metadata:?}");
    assert!(debug_str.contains("firms: 1"));
    assert!(debug_str.contains("revisions: 1"));
    assert!(!debug_str.contains("redacted-sic-evidence-5331"));

    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &metadata);
    let state = &enc.latent_states()[0];
    let snap = &enc.snapshots()[0];

    assert_eq!(state.slots().len(), crate::LATENT_SIGNAL_SLOTS);
    assert_eq!(state.fused_vector().len(), crate::FUSED_LATENT_DIM);

    let asinh_opt = |opt: Option<Binary64Scalar>| -> (f64, bool) {
        match opt {
            Some(v) => (libm::asinh(v.get()), true),
            None => (0.0, false),
        }
    };
    let unit_opt = |opt: Option<Binary64Scalar>| -> (f64, bool) {
        match opt {
            Some(v) => (v.get(), true),
            None => (0.0, false),
        }
    };

    let expected_slots: [(f64, bool); crate::LATENT_SIGNAL_SLOTS] = [
        // 0..=5: Structure
        asinh_opt(snap.structure().current_ratio()),
        asinh_opt(snap.structure().quick_ratio()),
        unit_opt(snap.structure().short_term_debt_to_current_liabilities()),
        asinh_opt(snap.structure().total_debt_to_total_capital()),
        asinh_opt(snap.structure().ncav_to_total_assets()),
        asinh_opt(snap.structure().cash_asset_value_to_total_assets()),
        // 6..=11: Flow
        asinh_opt(snap.flow().operating_margin()),
        asinh_opt(snap.flow().depreciation_to_net_ppe()),
        asinh_opt(snap.flow().capex_to_depreciation()),
        (0.0, true), // is_operating_deficit = Some(false)
        asinh_opt(snap.flow().senior_coverage_multiple()),
        (0.0, false), // senior_shortfall_to_capital absent when profitable
        // 12..=15: Near-horizon (annual fallback -> cadence code 0.0, observed)
        (0.0, true),
        asinh_opt(snap.near_horizon().revenue_growth()),
        asinh_opt(snap.near_horizon().operating_margin_change()),
        asinh_opt(snap.near_horizon().inventory_to_revenue_change()),
        // 16..=19: Cycle
        unit_opt(snap.cycle().deficit_year_fraction()),
        asinh_opt(snap.cycle().modal_stability_ratio()),
        asinh_opt(snap.cycle().average_return_on_total_capital()),
        asinh_opt(snap.cycle().incremental_return_on_reinvested_capital()),
        // 20..=22: Cross-section
        (1.0, true), // Homogeneous
        unit_opt(snap.cross_section().operating_margin_rank()),
        unit_opt(snap.cross_section().return_on_total_capital_rank()),
        // 23..=24: Regime
        (snap.regime().canonical_metric_coverage().get(), true),
        asinh_opt(snap.regime().mean_vendor_capture_age_days()),
    ];

    for (idx, (slot, &(expected_val, expected_obs))) in
        state.slots().iter().zip(&expected_slots).enumerate()
    {
        assert_eq!(
            slot.is_observed(),
            expected_obs,
            "slot {idx} observed flag mismatch"
        );
        assert_eq!(
            slot.value().get().to_bits(),
            expected_val.to_bits(),
            "slot {idx} value mismatch"
        );
        assert_eq!(state.fused_vector()[2 * idx], slot.value());
        let expected_mask = if expected_obs {
            Binary64Scalar::ONE
        } else {
            Binary64Scalar::ZERO
        };
        assert_eq!(state.fused_vector()[2 * idx + 1], expected_mask);
    }

    assert_eq!(state.observed_slot_count(), 24);
    assert_eq!(
        state.digest().to_string(),
        "5b5d08e6d2ea3f8fcc967b41b3e8bbfc27613c02a8a5aa56344b7e9f14c4b688"
    );
}

#[allow(clippy::too_many_lines)]
#[test]
fn invalid_only_periods_do_not_displace_valid_balance_sheet_or_annual_near_horizon() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-08-01T00:00:00Z");
    let filed_at = kt("2026-07-15T00:00:00Z");

    let annual_income = make_period_statement(
        "chiaro",
        "ent-inv",
        "ann-is",
        filed_at,
        VendorPeriodicity::Annual,
        "Annual IS",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![
            VendorPeriod::annual(VendorPeriodId::new("fy-2024").unwrap(), date(2024, 12, 31)),
            VendorPeriod::annual(VendorPeriodId::new("fy-2025").unwrap(), date(2025, 12, 31)),
        ],
        &[
            (M::Revenue, "fy-2024", "$1000", VendorValueKind::Amount),
            (M::Revenue, "fy-2025", "$1200", VendorValueKind::Amount),
        ],
    );
    let annual_balance = make_period_statement(
        "chiaro",
        "ent-inv",
        "ann-bs",
        filed_at,
        VendorPeriodicity::Annual,
        "Annual BS",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        vec![VendorPeriod::annual(
            VendorPeriodId::new("fy-2025").unwrap(),
            date(2025, 12, 31),
        )],
        &[
            (M::CashAssets, "fy-2025", "$500", VendorValueKind::Amount),
            (M::Receivables, "fy-2025", "$100", VendorValueKind::Amount),
            (
                M::TradeAndAccruedCurrentLiabilities,
                "fy-2025",
                "$200",
                VendorValueKind::Amount,
            ),
            (M::ShortTermDebt, "fy-2025", "$0", VendorValueKind::Amount),
        ],
    );
    // Invalid-only quarterly duration (PerShare unit family for Amount metric) and
    // invalid-only newer quarterly balance sheet (negative CashAssets).
    let invalid_quarterly_income = make_period_statement(
        "chiaro",
        "ent-inv",
        "bad-q-is",
        filed_at,
        VendorPeriodicity::Quarterly,
        "Invalid Quarterly IS",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![VendorPeriod::quarterly(
            VendorPeriodId::new("q1-2026").unwrap(),
            date(2026, 3, 31),
        )],
        &[(
            M::DepreciationAndAmortizationPpe,
            "q1-2026",
            "$99",
            VendorValueKind::PerShare,
        )],
    );
    let invalid_quarterly_balance = make_period_statement(
        "chiaro",
        "ent-inv",
        "bad-q-bs",
        filed_at,
        VendorPeriodicity::Quarterly,
        "Invalid Quarterly BS",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        vec![VendorPeriod::quarterly(
            VendorPeriodId::new("q1-2026").unwrap(),
            date(2026, 3, 31),
        )],
        &[(M::CashAssets, "q1-2026", "$-10", VendorValueKind::Amount)],
    );

    let mut times = BTreeMap::new();
    times.insert(
        ("ann-is".into(), "fy-2024".into()),
        EconomicTime::duration(date(2024, 1, 1), date(2024, 12, 31)).unwrap(),
    );
    times.insert(
        ("ann-is".into(), "fy-2025".into()),
        EconomicTime::duration(date(2025, 1, 1), date(2025, 12, 31)).unwrap(),
    );
    times.insert(
        ("ann-bs".into(), "fy-2025".into()),
        EconomicTime::instant(date(2025, 12, 31)),
    );
    times.insert(
        ("bad-q-is".into(), "q1-2026".into()),
        EconomicTime::duration(date(2026, 1, 1), date(2026, 3, 31)).unwrap(),
    );
    times.insert(
        ("bad-q-bs".into(), "q1-2026".into()),
        EconomicTime::instant(date(2026, 3, 31)),
    );

    let mut unit_overrides = BTreeMap::new();
    unit_overrides.insert(
        M::DepreciationAndAmortizationPpe,
        MonetaryUnitFamily::PerShare,
    );

    let panel = build_custom_panel(
        cutoff,
        "firm-inv",
        vec![(
            "chiaro",
            "ent-inv",
            vec![
                annual_income,
                annual_balance,
                invalid_quarterly_income,
                invalid_quarterly_balance,
            ],
        )],
        &times,
        &unit_overrides,
        PanelCollisionPolicies::default(),
    );
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap = &enc.snapshots()[0];

    // Valid 2025-12-31 balance sheet survives invalid newer 2026-03-31 instant.
    assert_eq!(snap.structure().as_of(), Some(date(2025, 12, 31)));
    assert_eq!(snap.structure().quick_ratio().unwrap().get(), 3.0);

    // Valid annual near-horizon survives invalid-only quarterly duration.
    assert_eq!(
        snap.near_horizon().cadence(),
        Some(VendorPeriodicity::Annual)
    );
    assert_eq!(
        snap.near_horizon().latest_period(),
        Some(EconomicPeriod::new(date(2025, 1, 1), date(2025, 12, 31)).unwrap())
    );
    assert_eq!(
        snap.near_horizon().prior_period(),
        Some(EconomicPeriod::new(date(2024, 1, 1), date(2024, 12, 31)).unwrap())
    );
    assert!((snap.near_horizon().revenue_growth().unwrap().get() - 0.20).abs() < 1e-12);
    assert_eq!(snap.cycle().observed_annual_periods(), 2);
}

#[test]
fn quick_ratio_debt_ratio_and_revenue_growth_use_exact_wide_arithmetic() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    // 2^53 + 1 + 1e-14 exceeds Decimal's 28-29 digit precision: intermediate Decimal
    // addition rounds down to 2^53 + 1 -> binary64 2^53, whereas exact SignedWide
    // addition rounds up to 2^53 + 2 (9007199254740994.0).
    let midpoint_stmts = build_firm_statements(
        "ent-mid",
        "mid-v1",
        filed_at,
        &[
            entry(M::CashAssets, 2025, "$9007199254740993"),
            entry(M::Receivables, 2025, "$0.00000000000001"),
            entry(M::Inventories, 2025, "$0"),
            entry(M::OtherCurrentAssets, 2025, "$0"),
            entry(M::TradeAndAccruedCurrentLiabilities, 2025, "$1"),
            entry(M::ShortTermDebt, 2025, "$0"),
            entry(M::Revenue, 2024, "$1000000000000000"),
            entry(M::Revenue, 2025, "$1000000000000000.0000000000001"),
        ],
    );
    // Debt components that overflow Decimal::checked_add (5e28 + 5e28 = 1e29 > Decimal::MAX),
    // yet yield exact 2/3 in SignedWide.
    let overflow_stmts = build_firm_statements(
        "ent-ovr",
        "ovr-v1",
        filed_at,
        &[
            entry(M::ShortTermDebt, 2025, "$50000000000000000000000000000"),
            entry(M::LongTermDebt, 2025, "$50000000000000000000000000000"),
            entry(M::PriorEquityClaims, 2025, "$0"),
            entry(M::CommonBookEquity, 2025, "$50000000000000000000000000000"),
        ],
    );

    let panel = build_panel(
        cutoff,
        &[
            ("firm-mid", "ent-mid", vec![midpoint_stmts]),
            ("firm-ovr", "ent-ovr", vec![overflow_stmts]),
        ],
    );
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap_mid = enc.snapshot_for(&FirmId::new("firm-mid").unwrap()).unwrap();
    let snap_ovr = enc.snapshot_for(&FirmId::new("firm-ovr").unwrap()).unwrap();

    assert_eq!(
        snap_mid.structure().quick_ratio().unwrap().get().to_bits(),
        9_007_199_254_740_994.0_f64.to_bits()
    );
    assert_eq!(
        snap_mid
            .structure()
            .current_ratio()
            .unwrap()
            .get()
            .to_bits(),
        9_007_199_254_740_994.0_f64.to_bits()
    );
    assert!((snap_mid.near_horizon().revenue_growth().unwrap().get() - 1e-28).abs() <= 1e-42);
    assert_eq!(
        snap_ovr
            .structure()
            .total_debt_to_total_capital()
            .unwrap()
            .get()
            .to_bits(),
        (2.0_f64 / 3.0_f64).to_bits()
    );
}

#[allow(clippy::too_many_lines)]
#[test]
fn near_horizon_retains_horizon_requires_contiguous_prior_and_encodes_cadence_slot() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-08-01T00:00:00Z");
    let filed_at = kt("2026-07-15T00:00:00Z");

    // 1. Missing Q4 2025 between Q3 2025 and Q1 2026: deltas must be absent and
    //    cadence latent slot 12 must be unobserved.
    let q_gap = make_period_statement(
        "chiaro",
        "ent-q-gap",
        "q-gap",
        filed_at,
        VendorPeriodicity::Quarterly,
        "Q3 + Q1 (missing Q4)",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![
            VendorPeriod::quarterly(VendorPeriodId::new("q3-2025").unwrap(), date(2025, 9, 30)),
            VendorPeriod::quarterly(VendorPeriodId::new("q1-2026").unwrap(), date(2026, 3, 31)),
        ],
        &[
            (M::Revenue, "q3-2025", "$200", VendorValueKind::Amount),
            (M::Revenue, "q1-2026", "$260", VendorValueKind::Amount),
        ],
    );
    let mut gap_times = BTreeMap::new();
    gap_times.insert(
        ("q-gap".into(), "q3-2025".into()),
        EconomicTime::duration(date(2025, 7, 1), date(2025, 9, 30)).unwrap(),
    );
    gap_times.insert(
        ("q-gap".into(), "q1-2026".into()),
        EconomicTime::duration(date(2026, 1, 1), date(2026, 3, 31)).unwrap(),
    );
    let panel_gap = build_custom_panel(
        cutoff,
        "firm-q-gap",
        vec![("chiaro", "ent-q-gap", vec![q_gap])],
        &gap_times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc_gap = SixHeadEncoder::encode(
        &FeaturePanel::extract(&panel_gap),
        &CrossSectionMetadata::new(),
    );
    let near_gap = enc_gap.snapshots()[0].near_horizon();
    assert_eq!(near_gap.cadence(), Some(VendorPeriodicity::Quarterly));
    assert_eq!(
        near_gap.latest_period(),
        Some(EconomicPeriod::new(date(2026, 1, 1), date(2026, 3, 31)).unwrap())
    );
    assert_eq!(near_gap.prior_period(), None);
    assert_eq!(near_gap.revenue_growth(), None);
    assert!(!enc_gap.latent_states()[0].slots()[12].is_observed());

    // 2. Contiguous Q4 2025 -> Q1 2026: quarterly cadence code = 1.0 (observed).
    let q_contig = make_period_statement(
        "chiaro",
        "ent-q-contig",
        "q-contig",
        filed_at,
        VendorPeriodicity::Quarterly,
        "Q4 + Q1",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        vec![
            VendorPeriod::quarterly(VendorPeriodId::new("q4-2025").unwrap(), date(2025, 12, 31)),
            VendorPeriod::quarterly(VendorPeriodId::new("q1-2026").unwrap(), date(2026, 3, 31)),
        ],
        &[
            (M::Revenue, "q4-2025", "$200", VendorValueKind::Amount),
            (M::Revenue, "q1-2026", "$250", VendorValueKind::Amount),
        ],
    );
    let mut contig_times = BTreeMap::new();
    contig_times.insert(
        ("q-contig".into(), "q4-2025".into()),
        EconomicTime::duration(date(2025, 10, 1), date(2025, 12, 31)).unwrap(),
    );
    contig_times.insert(
        ("q-contig".into(), "q1-2026".into()),
        EconomicTime::duration(date(2026, 1, 1), date(2026, 3, 31)).unwrap(),
    );
    let panel_contig = build_custom_panel(
        cutoff,
        "firm-q-contig",
        vec![("chiaro", "ent-q-contig", vec![q_contig])],
        &contig_times,
        &BTreeMap::new(),
        PanelCollisionPolicies::default(),
    );
    let enc_contig = SixHeadEncoder::encode(
        &FeaturePanel::extract(&panel_contig),
        &CrossSectionMetadata::new(),
    );
    let near_contig = enc_contig.snapshots()[0].near_horizon();
    assert_eq!(near_contig.cadence(), Some(VendorPeriodicity::Quarterly));
    assert_eq!(
        near_contig.prior_period(),
        Some(EconomicPeriod::new(date(2025, 10, 1), date(2025, 12, 31)).unwrap())
    );
    assert!((near_contig.revenue_growth().unwrap().get() - 0.25).abs() < 1e-12);
    assert!(enc_contig.latent_states()[0].slots()[12].is_observed());
    assert_eq!(
        enc_contig.latent_states()[0].slots()[12].value(),
        Binary64Scalar::ONE
    );

    // 3. Contiguous annual fallback FY2024 -> FY2025: annual cadence code = 0.0 (observed).
    let ann = build_firm_statements(
        "ent-ann",
        "ann-v1",
        filed_at,
        &[
            entry(M::Revenue, 2024, "$1000"),
            entry(M::Revenue, 2025, "$1200"),
        ],
    );
    let panel_ann = build_panel(cutoff, &[("firm-ann", "ent-ann", vec![ann])]);
    let enc_ann = SixHeadEncoder::encode(
        &FeaturePanel::extract(&panel_ann),
        &CrossSectionMetadata::new(),
    );
    assert_eq!(
        enc_ann.snapshots()[0].near_horizon().cadence(),
        Some(VendorPeriodicity::Annual)
    );
    assert!(enc_ann.latent_states()[0].slots()[12].is_observed());
    assert_eq!(
        enc_ann.latent_states()[0].slots()[12].value(),
        Binary64Scalar::ZERO
    );
}

#[test]
fn recapturing_unchanged_multi_year_dataset_advances_vendor_capture_age_only() {
    let cutoff = kt("2026-04-01T00:00:00Z");
    let capture_t1 = kt("2026-02-15T00:00:00Z");
    let capture_t2 = kt("2026-03-17T00:00:00Z"); // +30 calendar days

    let stmts_t1 = build_firm_statements("ent-kress", "kress-v1", capture_t1, &kress_entries());
    let stmts_t2 = build_firm_statements("ent-kress", "kress-v1", capture_t2, &kress_entries());

    let panel_t1 = build_panel(cutoff, &[("firm-kress", "ent-kress", vec![stmts_t1])]);
    let panel_t2 = build_panel(cutoff, &[("firm-kress", "ent-kress", vec![stmts_t2])]);

    let enc_t1 = SixHeadEncoder::encode(
        &FeaturePanel::extract(&panel_t1),
        &CrossSectionMetadata::new(),
    );
    let enc_t2 = SixHeadEncoder::encode(
        &FeaturePanel::extract(&panel_t2),
        &CrossSectionMetadata::new(),
    );
    let s1 = &enc_t1.snapshots()[0];
    let s2 = &enc_t2.snapshots()[0];

    assert_eq!(s1.structure(), s2.structure());
    assert_eq!(s1.flow(), s2.flow());
    assert_eq!(s1.near_horizon(), s2.near_horizon());
    assert_eq!(s1.cycle(), s2.cycle());
    assert_eq!(s1.cross_section(), s2.cross_section());

    let age1 = s1.regime().mean_vendor_capture_age_days().unwrap().get();
    let age2 = s2.regime().mean_vendor_capture_age_days().unwrap().get();
    assert!((age2 - age1 - 30.0).abs() < 1e-12);
}

#[test]
fn canceling_capital_components_preserve_cycle_inclusion_and_deficit_coverage() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    // ST debt (5e28) + LT debt (5e28) overflows Decimal, yet + prior (0) +
    // common equity (-5e28) = exact 5e28 invested capital.
    let stmts = build_firm_statements(
        "ent-cancel-cap",
        "cancel-cap-v1",
        filed_at,
        &[
            entry(M::ShortTermDebt, 2024, "$50000000000000000000000000000"),
            entry(M::LongTermDebt, 2024, "$50000000000000000000000000000"),
            entry(M::PriorEquityClaims, 2024, "$0"),
            entry(M::CommonBookEquity, 2024, "$-50000000000000000000000000000"),
            entry(M::OperatingIncome, 2024, "$-10000000000000000000000000000"),
            entry(M::NetIncome, 2024, "$-15000000000000000000000000000"),
            entry(
                M::FixedInterestExpense,
                2024,
                "$5000000000000000000000000000",
            ),
            entry(M::LeaseEquivalentCharges, 2024, "$0"),
            entry(M::PreferredDividendsPaid, 2024, "$0"),
            entry(M::ShortTermDebt, 2025, "$50000000000000000000000000000"),
            entry(M::LongTermDebt, 2025, "$50000000000000000000000000000"),
            entry(M::PriorEquityClaims, 2025, "$0"),
            entry(M::CommonBookEquity, 2025, "$-50000000000000000000000000000"),
            entry(M::OperatingIncome, 2025, "$-10000000000000000000000000000"),
            entry(M::NetIncome, 2025, "$-15000000000000000000000000000"),
            entry(
                M::FixedInterestExpense,
                2025,
                "$5000000000000000000000000000",
            ),
            entry(M::LeaseEquivalentCharges, 2025, "$0"),
            entry(M::PreferredDividendsPaid, 2025, "$0"),
        ],
    );

    let panel = build_panel(
        cutoff,
        &[("firm-cancel-cap", "ent-cancel-cap", vec![stmts])],
    );
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap = &enc.snapshots()[0];

    // Deficit shortfall = (5e27 - (-1e28)) / 5e28 = 1.5e28 / 5e28 = 0.30.
    assert_eq!(snap.flow().is_operating_deficit(), Some(true));
    assert!((snap.flow().senior_shortfall_to_capital().unwrap().get() - 0.30).abs() < 1e-12);
    // Cycle includes both years and constructs scuro::EarningPowerCycle.
    assert!(snap.cycle().cycle().is_some());
    assert!(
        (snap
            .cycle()
            .average_return_on_total_capital()
            .unwrap()
            .get()
            + 0.20)
            .abs()
            < 1e-12
    );
}

#[test]
fn operating_income_fallback_handles_canceling_differently_scaled_inputs() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    // 1e28 - 0.1 - 1e28 - 0 = -0.1: sequential Money::checked_sub fails on
    // 1e28 - 0.1, whereas exact SignedWide yields exact EBIT = -0.1.
    let stmts = build_firm_statements(
        "ent-ebit-fb",
        "ebit-fb-v1",
        filed_at,
        &[
            entry(M::Revenue, 2025, "$10000000000000000000000000000"),
            entry(M::CashOperatingExpenses, 2025, "$0.1"),
            entry(
                M::DepreciationAndAmortizationPpe,
                2025,
                "$10000000000000000000000000000",
            ),
            entry(M::IntangibleAmortization, 2025, "$0"),
        ],
    );
    let panel = build_panel(cutoff, &[("firm-ebit-fb", "ent-ebit-fb", vec![stmts])]);
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap = &enc.snapshots()[0];
    let state = &enc.latent_states()[0];

    assert_eq!(snap.flow().is_operating_deficit(), Some(true));
    assert!((snap.flow().operating_margin().unwrap().get() + 1e-29).abs() <= 1e-43);
    assert!(state.slots()[6].is_observed());
    assert!(state.slots()[9].is_observed());
    assert_eq!(state.slots()[9].value(), Binary64Scalar::ONE);
}

#[test]
fn senior_coverage_succeeds_when_residual_exceeds_decimal_precision() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");

    // EBIT = 1e28, FixedInterest = 0.1: SeniorClaimWaterfall rejects the
    // unconsumed residual (1e28 - 0.1), yet exact coverage multiple is 1e29.
    let stmts = build_firm_statements(
        "ent-cov-wide",
        "cov-wide-v1",
        filed_at,
        &[
            entry(M::OperatingIncome, 2025, "$10000000000000000000000000000"),
            entry(M::FixedInterestExpense, 2025, "$0.1"),
            entry(M::LeaseEquivalentCharges, 2025, "$0"),
            entry(M::PreferredDividendsPaid, 2025, "$0"),
        ],
    );
    let panel = build_panel(cutoff, &[("firm-cov-wide", "ent-cov-wide", vec![stmts])]);
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &CrossSectionMetadata::new());
    let snap = &enc.snapshots()[0];
    let state = &enc.latent_states()[0];

    let mult = snap.flow().senior_coverage_multiple().unwrap().get();
    assert!((mult - 1e29).abs() / 1e29 < 1e-12);
    assert_eq!(snap.flow().senior_shortfall_to_capital(), None);
    assert!(state.slots()[10].is_observed());
    assert!(!state.slots()[11].is_observed());
}

#[test]
fn v2_canonical_metrics_do_not_perturb_v1_coverage_periods_or_fused_vector() {
    use CanonicalFundamentalMetric as M;
    let cutoff = kt("2026-08-01T00:00:00Z");
    let filed_2024 = kt("2025-02-15T00:00:00Z");
    // Deliberately different capture delay (166 days vs 46 days) to prove v2
    // observations cannot perturb v1 mean_vendor_capture_age_days (slot 24).
    let filed_2025 = kt("2026-06-15T00:00:00Z");

    let make_base = || {
        vec![
            entry(M::CashAssets, 2024, "$100"),
            entry(M::Receivables, 2024, "$50"),
            entry(M::Inventories, 2024, "$50"),
            entry(M::OtherCurrentAssets, 2024, "$20"),
            entry(M::NetFixedAssets, 2024, "$200"),
            entry(M::IntangibleAssets, 2024, "$10"),
            entry(M::TradeAndAccruedCurrentLiabilities, 2024, "$60"),
            entry(M::ShortTermDebt, 2024, "$40"),
            entry(M::LongTermDebt, 2024, "$80"),
            entry(M::OtherNonCurrentLiabilities, 2024, "$20"),
            entry(M::PriorEquityClaims, 2024, "$10"),
            entry(M::CommonBookEquity, 2024, "$220"),
            entry(M::Revenue, 2024, "$500"),
            entry(M::OperatingIncome, 2024, "$50"),
        ]
    };
    let base_entries = make_base();
    let v2_only_2025 = [
        entry(M::DeferredRevenue, 2025, "$25"),
        entry(M::CostOfGoodsSold, 2025, "$80"),
    ];

    let panel_base = build_panel(
        cutoff,
        &[(
            "firm-v1-compat",
            "ent-v1-compat",
            vec![build_firm_statements(
                "ent-v1-compat",
                "v1",
                filed_2024,
                &base_entries,
            )],
        )],
    );
    let panel_v2 = build_panel(
        cutoff,
        &[
            (
                "firm-v1-compat",
                "ent-v1-compat",
                vec![build_firm_statements(
                    "ent-v1-compat",
                    "v1",
                    filed_2024,
                    &base_entries,
                )],
            ),
            (
                "firm-v1-compat",
                "ent-v2-2025",
                vec![build_firm_statements(
                    "ent-v2-2025",
                    "v2-2025",
                    filed_2025,
                    &v2_only_2025,
                )],
            ),
        ],
    );

    let enc_base = SixHeadEncoder::encode(
        &FeaturePanel::extract(&panel_base),
        &CrossSectionMetadata::new(),
    );
    let enc_v2 = SixHeadEncoder::encode(
        &FeaturePanel::extract(&panel_v2),
        &CrossSectionMetadata::new(),
    );
    assert!(enc_v2.snapshots()[0].structure().asset_floors().is_some());
    assert_eq!(
        enc_base.snapshots()[0].structure().as_of(),
        enc_v2.snapshots()[0].structure().as_of()
    );
    assert_eq!(
        enc_base.snapshots()[0].flow().operating_margin(),
        enc_v2.snapshots()[0].flow().operating_margin()
    );
    assert_eq!(
        enc_base.snapshots()[0].regime().canonical_metric_coverage(),
        enc_v2.snapshots()[0].regime().canonical_metric_coverage()
    );
    assert_eq!(
        enc_base.latent_states()[0].fused_vector(),
        enc_v2.latent_states()[0].fused_vector()
    );
}

#[test]
fn archetype_guard_blocks_bank_insurer_and_rejected_unknown_from_industrial_floors() {
    use CanonicalFundamentalMetric as M;
    use scuro::{
        ArchetypeEvidence, FirmAccountingArchetype, FirmArchetypeRegistry, FirmArchetypeRevision,
        UnknownArchetypePolicy,
    };

    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");
    let full_bs = |ent: &str| {
        build_firm_statements(
            ent,
            "bs-v1",
            filed_at,
            &[
                entry(M::CashAssets, 2025, "$100"),
                entry(M::Receivables, 2025, "$50"),
                entry(M::Inventories, 2025, "$50"),
                entry(M::OtherCurrentAssets, 2025, "$20"),
                entry(M::NetFixedAssets, 2025, "$200"),
                entry(M::IntangibleAssets, 2025, "$10"),
                entry(M::TradeAndAccruedCurrentLiabilities, 2025, "$60"),
                entry(M::ShortTermDebt, 2025, "$40"),
                entry(M::LongTermDebt, 2025, "$80"),
                entry(M::OtherNonCurrentLiabilities, 2025, "$20"),
                entry(M::PriorEquityClaims, 2025, "$10"),
                entry(M::CommonBookEquity, 2025, "$220"),
            ],
        )
    };
    let panel = build_panel(
        cutoff,
        &[
            ("firm-ind", "ent-ind", vec![full_bs("ent-ind")]),
            ("firm-bank", "ent-bank", vec![full_bs("ent-bank")]),
            ("firm-ins", "ent-ins", vec![full_bs("ent-ins")]),
            ("firm-unk", "ent-unk", vec![full_bs("ent-unk")]),
        ],
    );

    let eff = CivilDate::new(2025, scuro::Month::new(1).unwrap(), 1).unwrap();
    let mut reg = FirmArchetypeRegistry::new();
    for (id, arch) in [
        ("firm-ind", FirmAccountingArchetype::IndustrialCommercial),
        ("firm-bank", FirmAccountingArchetype::Bank),
        ("firm-ins", FirmAccountingArchetype::Insurer),
    ] {
        reg.insert(
            FirmArchetypeRevision::try_new(
                FirmId::new(id).unwrap(),
                eff,
                filed_at,
                arch,
                ArchetypeEvidence::try_new("sic:test").unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
    }

    let meta_strict =
        CrossSectionMetadata::new().with_archetype_guard(reg, UnknownArchetypePolicy::Reject);
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &meta_strict);
    let by_id = |id: &str| {
        enc.snapshots()
            .iter()
            .find(|s| s.firm().as_str() == id)
            .unwrap()
    };

    assert!(by_id("firm-ind").structure().asset_floors().is_some());
    assert!(by_id("firm-ind").structure().current_ratio().is_some());
    assert_eq!(
        by_id("firm-ind").regime().firm_archetype(),
        Some(FirmAccountingArchetype::IndustrialCommercial)
    );

    for blocked in ["firm-bank", "firm-ins", "firm-unk"] {
        let snap = by_id(blocked);
        assert!(snap.structure().asset_floors().is_none(), "{blocked}");
        assert!(snap.structure().current_ratio().is_none(), "{blocked}");
        assert!(
            snap.structure().ncav_to_total_assets().is_none(),
            "{blocked}"
        );
    }
    assert_eq!(
        by_id("firm-bank").regime().firm_archetype(),
        Some(FirmAccountingArchetype::Bank)
    );
    assert_eq!(
        by_id("firm-ins").regime().firm_archetype(),
        Some(FirmAccountingArchetype::Insurer)
    );
    assert_eq!(by_id("firm-unk").regime().firm_archetype(), None);
}

#[test]
fn archetype_guard_suppresses_near_horizon_working_capital_deltas_for_blocked_firms() {
    use CanonicalFundamentalMetric as M;
    use scuro::{
        ArchetypeEvidence, FirmAccountingArchetype, FirmArchetypeRegistry, FirmArchetypeRevision,
        UnknownArchetypePolicy,
    };

    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed_at = kt("2026-02-15T00:00:00Z");
    let two_year = |ent: &str| {
        build_firm_statements(
            ent,
            "wc-2y",
            filed_at,
            &[
                entry(M::Revenue, 2024, "$400"),
                entry(M::Revenue, 2025, "$500"),
                entry(M::Inventories, 2024, "$40"),
                entry(M::Inventories, 2025, "$75"),
                entry(M::Receivables, 2024, "$40"),
                entry(M::Receivables, 2025, "$60"),
            ],
        )
    };
    let panel = build_panel(
        cutoff,
        &[
            ("firm-ind-wc", "ent-ind-wc", vec![two_year("ent-ind-wc")]),
            ("firm-bank-wc", "ent-bank-wc", vec![two_year("ent-bank-wc")]),
            ("firm-unk-wc", "ent-unk-wc", vec![two_year("ent-unk-wc")]),
        ],
    );

    let eff = CivilDate::new(2024, scuro::Month::new(1).unwrap(), 1).unwrap();
    let mut reg = FirmArchetypeRegistry::new();
    for (id, arch) in [
        ("firm-ind-wc", FirmAccountingArchetype::IndustrialCommercial),
        ("firm-bank-wc", FirmAccountingArchetype::Bank),
    ] {
        reg.insert(
            FirmArchetypeRevision::try_new(
                FirmId::new(id).unwrap(),
                eff,
                filed_at,
                arch,
                ArchetypeEvidence::try_new("sic:wc-test").unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
    }

    let meta =
        CrossSectionMetadata::new().with_archetype_guard(reg, UnknownArchetypePolicy::Reject);
    let enc = SixHeadEncoder::encode(&FeaturePanel::extract(&panel), &meta);
    let find = |id: &str| {
        enc.snapshots()
            .iter()
            .zip(enc.latent_states())
            .find(|(s, _)| s.firm().as_str() == id)
            .unwrap()
    };

    let (ind_snap, ind_latent) = find("firm-ind-wc");
    assert!(
        ind_snap
            .near_horizon()
            .inventory_to_revenue_change()
            .is_some()
    );
    assert!(
        ind_snap
            .near_horizon()
            .receivables_to_revenue_change()
            .is_some()
    );
    assert!(ind_latent.slots()[15].is_observed());

    for blocked in ["firm-bank-wc", "firm-unk-wc"] {
        let (snap, latent) = find(blocked);
        assert!(
            snap.near_horizon().inventory_to_revenue_change().is_none(),
            "{blocked}"
        );
        assert!(
            snap.near_horizon()
                .receivables_to_revenue_change()
                .is_none(),
            "{blocked}"
        );
        assert!(!latent.slots()[15].is_observed(), "{blocked}");
    }
}

fn guarded_v1_rows(
    cash: &'static str,
    inv: &'static str,
    ppe: &'static str,
    ltd: &'static str,
    eq: &'static str,
    ebit: &'static str,
) -> Vec<MetricEntry> {
    use CanonicalFundamentalMetric as M;
    vec![
        entry(M::CashAssets, 2025, cash),
        entry(M::Receivables, 2025, "$50"),
        entry(M::Inventories, 2025, inv),
        entry(M::OtherCurrentAssets, 2025, "$10"),
        entry(M::NetFixedAssets, 2025, ppe),
        entry(M::IntangibleAssets, 2025, "$10"),
        entry(M::TradeAndAccruedCurrentLiabilities, 2025, "$40"),
        entry(M::ShortTermDebt, 2025, "$20"),
        entry(M::LongTermDebt, 2025, ltd),
        entry(M::OtherNonCurrentLiabilities, 2025, "$10"),
        entry(M::PriorEquityClaims, 2025, "$10"),
        entry(M::CommonBookEquity, 2025, eq),
        entry(M::Revenue, 2025, "$500"),
        entry(M::OperatingIncome, 2025, ebit),
    ]
}

#[test]
fn guarded_panel_preserves_legacy_v1_cross_section_ranks_and_digest() {
    use scuro::{
        ArchetypeEvidence, FirmAccountingArchetype, FirmArchetypeRegistry, FirmArchetypeRevision,
        UnknownArchetypePolicy,
    };

    let cutoff = kt("2026-04-01T00:00:00Z");
    let f25 = kt("2026-02-15T00:00:00Z");
    let ind_rows = guarded_v1_rows("$100", "$50", "$100", "$40", "$200", "$100");
    let bank_rows = guarded_v1_rows("$500", "$0", "$50", "$100", "$440", "$200");
    let panel = build_panel(
        cutoff,
        &[
            (
                "firm-ind-v1",
                "ent-ind-v1",
                vec![build_firm_statements("ent-ind-v1", "d25", f25, &ind_rows)],
            ),
            (
                "firm-bank-v1",
                "ent-bank-v1",
                vec![build_firm_statements("ent-bank-v1", "d25", f25, &bank_rows)],
            ),
        ],
    );
    let mut reg = FirmArchetypeRegistry::new();
    for (id, arch) in [
        ("firm-ind-v1", FirmAccountingArchetype::IndustrialCommercial),
        ("firm-bank-v1", FirmAccountingArchetype::Bank),
    ] {
        reg.insert(
            FirmArchetypeRevision::try_new(
                FirmId::new(id).unwrap(),
                date(2025, 1, 1),
                f25,
                arch,
                ArchetypeEvidence::try_new("sic:v1").unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
    }
    let unguarded = CrossSectionMetadata::new();
    let guarded =
        CrossSectionMetadata::new().with_archetype_guard(reg, UnknownArchetypePolicy::Reject);
    let fp = FeaturePanel::extract(&panel);
    let enc_unguarded = SixHeadEncoder::encode(&fp, &unguarded);
    let enc_guarded = SixHeadEncoder::encode(&fp, &guarded);

    let ind_id = FirmId::new("firm-ind-v1").unwrap();
    let bank_id = FirmId::new("firm-bank-v1").unwrap();
    let ind_g = enc_guarded.snapshot_for(&ind_id).unwrap();
    let bank_g = enc_guarded.snapshot_for(&bank_id).unwrap();
    assert_eq!(ind_g.cross_section().peer_count(), 2);
    assert_eq!(bank_g.cross_section().peer_count(), 2);
    assert_eq!(
        ind_g.cross_section().operating_margin_rank(),
        Some(Binary64Scalar::ZERO)
    );
    assert_eq!(
        bank_g.cross_section().operating_margin_rank(),
        Some(Binary64Scalar::ONE)
    );
    assert_eq!(
        enc_guarded
            .latent_state_for(&ind_id)
            .unwrap()
            .fused_vector(),
        enc_unguarded
            .latent_state_for(&ind_id)
            .unwrap()
            .fused_vector()
    );
    assert_eq!(
        enc_guarded.latent_state_for(&ind_id).unwrap().digest(),
        enc_unguarded.latent_state_for(&ind_id).unwrap().digest()
    );
}
