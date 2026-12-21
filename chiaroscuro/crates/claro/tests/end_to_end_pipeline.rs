use std::collections::BTreeMap;

use claro::{
    DeterministicUnitSampler, FundamentalTrajectory, HydrationError, InvalidTrajectory,
    ReversionTarget, RolloutError, StructuralReversionModel, StructuralReversionParameters,
    StructuralReversionParametersInput, TerminalFloorPolicy, TrajectoryEnsemble, ValuationLens,
    hydrate_firm_from_panel, hydrate_firm_from_panel_guarded,
};
use clero::{
    CrossSectionMetadata, FeaturePanel, PeerHomogeneity, PeerHomogeneityRevision, SixHeadEncoder,
};
use scuro::{
    AnalyticalPolarity, BalanceSheetSection, Basis, CanonicalFundamentalMetric, CivilDate,
    Currency, CurrencyResolutionCoordinate, CurrencyResolutionEvidence, CurrencyResolutionRevision,
    CurrencyResolutionStream, CurrencyResolutions, Decimal, EconomicTime, EconomicTimeCoordinate,
    EconomicTimeEvidence, EconomicTimeRevision, EconomicTimeStream, EconomicTimes,
    EconomicValidity, EntityBindingEvidence, EntityBindingId, EntityBindingRevision,
    EntityBindingStream, EntityBindings, FirmId, FiscalPeriod, IncomeStatementSection,
    InitialUsdNormalizationProfile, KnowledgeTime, LiquidationRealizationSchedule,
    MetricDisposition, MetricDispositionEntry, MetricDispositionKey, MetricDispositions,
    MetricMapping, MetricMeasurement, MetricTemporalShape, MonetaryTranslation, MonetaryUnitFamily,
    Month, NonNegativeMoney, NormalizationProfileVersion, NormalizedPanel, OutstandingShares,
    PanelCollisionPolicies, PeriodRatePolicyId, RealizationFactor, ShareQuantity, VendorDatasetId,
    VendorDecimal, VendorEntityKey, VendorFundamentalsHistory, VendorFundamentalsSelection,
    VendorId, VendorMetric, VendorMetricId, VendorMetricRole, VendorMetricSchemaId,
    VendorNumericContext, VendorNumericGrammar, VendorObservation, VendorPeriod, VendorPeriodId,
    VendorPeriodicity, VendorSource, VendorStatement, VendorStatementSection, VendorValueKind,
};

struct SplitMixSampler(u64);

impl DeterministicUnitSampler for SplitMixSampler {
    fn next_unit(&mut self) -> f64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        let mantissa = z >> 11;
        #[allow(clippy::cast_precision_loss)]
        let unit = (mantissa as f64) / ((1_u64 << 53) as f64);
        unit
    }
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
        VendorMetricSchemaId::new("e2e-v1").unwrap(),
        title,
        VendorPeriodicity::Annual,
        metrics,
        periods,
        observations,
    )
    .unwrap()
}

fn normalize_firms(
    cutoff: KnowledgeTime,
    firms: &[(&str, &str, Vec<VendorStatement>)],
) -> NormalizedPanel {
    let mut bindings = Vec::new();
    let mut dispositions: BTreeMap<MetricDispositionKey, MetricDispositionEntry> = BTreeMap::new();
    let mut times = Vec::new();
    let mut currencies = Vec::new();
    let mut histories = Vec::new();

    for (firm, entity, stmts) in firms {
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
            for bound in stmt.bound_observations() {
                if bound.observation().numeric_value().is_none() {
                    continue;
                }
                let metric = CanonicalFundamentalMetric::from_canonical_str(
                    bound.observation().metric().as_str(),
                )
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
                let year = bound.period().period_end().unwrap().year();
                let econ_time = match metric.temporal_shape() {
                    MetricTemporalShape::Instant => EconomicTime::instant(date(year, 12, 31)),
                    MetricTemporalShape::Duration => {
                        EconomicTime::duration(date(year, 1, 1), date(year, 12, 31)).unwrap()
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
                currencies.push(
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
        histories.push(VendorFundamentalsHistory::try_new(stmts.clone()).unwrap());
    }

    let profile = InitialUsdNormalizationProfile::try_new(
        NormalizationProfileVersion::new("e2e-usd-v1").unwrap(),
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

fn build_lens() -> ValuationLens {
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
        TerminalFloorPolicy::MaxOfEarningPowerAndLiquidation,
    )
    .unwrap()
}

#[test]
fn end_to_end_scuro_clero_claro_pipeline_and_causal_leakage_law() {
    use CanonicalFundamentalMetric as M;

    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed = kt("2026-02-10T00:00:00Z");
    let post_cutoff = kt("2026-08-01T00:00:00Z");

    // Fallen but well-capitalized industrial: depressed 2% operating margin,
    // strong net current assets, zero short-term debt cliff.
    let fallen_bs = build_statement(
        "ent-fallen",
        "fallen-bs-v1",
        filed,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2025, "$600"),
            (M::Receivables, 2025, "$300"),
            (M::Inventories, 2025, "$300"),
            (M::OtherCurrentAssets, 2025, "$0"),
            (M::NetFixedAssets, 2025, "$1000"),
            (M::IntangibleAssets, 2025, "$0"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$200"),
            (M::ShortTermDebt, 2025, "$0"),
            (M::LongTermDebt, 2025, "$100"),
            (M::OtherNonCurrentLiabilities, 2025, "$0"),
            (M::PriorEquityClaims, 2025, "$0"),
            (M::CommonBookEquity, 2025, "$1900"),
        ],
    );
    let fallen_is = build_statement(
        "ent-fallen",
        "fallen-is-v1",
        filed,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2024, "$2000"),
            (M::OperatingIncome, 2024, "$120"),
            (M::FixedInterestExpense, 2024, "$5"),
            (M::LeaseEquivalentCharges, 2024, "$0"),
            (M::PreferredDividendsPaid, 2024, "$0"),
            (M::NetIncome, 2024, "$90"),
            (M::Revenue, 2025, "$2000"),
            (M::OperatingIncome, 2025, "$40"),
            (M::FixedInterestExpense, 2025, "$5"),
            (M::LeaseEquivalentCharges, 2025, "$0"),
            (M::PreferredDividendsPaid, 2025, "$0"),
            (M::NetIncome, 2025, "$28"),
        ],
    );

    // Post-cutoff restatement that must have ZERO effect at `cutoff`.
    let fallen_future_restatement = build_statement(
        "ent-fallen",
        "fallen-bs-v2-restated",
        post_cutoff,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2025, "$5"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$999"),
        ],
    );

    // Fragile over-leveraged firm facing a short-term debt maturity cliff.
    let fragile_bs = build_statement(
        "ent-fragile",
        "fragile-bs-v1",
        filed,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2025, "$60"),
            (M::Receivables, 2025, "$150"),
            (M::Inventories, 2025, "$200"),
            (M::OtherCurrentAssets, 2025, "$0"),
            (M::NetFixedAssets, 2025, "$900"),
            (M::IntangibleAssets, 2025, "$0"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$200"),
            (M::ShortTermDebt, 2025, "$400"),
            (M::LongTermDebt, 2025, "$500"),
            (M::OtherNonCurrentLiabilities, 2025, "$0"),
            (M::PriorEquityClaims, 2025, "$100"),
            (M::CommonBookEquity, 2025, "$110"),
        ],
    );
    let fragile_is = build_statement(
        "ent-fragile",
        "fragile-is-v1",
        filed,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2024, "$1500"),
            (M::OperatingIncome, 2024, "$60"),
            (M::FixedInterestExpense, 2024, "$63"),
            (M::LeaseEquivalentCharges, 2024, "$0"),
            (M::PreferredDividendsPaid, 2024, "$6"),
            (M::NetIncome, 2024, "$-10"),
            (M::Revenue, 2025, "$1400"),
            (M::OperatingIncome, 2025, "$14"),
            (M::FixedInterestExpense, 2025, "$63"),
            (M::LeaseEquivalentCharges, 2025, "$0"),
            (M::PreferredDividendsPaid, 2025, "$6"),
            (M::NetIncome, 2025, "$-60"),
        ],
    );

    let clean_panel = normalize_firms(
        cutoff,
        &[
            (
                "firm-fallen",
                "ent-fallen",
                vec![fallen_bs.clone(), fallen_is.clone()],
            ),
            (
                "firm-fragile",
                "ent-fragile",
                vec![fragile_bs.clone(), fragile_is.clone()],
            ),
        ],
    );
    let future_mutated_panel = normalize_firms(
        cutoff,
        &[
            (
                "firm-fallen",
                "ent-fallen",
                vec![fallen_bs, fallen_is, fallen_future_restatement],
            ),
            ("firm-fragile", "ent-fragile", vec![fragile_bs, fragile_is]),
        ],
    );

    let fallen_id = FirmId::new("firm-fallen").unwrap();
    let fragile_id = FirmId::new("firm-fragile").unwrap();
    let mut meta = CrossSectionMetadata::new();
    meta.insert(
        fallen_id.clone(),
        PeerHomogeneityRevision::try_new(filed, "sic:3559", PeerHomogeneity::Homogeneous).unwrap(),
    )
    .unwrap();
    meta.insert(
        fragile_id.clone(),
        PeerHomogeneityRevision::try_new(filed, "sic:3559", PeerHomogeneity::Homogeneous).unwrap(),
    )
    .unwrap();

    // Stage 1: clero six-head causal encoding.
    let enc_clean = SixHeadEncoder::encode(&FeaturePanel::extract(&clean_panel), &meta);
    let enc_future = SixHeadEncoder::encode(&FeaturePanel::extract(&future_mutated_panel), &meta);
    assert_eq!(enc_clean, enc_future);
    let fallen_snap = enc_clean.snapshot_for(&fallen_id).unwrap();
    let fragile_snap = enc_clean.snapshot_for(&fragile_id).unwrap();
    assert_eq!(fallen_snap.structure().current_ratio().unwrap().get(), 6.0);
    assert!(
        fragile_snap
            .structure()
            .short_term_debt_to_current_liabilities()
            .unwrap()
            .get()
            > 0.6
    );
    assert_ne!(
        enc_clean.latent_state_for(&fallen_id).unwrap().digest(),
        enc_clean.latent_state_for(&fragile_id).unwrap().digest()
    );

    // Stage 2: claro hydration from normalized panel.
    let shares = OutstandingShares::new(ShareQuantity::new(Decimal::from(100)).unwrap());
    let fallen_anchor =
        hydrate_firm_from_panel(&clean_panel, &fallen_id, Basis::US_GAAP, shares).unwrap();
    let fallen_anchor_future =
        hydrate_firm_from_panel(&future_mutated_panel, &fallen_id, Basis::US_GAAP, shares).unwrap();
    assert_eq!(fallen_anchor, fallen_anchor_future);
    assert_eq!(
        fallen_anchor.latest_operating_margin(),
        Some(Decimal::new(2, 2))
    );

    let fragile_anchor =
        hydrate_firm_from_panel(&clean_panel, &fragile_id, Basis::US_GAAP, shares).unwrap();

    // Verify encoder-to-decoder handoff: clero's encoded operating margin and
    // structure metrics agree with claro's hydrated anchor, and a March-hydrated
    // state cannot be backdated to a January trajectory cutoff.
    assert!((fallen_snap.flow().operating_margin().unwrap().get() - 0.02).abs() < 1e-12);
    assert_eq!(fallen_anchor.state().known_at(), cutoff);
    let earlier_cutoff = kt("2026-01-15T00:00:00Z");
    assert_eq!(
        FundamentalTrajectory::try_from_proposals(
            earlier_cutoff,
            fallen_anchor.state().clone(),
            [],
        ),
        Err(InvalidTrajectory::CutoffPrecedesStateKnowledge {
            state_known_at: cutoff,
            trajectory_cutoff: earlier_cutoff,
        })
    );

    // Stage 3: claro constrained mean-reverting rollouts, parameterized using
    // clero's encoded short-term debt maturity pressure alongside the anchor.
    let horizon = [
        fy(2026),
        fy(2027),
        fy(2028),
        fy(2029),
        fy(2030),
        fy(2031),
        fy(2032),
    ];
    let st_debt_paydown_for = |snap: &clero::SixHeadFirmSnapshot| {
        if snap
            .structure()
            .short_term_debt_to_current_liabilities()
            .is_some_and(|ratio| ratio.get() > 0.5)
        {
            Decimal::new(50, 2)
        } else {
            Decimal::ZERO
        }
    };

    let fallen_model = StructuralReversionModel::new(
        StructuralReversionParameters::try_new(StructuralReversionParametersInput {
            initial_revenue: fallen_anchor.latest_revenue().unwrap(),
            initial_operating_margin: fallen_anchor.latest_operating_margin().unwrap(),
            equilibrium_operating_margin: Decimal::new(14, 2),
            margin_reversion_speed: Decimal::new(40, 2),
            revenue_growth_drift: Decimal::new(3, 2),
            revenue_growth_volatility: Decimal::new(5, 2),
            margin_volatility: Decimal::new(2, 2),
            depreciation_rate_on_ppe: Decimal::new(8, 2),
            capex_to_depreciation_ratio: Decimal::ONE,
            effective_debt_interest_rate: Decimal::new(5, 2),
            preferred_dividend_rate: Decimal::ZERO,
            effective_tax_rate: Decimal::new(25, 2),
            common_dividend_payout_ratio: Decimal::new(30, 2),
            short_term_debt_paydown_fraction: st_debt_paydown_for(fallen_snap),
        })
        .unwrap(),
    );

    // Rollout also rejects backdating a March-hydrated state to January.
    assert_eq!(
        FundamentalTrajectory::rollout(
            earlier_cutoff,
            fallen_anchor.state().clone(),
            horizon,
            &fallen_model,
            &mut SplitMixSampler(1),
        ),
        Err(RolloutError::Trajectory(
            InvalidTrajectory::CutoffPrecedesStateKnowledge {
                state_known_at: cutoff,
                trajectory_cutoff: earlier_cutoff,
            }
        ))
    );

    let fragile_model = StructuralReversionModel::new(
        StructuralReversionParameters::try_new(StructuralReversionParametersInput {
            initial_revenue: fragile_anchor.latest_revenue().unwrap(),
            initial_operating_margin: fragile_anchor.latest_operating_margin().unwrap(),
            equilibrium_operating_margin: Decimal::new(14, 2),
            margin_reversion_speed: Decimal::new(20, 2),
            revenue_growth_drift: Decimal::new(-2, 2),
            revenue_growth_volatility: Decimal::new(8, 2),
            margin_volatility: Decimal::new(3, 2),
            depreciation_rate_on_ppe: Decimal::new(8, 2),
            capex_to_depreciation_ratio: Decimal::ONE,
            effective_debt_interest_rate: Decimal::new(7, 2),
            preferred_dividend_rate: Decimal::new(6, 2),
            effective_tax_rate: Decimal::new(25, 2),
            common_dividend_payout_ratio: Decimal::ZERO,
            short_term_debt_paydown_fraction: st_debt_paydown_for(fragile_snap),
        })
        .unwrap(),
    );

    let rollout_ensemble = |anchor: &claro::HydratedFirmAnchor,
                            model: &StructuralReversionModel| {
        let paths: Vec<_> = (1_u64..=30)
            .map(|seed| {
                FundamentalTrajectory::rollout(
                    anchor.cutoff(),
                    anchor.state().clone(),
                    horizon,
                    model,
                    &mut SplitMixSampler(seed * 1_009),
                )
                .unwrap()
            })
            .collect();
        TrajectoryEnsemble::try_new(paths).unwrap()
    };

    let fallen_ens_clean = rollout_ensemble(&fallen_anchor, &fallen_model);
    let fallen_ens_future = rollout_ensemble(&fallen_anchor_future, &fallen_model);
    let fragile_ens = rollout_ensemble(&fragile_anchor, &fragile_model);

    let lens = build_lens();
    let target = ReversionTarget::try_new(Decimal::new(11, 2), Decimal::new(17, 2)).unwrap();

    let fallen_val = fallen_ens_clean.intrinsic_value_distribution(lens).unwrap();
    let fallen_val_future = fallen_ens_future
        .intrinsic_value_distribution(lens)
        .unwrap();
    let fallen_rev = fallen_ens_clean.reversion_horizon_distribution(target);
    let fallen_rev_future = fallen_ens_future.reversion_horizon_distribution(target);
    let fragile_val = fragile_ens.intrinsic_value_distribution(lens).unwrap();
    let fragile_rev = fragile_ens.reversion_horizon_distribution(target);

    // End-to-end causal leakage law: future restatements change nothing.
    assert_eq!(fallen_val, fallen_val_future);
    assert_eq!(fallen_rev, fallen_rev_future);

    // Fallen firm with strong balance sheet survives and reverts upward to equilibrium.
    assert_eq!(fallen_val.going_concern_count(), 30);
    assert!(fallen_rev.reverted_count() >= 25);
    assert!(fallen_rev.median_periods().unwrap() <= 5);
    assert!(fallen_val.median().amount() > NonNegativeMoney::zero(Currency::USD).amount());

    // Fragile leveraged firm with short-term debt cliff suffers insolvency before reversion.
    assert!(fragile_val.insolvent_count() > 0);
    assert!(fragile_rev.insolvent_before_reversion_count() > 0);
    assert!(fragile_val.median().amount() < fallen_val.median().amount());
}

#[test]
fn hydration_fails_closed_on_missing_or_negative_stocks_without_zero_fabrication() {
    use CanonicalFundamentalMetric as M;

    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed = kt("2026-02-10T00:00:00Z");
    let shares = OutstandingShares::new(ShareQuantity::new(Decimal::from(100)).unwrap());

    // Missing LongTermDebt must fail closed instead of fabricating zero debt.
    let incomplete_bs = build_statement(
        "ent-incomplete",
        "incomplete-bs",
        filed,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2025, "$600"),
            (M::Receivables, 2025, "$300"),
            (M::Inventories, 2025, "$300"),
            (M::OtherCurrentAssets, 2025, "$0"),
            (M::NetFixedAssets, 2025, "$1000"),
            (M::IntangibleAssets, 2025, "$0"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$200"),
            (M::ShortTermDebt, 2025, "$0"),
            (M::OtherNonCurrentLiabilities, 2025, "$0"),
            (M::PriorEquityClaims, 2025, "$0"),
        ],
    );
    // Negative CashAssets must fail closed with NegativeStock.
    let negative_bs = build_statement(
        "ent-negative",
        "negative-bs",
        filed,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2025, "$-10"),
            (M::Receivables, 2025, "$300"),
            (M::Inventories, 2025, "$300"),
            (M::OtherCurrentAssets, 2025, "$0"),
            (M::NetFixedAssets, 2025, "$1000"),
            (M::IntangibleAssets, 2025, "$0"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$200"),
            (M::ShortTermDebt, 2025, "$0"),
            (M::LongTermDebt, 2025, "$100"),
            (M::OtherNonCurrentLiabilities, 2025, "$0"),
            (M::PriorEquityClaims, 2025, "$0"),
        ],
    );

    let panel = normalize_firms(
        cutoff,
        &[
            ("firm-incomplete", "ent-incomplete", vec![incomplete_bs]),
            ("firm-negative", "ent-negative", vec![negative_bs]),
        ],
    );
    assert_eq!(
        hydrate_firm_from_panel(
            &panel,
            &FirmId::new("firm-incomplete").unwrap(),
            Basis::US_GAAP,
            shares,
        ),
        Err(HydrationError::MissingRequiredMetric {
            metric: M::LongTermDebt
        })
    );
    assert_eq!(
        hydrate_firm_from_panel(
            &panel,
            &FirmId::new("firm-negative").unwrap(),
            Basis::US_GAAP,
            shares,
        ),
        Err(HydrationError::NegativeStock {
            metric: M::CashAssets
        })
    );
    assert_eq!(
        hydrate_firm_from_panel(
            &panel,
            &FirmId::new("firm-missing").unwrap(),
            Basis::US_GAAP,
            shares,
        ),
        Err(HydrationError::FirmNotFoundInPanel)
    );
}

#[test]
fn hydration_excludes_future_dated_annual_flows_after_panel_cutoff() {
    use CanonicalFundamentalMetric as M;

    let cutoff = kt("2026-03-01T00:00:00Z");
    let filed = kt("2026-02-15T00:00:00Z");
    let shares = OutstandingShares::new(ShareQuantity::new(Decimal::from(100)).unwrap());

    // Statement observed in Feb 2026 containing both historical FY2025 and a
    // complete future-dated FY2026 balance sheet + income statement (ending
    // 2026-12-31, after the March 2026 cutoff).
    let bs_with_complete_future = build_statement(
        "ent-fut-flow",
        "fut-flow-bs",
        filed,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2025, "$600"),
            (M::Receivables, 2025, "$300"),
            (M::Inventories, 2025, "$300"),
            (M::OtherCurrentAssets, 2025, "$0"),
            (M::NetFixedAssets, 2025, "$1000"),
            (M::IntangibleAssets, 2025, "$0"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$200"),
            (M::ShortTermDebt, 2025, "$0"),
            (M::LongTermDebt, 2025, "$100"),
            (M::OtherNonCurrentLiabilities, 2025, "$0"),
            (M::PriorEquityClaims, 2025, "$0"),
            (M::CashAssets, 2026, "$9999"),
            (M::Receivables, 2026, "$300"),
            (M::Inventories, 2026, "$300"),
            (M::OtherCurrentAssets, 2026, "$0"),
            (M::NetFixedAssets, 2026, "$1000"),
            (M::IntangibleAssets, 2026, "$0"),
            (M::TradeAndAccruedCurrentLiabilities, 2026, "$200"),
            (M::ShortTermDebt, 2026, "$0"),
            (M::LongTermDebt, 2026, "$100"),
            (M::OtherNonCurrentLiabilities, 2026, "$0"),
            (M::PriorEquityClaims, 2026, "$0"),
        ],
    );
    let is_with_future = build_statement(
        "ent-fut-flow",
        "fut-flow-is",
        filed,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2025, "$2000"),
            (M::OperatingIncome, 2025, "$100"),
            (M::Revenue, 2026, "$9999"),
            (M::OperatingIncome, 2026, "$4999"),
        ],
    );
    let is_only_future = build_statement(
        "ent-only-fut",
        "only-fut-is",
        filed,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2026, "$9999"),
            (M::OperatingIncome, 2026, "$4999"),
        ],
    );
    // Valid historical FY2025 balance sheet alongside a partial future FY2026
    // balance sheet (only CashAssets reported for 2026) from a second entity
    // bound to the same firm.
    let bs_hist_2025 = build_statement(
        "ent-only-fut",
        "only-fut-bs",
        filed,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[
            (M::CashAssets, 2025, "$600"),
            (M::Receivables, 2025, "$300"),
            (M::Inventories, 2025, "$300"),
            (M::OtherCurrentAssets, 2025, "$0"),
            (M::NetFixedAssets, 2025, "$1000"),
            (M::IntangibleAssets, 2025, "$0"),
            (M::TradeAndAccruedCurrentLiabilities, 2025, "$200"),
            (M::ShortTermDebt, 2025, "$0"),
            (M::LongTermDebt, 2025, "$100"),
            (M::OtherNonCurrentLiabilities, 2025, "$0"),
            (M::PriorEquityClaims, 2025, "$0"),
        ],
    );
    let bs_partial_future_2026 = build_statement(
        "ent-only-fut-2026",
        "only-fut-bs-2026",
        filed,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &[(M::CashAssets, 2026, "$1234")],
    );

    let panel = normalize_firms(
        cutoff,
        &[
            (
                "firm-fut-flow",
                "ent-fut-flow",
                vec![bs_with_complete_future, is_with_future],
            ),
            (
                "firm-only-fut",
                "ent-only-fut",
                vec![bs_hist_2025, is_only_future],
            ),
            (
                "firm-only-fut",
                "ent-only-fut-2026",
                vec![bs_partial_future_2026],
            ),
        ],
    );

    // Future FY2026 balance sheet and flow are excluded; FY2025 is selected.
    let anchor = hydrate_firm_from_panel(
        &panel,
        &FirmId::new("firm-fut-flow").unwrap(),
        Basis::US_GAAP,
        shares,
    )
    .unwrap();
    assert_eq!(anchor.state().as_of(), date(2025, 12, 31));
    assert_eq!(anchor.state().cash_assets().amount(), Decimal::from(600));
    assert_eq!(
        anchor.latest_annual_period(),
        Some(scuro::EconomicPeriod::new(date(2025, 1, 1), date(2025, 12, 31)).unwrap())
    );
    assert_eq!(
        anchor.latest_revenue().unwrap().amount(),
        Decimal::from(2000)
    );
    assert_eq!(anchor.latest_operating_margin(), Some(Decimal::new(5, 2)));

    // Partial future FY2026 stock column is ignored; historical FY2025 survives,
    // while future-only FY2026 flow leaves operating baseline absent.
    let only_fut = hydrate_firm_from_panel(
        &panel,
        &FirmId::new("firm-only-fut").unwrap(),
        Basis::US_GAAP,
        shares,
    )
    .unwrap();
    assert_eq!(only_fut.state().as_of(), date(2025, 12, 31));
    assert_eq!(only_fut.state().cash_assets().amount(), Decimal::from(600));
    assert_eq!(only_fut.latest_annual_period(), None);
    assert_eq!(only_fut.latest_revenue(), None);
    assert_eq!(only_fut.latest_operating_margin(), None);
}

#[test]
fn guarded_hydration_rejects_bank_insurer_and_unregistered_firms_under_strict_policy() {
    use CanonicalFundamentalMetric as M;
    use scuro::{
        ArchetypeEvidence, FirmAccountingArchetype, FirmArchetypeRegistry, FirmArchetypeRevision,
        UnknownArchetypePolicy,
    };

    let cutoff = kt("2026-06-01T00:00:00Z");
    let filed = kt("2026-02-15T00:00:00Z");
    let shares = OutstandingShares::new(scuro::ShareQuantity::new(Decimal::from(100)).unwrap());
    let bs_rows = [
        (M::CashAssets, 2025, "$600"),
        (M::Receivables, 2025, "$200"),
        (M::Inventories, 2025, "$100"),
        (M::OtherCurrentAssets, 2025, "$50"),
        (M::NetFixedAssets, 2025, "$400"),
        (M::IntangibleAssets, 2025, "$50"),
        (M::TradeAndAccruedCurrentLiabilities, 2025, "$150"),
        (M::ShortTermDebt, 2025, "$100"),
        (M::LongTermDebt, 2025, "$200"),
        (M::OtherNonCurrentLiabilities, 2025, "$50"),
        (M::PriorEquityClaims, 2025, "$50"),
    ];
    let mk_bs = |ent: &str, ds: &str| {
        vec![build_statement(
            ent,
            ds,
            filed,
            "Balance Sheet",
            VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
            &bs_rows,
        )]
    };
    let panel = normalize_firms(
        cutoff,
        &[
            ("firm-ind-h", "ent-ind-h", mk_bs("ent-ind-h", "bs-ind")),
            ("firm-bank-h", "ent-bank-h", mk_bs("ent-bank-h", "bs-bank")),
            ("firm-ins-h", "ent-ins-h", mk_bs("ent-ins-h", "bs-ins")),
            ("firm-unk-h", "ent-unk-h", mk_bs("ent-unk-h", "bs-unk")),
        ],
    );

    let eff = date(2025, 1, 1);
    let mut reg = FirmArchetypeRegistry::new();
    for (id, arch) in [
        ("firm-ind-h", FirmAccountingArchetype::IndustrialCommercial),
        ("firm-bank-h", FirmAccountingArchetype::Bank),
        ("firm-ins-h", FirmAccountingArchetype::Insurer),
    ] {
        reg.insert(
            FirmArchetypeRevision::try_new(
                FirmId::new(id).unwrap(),
                eff,
                filed,
                arch,
                ArchetypeEvidence::try_new("sic:guarded-test").unwrap(),
            )
            .unwrap(),
        )
        .unwrap();
    }

    let check = |id: &str, policy: UnknownArchetypePolicy| {
        hydrate_firm_from_panel_guarded(
            &panel,
            &FirmId::new(id).unwrap(),
            Basis::US_GAAP,
            shares,
            &reg,
            policy,
        )
    };
    assert!(check("firm-ind-h", UnknownArchetypePolicy::Reject).is_ok());
    assert_eq!(
        check("firm-bank-h", UnknownArchetypePolicy::TreatAsIndustrial),
        Err(HydrationError::NonIndustrialArchetype {
            archetype: FirmAccountingArchetype::Bank,
        })
    );
    assert_eq!(
        check("firm-ins-h", UnknownArchetypePolicy::TreatAsIndustrial),
        Err(HydrationError::NonIndustrialArchetype {
            archetype: FirmAccountingArchetype::Insurer,
        })
    );
    assert_eq!(
        check("firm-unk-h", UnknownArchetypePolicy::Reject),
        Err(HydrationError::UnknownArchetype)
    );
    assert!(check("firm-unk-h", UnknownArchetypePolicy::TreatAsIndustrial).is_ok());
}

#[test]
fn newer_v2_only_observations_do_not_displace_v1_hydration_state_or_baseline() {
    use CanonicalFundamentalMetric as M;
    let filed = kt("2026-02-15T00:00:00Z");
    let shares = OutstandingShares::new(scuro::ShareQuantity::new(Decimal::from(100)).unwrap());
    let bs_rows = [
        (M::CashAssets, 2025, "$600"),
        (M::Receivables, 2025, "$200"),
        (M::Inventories, 2025, "$100"),
        (M::OtherCurrentAssets, 2025, "$50"),
        (M::NetFixedAssets, 2025, "$400"),
        (M::IntangibleAssets, 2025, "$50"),
        (M::TradeAndAccruedCurrentLiabilities, 2025, "$150"),
        (M::ShortTermDebt, 2025, "$100"),
        (M::LongTermDebt, 2025, "$200"),
        (M::OtherNonCurrentLiabilities, 2025, "$50"),
        (M::PriorEquityClaims, 2025, "$50"),
    ];
    let v2_bs_2026 = build_statement(
        "ent-v2-compat-2026",
        "bs-v2-2026",
        kt("2027-02-15T00:00:00Z"),
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentLiabilities),
        &[(M::DeferredRevenue, 2026, "$50")],
    );
    let v1_bs_2025 = build_statement(
        "ent-v2-compat",
        "bs-v1-2025",
        filed,
        "Balance Sheet",
        VendorStatementSection::BalanceSheet(BalanceSheetSection::CurrentAssets),
        &bs_rows,
    );
    let v1_is_2025 = build_statement(
        "ent-v2-compat",
        "is-v1-2025",
        filed,
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[
            (M::Revenue, 2025, "$1000"),
            (M::OperatingIncome, 2025, "$150"),
        ],
    );
    let v2_is_2026 = build_statement(
        "ent-v2-compat-2026",
        "is-v2-2026",
        kt("2027-02-15T00:00:00Z"),
        "Income Statement",
        VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
        &[(M::CostOfGoodsSold, 2026, "$400")],
    );
    let panel_v2 = normalize_firms(
        kt("2027-06-01T00:00:00Z"),
        &[
            (
                "firm-v2-compat",
                "ent-v2-compat",
                vec![v1_bs_2025, v1_is_2025],
            ),
            (
                "firm-v2-compat",
                "ent-v2-compat-2026",
                vec![v2_bs_2026, v2_is_2026],
            ),
        ],
    );
    let anchor = hydrate_firm_from_panel(
        &panel_v2,
        &FirmId::new("firm-v2-compat").unwrap(),
        Basis::US_GAAP,
        shares,
    )
    .unwrap();
    assert_eq!(anchor.state().as_of(), date(2025, 12, 31));
    assert_eq!(
        anchor.latest_revenue().unwrap().amount(),
        Decimal::from(1000)
    );
    assert_eq!(anchor.latest_operating_margin(), Some(Decimal::new(15, 2)));
}
