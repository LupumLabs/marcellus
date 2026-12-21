use super::*;

#[test]
fn unique_observation_is_owned_canonical_and_traceable() {
    let statements = vec![statement("alpha", "entity-a", "dataset-a", "$1.25MM")];
    let profile = profile(&statements, PanelCollisionPolicies::default());
    let histories = statements
        .iter()
        .cloned()
        .map(|statement| VendorFundamentalsHistory::try_new([statement]).unwrap())
        .collect::<Vec<_>>();
    let cutoff = time("2026-02-01T00:00:00Z");
    let cutoff_views = views(&histories, cutoff);
    let selected = profile.at(cutoff).unwrap();
    let panel = NormalizedPanel::try_new(cutoff, selected, cutoff_views.iter()).unwrap();
    assert_eq!(panel.as_of(), cutoff);
    assert_eq!(panel.profile_id(), selected.id());
    assert_eq!(panel.canonical_currency(), Currency::USD);
    let observation = panel.observations().next().unwrap();
    assert_eq!(observation.coordinate(), &target());
    assert_eq!(observation.resolution(), AppliedPanelCollision::Unique);
    assert_eq!(
        observation.value().amount(),
        Decimal::from_str("1250000.00").unwrap()
    );
    assert_eq!(
        observation
            .selected_provenance()
            .unwrap()
            .source()
            .dataset()
            .as_str(),
        "dataset-a"
    );
    assert_eq!(
        observation.selected_provenance().unwrap().period_kind(),
        VendorPeriodKind::Annual {
            period_end: crate::CivilDate::new(2025, Month::DECEMBER, 31).unwrap(),
        }
    );
    drop(histories);
    assert_eq!(panel.observations().len(), 1);
}

#[allow(clippy::too_many_lines)]
#[test]
fn provenance_preserves_annual_versus_ltm_period_kind_on_annual_statement() {
    use crate::CurrencyResolutions;
    let metric = VendorMetricId::new("revenue").unwrap();
    let fy_id = VendorPeriodId::new("fy-2025").unwrap();
    let ltm_id = VendorPeriodId::new("ltm-2026q2").unwrap();
    let stmt = VendorStatement::try_new(
        VendorSource::new(
            VendorId::new("alpha").unwrap(),
            VendorEntityKey::new("entity-a").unwrap(),
            VendorDatasetId::new("dataset-a").unwrap(),
            time("2026-07-15T00:00:00Z"),
        ),
        VendorMetricSchemaId::new("financial-v1").unwrap(),
        "Income Statement",
        VendorPeriodicity::Annual,
        [VendorMetric::primary(
            metric.clone(),
            "Revenue",
            "Income Statement",
            VendorStatementSection::IncomeStatement(IncomeStatementSection::Primary),
            VendorValueKind::Amount,
        )
        .unwrap()],
        [
            VendorPeriod::annual(
                fy_id.clone(),
                crate::CivilDate::new(2025, Month::DECEMBER, 31).unwrap(),
            ),
            VendorPeriod::ltm(ltm_id.clone()),
        ],
        [
            VendorObservation::numeric(
                metric.clone(),
                fy_id,
                VendorDecimal::parse(
                    "$100",
                    VendorNumericGrammar::ChiaroV1,
                    VendorNumericContext::Lexeme,
                )
                .unwrap(),
            ),
            VendorObservation::numeric(
                metric,
                ltm_id,
                VendorDecimal::parse(
                    "$120",
                    VendorNumericGrammar::ChiaroV1,
                    VendorNumericContext::Lexeme,
                )
                .unwrap(),
            ),
        ],
    )
    .unwrap();

    let binding = EntityBindingStream::try_new(
        stmt.source().vendor().clone(),
        stmt.source().entity().clone(),
        EntityBindingId::new("registry-primary").unwrap(),
        [EntityBindingRevision::bind(
            time("2026-01-01T00:00:00Z"),
            EntityBindingEvidence::new("issuer-registry:2026-01").unwrap(),
            FirmId::new("firm-a").unwrap(),
            EconomicValidity::unbounded(),
        )],
    )
    .unwrap();
    let disposition = MetricDispositionEntry::new(
        MetricDispositionKey::new(
            stmt.source().vendor().clone(),
            stmt.metric_schema().clone(),
            VendorStatementKind::IncomeStatement,
            VendorMetricId::new("revenue").unwrap(),
        ),
        MetricDisposition::Map(
            MetricMapping::try_new(
                AnalyticalMetricId::new("revenue").unwrap(),
                VendorMetricRole::Primary {
                    value_kind: VendorValueKind::Amount,
                },
                MetricMeasurement::Monetary {
                    unit: MonetaryUnitFamily::Amount,
                    translation: MonetaryTranslation::Duration {
                        rate_policy: PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
                    },
                },
                AnalyticalPolarity::Preserve,
            )
            .unwrap(),
        ),
    );
    let mut time_streams = Vec::new();
    let mut currency_streams = Vec::new();
    for bound in stmt.bound_observations() {
        let econ = if bound.period().id().as_str() == "fy-2025" {
            economic_time()
        } else {
            EconomicTime::duration(
                crate::CivilDate::new(2025, Month::JULY, 1).unwrap(),
                crate::CivilDate::new(2026, Month::JUNE, 30).unwrap(),
            )
            .unwrap()
        };
        time_streams.push(
            EconomicTimeStream::try_new(
                EconomicTimeCoordinate::for_observation(bound),
                [EconomicTimeRevision::set(
                    stmt.source().observed_at(),
                    EconomicTimeEvidence::new("cal:v1").unwrap(),
                    econ,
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
    let profile = InitialUsdNormalizationProfile::try_new(
        NormalizationProfileVersion::new("period-kind-v1").unwrap(),
        EntityBindings::try_new([binding]).unwrap(),
        MetricDispositions::try_new([disposition]).unwrap(),
        EconomicTimes::try_new(time_streams).unwrap(),
        CurrencyResolutions::try_new(currency_streams).unwrap(),
        PanelCollisionPolicies::default(),
    )
    .unwrap();
    let history = VendorFundamentalsHistory::try_new([stmt]).unwrap();
    let cutoff = time("2026-08-01T00:00:00Z");
    let view = match history.latest_known_at(cutoff) {
        VendorFundamentalsSelection::Available(v) => v,
        VendorFundamentalsSelection::Unavailable { .. } => panic!("expected view"),
    };
    let panel = NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), [&view]).unwrap();
    let kinds: Vec<VendorPeriodKind> = panel
        .observations()
        .map(|obs| obs.selected_provenance().unwrap().period_kind())
        .collect();
    assert!(kinds.contains(&VendorPeriodKind::Annual {
        period_end: crate::CivilDate::new(2025, Month::DECEMBER, 31).unwrap(),
    }));
    assert!(kinds.contains(&VendorPeriodKind::Ltm));
}

#[test]
fn panel_rejects_mixed_cutoffs_and_duplicate_input_sources() {
    let statements = vec![statement("alpha", "entity-a", "dataset-a", "$1MM")];
    let profile = profile(&statements, PanelCollisionPolicies::default());
    let histories = statements
        .iter()
        .cloned()
        .map(|statement| VendorFundamentalsHistory::try_new([statement]).unwrap())
        .collect::<Vec<_>>();
    let cutoff = time("2026-02-01T00:00:00Z");
    let cutoff_views = views(&histories, cutoff);
    assert!(matches!(
        NormalizedPanel::try_new(
            cutoff,
            profile.at(cutoff).unwrap(),
            [&cutoff_views[0], &cutoff_views[0]],
        ),
        Err(NormalizedPanelError::DuplicateInputSource { .. })
    ));
    let later = time("2026-03-01T00:00:00Z");
    let later_views = views(&histories, later);
    assert!(matches!(
        NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), later_views.iter()),
        Err(NormalizedPanelError::InputCutoffMismatch { .. })
    ));
    assert!(matches!(
        NormalizedPanel::try_new(cutoff, profile.at(later).unwrap(), cutoff_views.iter(),),
        Err(NormalizedPanelError::ProfileCutoffMismatch { .. })
    ));
}

#[test]
fn future_source_captures_cannot_change_a_past_panel() {
    let initial = statement("alpha", "entity-a", "dataset-a", "$1MM");
    let future = statement_at(
        "alpha",
        "entity-a",
        "dataset-future",
        "$9MM",
        "2026-03-01T00:00:00Z",
    );
    let profile = profile(
        std::slice::from_ref(&initial),
        PanelCollisionPolicies::default(),
    );
    let base_history = VendorFundamentalsHistory::try_new([initial.clone()]).unwrap();
    let extended_history = VendorFundamentalsHistory::try_new([future, initial]).unwrap();
    let cutoff = time("2026-02-01T00:00:00Z");
    let base_views = views(std::slice::from_ref(&base_history), cutoff);
    let extended_views = views(std::slice::from_ref(&extended_history), cutoff);
    let selected = profile.at(cutoff).unwrap();
    assert_eq!(
        NormalizedPanel::try_new(cutoff, selected, base_views.iter()).unwrap(),
        NormalizedPanel::try_new(cutoff, selected, extended_views.iter()).unwrap()
    );
}

#[test]
fn lifecycle_registry_audits_panel_survivorship_causally() {
    let statements = vec![statement("alpha", "entity-a", "dataset-a", "$1MM")];
    let profile = profile(&statements, PanelCollisionPolicies::default());
    let history = VendorFundamentalsHistory::try_new(statements).unwrap();
    let cutoff = time("2026-02-01T00:00:00Z");
    let cutoff_views = views(std::slice::from_ref(&history), cutoff);
    let panel =
        NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), cutoff_views.iter()).unwrap();
    let panel_firm = panel
        .observations()
        .next()
        .unwrap()
        .coordinate()
        .firm()
        .clone();
    let missing_firm = crate::FirmId::new("firm-dropped-bankrupt").unwrap();
    let ev = crate::LifecycleEvidence::try_new("sec-form-25").unwrap();
    let active_2020 = crate::FirmLifecycleState::Active {
        effective_date: crate::CivilDate::new(2020, Month::JANUARY, 1).unwrap(),
    };

    // Clean registry containing only panel_firm -> complete and clean.
    let clean_reg = crate::FirmLifecycleRegistry::try_new([crate::FirmLifecycleRevision::new(
        panel_firm.clone(),
        time("2020-01-02T00:00:00Z"),
        active_2020,
        ev.clone(),
    )])
    .unwrap();
    let clean_audit = clean_reg.audit_panel_survivorship(&panel);
    assert!(clean_audit.is_complete_and_clean());
    assert_eq!(clean_audit.active_present_count(), 1);

    // Adding a post-cutoff bankruptcy revision leaves the historical audit bit-identical.
    let future_reg = crate::FirmLifecycleRegistry::try_new([
        crate::FirmLifecycleRevision::new(
            panel_firm.clone(),
            time("2020-01-02T00:00:00Z"),
            active_2020,
            ev.clone(),
        ),
        crate::FirmLifecycleRevision::new(
            panel_firm.clone(),
            time("2026-09-01T00:00:00Z"),
            crate::FirmLifecycleState::Delisted {
                effective_date: crate::CivilDate::new(2026, Month::AUGUST, 15).unwrap(),
                reason: crate::DelistingReason::BankruptcyLiquidation,
                terminal_recovery_per_share: None,
            },
            ev.clone(),
        ),
    ])
    .unwrap();
    assert_eq!(future_reg.audit_panel_survivorship(&panel), clean_audit);

    // Survivorship omission: missing_firm is Active at cutoff but absent from panel.
    let omitted_reg = crate::FirmLifecycleRegistry::try_new([
        crate::FirmLifecycleRevision::new(
            panel_firm.clone(),
            time("2020-01-02T00:00:00Z"),
            active_2020,
            ev.clone(),
        ),
        crate::FirmLifecycleRevision::new(
            missing_firm.clone(),
            time("2020-01-02T00:00:00Z"),
            active_2020,
            ev.clone(),
        ),
    ])
    .unwrap();
    let omitted_audit = omitted_reg.audit_panel_survivorship(&panel);
    assert!(!omitted_audit.is_complete_and_clean());
    assert_eq!(omitted_audit.active_missing_from_panel(), &[missing_firm]);

    // Stale already-delisted firm still present in panel is flagged.
    let stale_reg = crate::FirmLifecycleRegistry::try_new([
        crate::FirmLifecycleRevision::new(
            panel_firm.clone(),
            time("2020-01-02T00:00:00Z"),
            active_2020,
            ev.clone(),
        ),
        crate::FirmLifecycleRevision::new(
            panel_firm.clone(),
            time("2025-12-01T00:00:00Z"),
            crate::FirmLifecycleState::Delisted {
                effective_date: crate::CivilDate::new(2025, Month::NOVEMBER, 30).unwrap(),
                reason: crate::DelistingReason::MergerAcquisition,
                terminal_recovery_per_share: None,
            },
            ev,
        ),
    ])
    .unwrap();
    let stale_audit = stale_reg.audit_panel_survivorship(&panel);
    assert!(!stale_audit.is_complete_and_clean());
    assert_eq!(
        stale_audit.delisted_present_in_panel(),
        std::slice::from_ref(&panel_firm)
    );

    // Unregistered panel firm is flagged.
    let empty_reg = crate::FirmLifecycleRegistry::try_new([]).unwrap();
    let unreg_audit = empty_reg.audit_panel_survivorship(&panel);
    assert!(!unreg_audit.is_complete_and_clean());
    assert_eq!(unreg_audit.unregistered_in_panel(), &[panel_firm]);
}

#[allow(clippy::too_many_lines)]
fn build_multicurrency_fx_fixture(
    canonical_currency: Currency,
    fx_streams: Vec<crate::FxRateStream>,
) -> (
    crate::FxNormalizationProfile,
    Vec<VendorFundamentalsHistory>,
) {
    let usd_rev = statement("alpha", "entity-us", "dataset-us", "$100MM");
    let eur_rev = statement("alpha", "entity-eu", "dataset-eu-is", "€200MM");

    let cash_metric = VendorMetricId::new("cash").unwrap();
    let fy_period = VendorPeriodId::new("fy-2025").unwrap();
    let eur_cash = VendorStatement::try_new(
        VendorSource::new(
            VendorId::new("alpha").unwrap(),
            VendorEntityKey::new("entity-eu").unwrap(),
            VendorDatasetId::new("dataset-eu-bs").unwrap(),
            time("2026-01-15T00:00:00Z"),
        ),
        VendorMetricSchemaId::new("financial-v1").unwrap(),
        "Balance Sheet",
        VendorPeriodicity::Annual,
        [VendorMetric::primary(
            cash_metric.clone(),
            "Cash",
            "Balance Sheet",
            VendorStatementSection::BalanceSheet(crate::BalanceSheetSection::CurrentAssets),
            VendorValueKind::Amount,
        )
        .unwrap()],
        [VendorPeriod::annual(
            fy_period.clone(),
            crate::CivilDate::new(2025, Month::DECEMBER, 31).unwrap(),
        )],
        [VendorObservation::numeric(
            cash_metric,
            fy_period,
            VendorDecimal::parse(
                "€50MM",
                VendorNumericGrammar::ChiaroV1,
                VendorNumericContext::Lexeme,
            )
            .unwrap(),
        )],
    )
    .unwrap();

    let all_stmts = [usd_rev.clone(), eur_rev.clone(), eur_cash.clone()];
    let mut dispositions = Vec::new();
    let mut times = Vec::new();
    let mut currencies = Vec::new();

    for (idx, stmt) in all_stmts.iter().enumerate() {
        let obs = stmt.bound_observations().next().unwrap();
        let is_stock = idx == 2;
        let (metric_id, stmt_kind, vendor_metric, translation, econ_time, cur) = if is_stock {
            (
                AnalyticalMetricId::new("cash").unwrap(),
                VendorStatementKind::BalanceSheet,
                VendorMetricId::new("cash").unwrap(),
                MonetaryTranslation::InstantClosing,
                EconomicTime::instant(crate::CivilDate::new(2025, Month::DECEMBER, 31).unwrap()),
                Currency::EUR,
            )
        } else {
            (
                AnalyticalMetricId::new("revenue").unwrap(),
                VendorStatementKind::IncomeStatement,
                VendorMetricId::new("revenue").unwrap(),
                MonetaryTranslation::Duration {
                    rate_policy: PeriodRatePolicyId::new("daily-mean").unwrap(),
                },
                economic_time(),
                if idx == 0 {
                    Currency::USD
                } else {
                    Currency::EUR
                },
            )
        };
        if idx != 1 {
            dispositions.push(MetricDispositionEntry::new(
                MetricDispositionKey::new(
                    stmt.source().vendor().clone(),
                    stmt.metric_schema().clone(),
                    stmt_kind,
                    vendor_metric,
                ),
                MetricDisposition::Map(
                    MetricMapping::try_new(
                        metric_id,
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
            ));
        }
        times.push(
            EconomicTimeStream::try_new(
                EconomicTimeCoordinate::for_observation(obs),
                [EconomicTimeRevision::set(
                    time("2026-01-01T00:00:00Z"),
                    EconomicTimeEvidence::new("calendar-policy:2026-01").unwrap(),
                    econ_time,
                )],
            )
            .unwrap(),
        );
        currencies.push(
            CurrencyResolutionStream::try_new(
                CurrencyResolutionCoordinate::for_observation(obs).unwrap(),
                [CurrencyResolutionRevision::resolve(
                    time("2026-01-01T00:00:00Z"),
                    CurrencyResolutionEvidence::new("currency-policy:2026-01").unwrap(),
                    cur,
                    EconomicValidity::unbounded(),
                )],
            )
            .unwrap(),
        );
    }

    let bindings = EntityBindings::try_new([
        EntityBindingStream::try_new(
            VendorId::new("alpha").unwrap(),
            VendorEntityKey::new("entity-us").unwrap(),
            EntityBindingId::new("registry-us").unwrap(),
            [EntityBindingRevision::bind(
                time("2026-01-01T00:00:00Z"),
                EntityBindingEvidence::new("issuer-registry:us").unwrap(),
                FirmId::new("firm-us").unwrap(),
                EconomicValidity::unbounded(),
            )],
        )
        .unwrap(),
        EntityBindingStream::try_new(
            VendorId::new("alpha").unwrap(),
            VendorEntityKey::new("entity-eu").unwrap(),
            EntityBindingId::new("registry-eu").unwrap(),
            [EntityBindingRevision::bind(
                time("2026-01-01T00:00:00Z"),
                EntityBindingEvidence::new("issuer-registry:eu").unwrap(),
                FirmId::new("firm-eu").unwrap(),
                EconomicValidity::unbounded(),
            )],
        )
        .unwrap(),
    ])
    .unwrap();

    let fx_profile = crate::FxNormalizationProfile::try_new(crate::FxNormalizationProfileSpec {
        version: NormalizationProfileVersion::new("fx-profile-v1").unwrap(),
        canonical_currency,
        fx_series: crate::FxSeriesId::new("ecb-daily").unwrap(),
        entity_bindings: bindings,
        metric_dispositions: MetricDispositions::try_new(dispositions).unwrap(),
        economic_times: EconomicTimes::try_new(times).unwrap(),
        currency_resolutions: crate::CurrencyResolutions::try_new(currencies).unwrap(),
        fx_rates: crate::FxRates::try_new(fx_streams).unwrap(),
        collision_policies: PanelCollisionPolicies::default(),
    })
    .unwrap();

    let histories = vec![
        VendorFundamentalsHistory::try_new([usd_rev]).unwrap(),
        VendorFundamentalsHistory::try_new([eur_rev, eur_cash]).unwrap(),
    ];
    (fx_profile, histories)
}

#[test]
#[allow(clippy::too_many_lines)]
fn fx_normalization_profile_translates_stocks_and_flows_causally_and_preserves_provenance() {
    let series = crate::FxSeriesId::new("ecb-daily").unwrap();
    let fx_ev = crate::FxRateEvidence::new("ecb:2026-01").unwrap();
    let start_date = crate::CivilDate::new(2025, Month::JANUARY, 1).unwrap();
    let closing_date = crate::CivilDate::new(2025, Month::DECEMBER, 31).unwrap();
    let eur_usd_instant = crate::FxRateCoordinate::new(
        series.clone(),
        Currency::EUR,
        Currency::USD,
        crate::FxRateBasis::instant_closing(closing_date),
    )
    .unwrap();
    let eur_usd_period = crate::FxRateCoordinate::new(
        series.clone(),
        Currency::EUR,
        Currency::USD,
        crate::FxRateBasis::exact_period(
            start_date,
            closing_date,
            PeriodRatePolicyId::new("daily-mean").unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    let cutoff = time("2026-02-01T00:00:00Z");

    let base_streams = vec![
        crate::FxRateStream::try_new(
            eur_usd_instant.clone(),
            [crate::FxRateRevision::set(
                time("2026-01-02T00:00:00Z"),
                fx_ev.clone(),
                crate::FxRate::new(Decimal::from_str("1.10").unwrap()).unwrap(),
            )],
        )
        .unwrap(),
        crate::FxRateStream::try_new(
            eur_usd_period.clone(),
            [crate::FxRateRevision::set(
                time("2026-01-02T00:00:00Z"),
                fx_ev.clone(),
                crate::FxRate::new(Decimal::from_str("1.08").unwrap()).unwrap(),
            )],
        )
        .unwrap(),
    ];
    let (fx_profile, histories) = build_multicurrency_fx_fixture(Currency::USD, base_streams);

    // Serde round-trip preserves exact FxNormalizationProfile equality.
    let json = serde_json::to_string(&fx_profile).unwrap();
    let roundtrip: crate::FxNormalizationProfile = serde_json::from_str(&json).unwrap();
    assert_eq!(roundtrip, fx_profile);

    let selected_views = views(&histories, cutoff);
    let selected_profile = fx_profile.at(cutoff).unwrap();
    let panel =
        NormalizedPanel::try_new_fx(cutoff, selected_profile, selected_views.iter()).unwrap();
    assert_eq!(panel.canonical_currency(), Currency::USD);
    assert_eq!(panel.observations().count(), 3);

    let obs_by = |firm_name: &str, metric_name: &str| {
        panel
            .observations()
            .find(|o| {
                o.coordinate().firm().as_str() == firm_name
                    && o.coordinate().metric().as_str() == metric_name
            })
            .unwrap()
    };

    // Native USD observation passes identity path without FX provenance.
    let us_rev = obs_by("firm-us", "revenue");
    assert_eq!(
        us_rev.value(),
        Money::new(Decimal::from(100_000_000), Currency::USD)
    );
    assert!(
        us_rev
            .selected_provenance()
            .unwrap()
            .fx_conversion()
            .is_none()
    );

    // EUR income-statement flow translates via exact period-average rate 1.08: 200M * 1.08 = 216M USD.
    let eu_rev = obs_by("firm-eu", "revenue");
    assert_eq!(
        eu_rev.value(),
        Money::new(Decimal::from(216_000_000), Currency::USD)
    );
    let eu_rev_fx = eu_rev
        .selected_provenance()
        .unwrap()
        .fx_conversion()
        .unwrap();
    assert_eq!(eu_rev_fx.coordinate(), &eur_usd_period);
    assert_eq!(
        eu_rev_fx.revision().payload(),
        crate::FxRatePayload::Set {
            rate: crate::FxRate::new(Decimal::from_str("1.08").unwrap()).unwrap(),
        }
    );
    assert_eq!(
        eu_rev_fx.source_amount(),
        Money::new(Decimal::from(200_000_000), Currency::EUR)
    );

    // EUR balance-sheet stock translates via exact instant closing rate 1.10: 50M * 1.10 = 55M USD.
    let eu_cash = obs_by("firm-eu", "cash");
    assert_eq!(
        eu_cash.value(),
        Money::new(Decimal::from(55_000_000), Currency::USD)
    );
    let eu_cash_fx = eu_cash
        .selected_provenance()
        .unwrap()
        .fx_conversion()
        .unwrap();
    assert_eq!(eu_cash_fx.coordinate(), &eur_usd_instant);
    assert_eq!(
        eu_cash_fx.revision().payload(),
        crate::FxRatePayload::Set {
            rate: crate::FxRate::new(Decimal::from_str("1.10").unwrap()).unwrap(),
        }
    );
    assert_eq!(
        eu_cash_fx.source_amount(),
        Money::new(Decimal::from(50_000_000), Currency::EUR)
    );

    // Serialized provenance omits fx_conversion on identity observations and retains it on translated ones.
    let us_prov_json = serde_json::to_value(us_rev.selected_provenance().unwrap()).unwrap();
    assert!(us_prov_json.get("fx_conversion").is_none());
    let eu_prov_json = serde_json::to_value(eu_rev.selected_provenance().unwrap()).unwrap();
    assert!(eu_prov_json.get("fx_conversion").is_some());

    // Profile cutoff mismatch fails closed on try_new_fx.
    let wrong_cutoff = time("2026-02-02T00:00:00Z");
    assert_eq!(
        NormalizedPanel::try_new_fx(wrong_cutoff, selected_profile, selected_views.iter())
            .unwrap_err(),
        NormalizedPanelError::ProfileCutoffMismatch {
            expected: wrong_cutoff,
            actual: cutoff,
        }
    );

    // Causal Leakage Law: post-cutoff FX rate revision leaves BOTH profile_id AND panel bit-identical.
    let future_streams = vec![
        crate::FxRateStream::try_new(
            eur_usd_instant,
            [
                crate::FxRateRevision::set(
                    time("2026-01-02T00:00:00Z"),
                    fx_ev.clone(),
                    crate::FxRate::new(Decimal::from_str("1.10").unwrap()).unwrap(),
                ),
                crate::FxRateRevision::set(
                    time("2026-03-01T00:00:00Z"),
                    fx_ev.clone(),
                    crate::FxRate::new(Decimal::from_str("1.99").unwrap()).unwrap(),
                ),
            ],
        )
        .unwrap(),
        crate::FxRateStream::try_new(
            eur_usd_period,
            [crate::FxRateRevision::set(
                time("2026-01-02T00:00:00Z"),
                fx_ev.clone(),
                crate::FxRate::new(Decimal::from_str("1.08").unwrap()).unwrap(),
            )],
        )
        .unwrap(),
    ];
    let (future_profile, _) = build_multicurrency_fx_fixture(Currency::USD, future_streams);
    let future_selected = future_profile.at(cutoff).unwrap();
    assert_eq!(future_selected.id(), selected_profile.id());
    let future_panel =
        NormalizedPanel::try_new_fx(cutoff, future_selected, selected_views.iter()).unwrap();
    assert_eq!(future_panel, panel);

    // Opposite-direction USD->EUR stream is NEVER inverted for EUR->USD (fail closed MissingCoordinate).
    let usd_eur_period = crate::FxRateCoordinate::new(
        series.clone(),
        Currency::USD,
        Currency::EUR,
        crate::FxRateBasis::exact_period(
            start_date,
            closing_date,
            PeriodRatePolicyId::new("daily-mean").unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    let reverse_only = vec![
        crate::FxRateStream::try_new(
            crate::FxRateCoordinate::new(
                series,
                Currency::USD,
                Currency::EUR,
                crate::FxRateBasis::instant_closing(closing_date),
            )
            .unwrap(),
            [crate::FxRateRevision::set(
                time("2026-01-02T00:00:00Z"),
                fx_ev.clone(),
                crate::FxRate::new(Decimal::from_str("0.90").unwrap()).unwrap(),
            )],
        )
        .unwrap(),
        crate::FxRateStream::try_new(
            usd_eur_period.clone(),
            [crate::FxRateRevision::set(
                time("2026-01-02T00:00:00Z"),
                fx_ev,
                crate::FxRate::new(Decimal::from_str("0.92").unwrap()).unwrap(),
            )],
        )
        .unwrap(),
    ];
    let (reverse_profile, _) = build_multicurrency_fx_fixture(Currency::USD, reverse_only.clone());
    let err = NormalizedPanel::try_new_fx(
        cutoff,
        reverse_profile.at(cutoff).unwrap(),
        selected_views.iter(),
    )
    .unwrap_err();
    assert!(matches!(
        err,
        NormalizedPanelError::Observation { error, .. }
            if matches!(
                error.as_ref(),
                PanelObservationError::FxNormalization(fx_err)
                    if matches!(
                        fx_err.as_ref(),
                        crate::FxNormalizedObservationError::FxRate(
                            crate::FxRateError::MissingCoordinate { .. }
                        )
                    )
            )
    ));

    // Non-USD canonical currency (EUR): native EUR passes identity path, USD translates via USD->EUR.
    let (eur_profile, _) = build_multicurrency_fx_fixture(Currency::EUR, reverse_only);
    let eur_panel = NormalizedPanel::try_new_fx(
        cutoff,
        eur_profile.at(cutoff).unwrap(),
        selected_views.iter(),
    )
    .unwrap();
    assert_eq!(eur_panel.canonical_currency(), Currency::EUR);
    let eur_us_rev = eur_panel
        .observations()
        .find(|o| o.coordinate().firm().as_str() == "firm-us")
        .unwrap();
    assert_eq!(
        eur_us_rev.value(),
        Money::new(Decimal::from(92_000_000), Currency::EUR)
    );
    assert_eq!(
        eur_us_rev
            .selected_provenance()
            .unwrap()
            .fx_conversion()
            .unwrap()
            .coordinate(),
        &usd_eur_period
    );
    let eur_eu_cash = eur_panel
        .observations()
        .find(|o| {
            o.coordinate().firm().as_str() == "firm-eu"
                && o.coordinate().metric().as_str() == "cash"
        })
        .unwrap();
    assert_eq!(
        eur_eu_cash.value(),
        Money::new(Decimal::from(50_000_000), Currency::EUR)
    );
    assert!(
        eur_eu_cash
            .selected_provenance()
            .unwrap()
            .fx_conversion()
            .is_none()
    );
}

fn multicurrency_fx_streams(evidence: &str) -> Vec<crate::FxRateStream> {
    let series = crate::FxSeriesId::new("ecb-daily").unwrap();
    let fx_ev = crate::FxRateEvidence::new(evidence).unwrap();
    let start_date = crate::CivilDate::new(2025, Month::JANUARY, 1).unwrap();
    let closing_date = crate::CivilDate::new(2025, Month::DECEMBER, 31).unwrap();
    let eur_usd_instant = crate::FxRateCoordinate::new(
        series.clone(),
        Currency::EUR,
        Currency::USD,
        crate::FxRateBasis::instant_closing(closing_date),
    )
    .unwrap();
    let eur_usd_period = crate::FxRateCoordinate::new(
        series,
        Currency::EUR,
        Currency::USD,
        crate::FxRateBasis::exact_period(
            start_date,
            closing_date,
            PeriodRatePolicyId::new("daily-mean").unwrap(),
        )
        .unwrap(),
    )
    .unwrap();
    vec![
        crate::FxRateStream::try_new(
            eur_usd_instant,
            [crate::FxRateRevision::set(
                time("2026-01-02T00:00:00Z"),
                fx_ev.clone(),
                crate::FxRate::new(Decimal::from_str("1.10").unwrap()).unwrap(),
            )],
        )
        .unwrap(),
        crate::FxRateStream::try_new(
            eur_usd_period,
            [crate::FxRateRevision::set(
                time("2026-01-02T00:00:00Z"),
                fx_ev,
                crate::FxRate::new(Decimal::from_str("1.08").unwrap()).unwrap(),
            )],
        )
        .unwrap(),
    ]
}

#[allow(dead_code)]
struct PreFxProvenanceLayout {
    source: EconomicTimeCoordinate,
    observed_at: KnowledgeTime,
    period_kind: VendorPeriodKind,
    mapping: MetricMapping,
    economic_time_revision: EconomicTimeRevision,
    entity_binding_id: EntityBindingId,
    entity_binding_revision: EntityBindingRevision,
    currency_coordinate: CurrencyResolutionCoordinate,
    currency_revision: CurrencyResolutionRevision,
}

fn expected_identity_provenance_bytes(prov: &NormalizedObservationProvenance) -> usize {
    mem::size_of::<PreFxProvenanceLayout>()
        + prov.source().retained_bytes()
        + prov.mapping().retained_bytes()
        + prov.economic_time_revision().retained_bytes()
        + prov.entity_binding_id().as_str().len()
        + prov.entity_binding_revision().retained_bytes()
        + prov.currency_coordinate().retained_bytes()
        + prov.currency_revision().retained_bytes()
}

#[test]
fn usd_and_fx_identity_provenance_byte_limits_match_exact_accounting() {
    let cutoff = time("2026-02-01T00:00:00Z");

    // USD-only InitialUsdNormalizationProfile preserves the pre-FX 9-field baseline independently.
    let usd_only_stmt = statement("alpha", "entity-a", "dataset-a", "$100MM");
    let usd_only_profile = profile(
        std::slice::from_ref(&usd_only_stmt),
        PanelCollisionPolicies::default(),
    );
    let usd_only_history = VendorFundamentalsHistory::try_new([usd_only_stmt]).unwrap();
    let usd_only_views = views(std::slice::from_ref(&usd_only_history), cutoff);
    let usd_only_selected = usd_only_profile.at(cutoff).unwrap();
    let usd_only_panel =
        NormalizedPanel::try_new(cutoff, usd_only_selected, usd_only_views.iter()).unwrap();
    let usd_only_prov = usd_only_panel
        .observations()
        .next()
        .unwrap()
        .selected_provenance()
        .unwrap();
    let expected_usd_only_bytes =
        mem::size_of::<NormalizedPanel>() + expected_identity_provenance_bytes(usd_only_prov);
    assert_eq!(
        usd_only_panel.retained_provenance_bytes(),
        expected_usd_only_bytes
    );
    assert!(
        NormalizedPanel::try_new_with_provenance_limit(
            cutoff,
            usd_only_selected,
            usd_only_views.iter(),
            expected_usd_only_bytes,
        )
        .is_ok()
    );
    assert_eq!(
        NormalizedPanel::try_new_with_provenance_limit(
            cutoff,
            usd_only_selected,
            usd_only_views.iter(),
            expected_usd_only_bytes - 1,
        )
        .unwrap_err(),
        NormalizedPanelError::TooManyProvenanceBytes {
            maximum: expected_usd_only_bytes - 1,
        }
    );

    // Identity-only USD candidate on FX profile matches the same pre-FX baseline.
    let (fx_profile, histories) = build_multicurrency_fx_fixture(
        Currency::USD,
        multicurrency_fx_streams("ecb:2026-01-redacted-tag"),
    );
    let selected_profile = fx_profile.at(cutoff).unwrap();
    let us_views = views(&histories[..1], cutoff);
    let us_panel = NormalizedPanel::try_new_fx(cutoff, selected_profile, us_views.iter()).unwrap();
    let us_prov = us_panel
        .observations()
        .next()
        .unwrap()
        .selected_provenance()
        .unwrap();
    let expected_us_bytes =
        mem::size_of::<NormalizedPanel>() + expected_identity_provenance_bytes(us_prov);
    assert_eq!(us_panel.retained_provenance_bytes(), expected_us_bytes);
    assert!(
        NormalizedPanel::try_new_fx_with_provenance_limit(
            cutoff,
            selected_profile,
            us_views.iter(),
            expected_us_bytes,
        )
        .is_ok()
    );
    assert_eq!(
        NormalizedPanel::try_new_fx_with_provenance_limit(
            cutoff,
            selected_profile,
            us_views.iter(),
            expected_us_bytes - 1,
        )
        .unwrap_err(),
        NormalizedPanelError::TooManyProvenanceBytes {
            maximum: expected_us_bytes - 1,
        }
    );
}

#[test]
fn fx_converted_provenance_counts_each_allocation_once_and_redacts_debug() {
    let cutoff = time("2026-02-01T00:00:00Z");
    let (fx_profile, histories) = build_multicurrency_fx_fixture(
        Currency::USD,
        multicurrency_fx_streams("ecb:2026-01-redacted-tag"),
    );
    let selected_profile = fx_profile.at(cutoff).unwrap();
    let eu_views = views(&histories[1..], cutoff);
    let eu_panel = NormalizedPanel::try_new_fx(cutoff, selected_profile, eu_views.iter()).unwrap();
    let fx_pointer_delta =
        mem::size_of::<NormalizedObservationProvenance>() - mem::size_of::<PreFxProvenanceLayout>();
    let expected_eu_bytes = mem::size_of::<NormalizedPanel>()
        + eu_panel
            .observations()
            .map(|obs| {
                let prov = obs.selected_provenance().unwrap();
                let fx = prov.fx_conversion().unwrap();
                expected_identity_provenance_bytes(prov)
                    + fx_pointer_delta
                    + mem::size_of::<NormalizedFxProvenance>()
                    + fx.coordinate().heap_bytes()
                    + fx.revision().heap_bytes()
            })
            .sum::<usize>();
    assert_eq!(eu_panel.retained_provenance_bytes(), expected_eu_bytes);
    for obs in eu_panel.observations() {
        let fx = obs.selected_provenance().unwrap().fx_conversion().unwrap();
        // Each boxed FX allocation is counted once plus coordinate and revision heap strings only.
        assert_eq!(
            fx.retained_bytes(),
            mem::size_of::<NormalizedFxProvenance>()
                + fx.coordinate().heap_bytes()
                + fx.revision().heap_bytes()
        );
        // Debug redacts both source_amount digits and FX evidence text.
        let debug = format!("{fx:?}");
        assert!(!debug.contains("200000000"));
        assert!(!debug.contains("50000000"));
        assert!(!debug.contains("redacted-tag"));
    }
    assert!(
        NormalizedPanel::try_new_fx_with_provenance_limit(
            cutoff,
            selected_profile,
            eu_views.iter(),
            expected_eu_bytes,
        )
        .is_ok()
    );
    assert_eq!(
        NormalizedPanel::try_new_fx_with_provenance_limit(
            cutoff,
            selected_profile,
            eu_views.iter(),
            expected_eu_bytes - 1,
        )
        .unwrap_err(),
        NormalizedPanelError::TooManyProvenanceBytes {
            maximum: expected_eu_bytes - 1,
        }
    );
}

#[test]
#[allow(clippy::too_many_lines)]
fn fx_panel_resolves_mixed_currency_sum_and_precedence_collisions() {
    let usd_stmt = statement("alpha", "entity-a", "dataset-a", "$100MM");
    let eur_stmt = statement("beta", "entity-b", "dataset-b", "€200MM");
    let alpha_src = source(&usd_stmt);
    let beta_src = source(&eur_stmt);
    let cutoff = time("2026-02-01T00:00:00Z");

    let start_date = crate::CivilDate::new(2025, Month::JANUARY, 1).unwrap();
    let closing_date = crate::CivilDate::new(2025, Month::DECEMBER, 31).unwrap();
    let series = crate::FxSeriesId::new("ecb-daily").unwrap();
    let eur_usd_period = crate::FxRateCoordinate::exact_period(
        series.clone(),
        Currency::EUR,
        Currency::USD,
        start_date,
        closing_date,
        PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
    )
    .unwrap();
    let fx_rates = crate::FxRates::try_new([crate::FxRateStream::try_new(
        eur_usd_period.clone(),
        [crate::FxRateRevision::set(
            time("2026-01-02T00:00:00Z"),
            crate::FxRateEvidence::new("ecb:2026-01").unwrap(),
            crate::FxRate::new(Decimal::from_str("1.08").unwrap()).unwrap(),
        )],
    )
    .unwrap()])
    .unwrap();

    let build_profile = |collision_policies: PanelCollisionPolicies| {
        let statements = [usd_stmt.clone(), eur_stmt.clone()];
        let mut bindings = Vec::new();
        let mut dispositions = Vec::new();
        let mut times = Vec::new();
        let mut currencies = Vec::new();
        for (idx, stmt) in statements.iter().enumerate() {
            let obs = stmt.bound_observations().next().unwrap();
            bindings.push(
                EntityBindingStream::try_new(
                    stmt.source().vendor().clone(),
                    stmt.source().entity().clone(),
                    EntityBindingId::new("registry-primary").unwrap(),
                    [EntityBindingRevision::bind(
                        time("2026-01-01T00:00:00Z"),
                        EntityBindingEvidence::new("issuer-registry:2026-01").unwrap(),
                        FirmId::new("firm-a").unwrap(),
                        EconomicValidity::unbounded(),
                    )],
                )
                .unwrap(),
            );
            dispositions.push(MetricDispositionEntry::new(
                MetricDispositionKey::new(
                    stmt.source().vendor().clone(),
                    stmt.metric_schema().clone(),
                    VendorStatementKind::IncomeStatement,
                    VendorMetricId::new("revenue").unwrap(),
                ),
                MetricDisposition::Map(
                    MetricMapping::try_new(
                        AnalyticalMetricId::new("revenue").unwrap(),
                        VendorMetricRole::Primary {
                            value_kind: VendorValueKind::Amount,
                        },
                        MetricMeasurement::Monetary {
                            unit: MonetaryUnitFamily::Amount,
                            translation: MonetaryTranslation::Duration {
                                rate_policy: PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
                            },
                        },
                        AnalyticalPolarity::Preserve,
                    )
                    .unwrap(),
                ),
            ));
            times.push(
                EconomicTimeStream::try_new(
                    EconomicTimeCoordinate::for_observation(obs),
                    [EconomicTimeRevision::set(
                        time("2026-01-01T00:00:00Z"),
                        EconomicTimeEvidence::new("calendar:fy-2025").unwrap(),
                        economic_time(),
                    )],
                )
                .unwrap(),
            );
            let cur = if idx == 0 {
                Currency::USD
            } else {
                Currency::EUR
            };
            currencies.push(
                CurrencyResolutionStream::try_new(
                    CurrencyResolutionCoordinate::for_observation(obs).unwrap(),
                    [CurrencyResolutionRevision::resolve(
                        time("2026-01-01T00:00:00Z"),
                        CurrencyResolutionEvidence::new("currency-registry:2026-01").unwrap(),
                        cur,
                        EconomicValidity::unbounded(),
                    )],
                )
                .unwrap(),
            );
        }
        crate::FxNormalizationProfile::try_new(crate::FxNormalizationProfileSpec {
            version: NormalizationProfileVersion::new("fx-collision-v1").unwrap(),
            canonical_currency: Currency::USD,
            fx_series: series.clone(),
            entity_bindings: EntityBindings::try_new(bindings).unwrap(),
            metric_dispositions: MetricDispositions::try_new(dispositions).unwrap(),
            economic_times: EconomicTimes::try_new(times).unwrap(),
            currency_resolutions: crate::CurrencyResolutions::try_new(currencies).unwrap(),
            fx_rates: fx_rates.clone(),
            collision_policies,
        })
        .unwrap()
    };

    let histories = vec![
        VendorFundamentalsHistory::try_new([usd_stmt.clone()]).unwrap(),
        VendorFundamentalsHistory::try_new([eur_stmt.clone()]).unwrap(),
    ];
    let selected_views = views(&histories, cutoff);

    // Mixed-currency Sum: $100M USD + (€200M * 1.08 = $216M USD) = $316M USD.
    let sum_policies = PanelCollisionPolicies::try_new([PanelCollisionPolicy::sum(
        target(),
        [alpha_src.clone(), beta_src.clone()],
    )
    .unwrap()])
    .unwrap();
    let sum_profile = build_profile(sum_policies);
    let sum_panel = NormalizedPanel::try_new_fx(
        cutoff,
        sum_profile.at(cutoff).unwrap(),
        selected_views.iter(),
    )
    .unwrap();
    let sum_obs = sum_panel.observations().next().unwrap();
    assert_eq!(sum_obs.resolution(), AppliedPanelCollision::Sum);
    assert!(sum_obs.selected_provenance().is_none());
    assert_eq!(
        sum_obs.value(),
        Money::new(Decimal::from(316_000_000), Currency::USD)
    );
    let provs: Vec<_> = sum_obs.provenance().collect();
    assert_eq!(provs.len(), 2);
    assert!(provs[0].fx_conversion().is_none());
    let beta_fx = provs[1].fx_conversion().unwrap();
    assert_eq!(beta_fx.coordinate(), &eur_usd_period);
    assert_eq!(
        beta_fx.source_amount(),
        Money::new(Decimal::from(200_000_000), Currency::EUR)
    );

    // Mixed-currency Precedence preferring USD (alpha): value is $100M USD,
    // losing EUR candidate (beta) still retains FX provenance and redacts its amount in Debug.
    let prefer_usd_policies = PanelCollisionPolicies::try_new([PanelCollisionPolicy::precedence(
        target(),
        [alpha_src.clone(), beta_src.clone()],
    )
    .unwrap()])
    .unwrap();
    let prefer_usd_panel = NormalizedPanel::try_new_fx(
        cutoff,
        build_profile(prefer_usd_policies).at(cutoff).unwrap(),
        selected_views.iter(),
    )
    .unwrap();
    let prefer_usd_obs = prefer_usd_panel.observations().next().unwrap();
    assert_eq!(
        prefer_usd_obs.resolution(),
        AppliedPanelCollision::Precedence
    );
    assert_eq!(
        prefer_usd_obs.value(),
        Money::new(Decimal::from(100_000_000), Currency::USD)
    );
    assert!(
        prefer_usd_obs
            .selected_provenance()
            .unwrap()
            .fx_conversion()
            .is_none()
    );
    let losing_prov = prefer_usd_obs
        .provenance()
        .find(|p| p.source() == &beta_src)
        .unwrap();
    let losing_fx = losing_prov.fx_conversion().unwrap();
    assert_eq!(losing_fx.coordinate(), &eur_usd_period);
    assert!(!format!("{losing_prov:?}").contains("200000000"));

    // Mixed-currency Precedence preferring EUR (beta): value is $216M USD with selected FX provenance.
    let prefer_eur_policies = PanelCollisionPolicies::try_new([PanelCollisionPolicy::precedence(
        target(),
        [beta_src, alpha_src],
    )
    .unwrap()])
    .unwrap();
    let prefer_eur_panel = NormalizedPanel::try_new_fx(
        cutoff,
        build_profile(prefer_eur_policies).at(cutoff).unwrap(),
        selected_views.iter(),
    )
    .unwrap();
    let prefer_eur_obs = prefer_eur_panel.observations().next().unwrap();
    assert_eq!(
        prefer_eur_obs.resolution(),
        AppliedPanelCollision::Precedence
    );
    assert_eq!(
        prefer_eur_obs.value(),
        Money::new(Decimal::from(216_000_000), Currency::USD)
    );
    assert_eq!(
        prefer_eur_obs
            .selected_provenance()
            .unwrap()
            .fx_conversion()
            .unwrap()
            .coordinate(),
        &eur_usd_period
    );
}
