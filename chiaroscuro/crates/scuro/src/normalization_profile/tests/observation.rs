use super::*;

#[test]
fn selected_profile_resolves_one_evidence_bound_usd_observation() {
    let (profile, statement) = fixture(
        "chiaro-usd-v1",
        Currency::USD,
        [binding_revision("2026-01-01T00:00:00Z", "firm-a")],
        false,
        false,
    );
    let selected = profile.at(time("2026-02-01T00:00:00Z")).unwrap();
    let ProfileObservationDisposition::Mapped(mapped) = selected
        .disposition_for(only_observation(&statement))
        .unwrap()
    else {
        panic!("fixture metric must map");
    };
    let resolved = mapped.resolve_usd().unwrap();
    assert_eq!(resolved.profile_id(), selected.id());
    assert_eq!(resolved.as_of(), selected.as_of());
    assert_eq!(resolved.binding().firm().as_str(), "firm-a");
    assert_eq!(
        resolved.binding().resolved_time().time(),
        EconomicTime::duration(
            date(2025, Month::JANUARY, 1),
            date(2025, Month::DECEMBER, 31),
        )
        .unwrap()
    );
    assert_eq!(resolved.amount().money().currency(), Currency::USD);
    assert_eq!(
        resolved.amount().money().amount(),
        Decimal::from_str("1250000.00").unwrap()
    );
    assert!(!format!("{resolved:?}").contains("1.25"));
}

#[test]
fn exclusions_and_non_usd_sources_fail_closed() {
    let revision = binding_revision("2026-01-01T00:00:00Z", "firm-a");
    let (excluded_profile, excluded_statement) = fixture(
        "chiaro-usd-v1",
        Currency::USD,
        [revision.clone()],
        true,
        false,
    );
    let selected = excluded_profile.at(time("2026-02-01T00:00:00Z")).unwrap();
    let ProfileObservationDisposition::Excluded(excluded) = selected
        .disposition_for(only_observation(&excluded_statement))
        .unwrap()
    else {
        panic!("fixture metric must be excluded");
    };
    assert_eq!(excluded.profile_id(), selected.id());
    assert_eq!(
        excluded.excluded().reason(),
        &MetricExclusionReason::NotInCanonicalVocabulary
    );
    let future_statement = statement_at("2026-03-01T00:00:00Z");
    assert_eq!(
        selected
            .disposition_for(only_observation(&future_statement))
            .unwrap_err(),
        NormalizationProfileDispositionError::SourceAfterCutoff {
            observed_at: time("2026-03-01T00:00:00Z"),
            as_of: time("2026-02-01T00:00:00Z"),
        }
    );

    let (eur_profile, eur_statement) =
        fixture("chiaro-usd-v1", Currency::EUR, [revision], false, false);
    let ProfileObservationDisposition::Mapped(mapped) = eur_profile
        .at(time("2026-02-01T00:00:00Z"))
        .unwrap()
        .disposition_for(only_observation(&eur_statement))
        .unwrap()
    else {
        panic!("fixture metric must map");
    };
    assert_eq!(
        mapped.resolve_usd().unwrap_err(),
        InitialUsdObservationError::CurrencyPolicy(UsdOnlyCurrencyError::FxUnavailable {
            source_currency: Currency::EUR,
        })
    );
}
