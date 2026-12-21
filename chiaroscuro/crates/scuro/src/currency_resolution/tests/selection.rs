use super::*;

#[test]
fn stream_selection_is_causal_canonical_and_revalidated() {
    let first = revision(
        "2026-01-01T00:00:00Z",
        Currency::USD,
        EconomicValidity::unbounded(),
    );
    let second = revision(
        "2026-02-01T00:00:00Z",
        Currency::EUR,
        EconomicValidity::unbounded(),
    );
    let stream = stream(
        coordinate(VendorCurrencyMarker::Dollar),
        [second.clone(), first.clone()],
    );

    assert_eq!(
        stream
            .revisions()
            .map(CurrencyResolutionRevision::known_at)
            .collect::<Vec<_>>(),
        [first.known_at(), second.known_at()]
    );
    assert!(matches!(
        stream.latest_known_at(time("2025-12-31T23:59:59Z")),
        CurrencyResolutionSelection::Unavailable { .. }
    ));
    let CurrencyResolutionSelection::Available(selected) =
        stream.latest_known_at(time("2026-01-15T00:00:00Z"))
    else {
        panic!("first revision must be available");
    };
    assert_eq!(selected.revision(), &first);
    assert_eq!(selected.coordinate(), stream.coordinate());

    let json = serde_json::to_string(&stream).unwrap();
    assert!(!json.contains("retained_bytes"));
    assert_eq!(
        serde_json::from_str::<CurrencyResolutionStream>(&json).unwrap(),
        stream
    );
}

#[test]
fn equal_time_revisions_are_ambiguous() {
    let first = revision(
        "2026-01-01T00:00:00Z",
        Currency::USD,
        EconomicValidity::unbounded(),
    );
    let second = revision(
        "2026-01-01T00:00:00Z",
        Currency::EUR,
        EconomicValidity::unbounded(),
    );

    assert!(matches!(
        CurrencyResolutionStream::try_new(
            coordinate(VendorCurrencyMarker::Dollar),
            [first, second]
        ),
        Err(InvalidCurrencyResolutionStream::AmbiguousRevision { .. })
    ));
}

#[test]
fn correction_and_withdrawal_never_revive_older_payloads() {
    let dispositions = dispositions(AnalyticalPolarity::Preserve);
    let initial = revision(
        "2026-01-01T00:00:00Z",
        Currency::USD,
        EconomicValidity::unbounded(),
    );
    let narrowed = revision(
        "2026-02-01T00:00:00Z",
        Currency::USD,
        EconomicValidity::starting_at(date(2026, Month::JANUARY, 1)),
    );
    let withdrawn = CurrencyResolutionRevision::withdraw(
        time("2026-03-01T00:00:00Z"),
        evidence("currency-registry:withdrawal"),
    );
    let coordinate = coordinate(VendorCurrencyMarker::Dollar);
    let source = statement_for_marker(VendorCurrencyMarker::Dollar);
    let times = economic_times(
        &source,
        EconomicTime::instant(date(2025, Month::DECEMBER, 31)),
    );
    let resolutions =
        CurrencyResolutions::try_new([stream(coordinate.clone(), [initial, narrowed, withdrawn])])
            .unwrap();

    assert!(matches!(
        resolutions.resolve(timed(
            &times,
            &dispositions,
            &source,
            time("2026-02-15T00:00:00Z"),
        )),
        Err(CurrencyResolutionError::OutsideValidity { .. })
    ));
    assert!(matches!(
        resolutions.resolve(timed(
            &times,
            &dispositions,
            &source,
            time("2026-03-15T00:00:00Z"),
        )),
        Err(CurrencyResolutionError::Withdrawn { .. })
    ));
}
