use super::*;

#[test]
fn registry_is_canonical_bounded_and_revalidated() {
    let dollar = stream(
        coordinate(VendorCurrencyMarker::Dollar),
        [revision(
            "2026-01-01T00:00:00Z",
            Currency::USD,
            EconomicValidity::unbounded(),
        )],
    );
    let yen = stream(
        coordinate(VendorCurrencyMarker::Yen),
        [revision(
            "2026-01-01T00:00:00Z",
            Currency::JPY,
            EconomicValidity::unbounded(),
        )],
    );
    let resolutions = CurrencyResolutions::try_new([yen.clone(), dollar.clone()]).unwrap();
    assert_eq!(
        resolutions
            .streams()
            .map(|stream| stream.coordinate().marker())
            .collect::<Vec<_>>(),
        [VendorCurrencyMarker::Dollar, VendorCurrencyMarker::Yen]
    );
    assert!(matches!(
        CurrencyResolutions::try_new([dollar.clone(), dollar]),
        Err(InvalidCurrencyResolutions::DuplicateCoordinate { .. })
    ));
    assert_eq!(
        CurrencyResolutions::try_new_with_limits(
            [yen.clone(), yen.clone()],
            1,
            CurrencyResolutions::MAX_RETAINED_BYTES,
        ),
        Err(InvalidCurrencyResolutions::TooManyStreams { maximum: 1 })
    );
    assert!(matches!(
        CurrencyResolutions::try_new_with_limits([yen], CurrencyResolutions::MAX_STREAMS, 1,),
        Err(InvalidCurrencyResolutions::TooManyBytes { maximum: 1 })
    ));

    let json = serde_json::to_string(&resolutions).unwrap();
    assert_eq!(
        serde_json::from_str::<CurrencyResolutions>(&json).unwrap(),
        resolutions
    );
}

#[test]
fn construction_stops_at_count_and_byte_limits() {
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
    assert!(matches!(
        CurrencyResolutionStream::try_new_with_limit(
            coordinate(VendorCurrencyMarker::Dollar),
            [first.clone(), second],
            CurrencyResolutionStream::MAX_RETAINED_BYTES,
            1,
        ),
        Err(InvalidCurrencyResolutionStream::TooManyRevisions { maximum: 1 })
    ));
    assert!(matches!(
        CurrencyResolutionStream::try_new_with_limit(
            coordinate(VendorCurrencyMarker::Dollar),
            [first],
            1,
            CurrencyResolutionStream::MAX_REVISIONS,
        ),
        Err(InvalidCurrencyResolutionStream::TooManyBytes { maximum: 1 })
    ));

    let consumed = Cell::new(0usize);
    let revisions = (0..=CurrencyResolutionStream::MAX_REVISIONS).map(|_| {
        consumed.set(consumed.get() + 1);
        revision(
            "2026-01-01T00:00:00Z",
            Currency::USD,
            EconomicValidity::unbounded(),
        )
    });
    assert!(matches!(
        CurrencyResolutionStream::try_new(coordinate(VendorCurrencyMarker::Dollar), revisions),
        Err(InvalidCurrencyResolutionStream::TooManyRevisions { .. })
    ));
    assert_eq!(consumed.get(), CurrencyResolutionStream::MAX_REVISIONS + 1);
}

#[test]
fn deserialization_rejects_duplicate_and_oversized_collections() {
    let stream = stream(
        coordinate(VendorCurrencyMarker::Dollar),
        [revision(
            "2026-01-01T00:00:00Z",
            Currency::USD,
            EconomicValidity::unbounded(),
        )],
    );
    let duplicate = serde_json::to_value([stream.clone(), stream.clone()]).unwrap();
    assert!(serde_json::from_value::<CurrencyResolutions>(duplicate).is_err());

    let mut value = serde_json::to_value(stream).unwrap();
    let Value::Array(revisions) = &mut value["revisions"] else {
        panic!("stream revisions must serialize as an array");
    };
    let revision = revisions[0].clone();
    revisions.resize(CurrencyResolutionStream::MAX_REVISIONS + 1, revision);
    assert!(serde_json::from_value::<CurrencyResolutionStream>(value).is_err());
}

#[test]
fn selected_debug_output_excludes_future_stream_state() {
    let dispositions = dispositions(AnalyticalPolarity::Preserve);
    let coordinate = coordinate(VendorCurrencyMarker::Dollar);
    let first = revision(
        "2026-01-01T00:00:00Z",
        Currency::USD,
        EconomicValidity::unbounded(),
    );
    let future = revision(
        "2026-03-01T00:00:00Z",
        Currency::EUR,
        EconomicValidity::unbounded(),
    );
    let initial = stream(coordinate.clone(), [first.clone()]);
    let extended = stream(coordinate.clone(), [future, first]);
    let cutoff = time("2026-02-01T00:00:00Z");

    assert_eq!(
        format!("{:?}", initial.latest_known_at(cutoff)),
        format!("{:?}", extended.latest_known_at(cutoff)),
    );

    let initial = CurrencyResolutions::try_new([initial]).unwrap();
    let extended = CurrencyResolutions::try_new([extended]).unwrap();
    let source = statement_for_marker(VendorCurrencyMarker::Dollar);
    let times = economic_times(
        &source,
        EconomicTime::instant(date(2025, Month::DECEMBER, 31)),
    );
    assert_eq!(
        format!(
            "{:?}",
            initial
                .resolve(timed(&times, &dispositions, &source, cutoff))
                .unwrap()
        ),
        format!(
            "{:?}",
            extended
                .resolve(timed(&times, &dispositions, &source, cutoff))
                .unwrap()
        )
    );
}
