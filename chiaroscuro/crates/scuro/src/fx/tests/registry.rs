use super::*;

#[test]
fn revision_selection_is_causal_canonical_and_withdrawal_safe() {
    let coordinate = coordinate(Currency::USD, Currency::EUR);
    let first = revision("2026-01-01T00:00:00Z", "0.90");
    let corrected = revision("2026-02-01T00:00:00Z", "0.91");
    let selected_stream = stream(coordinate.clone(), [corrected.clone(), first.clone()]);
    assert_eq!(
        selected_stream
            .revisions()
            .map(FxRateRevision::known_at)
            .collect::<Vec<_>>(),
        [first.known_at(), corrected.known_at()]
    );
    assert!(matches!(
        selected_stream.latest_known_at(time("2025-12-31T00:00:00Z")),
        FxRateSelection::Unavailable { .. }
    ));
    let FxRateSelection::Available(selected) =
        selected_stream.latest_known_at(time("2026-01-15T00:00:00Z"))
    else {
        panic!("initial rate must be available");
    };
    assert_eq!(selected.revision(), &first);
    assert!(matches!(
        FxRateStream::try_new(
            coordinate.clone(),
            [
                revision("2026-01-01T00:00:00Z", "0.90"),
                revision("2026-01-01T00:00:00Z", "0.91"),
            ],
        ),
        Err(InvalidFxRateStream::AmbiguousRevision { .. })
    ));
    let rates = FxRates::try_new([stream(
        coordinate.clone(),
        [
            first,
            FxRateRevision::withdraw(time("2026-02-01T00:00:00Z"), evidence("ecb:withdrawal")),
        ],
    )])
    .unwrap();
    assert!(matches!(
        rates.rate_at(&coordinate, time("2026-03-01T00:00:00Z")),
        Err(FxRateError::Withdrawn { .. })
    ));
}

#[test]
fn exact_period_policy_is_part_of_identity() {
    let start = date(2025, Month::JANUARY, 1);
    let end = date(2025, Month::DECEMBER, 31);
    let mean = FxRateCoordinate::exact_period(
        series(),
        Currency::USD,
        Currency::EUR,
        start,
        end,
        PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
    )
    .unwrap();
    let other = FxRateCoordinate::exact_period(
        series(),
        Currency::USD,
        Currency::EUR,
        start,
        end,
        PeriodRatePolicyId::new("month-end-mean-v1").unwrap(),
    )
    .unwrap();
    let rates = FxRates::try_new([stream(
        mean.clone(),
        [revision("2026-01-01T00:00:00Z", "0.90")],
    )])
    .unwrap();
    assert!(rates.rate_at(&mean, time("2026-02-01T00:00:00Z")).is_ok());
    assert!(matches!(
        rates.rate_at(&other, time("2026-02-01T00:00:00Z")),
        Err(FxRateError::MissingCoordinate { .. })
    ));
}

#[test]
fn registry_and_deserialization_are_bounded_and_canonical() {
    let first = stream(
        coordinate(Currency::USD, Currency::EUR),
        [revision("2026-01-01T00:00:00Z", "0.90")],
    );
    assert!(matches!(
        FxRates::try_new([first.clone(), first.clone()]),
        Err(InvalidFxRates::DuplicateCoordinate { .. })
    ));
    assert_eq!(
        FxRates::try_new_with_limits([first.clone()], 0, FxRates::MAX_RETAINED_BYTES),
        Err(InvalidFxRates::TooManyStreams { maximum: 0 })
    );
    assert!(matches!(
        FxRates::try_new_with_limits([first.clone()], FxRates::MAX_STREAMS, 1),
        Err(InvalidFxRates::TooManyBytes { maximum: 1 })
    ));
    assert!(matches!(
        FxRateStream::try_new_with_limits(
            coordinate(Currency::GBP, Currency::USD),
            [revision("2026-01-01T00:00:00Z", "1.25")],
            FxRateStream::MAX_REVISIONS,
            1,
        ),
        Err(InvalidFxRateStream::TooManyBytes { maximum: 1 })
    ));
    assert!(matches!(
        FxRateStream::try_new_with_limits(
            coordinate(Currency::GBP, Currency::USD),
            [revision("2026-01-01T00:00:00Z", "1.25")],
            0,
            FxRateStream::MAX_RETAINED_BYTES,
        ),
        Err(InvalidFxRateStream::TooManyRevisions { maximum: 0 })
    ));
    let rates = FxRates::try_new([first.clone()]).unwrap();
    let encoded = serde_json::to_string(&rates).unwrap();
    assert_eq!(serde_json::from_str::<FxRates>(&encoded).unwrap(), rates);

    let mut value = serde_json::to_value(first).unwrap();
    let Value::Array(revisions) = &mut value["revisions"] else {
        panic!("stream revisions must serialize as an array");
    };
    let revision = revisions[0].clone();
    revisions.resize(FxRateStream::MAX_REVISIONS + 1, revision);
    assert!(serde_json::from_value::<FxRateStream>(value).is_err());
}

#[test]
fn selected_debug_is_cutoff_stable_and_evidence_is_redacted() {
    let coordinate = coordinate(Currency::USD, Currency::EUR);
    let first = revision("2026-01-01T00:00:00Z", "0.90");
    let future = revision("2026-03-01T00:00:00Z", "0.91");
    let cutoff = time("2026-02-01T00:00:00Z");
    let initial = FxRates::try_new([stream(coordinate.clone(), [first.clone()])]).unwrap();
    let extended = FxRates::try_new([stream(coordinate.clone(), [future, first])]).unwrap();
    assert_eq!(
        format!("{:?}", initial.rate_at(&coordinate, cutoff).unwrap()),
        format!("{:?}", extended.rate_at(&coordinate, cutoff).unwrap()),
    );
    let evidence = evidence("provider-secret-record");
    assert!(!format!("{evidence:?}").contains("secret"));
    assert_eq!(FxRateEvidence::new(""), Err(InvalidFxRateEvidence::Empty));
}
