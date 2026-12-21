use super::*;

#[test]
fn registries_are_bounded_canonical_and_revalidated() {
    let statement = annual_statement("2026-01-01T00:00:00Z");
    let coordinate = EconomicTimeCoordinate::for_observation(only_observation(&statement));
    let initial_revision = revision(
        "2026-01-01T00:00:00Z",
        EconomicTime::instant(date(2025, Month::DECEMBER, 31)),
    );
    let initial_stream = stream(coordinate, [initial_revision]);
    assert_eq!(
        EconomicTimes::try_new([initial_stream.clone(), initial_stream.clone()]),
        Err(InvalidEconomicTimes::DuplicateCoordinate {
            coordinate: initial_stream.coordinate().clone()
        })
    );
    assert_eq!(
        EconomicTimes::try_new_with_limits([initial_stream.clone()], EconomicTimes::MAX_STREAMS, 1,),
        Err(InvalidEconomicTimes::TooManyBytes { maximum: 1 })
    );
    let json = serde_json::to_string(&EconomicTimes::try_new([initial_stream]).unwrap()).unwrap();
    assert!(!json.contains("retained_bytes"));
    let decoded: EconomicTimes = serde_json::from_str(&json).unwrap();
    assert_eq!(decoded.streams().count(), 1);

    let consumed = Cell::new(0usize);
    let revisions = (0..=EconomicTimeStream::MAX_REVISIONS).map(|_| {
        consumed.set(consumed.get() + 1);
        revision(
            "2026-01-01T00:00:00Z",
            EconomicTime::instant(date(2025, Month::DECEMBER, 31)),
        )
    });
    assert!(matches!(
        EconomicTimeStream::try_new_with_limits(
            EconomicTimeCoordinate::for_observation(only_observation(&statement)),
            revisions,
            EconomicTimeStream::MAX_REVISIONS,
            EconomicTimeStream::MAX_RETAINED_BYTES,
        ),
        Err(InvalidEconomicTimeStream::TooManyRevisions { .. })
    ));
    assert_eq!(consumed.get(), EconomicTimeStream::MAX_REVISIONS + 1);

    let mut oversized = serde_json::to_value(stream(
        EconomicTimeCoordinate::for_observation(only_observation(&statement)),
        [revision(
            "2026-01-01T00:00:00Z",
            EconomicTime::instant(date(2025, Month::DECEMBER, 31)),
        )],
    ))
    .unwrap();
    let Value::Array(revisions) = &mut oversized["revisions"] else {
        panic!("revisions must serialize as an array");
    };
    let value = revisions[0].clone();
    revisions.resize(EconomicTimeStream::MAX_REVISIONS + 1, value);
    assert!(serde_json::from_value::<EconomicTimeStream>(oversized).is_err());
}
