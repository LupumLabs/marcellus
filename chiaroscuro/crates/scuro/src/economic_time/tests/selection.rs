use super::*;

#[test]
fn selection_is_causal_canonical_and_withdrawal_safe() {
    let statement = annual_statement("2026-01-01T00:00:00Z");
    let coordinate = EconomicTimeCoordinate::for_observation(only_observation(&statement));
    let first = revision(
        "2026-01-01T00:00:00Z",
        EconomicTime::duration(
            date(2025, Month::JANUARY, 1),
            date(2025, Month::DECEMBER, 31),
        )
        .unwrap(),
    );
    let corrected = revision(
        "2026-02-01T00:00:00Z",
        EconomicTime::duration(
            date(2025, Month::JANUARY, 2),
            date(2025, Month::DECEMBER, 31),
        )
        .unwrap(),
    );
    let withdrawn = EconomicTimeRevision::withdraw(
        time("2026-03-01T00:00:00Z"),
        evidence("calendar:withdrawal"),
    );
    let stream = stream(
        coordinate.clone(),
        [withdrawn.clone(), corrected.clone(), first.clone()],
    );
    assert_eq!(
        stream
            .revisions()
            .map(EconomicTimeRevision::known_at)
            .collect::<Vec<_>>(),
        [first.known_at(), corrected.known_at(), withdrawn.known_at()]
    );
    assert!(matches!(
        stream.latest_known_at(time("2025-12-31T00:00:00Z")),
        EconomicTimeSelection::Unavailable { .. }
    ));
    let EconomicTimeSelection::Available(selected) =
        stream.latest_known_at(time("2026-02-15T00:00:00Z"))
    else {
        panic!("correction must be selected");
    };
    assert_eq!(selected.coordinate(), &coordinate);
    assert_eq!(selected.revision(), &corrected);

    assert!(matches!(
        EconomicTimeStream::try_new(coordinate, [first, corrected.clone(), corrected]),
        Err(InvalidEconomicTimeStream::AmbiguousRevision { .. })
    ));
}

#[test]
fn resolved_debug_excludes_future_state_and_withdrawal_is_terminal() {
    let statement = annual_statement("2026-01-01T00:00:00Z");
    let dispositions = dispositions(MetricTemporalShape::Duration);
    let coordinate = EconomicTimeCoordinate::for_observation(only_observation(&statement));
    let first = revision(
        "2026-01-01T00:00:00Z",
        EconomicTime::duration(
            date(2025, Month::JANUARY, 1),
            date(2025, Month::DECEMBER, 31),
        )
        .unwrap(),
    );
    let withdrawn = EconomicTimeRevision::withdraw(
        time("2026-03-01T00:00:00Z"),
        evidence("calendar:withdrawal"),
    );
    let initial = EconomicTimes::try_new([stream(coordinate.clone(), [first.clone()])]).unwrap();
    let extended = EconomicTimes::try_new([stream(coordinate, [withdrawn, first])]).unwrap();
    let cutoff = time("2026-02-01T00:00:00Z");

    assert_eq!(
        format!(
            "{:?}",
            initial
                .resolve(mapped(&dispositions, &statement), cutoff)
                .unwrap()
        ),
        format!(
            "{:?}",
            extended
                .resolve(mapped(&dispositions, &statement), cutoff)
                .unwrap()
        ),
    );
    assert!(matches!(
        extended.resolve(
            mapped(&dispositions, &statement),
            time("2026-04-01T00:00:00Z")
        ),
        Err(EconomicTimeResolutionError::Withdrawn { .. })
    ));
}
