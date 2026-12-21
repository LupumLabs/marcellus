use super::*;

#[test]
fn selected_correction_prevents_fallback_to_an_older_payload() {
    let initial = revision(
        "2026-01-01T00:00:00Z",
        "firm-a",
        EconomicValidity::unbounded(),
    );
    let narrowed = revision(
        "2026-02-01T00:00:00Z",
        "firm-a",
        EconomicValidity::starting_at(date(2020, Month::JANUARY, 1)),
    );
    let withdrawn = EntityBindingRevision::withdraw(
        time("2026-03-01T00:00:00Z"),
        evidence("registry:withdrawal"),
    );
    let bindings =
        EntityBindings::try_new([stream("primary", [initial, narrowed, withdrawn])]).unwrap();
    let before_validity = TimeFixture::new(EconomicTime::instant(date(2019, Month::DECEMBER, 31)));
    let after_withdrawal = TimeFixture::new(EconomicTime::instant(date(2021, Month::JANUARY, 1)));

    assert!(matches!(
        bindings.resolve(before_validity.resolved_time(time("2026-02-15T00:00:00Z"))),
        Err(EntityBindingResolutionError::Missing)
    ));
    assert!(matches!(
        bindings.resolve(after_withdrawal.resolved_time(time("2026-03-15T00:00:00Z"))),
        Err(EntityBindingResolutionError::Missing)
    ));
}

#[test]
fn selected_debug_output_excludes_future_stream_state() {
    let first = revision(
        "2026-01-01T00:00:00Z",
        "firm-a",
        EconomicValidity::unbounded(),
    );
    let future = revision(
        "2026-03-01T00:00:00Z",
        "firm-b",
        EconomicValidity::unbounded(),
    );
    let initial_stream = stream("primary", [first.clone()]);
    let extended_stream = stream("primary", [future, first]);
    let cutoff = time("2026-02-01T00:00:00Z");

    assert_eq!(
        format!("{:?}", initial_stream.latest_known_at(cutoff)),
        format!("{:?}", extended_stream.latest_known_at(cutoff)),
    );

    let source = TimeFixture::new(EconomicTime::instant(date(2020, Month::JANUARY, 1)));
    let initial = EntityBindings::try_new([initial_stream]).unwrap();
    let extended = EntityBindings::try_new([extended_stream]).unwrap();
    assert_eq!(
        format!(
            "{:?}",
            initial.resolve(source.resolved_time(cutoff)).unwrap()
        ),
        format!(
            "{:?}",
            extended.resolve(source.resolved_time(cutoff)).unwrap()
        ),
    );
}

#[test]
fn resolution_requires_one_stream_and_whole_period_containment() {
    let validity =
        EconomicValidity::between(date(2020, Month::JANUARY, 1), date(2021, Month::JANUARY, 1))
            .unwrap();
    let bindings = EntityBindings::try_new([stream(
        "primary",
        [revision("2026-01-01T00:00:00Z", "firm-a", validity)],
    )])
    .unwrap();
    let cutoff = time("2026-02-01T00:00:00Z");
    let contained = TimeFixture::new(
        EconomicTime::duration(
            date(2020, Month::JANUARY, 1),
            date(2020, Month::DECEMBER, 31),
        )
        .unwrap(),
    );

    let resolved = bindings.resolve(contained.resolved_time(cutoff)).unwrap();
    assert_eq!(resolved.firm().as_str(), "firm-a");
    assert_eq!(resolved.validity(), validity);
    assert_eq!(resolved.as_of(), cutoff);
    assert_eq!(resolved.vendor().as_str(), "chiaro");
    assert_eq!(resolved.entity().as_str(), "vendor-entity-1");
    assert_eq!(resolved.id().as_str(), "primary");
    assert_eq!(
        resolved.resolved_time().time(),
        EconomicTime::duration(
            date(2020, Month::JANUARY, 1),
            date(2020, Month::DECEMBER, 31),
        )
        .unwrap()
    );
    let outside = TimeFixture::new(
        EconomicTime::duration(date(2020, Month::JANUARY, 1), date(2021, Month::JANUARY, 1))
            .unwrap(),
    );
    assert!(matches!(
        bindings.resolve(outside.resolved_time(cutoff)),
        Err(EntityBindingResolutionError::Missing)
    ));
}

#[test]
fn overlapping_streams_fail_even_when_they_name_the_same_firm() {
    let validity = EconomicValidity::unbounded();
    let bindings = EntityBindings::try_new([
        stream(
            "secondary",
            [revision("2026-01-02T00:00:00Z", "firm-a", validity)],
        ),
        stream(
            "primary",
            [revision("2026-01-01T00:00:00Z", "firm-a", validity)],
        ),
    ])
    .unwrap();
    let source = TimeFixture::new(EconomicTime::instant(date(2020, Month::JANUARY, 1)));

    assert!(matches!(
        bindings.resolve(source.resolved_time(time("2026-02-01T00:00:00Z"))),
        Err(EntityBindingResolutionError::Conflicting { first, second })
            if first.as_str() == "primary" && second.as_str() == "secondary"
    ));
}
