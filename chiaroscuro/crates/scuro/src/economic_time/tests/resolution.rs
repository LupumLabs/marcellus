use super::*;

#[test]
fn resolution_binds_mapping_source_time_and_evidence() {
    let statement = annual_statement("2026-01-01T00:00:00Z");
    let dispositions = dispositions(MetricTemporalShape::Duration);
    let exact = EconomicTime::duration(
        date(2025, Month::JANUARY, 1),
        date(2025, Month::DECEMBER, 31),
    )
    .unwrap();
    let revision = revision("2026-01-15T00:00:00Z", exact);
    let times = EconomicTimes::try_new([stream(
        EconomicTimeCoordinate::for_observation(only_observation(&statement)),
        [revision.clone()],
    )])
    .unwrap();
    let resolved = times
        .resolve(
            mapped(&dispositions, &statement),
            time("2026-02-01T00:00:00Z"),
        )
        .unwrap();

    assert_eq!(resolved.time(), exact);
    assert_eq!(resolved.revision(), &revision);
    assert_eq!(resolved.as_of(), time("2026-02-01T00:00:00Z"));
    let monetary = resolved.into_monetary().unwrap();
    assert_eq!(monetary.resolved_time().time(), exact);
    assert_eq!(monetary.monetary().decimal().raw_value(), "$1.25MM");
    assert_eq!(
        monetary.monetary().display_scale(),
        VendorCurrencyScale::Millions
    );
    assert!(!format!("{monetary:?}").contains("1.25"));
}

#[test]
fn resolution_rejects_shape_end_cutoff_and_missing_coordinate() {
    let statement = annual_statement("2026-03-01T00:00:00Z");
    let coordinate = EconomicTimeCoordinate::for_observation(only_observation(&statement));
    let wrong_end = EconomicTime::duration(
        date(2025, Month::JANUARY, 1),
        date(2025, Month::DECEMBER, 30),
    )
    .unwrap();
    let times = EconomicTimes::try_new([stream(
        coordinate,
        [revision("2026-01-01T00:00:00Z", wrong_end)],
    )])
    .unwrap();
    let duration = dispositions(MetricTemporalShape::Duration);
    assert!(matches!(
        times.resolve(mapped(&duration, &statement), time("2026-02-01T00:00:00Z")),
        Err(EconomicTimeResolutionError::SourceAfterCutoff { .. })
    ));
    assert!(matches!(
        times.resolve(mapped(&duration, &statement), time("2026-04-01T00:00:00Z")),
        Err(EconomicTimeResolutionError::PeriodEndMismatch { .. })
    ));

    let instant = dispositions(MetricTemporalShape::Instant);
    assert!(matches!(
        times.resolve(mapped(&instant, &statement), time("2026-04-01T00:00:00Z")),
        Err(EconomicTimeResolutionError::TemporalShapeMismatch { .. })
    ));

    let another = annual_statement("2026-01-01T00:00:00Z");
    let missing = EconomicTimes::try_new([stream(
        EconomicTimeCoordinate::for_observation(only_observation(&another)),
        [revision(
            "2026-01-01T00:00:00Z",
            EconomicTime::duration(
                date(2025, Month::JANUARY, 1),
                date(2025, Month::DECEMBER, 31),
            )
            .unwrap(),
        )],
    )])
    .unwrap();
    let changed_dataset = VendorStatement::try_new(
        VendorSource::new(
            VendorId::new("chiaro").unwrap(),
            VendorEntityKey::new("vendor-entity-1").unwrap(),
            VendorDatasetId::new("another-dataset").unwrap(),
            time("2026-01-01T00:00:00Z"),
        ),
        another.metric_schema().clone(),
        "Income Statement",
        VendorPeriodicity::Annual,
        another.metrics().cloned(),
        another.periods().cloned(),
        another.observations().cloned(),
    )
    .unwrap();
    assert!(matches!(
        missing.resolve(
            mapped(&duration, &changed_dataset),
            time("2026-02-01T00:00:00Z")
        ),
        Err(EconomicTimeResolutionError::MissingCoordinate { .. })
    ));
}

#[test]
fn ltm_requires_and_accepts_an_explicit_full_interval() {
    let statement = ltm_statement();
    let dispositions = dispositions(MetricTemporalShape::Duration);
    let exact = EconomicTime::duration(
        date(2025, Month::JANUARY, 1),
        date(2025, Month::DECEMBER, 31),
    )
    .unwrap();
    let times = EconomicTimes::try_new([stream(
        EconomicTimeCoordinate::for_observation(ltm_observation(&statement)),
        [revision("2026-01-01T00:00:00Z", exact)],
    )])
    .unwrap();
    let ObservationDisposition::Mapped(mapped) = dispositions
        .disposition_for(ltm_observation(&statement))
        .unwrap()
    else {
        panic!("test disposition must map");
    };
    assert_eq!(
        times
            .resolve(mapped, time("2026-02-01T00:00:00Z"))
            .unwrap()
            .time(),
        exact
    );
}
