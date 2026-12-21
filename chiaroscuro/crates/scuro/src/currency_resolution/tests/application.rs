use super::*;

#[test]
fn lookup_requires_the_complete_source_coordinate() {
    let dispositions = dispositions(AnalyticalPolarity::Preserve);
    let dollar = coordinate(VendorCurrencyMarker::Dollar);
    let resolutions = CurrencyResolutions::try_new([stream(
        dollar.clone(),
        [revision(
            "2026-01-01T00:00:00Z",
            Currency::USD,
            EconomicValidity::unbounded(),
        )],
    )])
    .unwrap();
    let dollar_source = statement_for_marker(VendorCurrencyMarker::Dollar);
    let times = economic_times(
        &dollar_source,
        EconomicTime::instant(date(2025, Month::DECEMBER, 31)),
    );
    let resolved = resolutions
        .resolve(timed(
            &times,
            &dispositions,
            &dollar_source,
            time("2026-02-01T00:00:00Z"),
        ))
        .unwrap();
    assert_eq!(resolved.currency(), Currency::USD);
    assert_eq!(resolved.coordinate(), &dollar);

    let non_currency_source = statement(numeric_observation("1"));
    let ObservationDisposition::Mapped(non_currency) = dispositions
        .disposition_for(only_observation(&non_currency_source))
        .unwrap()
    else {
        panic!("test disposition must map");
    };
    assert!(matches!(
        non_currency.into_monetary(),
        Err(crate::MappedMonetaryObservationError::NonCurrencyUnit { .. })
    ));

    let yen = coordinate(VendorCurrencyMarker::Yen);
    let yen_source = statement_for_marker(VendorCurrencyMarker::Yen);
    let yen_times = economic_times(
        &yen_source,
        EconomicTime::instant(date(2025, Month::DECEMBER, 31)),
    );
    assert_eq!(
        resolutions
            .resolve(timed(
                &yen_times,
                &dispositions,
                &yen_source,
                time("2026-02-01T00:00:00Z"),
            ))
            .unwrap_err(),
        CurrencyResolutionError::MissingCoordinate { coordinate: yen }
    );
}

#[test]
fn resolved_currency_applies_display_scale_then_polarity_and_retains_evidence() {
    let dispositions = dispositions(AnalyticalPolarity::Negate);
    let source = statement(numeric_observation("$12.50MM"));
    let coordinate =
        CurrencyResolutionCoordinate::for_observation(only_observation(&source)).unwrap();
    let resolution = revision(
        "2026-01-01T00:00:00Z",
        Currency::USD,
        EconomicValidity::unbounded(),
    );
    let resolutions =
        CurrencyResolutions::try_new([stream(coordinate, [resolution.clone()])]).unwrap();
    let times = economic_times(
        &source,
        EconomicTime::instant(date(2025, Month::DECEMBER, 31)),
    );
    let resolved = resolutions
        .resolve(timed(
            &times,
            &dispositions,
            &source,
            time("2026-02-01T00:00:00Z"),
        ))
        .unwrap();

    assert_eq!(resolved.decimal().raw_value(), "$12.50MM");
    assert_eq!(resolved.display_scale(), VendorCurrencyScale::Millions);
    assert_eq!(
        resolved.mapped_observation().mapping().polarity(),
        AnalyticalPolarity::Negate
    );
    let amount = resolved.normalize_source_amount().unwrap();
    assert_eq!(
        amount.money(),
        Money::new(
            Decimal::from_str_exact("-12500000.00").unwrap(),
            Currency::USD
        )
    );
    assert_eq!(amount.resolution().revision(), &resolution);
    assert_eq!(amount.display_scale(), VendorCurrencyScale::Millions);
    assert!(!format!("{amount:?}").contains("12.50"));
}

#[test]
fn display_scale_overflow_is_typed() {
    let dispositions = dispositions(AnalyticalPolarity::Preserve);
    let raw = format!("${}B", Decimal::MAX);
    let source = statement(numeric_observation(&raw));
    let coordinate =
        CurrencyResolutionCoordinate::for_observation(only_observation(&source)).unwrap();
    let resolutions = CurrencyResolutions::try_new([stream(
        coordinate,
        [revision(
            "2026-01-01T00:00:00Z",
            Currency::USD,
            EconomicValidity::unbounded(),
        )],
    )])
    .unwrap();
    let times = economic_times(
        &source,
        EconomicTime::instant(date(2025, Month::DECEMBER, 31)),
    );
    let resolved = resolutions
        .resolve(timed(
            &times,
            &dispositions,
            &source,
            time("2026-02-01T00:00:00Z"),
        ))
        .unwrap();

    assert_eq!(
        resolved.normalize_source_amount().unwrap_err(),
        CurrencyScaleError::Overflow {
            currency: Currency::USD,
            scale: VendorCurrencyScale::Billions,
        }
    );
}

#[test]
fn whole_period_validity_is_checked_against_selected_time() {
    let dispositions = duration_dispositions(AnalyticalPolarity::Preserve);
    let validity =
        EconomicValidity::between(date(2025, Month::JANUARY, 1), date(2026, Month::JANUARY, 1))
            .unwrap();
    let coordinate = coordinate(VendorCurrencyMarker::Dollar);
    let resolutions = CurrencyResolutions::try_new([stream(
        coordinate.clone(),
        [revision("2026-02-01T00:00:00Z", Currency::USD, validity)],
    )])
    .unwrap();
    let source = statement_for_marker(VendorCurrencyMarker::Dollar);
    let cutoff = time("2026-03-01T00:00:00Z");
    let contained_times = economic_times(
        &source,
        EconomicTime::duration(
            date(2025, Month::JANUARY, 1),
            date(2025, Month::DECEMBER, 31),
        )
        .unwrap(),
    );

    assert!(
        resolutions
            .resolve(timed(&contained_times, &dispositions, &source, cutoff))
            .is_ok()
    );
    let outside_times = economic_times(
        &source,
        EconomicTime::duration(
            date(2024, Month::JANUARY, 1),
            date(2025, Month::DECEMBER, 31),
        )
        .unwrap(),
    );
    assert!(matches!(
        resolutions.resolve(timed(&outside_times, &dispositions, &source, cutoff)),
        Err(CurrencyResolutionError::OutsideValidity { .. })
    ));
}
