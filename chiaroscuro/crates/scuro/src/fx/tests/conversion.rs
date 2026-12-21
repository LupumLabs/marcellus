use super::*;

#[test]
fn identity_conversion_preserves_amount_without_fx_evidence() {
    let statement = source_statement("$125.2300");
    let resolutions = currency_resolutions(&statement, Currency::USD);
    let dispositions = metric_dispositions(AnalyticalPolarity::Preserve);
    let times = economic_times(&statement);
    let source = resolved_source(&resolutions, &times, &dispositions, &statement);
    let CurrencyConversion::Identity(identity) = CurrencyConversion::new(source, Currency::USD)
    else {
        panic!("same-currency conversion must be identity");
    };
    assert_eq!(identity.money(), source.money());
    assert_eq!(identity.resolution().decimal().raw_value(), "$125.2300");
    assert_eq!(
        identity.resolution().revision(),
        source.resolution().revision()
    );
}

#[test]
fn usd_only_policy_admits_identity_and_fails_non_usd_closed() {
    let policy = UsdOnlyCurrencyPolicy::default();
    assert_eq!(policy, UsdOnlyCurrencyPolicy::new());
    assert_eq!(policy.canonical_currency(), Currency::USD);

    let statement = source_statement("$125.2300");
    let dispositions = metric_dispositions(AnalyticalPolarity::Preserve);
    let times = economic_times(&statement);
    let usd_resolutions = currency_resolutions(&statement, Currency::USD);
    let usd = policy
        .normalize(resolved_source(
            &usd_resolutions,
            &times,
            &dispositions,
            &statement,
        ))
        .unwrap();
    assert_eq!(usd.money().currency(), Currency::USD);
    assert_eq!(
        usd.money().amount(),
        Decimal::from_str_exact("125.2300").unwrap()
    );
    assert_eq!(
        usd.source().resolution().revision(),
        usd_resolutions
            .streams()
            .next()
            .unwrap()
            .revisions()
            .next()
            .unwrap()
    );
    assert!(!format!("{usd:?}").contains("125.2300"));

    let eur_resolutions = currency_resolutions(&statement, Currency::EUR);
    let rejected = policy
        .normalize(resolved_source(
            &eur_resolutions,
            &times,
            &dispositions,
            &statement,
        ))
        .unwrap_err();
    assert_eq!(
        rejected,
        UsdOnlyCurrencyError::FxUnavailable {
            source_currency: Currency::EUR,
        }
    );
}

#[test]
fn required_conversion_derives_direction_and_retains_selected_evidence() {
    let statement = source_statement("$125.25");
    let resolutions = currency_resolutions(&statement, Currency::USD);
    let dispositions = metric_dispositions(AnalyticalPolarity::Preserve);
    let times = economic_times(&statement);
    let source = resolved_source(&resolutions, &times, &dispositions, &statement);
    let CurrencyConversion::RequiresRate(required) = CurrencyConversion::new(source, Currency::EUR)
    else {
        panic!("cross-currency conversion must require a rate");
    };
    let coordinate = required.coordinate(series());
    assert_eq!(coordinate.source(), Currency::USD);
    assert_eq!(coordinate.target(), Currency::EUR);
    assert_eq!(
        coordinate.basis().exact_period_dates(),
        Some((
            date(2025, Month::JANUARY, 1),
            date(2025, Month::DECEMBER, 31)
        ))
    );
    assert_eq!(
        coordinate
            .basis()
            .rate_policy()
            .map(PeriodRatePolicyId::as_str),
        Some("daily-mean-v1")
    );
    let rates = FxRates::try_new([stream(
        coordinate.clone(),
        [revision("2026-01-01T00:00:00Z", "0.8")],
    )])
    .unwrap();
    let selected = rates
        .rate_at(&coordinate, time("2026-02-01T00:00:00Z"))
        .unwrap();
    let applied = required.apply(selected).unwrap();
    assert_eq!(applied.source().money(), source.money());
    assert_eq!(
        applied.source().resolution().revision(),
        source.resolution().revision()
    );
    assert_eq!(
        applied.target(),
        Money::new(Decimal::from_str_exact("100.200").unwrap(), Currency::EUR)
    );
    assert_eq!(
        applied.selected_rate().revision().known_at(),
        time("2026-01-01T00:00:00Z")
    );
}

#[test]
fn selected_rate_must_match_the_required_direction() {
    let statement = source_statement("$1");
    let resolutions = currency_resolutions(&statement, Currency::USD);
    let dispositions = metric_dispositions(AnalyticalPolarity::Preserve);
    let times = economic_times(&statement);
    let source = resolved_source(&resolutions, &times, &dispositions, &statement);
    let CurrencyConversion::RequiresRate(required) = CurrencyConversion::new(source, Currency::EUR)
    else {
        panic!("cross-currency conversion must require a rate");
    };
    let wrong = coordinate(Currency::EUR, Currency::USD);
    let rates = FxRates::try_new([stream(
        wrong.clone(),
        [revision("2026-01-01T00:00:00Z", "1.1")],
    )])
    .unwrap();
    let selected = rates.rate_at(&wrong, time("2026-02-01T00:00:00Z")).unwrap();
    assert_eq!(
        required.apply(selected).unwrap_err(),
        FxConversionError::RateDirectionMismatch {
            expected_source: Currency::USD,
            expected_target: Currency::EUR,
            actual_source: Currency::EUR,
            actual_target: Currency::USD,
        }
    );
}

#[test]
fn selected_rate_must_match_the_derived_period_policy() {
    let statement = source_statement("$1");
    let resolutions = currency_resolutions(&statement, Currency::USD);
    let dispositions = metric_dispositions(AnalyticalPolarity::Preserve);
    let times = economic_times(&statement);
    let source = resolved_source(&resolutions, &times, &dispositions, &statement);
    let CurrencyConversion::RequiresRate(required) = CurrencyConversion::new(source, Currency::EUR)
    else {
        panic!("cross-currency conversion must require a rate");
    };
    let wrong = FxRateCoordinate::exact_period(
        series(),
        Currency::USD,
        Currency::EUR,
        date(2025, Month::JANUARY, 1),
        date(2025, Month::DECEMBER, 31),
        PeriodRatePolicyId::new("month-end-mean-v1").unwrap(),
    )
    .unwrap();
    let rates = FxRates::try_new([stream(
        wrong.clone(),
        [revision("2026-01-01T00:00:00Z", "1.1")],
    )])
    .unwrap();
    let selected = rates.rate_at(&wrong, time("2026-02-01T00:00:00Z")).unwrap();

    assert_eq!(
        required.apply(selected).unwrap_err(),
        FxConversionError::RateBasisMismatch {
            expected: FxRateBasis::exact_period(
                date(2025, Month::JANUARY, 1),
                date(2025, Month::DECEMBER, 31),
                PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
            )
            .unwrap(),
            actual: wrong.basis().clone(),
        }
    );
}

#[test]
fn selected_rate_must_share_the_source_cutoff() {
    let statement = source_statement("$1");
    let resolutions = currency_resolutions(&statement, Currency::USD);
    let dispositions = metric_dispositions(AnalyticalPolarity::Preserve);
    let times = economic_times(&statement);
    let source = resolved_source(&resolutions, &times, &dispositions, &statement);
    let CurrencyConversion::RequiresRate(required) = CurrencyConversion::new(source, Currency::EUR)
    else {
        panic!("cross-currency conversion must require a rate");
    };
    let coordinate = required.coordinate(series());
    let rates = FxRates::try_new([stream(
        coordinate.clone(),
        [revision("2026-01-01T00:00:00Z", "1.1")],
    )])
    .unwrap();
    let rate_as_of = time("2026-03-01T00:00:00Z");
    let selected = rates.rate_at(&coordinate, rate_as_of).unwrap();

    assert_eq!(
        required.apply(selected).unwrap_err(),
        FxConversionError::CutoffMismatch {
            source_as_of: time("2026-02-01T00:00:00Z"),
            rate_as_of,
        }
    );
}

#[test]
fn conversion_rejects_overflow_and_representational_loss() {
    let cases = [
        (
            format!("${}", Decimal::MAX),
            "2",
            FxConversionError::Overflow {
                source_currency: Currency::USD,
                target_currency: Currency::EUR,
            },
        ),
        (
            "$0.0000000000000000000000000001".to_owned(),
            "0.1",
            FxConversionError::RepresentationalLoss {
                source_currency: Currency::USD,
                target_currency: Currency::EUR,
            },
        ),
    ];

    for (raw, rate_value, expected) in cases {
        let statement = source_statement(&raw);
        let resolutions = currency_resolutions(&statement, Currency::USD);
        let dispositions = metric_dispositions(AnalyticalPolarity::Preserve);
        let times = economic_times(&statement);
        let source = resolved_source(&resolutions, &times, &dispositions, &statement);
        let CurrencyConversion::RequiresRate(required) =
            CurrencyConversion::new(source, Currency::EUR)
        else {
            panic!("cross-currency conversion must require a rate");
        };
        let coordinate = required.coordinate(series());
        let rates = FxRates::try_new([stream(
            coordinate.clone(),
            [revision("2026-01-01T00:00:00Z", rate_value)],
        )])
        .unwrap();
        let selected = rates
            .rate_at(&coordinate, time("2026-02-01T00:00:00Z"))
            .unwrap();
        assert_eq!(required.apply(selected).unwrap_err(), expected);
    }
}
