use super::*;

#[test]
fn policy_coordinate_round_trips_and_evidence_revalidates() {
    let coordinate = coordinate(VendorCurrencyMarker::Dollar);
    let json = serde_json::to_string(&coordinate).unwrap();
    assert_eq!(
        serde_json::from_str::<CurrencyResolutionCoordinate>(&json).unwrap(),
        coordinate
    );
    assert_eq!(
        CurrencyResolutionEvidence::new(""),
        Err(InvalidCurrencyResolutionEvidence::Empty)
    );
    assert!(
        CurrencyResolutionEvidence::new(&"e".repeat(CurrencyResolutionEvidence::MAX_BYTES)).is_ok()
    );
    assert!(
        CurrencyResolutionEvidence::new(&"e".repeat(CurrencyResolutionEvidence::MAX_BYTES + 1))
            .is_err()
    );
    assert!(serde_json::from_value::<CurrencyResolutionEvidence>(json!("")).is_err());

    let evidence = evidence("secret-registry-record");
    let debug = format!("{evidence:?}");
    assert!(debug.contains("bytes"));
    assert!(!debug.contains("secret"));
}

#[test]
fn coordinate_is_derived_from_a_currency_valued_statement_member() {
    let currency_statement = statement(numeric_observation("$1,000"));
    let coordinate =
        CurrencyResolutionCoordinate::for_observation(only_observation(&currency_statement))
            .unwrap();
    assert_eq!(coordinate.marker(), VendorCurrencyMarker::Dollar);
    assert_eq!(coordinate.vendor().as_str(), "chiaro");
    assert_eq!(coordinate.dataset().as_str(), "dataset-2025");

    let number_statement = statement(numeric_observation("1,000"));
    assert!(matches!(
        CurrencyResolutionCoordinate::for_observation(only_observation(&number_statement)),
        Err(CurrencyResolutionCoordinateError::NonCurrencyUnit {
            unit: VendorDisplayedUnit::Number,
            ..
        })
    ));

    let missing_statement =
        statement(VendorObservation::missing(metric_id(), period_id(), "-").unwrap());
    assert!(matches!(
        CurrencyResolutionCoordinate::for_observation(only_observation(&missing_statement)),
        Err(CurrencyResolutionCoordinateError::NonNumeric { .. })
    ));
}
