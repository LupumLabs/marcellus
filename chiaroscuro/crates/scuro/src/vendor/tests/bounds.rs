use super::*;

#[test]
fn deserialization_cannot_bypass_collection_invariants() {
    let mut value = serde_json::to_value(statement()).unwrap();
    let Value::Array(observations) = &mut value["observations"] else {
        panic!("observations must serialize as an array");
    };
    observations.pop();
    assert!(serde_json::from_value::<VendorStatement>(value).is_err());

    let mut value = serde_json::to_value(statement()).unwrap();
    value["kind"] = json!("ratios");
    assert!(serde_json::from_value::<VendorStatement>(value).is_err());

    let mut value = serde_json::to_value(statement()).unwrap();
    value["retained_bytes"] = json!(0);
    assert!(serde_json::from_value::<VendorStatement>(value).is_err());
}

#[test]
fn identifier_and_payload_bounds_are_enforced_at_construction() {
    assert!(VendorId::new("").is_err());
    assert!(VendorMetricId::new(&"m".repeat(MAX_ID_BYTES)).is_ok());
    assert!(VendorMetricId::new(&"m".repeat(MAX_ID_BYTES + 1)).is_err());
    assert!(
        VendorObservation::text(
            id("revenue"),
            period_id("2024"),
            &"x".repeat(MAX_RAW_VALUE_BYTES + 1),
        )
        .is_err()
    );
}

#[test]
fn deserialization_bounds_aggregate_collections() {
    let mut value = serde_json::to_value(statement()).unwrap();
    let metric = value["metrics"][0].clone();
    value["metrics"] = Value::Array(vec![metric; VendorStatement::MAX_METRICS + 1]);

    assert!(serde_json::from_value::<VendorStatement>(value).is_err());

    let metrics = json!([primary_metric()]);
    assert!(serde_json::from_value::<BoundedVec<VendorMetric, 1, 1>>(metrics).is_err());

    let oversized_id = json!("m".repeat(MAX_ID_BYTES + 1));
    assert!(serde_json::from_value::<VendorMetricId>(oversized_id).is_err());
}

#[test]
fn construction_stops_iteration_at_the_shared_byte_limit() {
    let source = source();
    let metric_schema = metric_schema();
    let title = NonEmptyText::new("statement title", "Income Statement").unwrap();
    let metric = primary_metric();
    let period = VendorPeriod::annual(period_id("2025"), "2025-12-31".parse().unwrap());
    let observation = numeric("revenue", "2025", 120.0, VendorDisplayedUnit::Number);
    let retained_limit = initial_retained_bytes(&source, &metric_schema, &title)
        + metric.retained_payload_bytes()
        + period.retained_payload_bytes()
        + observation.retained_payload_bytes();
    let pulls = Cell::new(0usize);
    let observations = std::iter::from_fn(|| {
        pulls.set(pulls.get() + 1);
        Some(observation.clone())
    });

    let error = VendorStatement::try_new_with_retained_limit(
        source,
        metric_schema,
        title.as_str(),
        VendorPeriodicity::Annual,
        ([metric], [period], observations),
        retained_limit,
    )
    .unwrap_err();

    assert_eq!(
        error,
        InvalidVendorStatement::TooManyBytes {
            maximum: retained_limit,
        }
    );
    assert_eq!(pulls.get(), 2);
}

#[test]
fn debug_output_redacts_raw_vendor_values() {
    let raw = VendorRawValue::new("not-for-diagnostics").unwrap();
    let debug = format!("{raw:?}");

    assert!(debug.contains("bytes: 19"));
    assert!(!debug.contains("not-for-diagnostics"));

    let decimal = VendorDecimal::parse(
        "$1,234.50MM",
        VendorNumericGrammar::ChiaroV1,
        VendorNumericContext::Lexeme,
    )
    .unwrap();
    let debug = format!("{decimal:?}");
    assert!(!debug.contains("1,234.50"));
}
