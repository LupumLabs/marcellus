use super::*;

#[test]
fn registry_rejects_duplicates_and_resource_overflow() {
    assert!(matches!(
        MetricDispositions::try_new([entry("revenue"), entry("revenue")]),
        Err(InvalidMetricDispositions::DuplicateKey { .. })
    ));
    assert_eq!(
        MetricDispositions::try_new_with_limits(
            [entry("one"), entry("two")],
            1,
            MetricDispositions::MAX_RETAINED_BYTES,
        ),
        Err(InvalidMetricDispositions::TooManyEntries { maximum: 1 })
    );
    assert!(matches!(
        MetricDispositions::try_new_with_limits([entry("one")], MetricDispositions::MAX_ENTRIES, 1,),
        Err(InvalidMetricDispositions::TooManyBytes { maximum: 1 })
    ));
}

#[test]
fn registry_round_trip_revalidates_and_preserves_order() {
    let dispositions = MetricDispositions::try_new([
        entry("revenue"),
        MetricDispositionEntry::new(
            key("other"),
            MetricDisposition::Exclude(MetricExclusionReason::AmbiguousSourceSemantics),
        ),
    ])
    .unwrap();
    let json = serde_json::to_string(&dispositions).unwrap();
    let decoded: MetricDispositions = serde_json::from_str(&json).unwrap();

    assert_eq!(decoded, dispositions);
    assert_eq!(decoded.retained_bytes(), dispositions.retained_bytes());
}
