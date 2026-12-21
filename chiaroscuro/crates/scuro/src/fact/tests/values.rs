use super::*;

#[test]
fn knowledge_clocks_remain_independent_without_fallback() {
    let clocks = FactKnowledgeTimes::new(time("2025-01-04T00:00:00Z"))
        .with_filing_acceptance(time("2025-01-01T00:00:00Z"))
        .with_first_public_availability(time("2025-01-02T00:00:00Z"))
        .with_vendor_observation(time("2025-01-03T00:00:00Z"));

    assert_eq!(
        clocks.get(KnowledgeTimeBasis::FilingAcceptance),
        clocks.filing_acceptance()
    );
    assert_eq!(
        clocks.get(KnowledgeTimeBasis::FirstPublicAvailability),
        clocks.first_public_availability()
    );
    assert_eq!(
        clocks.get(KnowledgeTimeBasis::VendorObservation),
        clocks.vendor_observation()
    );
    assert_eq!(
        clocks.get(KnowledgeTimeBasis::LocalIngestion),
        Some(clocks.local_ingestion())
    );

    let local_only = FactKnowledgeTimes::new(time("2025-01-04T00:00:00Z"));
    assert_eq!(local_only.get(KnowledgeTimeBasis::FilingAcceptance), None);
}

#[test]
fn nil_facts_retain_numeric_or_language_aspects() {
    let numeric = ReportedFactValue::numeric(UnitExpr::shares(), None);
    let language = LanguageTag::new("EN-us").unwrap();
    let text = ReportedFactValue::non_numeric(Some(language.clone()), None);

    assert!(numeric.is_nil());
    assert!(numeric.unit().unwrap().is_shares());
    assert_eq!(numeric.language(), None);
    assert!(text.is_nil());
    assert_eq!(text.language(), Some(&language));
    assert_eq!(text.unit(), None);
}

#[test]
fn typed_decimal_validation_is_arbitrary_precision_and_lexically_strict() {
    let large_magnitude = "9".repeat(256);
    let fine_scale = format!("0.{}", "1".repeat(256));
    for valid in [
        large_magnitude.as_str(),
        fine_scale.as_str(),
        "+001.2300",
        "-.5",
        "5.",
    ] {
        assert!(is_xsd_decimal(valid), "rejected {valid:?}");
    }
    for invalid in ["", "+", "-", ".", "1e3", "1.2.3", " 1", "1 "] {
        assert!(!is_xsd_decimal(invalid), "accepted {invalid:?}");
    }
}

#[test]
fn non_numeric_values_are_bounded_and_revalidated() {
    let maximum = "x".repeat(NonNumericFactValue::MAX_BYTES);
    let value = NonNumericFactValue::new(&maximum).unwrap();
    let json = serde_json::to_string(&value).unwrap();
    assert_eq!(
        serde_json::from_str::<NonNumericFactValue>(&json).unwrap(),
        value
    );

    let oversized = format!("{maximum}x");
    assert_eq!(
        NonNumericFactValue::new(&oversized),
        Err(InvalidNonNumericFactValue::TooLong {
            length: NonNumericFactValue::MAX_BYTES + 1,
            maximum: NonNumericFactValue::MAX_BYTES,
        })
    );
    assert!(
        serde_json::from_str::<NonNumericFactValue>(&serde_json::to_string(&oversized).unwrap())
            .is_err()
    );
}
