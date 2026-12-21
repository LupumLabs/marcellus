use super::*;

#[test]
fn exact_period_and_evidence_boundaries_revalidate() {
    let start = date(2025, Month::JANUARY, 1);
    let end = date(2025, Month::DECEMBER, 31);
    let period = EconomicPeriod::new(start, end).unwrap();
    assert_eq!(period.start(), start);
    assert_eq!(period.end(), end);
    assert_eq!(
        EconomicPeriod::new(end, start),
        Err(InvalidEconomicPeriod::Reversed {
            start: end,
            end: start
        })
    );
    assert!(
        serde_json::from_value::<EconomicPeriod>(json!({
            "start": "2025-12-31",
            "end": "2025-01-01"
        }))
        .is_err()
    );
    assert_eq!(
        EconomicTimeEvidence::new(""),
        Err(InvalidEconomicTimeEvidence::Empty)
    );
    assert!(EconomicTimeEvidence::new(&"e".repeat(EconomicTimeEvidence::MAX_BYTES)).is_ok());
    assert!(EconomicTimeEvidence::new(&"e".repeat(EconomicTimeEvidence::MAX_BYTES + 1)).is_err());
    assert!(!format!("{:?}", evidence("secret-calendar-row")).contains("secret"));
}
