use super::*;
use proptest::prelude::*;

fn date(year: u16, month: Month, day: u8) -> CivilDate {
    CivilDate::new(year, month, day).unwrap()
}

fn local(value: &str) -> FactTime {
    value.parse().unwrap()
}

#[test]
fn canonical_text_preserves_local_versus_utc() {
    let local = local("2024-04-01T00:00:00");
    let utc: FactTime = "2024-04-01T00:00:00Z".parse().unwrap();
    let fractional: FactTime = "2024-04-01T12:30:05.000000001Z".parse().unwrap();

    assert_eq!(local.basis(), FactTimeBasis::Local);
    assert_eq!(utc.basis(), FactTimeBasis::Utc);
    assert_eq!(fractional.nanosecond(), 1);
    assert_eq!(local.to_string(), "2024-04-01T00:00:00");
    assert_eq!(fractional.to_string(), "2024-04-01T12:30:05.000000001Z");
    assert_eq!(local.checked_cmp(utc), None);
}

#[test]
fn parsing_rejects_noncanonical_or_ambiguous_time() {
    for invalid in [
        "2024-04-01",
        "2024-04-01T00:00",
        "2024-04-01t00:00:00z",
        "2024-04-01T00:00:00+00:00",
        "2024-04-01T24:00:00",
        "2024-04-01T23:60:00",
        "2016-12-31T23:59:60Z",
        "2024-04-01T00:00:00.0",
        "2024-04-01T00:00:00.100",
        "2024-04-01T00:00:00.1234567890",
    ] {
        assert!(invalid.parse::<FactTime>().is_err(), "accepted {invalid:?}");
    }
}

#[test]
fn component_construction_reports_the_invalid_field() {
    let date = date(2024, Month::APRIL, 1);
    assert_eq!(
        FactTime::new(date, 24, 0, 0, 0, FactTimeBasis::Local),
        Err(InvalidFactTime::HourOutOfRange { hour: 24 })
    );
    assert_eq!(
        FactTime::new(date, 0, 0, 0, 1_000_000_000, FactTimeBasis::Utc),
        Err(InvalidFactTime::NanosecondOutOfRange {
            nanosecond: 1_000_000_000,
        })
    );
}

#[test]
fn xbrl_date_shorthand_converts_at_the_named_boundary() {
    let start_date = date(2023, Month::APRIL, 1);
    let end_date = date(2024, Month::MARCH, 31);
    assert_eq!(
        FactTime::from_xbrl_start_date(start_date).to_string(),
        "2023-04-01T00:00:00"
    );
    assert_eq!(
        FactTime::from_xbrl_end_or_instant_date(end_date)
            .unwrap()
            .to_string(),
        "2024-04-01T00:00:00"
    );

    let maximum = date(9999, Month::DECEMBER, 31);
    assert_eq!(
        FactTime::from_xbrl_end_or_instant_date(maximum),
        Err(InvalidFactTime::EndDateOutOfRange { date: maximum })
    );
}

#[test]
fn durations_are_nonzero_ordered_and_use_one_time_basis() {
    let start = local("2023-04-01T00:00:00");
    let end = local("2024-04-01T00:00:00");
    let duration = FactDuration::new(start, end).unwrap();
    assert_eq!(duration.start(), start);
    assert_eq!(duration.end(), end);
    assert_eq!(duration.basis(), FactTimeBasis::Local);

    assert_eq!(
        FactDuration::new(start, start),
        Err(InvalidFactDuration::NonPositive { start, end: start })
    );
    assert!(matches!(
        FactDuration::new(end, start),
        Err(InvalidFactDuration::NonPositive { .. })
    ));

    let utc: FactTime = "2024-04-01T00:00:00Z".parse().unwrap();
    assert_eq!(
        FactDuration::new(start, utc),
        Err(InvalidFactDuration::MixedTimeBasis {
            start: FactTimeBasis::Local,
            end: FactTimeBasis::Utc,
        })
    );
}

#[test]
fn period_serialization_revalidates_duration_and_preserves_forever() {
    let start = local("2023-04-01T00:00:00");
    let end = local("2024-04-01T00:00:00");
    let period = FactPeriod::duration(start, end).unwrap();
    let json = serde_json::to_string(&period).unwrap();
    assert_eq!(serde_json::from_str::<FactPeriod>(&json).unwrap(), period);

    let instant = FactPeriod::instant(end);
    let json = serde_json::to_string(&instant).unwrap();
    assert_eq!(serde_json::from_str::<FactPeriod>(&json).unwrap(), instant);

    let invalid = r#"{
        "kind":"duration",
        "value":{"start":"2024-04-01T00:00:00","end":"2024-04-01T00:00:00"}
    }"#;
    assert!(serde_json::from_str::<FactPeriod>(invalid).is_err());

    let forever = serde_json::to_string(&FactPeriod::forever()).unwrap();
    assert_eq!(
        serde_json::from_str::<FactPeriod>(&forever).unwrap(),
        FactPeriod::Forever
    );
}

#[test]
fn rejected_text_diagnostics_are_bounded() {
    let oversized = "x".repeat(10_000);
    let error = oversized.parse::<FactTime>().unwrap_err();
    assert!(
        error.rejected_text().unwrap().chars().count() <= InvalidFactTime::MAX_DIAGNOSTIC_CHARS + 1
    );
    assert!(error.to_string().len() <= 512);
}

proptest! {
    #[test]
    fn component_text_and_json_round_trip(
        year in 1u16..=9999,
        month in 1u8..=12,
        day in 1u8..=28,
        hour in 0u8..=23,
        minute in 0u8..=59,
        second in 0u8..=59,
        nanosecond in 0u32..=999_999_999,
        utc in any::<bool>(),
    ) {
        let date = CivilDate::new(year, Month::new(month).unwrap(), day).unwrap();
        let basis = if utc { FactTimeBasis::Utc } else { FactTimeBasis::Local };
        let time = FactTime::new(date, hour, minute, second, nanosecond, basis).unwrap();
        let text = time.to_string();
        prop_assert_eq!(text.parse::<FactTime>().unwrap(), time);

        let json = serde_json::to_string(&time).unwrap();
        prop_assert_eq!(serde_json::from_str::<FactTime>(&json).unwrap(), time);
    }
}
