use super::*;
use proptest::prelude::*;

const DECEMBER: Month = Month::DECEMBER;

fn date(year: u16, month: Month, day: u8) -> CivilDate {
    CivilDate::new(year, month, day).unwrap()
}

fn period(start: (u16, Month, u8), end: (u16, Month, u8), fiscal_year_end: Month) -> FiscalPeriod {
    FiscalPeriod::new(
        date(start.0, start.1, start.2),
        date(end.0, end.1, end.2),
        fiscal_year_end,
    )
    .unwrap()
}

fn annual(year: u16, fiscal_year_end: Month) -> FiscalPeriod {
    period(
        (year, Month::JANUARY, 1),
        (year, Month::DECEMBER, 31),
        fiscal_year_end,
    )
}

#[test]
fn fiscal_period_rejects_reversed_interval() {
    let start = date(2024, Month::APRIL, 1);
    let end = date(2024, Month::MARCH, 31);
    let error = FiscalPeriod::new(start, end, DECEMBER).unwrap_err();
    assert_eq!(error.start(), start);
    assert_eq!(error.end(), end);
}

#[test]
fn periods_order_by_reporting_end() {
    let first = period(
        (2024, Month::JANUARY, 1),
        (2024, Month::MARCH, 31),
        DECEMBER,
    );
    let second = period(
        (2024, Month::FEBRUARY, 1),
        (2024, Month::JUNE, 30),
        DECEMBER,
    );
    assert!(first < second);
}

#[test]
fn calendar_accepts_chronological_periods_and_gaps() {
    let first = annual(2020, DECEMBER);
    let third = annual(2022, DECEMBER);
    let calendar =
        FiscalCalendar::try_from_advances(first, [FiscalCalendarAdvance::Continuing(third)])
            .unwrap();
    assert_eq!(calendar.period_count(), 2);
    assert_eq!(calendar.periods().collect::<Vec<_>>(), [first, third]);
    assert_eq!(calendar.last(), third);
}

#[test]
fn rejected_advance_leaves_calendar_unchanged() {
    let first = annual(2020, DECEMBER);
    let overlapping = period(
        (2020, Month::DECEMBER, 31),
        (2021, Month::MARCH, 31),
        DECEMBER,
    );
    let mut calendar = FiscalCalendar::new(first);
    assert!(matches!(
        calendar.try_push(FiscalCalendarAdvance::Continuing(overlapping)),
        Err(FiscalCalendarError::PeriodNotAfterPrevious { .. })
    ));
    assert_eq!(calendar.periods().collect::<Vec<_>>(), [first]);
}

#[test]
fn year_end_changes_must_be_explicit_and_real() {
    let first = annual(2020, DECEMBER);
    let june_period = annual(2021, Month::JUNE);
    let mut calendar = FiscalCalendar::new(first);

    assert!(matches!(
        calendar.try_push(FiscalCalendarAdvance::Continuing(june_period)),
        Err(FiscalCalendarError::UndeclaredYearEndChange { .. })
    ));
    calendar
        .try_push(FiscalCalendarAdvance::YearEndChanged(june_period))
        .unwrap();

    let next = annual(2022, Month::JUNE);
    assert!(matches!(
        calendar.try_push(FiscalCalendarAdvance::YearEndChanged(next)),
        Err(FiscalCalendarError::UnchangedYearEnd { .. })
    ));
    calendar
        .try_push(FiscalCalendarAdvance::Continuing(next))
        .unwrap();

    let json = serde_json::to_string(&calendar).unwrap();
    assert_eq!(
        serde_json::from_str::<FiscalCalendar>(&json).unwrap(),
        calendar
    );
}

#[test]
fn deserialization_revalidates_period_and_calendar_invariants() {
    let reversed = r#"{
        "start":"2024-12-31",
        "end":"2024-01-01",
        "fiscal_year_end":12
    }"#;
    assert!(serde_json::from_str::<FiscalPeriod>(reversed).is_err());

    let unknown_period_field = r#"{
        "start":"2024-01-01",
        "end":"2024-12-31",
        "fiscal_year_end":12,
        "fiscal_year_end_month":12
    }"#;
    assert!(serde_json::from_str::<FiscalPeriod>(unknown_period_field).is_err());

    let undeclared_change = r#"{
        "first":{
            "start":"2020-01-01",
            "end":"2020-12-31",
            "fiscal_year_end":12
        },
        "advances":[{
            "transition":"continuing",
            "period":{
                "start":"2021-01-01",
                "end":"2021-12-31",
                "fiscal_year_end":6
            }
        }]
    }"#;
    assert!(serde_json::from_str::<FiscalCalendar>(undeclared_change).is_err());
}

#[test]
fn capacity_is_enforced_before_mutation() {
    let first = annual(1, DECEMBER);
    let mut calendar = FiscalCalendar::new(first);
    let max_year = u16::try_from(FiscalCalendar::MAX_PERIODS).unwrap();
    for year in 2..=max_year {
        calendar
            .try_push(FiscalCalendarAdvance::Continuing(annual(year, DECEMBER)))
            .unwrap();
    }
    assert_eq!(calendar.period_count(), FiscalCalendar::MAX_PERIODS);

    let error = calendar
        .try_push(FiscalCalendarAdvance::Continuing(annual(513, DECEMBER)))
        .unwrap_err();
    assert_eq!(
        error,
        FiscalCalendarError::TooManyPeriods {
            maximum: FiscalCalendar::MAX_PERIODS
        }
    );
    assert_eq!(calendar.period_count(), FiscalCalendar::MAX_PERIODS);
}

#[test]
fn deserialization_rejects_an_oversized_calendar_before_construction() {
    let first = serde_json::to_string(&annual(1, DECEMBER)).unwrap();
    let advance =
        serde_json::to_string(&FiscalCalendarAdvance::Continuing(annual(2, DECEMBER))).unwrap();
    let advances = vec![advance; FiscalCalendar::MAX_PERIODS].join(",");
    let json = format!(r#"{{"first":{first},"advances":[{advances}]}}"#);

    let error = serde_json::from_str::<FiscalCalendar>(&json).unwrap_err();
    assert!(error.to_string().contains("exceeds 512 periods"));
}

proptest! {
    #[test]
    fn annual_calendars_round_trip_through_json(
        first_year in 1u16..=9991,
        additional in 0u16..=8,
    ) {
        let first = annual(first_year, DECEMBER);
        let advances = (1..=additional).map(|offset| {
            FiscalCalendarAdvance::Continuing(annual(first_year + offset, DECEMBER))
        });
        let calendar = FiscalCalendar::try_from_advances(first, advances).unwrap();
        let json = serde_json::to_string(&calendar).unwrap();
        let parsed: FiscalCalendar = serde_json::from_str(&json).unwrap();
        prop_assert_eq!(parsed, calendar);
    }
}
