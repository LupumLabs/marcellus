use std::borrow::Cow;
use std::fmt;
use std::str::FromStr;

use jiff::civil::Date as JiffDate;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// A Gregorian calendar month.
///
/// The private representation admits only `1..=12`, so a [`Month`] can be
/// copied into a fiscal period without repeating range checks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Month(u8);

impl Month {
    pub const JANUARY: Self = Self(1);
    pub const FEBRUARY: Self = Self(2);
    pub const MARCH: Self = Self(3);
    pub const APRIL: Self = Self(4);
    pub const MAY: Self = Self(5);
    pub const JUNE: Self = Self(6);
    pub const JULY: Self = Self(7);
    pub const AUGUST: Self = Self(8);
    pub const SEPTEMBER: Self = Self(9);
    pub const OCTOBER: Self = Self(10);
    pub const NOVEMBER: Self = Self(11);
    pub const DECEMBER: Self = Self(12);

    /// Validate a one-based calendar month number.
    ///
    /// # Errors
    /// Returns [`InvalidMonth`] unless `number` is in `1..=12`.
    pub const fn new(number: u8) -> Result<Self, InvalidMonth> {
        if number >= 1 && number <= 12 {
            Ok(Self(number))
        } else {
            Err(InvalidMonth { number })
        }
    }

    #[must_use]
    pub const fn number(self) -> u8 {
        self.0
    }

    #[allow(clippy::cast_possible_wrap)]
    const fn as_i8(self) -> i8 {
        // The representation is always in 1..=12.
        self.0 as i8
    }

    #[allow(clippy::cast_sign_loss)]
    const fn from_valid_i8(number: i8) -> Self {
        // Only called with a month obtained from a validated Jiff date.
        Self(number as u8)
    }
}

impl fmt::Display for Month {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:02}", self.0)
    }
}

impl TryFrom<u8> for Month {
    type Error = InvalidMonth;

    fn try_from(number: u8) -> Result<Self, Self::Error> {
        Self::new(number)
    }
}

impl From<Month> for u8 {
    fn from(month: Month) -> Self {
        month.number()
    }
}

impl Serialize for Month {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_u8(self.0)
    }
}

impl<'de> Deserialize<'de> for Month {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        Self::new(u8::deserialize(deserializer)?).map_err(serde::de::Error::custom)
    }
}

/// A number outside the Gregorian month range.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("invalid calendar month {number}: expected 1 through 12")]
pub struct InvalidMonth {
    number: u8,
}

impl InvalidMonth {
    #[must_use]
    pub const fn number(self) -> u8 {
        self.number
    }
}

/// A validated proleptic Gregorian civil date in years `0001..=9999`.
///
/// Fiscal periods use civil dates because statement boundaries are dates, not
/// instants. The restricted positive four-digit year range gives the serialized
/// form one canonical shape: `YYYY-MM-DD`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct CivilDate(JiffDate);

impl CivilDate {
    /// Construct a civil date from validated components.
    ///
    /// # Errors
    /// Returns [`InvalidCivilDate`] when the year is outside `1..=9999` or the
    /// day does not exist in `month` for that year.
    pub fn new(year: u16, month: Month, day: u8) -> Result<Self, InvalidCivilDate> {
        let invalid = || InvalidCivilDate::from_components(year, month.number(), day);
        if !(1..=9999).contains(&year) {
            return Err(invalid());
        }
        let year = i16::try_from(year).map_err(|_| invalid())?;
        let day = i8::try_from(day).map_err(|_| invalid())?;
        JiffDate::new(year, month.as_i8(), day)
            .map(Self)
            .map_err(|_| invalid())
    }

    #[must_use]
    #[allow(clippy::cast_sign_loss)]
    pub fn year(self) -> u16 {
        // Construction rejects non-positive years.
        self.0.year() as u16
    }

    #[must_use]
    pub fn month(self) -> Month {
        Month::from_valid_i8(self.0.month())
    }

    #[must_use]
    #[allow(clippy::cast_sign_loss)]
    pub fn day(self) -> u8 {
        // Jiff dates carry a validated positive day.
        self.0.day() as u8
    }

    #[must_use]
    pub(crate) const fn from_validated_jiff(date: JiffDate) -> Self {
        Self(date)
    }

    /// The immediately following Gregorian calendar day within `0001..=9999`.
    #[must_use]
    pub fn next_day(self) -> Option<Self> {
        let next = self.0.tomorrow().ok()?;
        (1..=9999).contains(&next.year()).then_some(Self(next))
    }

    /// Signed calendar-day distance `self - earlier`.
    #[must_use]
    pub fn days_since(self, earlier: Self) -> i64 {
        earlier
            .0
            .until(self.0)
            .map_or(0, |span| i64::from(span.get_days()))
    }
}

impl fmt::Display for CivilDate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl FromStr for CivilDate {
    type Err = InvalidCivilDate;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        let [y0, y1, y2, y3, b'-', m0, m1, b'-', d0, d1] = value.as_bytes() else {
            return Err(InvalidCivilDate::new(value));
        };
        let year = four_digits(*y0, *y1, *y2, *y3).ok_or_else(|| InvalidCivilDate::new(value))?;
        let month = two_digits(*m0, *m1).ok_or_else(|| InvalidCivilDate::new(value))?;
        let day = two_digits(*d0, *d1).ok_or_else(|| InvalidCivilDate::new(value))?;
        let month = Month::new(month).map_err(|_| InvalidCivilDate::new(value))?;
        Self::new(year, month, day).map_err(|_| InvalidCivilDate::new(value))
    }
}

impl Serialize for CivilDate {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for CivilDate {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        value.parse().map_err(serde::de::Error::custom)
    }
}

/// Text or components that did not identify a supported Gregorian date.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("invalid civil date {value:?}: expected YYYY-MM-DD in years 0001 through 9999")]
pub struct InvalidCivilDate {
    value: String,
}

impl InvalidCivilDate {
    const MAX_DIAGNOSTIC_CHARS: usize = 32;

    fn new(value: &str) -> Self {
        let mut kept: String = value.chars().take(Self::MAX_DIAGNOSTIC_CHARS).collect();
        if value.chars().nth(Self::MAX_DIAGNOSTIC_CHARS).is_some() {
            kept.push('…');
        }
        Self { value: kept }
    }

    fn from_components(year: u16, month: u8, day: u8) -> Self {
        Self::new(&format!("{year:04}-{month:02}-{day:02}"))
    }

    /// The rejected representation, truncated with `…` if it was overlong.
    #[must_use]
    pub fn value(&self) -> &str {
        &self.value
    }
}

fn two_digits(a: u8, b: u8) -> Option<u8> {
    Some(as_digit(a)? * 10 + as_digit(b)?)
}

fn four_digits(a: u8, b: u8, c: u8, d: u8) -> Option<u16> {
    Some(
        u16::from(as_digit(a)?) * 1000
            + u16::from(as_digit(b)?) * 100
            + u16::from(as_digit(c)?) * 10
            + u16::from(as_digit(d)?),
    )
}

fn as_digit(byte: u8) -> Option<u8> {
    byte.checked_sub(b'0').filter(|digit| *digit <= 9)
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn month_rejects_values_outside_the_calendar_range() {
        assert_eq!(Month::new(0).unwrap_err().number(), 0);
        assert_eq!(Month::new(13).unwrap_err().number(), 13);
        assert_eq!(Month::DECEMBER.number(), 12);
    }

    #[test]
    fn civil_date_validates_leap_days_and_year_range() {
        assert!(CivilDate::new(2024, Month::FEBRUARY, 29).is_ok());
        assert!(CivilDate::new(2023, Month::FEBRUARY, 29).is_err());
        assert!(CivilDate::new(0, Month::JANUARY, 1).is_err());
        assert!(CivilDate::new(10_000, Month::JANUARY, 1).is_err());
        assert_eq!(
            CivilDate::new(2024, Month::FEBRUARY, 28)
                .unwrap()
                .next_day(),
            Some(CivilDate::new(2024, Month::FEBRUARY, 29).unwrap())
        );
        assert_eq!(
            CivilDate::new(2024, Month::FEBRUARY, 29)
                .unwrap()
                .next_day(),
            Some(CivilDate::new(2024, Month::MARCH, 1).unwrap())
        );
        assert_eq!(
            CivilDate::new(2023, Month::FEBRUARY, 28)
                .unwrap()
                .next_day(),
            Some(CivilDate::new(2023, Month::MARCH, 1).unwrap())
        );
        assert_eq!(
            CivilDate::new(2023, Month::DECEMBER, 31)
                .unwrap()
                .next_day(),
            Some(CivilDate::new(2024, Month::JANUARY, 1).unwrap())
        );
        assert_eq!(
            CivilDate::new(9999, Month::DECEMBER, 31)
                .unwrap()
                .next_day(),
            None
        );

        let d2023_start = CivilDate::new(2023, Month::JANUARY, 1).unwrap();
        let d2024_start = CivilDate::new(2024, Month::JANUARY, 1).unwrap();
        let d2025_start = CivilDate::new(2025, Month::JANUARY, 1).unwrap();
        assert_eq!(d2023_start.days_since(d2023_start), 0);
        assert_eq!(d2024_start.days_since(d2023_start), 365);
        assert_eq!(d2023_start.days_since(d2024_start), -365);
        assert_eq!(d2025_start.days_since(d2024_start), 366);

        let min_date = CivilDate::new(1, Month::JANUARY, 1).unwrap();
        let max_date = CivilDate::new(9999, Month::DECEMBER, 31).unwrap();
        assert_eq!(max_date.days_since(min_date), 3_652_058);
        assert_eq!(min_date.days_since(max_date), -3_652_058);
    }

    #[test]
    fn date_text_is_strict_and_diagnostics_are_bounded() {
        for bad in ["2024-2-01", "2024/02/01", "0000-01-01", "2023-02-29"] {
            assert!(bad.parse::<CivilDate>().is_err(), "accepted {bad:?}");
        }

        let oversized = "x".repeat(10_000);
        let error = oversized.parse::<CivilDate>().unwrap_err();
        assert!(error.value().chars().count() <= InvalidCivilDate::MAX_DIAGNOSTIC_CHARS + 1);
        assert!(error.to_string().len() <= 256);
    }

    #[test]
    fn non_digits_never_panic_in_numeric_positions() {
        const DIGIT_POSITIONS: [usize; 8] = [0, 1, 2, 3, 5, 6, 8, 9];
        for position in DIGIT_POSITIONS {
            for replacement in *b"\0/: " {
                let mut bytes = *b"2024-02-01";
                bytes[position] = replacement;
                let malformed = String::from_utf8(bytes.to_vec()).unwrap();
                assert!(malformed.parse::<CivilDate>().is_err());
            }
        }
    }

    proptest! {
        #[test]
        fn valid_dates_round_trip_through_text_and_json(
            year in 1u16..=9999,
            month in 1u8..=12,
            day in 1u8..=28,
        ) {
            let date = CivilDate::new(year, Month::new(month).unwrap(), day).unwrap();
            let text = date.to_string();
            prop_assert_eq!(text.parse::<CivilDate>().unwrap(), date);

            let json = serde_json::to_string(&date).unwrap();
            prop_assert_eq!(serde_json::from_str::<CivilDate>(&json).unwrap(), date);
            prop_assert_eq!(json, format!("\"{text}\""));
        }

        #[test]
        fn month_json_round_trips(number in 1u8..=12) {
            let month = Month::new(number).unwrap();
            let json = serde_json::to_string(&month).unwrap();
            prop_assert_eq!(serde_json::from_str::<Month>(&json).unwrap(), month);
            prop_assert_eq!(json, number.to_string());
        }
    }
}
