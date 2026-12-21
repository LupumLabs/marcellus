use std::borrow::Cow;
use std::fmt;
use std::str::FromStr;

use jiff::{Timestamp, civil::Date};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// The instant at which a fundamental became available to the model.
///
/// `KnowledgeTime` is distinct from [`crate::CivilDate`] and has no constructor
/// from a fiscal period. Callers must supply the observed filing or vendor
/// availability instant. Text uses a canonical RFC 3339 subset with uppercase
/// separators, required seconds and offset, at most nine fractional digits, and
/// no leap-second notation. Output is normalized to UTC. Resolution is one
/// nanosecond.
///
/// The supported range is `0001-01-01T00:00:00Z` through
/// `9999-12-30T22:00:00.999999999Z`, the instants Jiff can format under every
/// legal offset while keeping every serialized year four digits.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct KnowledgeTime(Timestamp);

impl KnowledgeTime {
    const MIN_UNIX_NANOSECONDS: i128 = -62_135_596_800_000_000_000;
    const MAX_UNIX_NANOSECONDS: i128 = 253_402_207_200_999_999_999;

    /// Earliest supported availability instant.
    pub const MIN: Self = Self(Timestamp::constant(-62_135_596_800, 0));
    /// Latest supported availability instant.
    pub const MAX: Self = Self(Timestamp::constant(253_402_207_200, 999_999_999));

    /// Construct an availability instant from nanoseconds since the Unix epoch.
    ///
    /// # Errors
    /// Returns [`InvalidKnowledgeTime::OutOfRange`] outside the supported
    /// four-digit-year range.
    pub fn from_unix_nanoseconds(unix_nanoseconds: i128) -> Result<Self, InvalidKnowledgeTime> {
        if !(Self::MIN_UNIX_NANOSECONDS..=Self::MAX_UNIX_NANOSECONDS).contains(&unix_nanoseconds) {
            return Err(InvalidKnowledgeTime::OutOfRange { unix_nanoseconds });
        }
        Timestamp::from_nanosecond(unix_nanoseconds)
            .map(Self)
            .map_err(|_| InvalidKnowledgeTime::OutOfRange { unix_nanoseconds })
    }

    #[must_use]
    pub fn as_unix_nanoseconds(self) -> i128 {
        self.0.as_nanosecond()
    }

    /// UTC calendar date corresponding to this availability instant.
    ///
    /// One-way projection for reporting-lag measurement; civil dates cannot
    /// construct a [`KnowledgeTime`].
    #[must_use]
    pub fn utc_date(self) -> crate::CivilDate {
        crate::CivilDate::from_validated_jiff(jiff::tz::Offset::UTC.to_datetime(self.0).date())
    }
}

impl fmt::Display for KnowledgeTime {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

impl FromStr for KnowledgeTime {
    type Err = InvalidKnowledgeTime;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        if !has_supported_rfc3339_shape(value.as_bytes()) {
            return Err(InvalidKnowledgeTime::invalid_text(value));
        }
        let timestamp = match value.parse::<Timestamp>() {
            Ok(timestamp) => timestamp,
            Err(_) if has_valid_civil_date(value) => {
                return Err(InvalidKnowledgeTime::text_out_of_range(value));
            }
            Err(_) => return Err(InvalidKnowledgeTime::invalid_text(value)),
        };
        Self::from_unix_nanoseconds(timestamp.as_nanosecond())
    }
}

impl Serialize for KnowledgeTime {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for KnowledgeTime {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        value.parse().map_err(serde::de::Error::custom)
    }
}

/// Why an availability instant could not be represented.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidKnowledgeTime {
    #[error(
        "knowledge time {unix_nanoseconds} Unix nanoseconds is outside 0001-01-01T00:00:00Z through 9999-12-30T22:00:00.999999999Z"
    )]
    OutOfRange { unix_nanoseconds: i128 },
    #[error(
        "knowledge time {value:?} is outside 0001-01-01T00:00:00Z through 9999-12-30T22:00:00.999999999Z"
    )]
    TextOutOfRange { value: String },
    #[error("invalid knowledge time {value:?}: expected an RFC 3339 instant with an offset")]
    InvalidText { value: String },
}

impl InvalidKnowledgeTime {
    const MAX_DIAGNOSTIC_CHARS: usize = 64;

    fn invalid_text(value: &str) -> Self {
        Self::InvalidText {
            value: Self::bounded_text(value),
        }
    }

    fn text_out_of_range(value: &str) -> Self {
        Self::TextOutOfRange {
            value: Self::bounded_text(value),
        }
    }

    fn bounded_text(value: &str) -> String {
        let mut kept: String = value.chars().take(Self::MAX_DIAGNOSTIC_CHARS).collect();
        if value.chars().nth(Self::MAX_DIAGNOSTIC_CHARS).is_some() {
            kept.push('…');
        }
        kept
    }

    /// Rejected text, when parsing failed rather than numeric range validation.
    #[must_use]
    pub fn rejected_text(&self) -> Option<&str> {
        match self {
            Self::InvalidText { value } | Self::TextOutOfRange { value } => Some(value),
            Self::OutOfRange { .. } => None,
        }
    }
}

fn has_valid_civil_date(value: &str) -> bool {
    value
        .get(..10)
        .is_some_and(|date| date.parse::<Date>().is_ok())
}

fn has_supported_rfc3339_shape(value: &[u8]) -> bool {
    let [
        y0,
        y1,
        y2,
        y3,
        b'-',
        m0,
        m1,
        b'-',
        d0,
        d1,
        b'T',
        h0,
        h1,
        b':',
        min0,
        min1,
        b':',
        s0,
        s1,
        suffix @ ..,
    ] = value
    else {
        return false;
    };

    [y0, y1, y2, y3, m0, m1, d0, d1]
        .into_iter()
        .all(u8::is_ascii_digit)
        && matches!(two_digits(*h0, *h1), Some(0..=23))
        && matches!(two_digits(*min0, *min1), Some(0..=59))
        && matches!(two_digits(*s0, *s1), Some(0..=59))
        && valid_suffix(suffix)
}

fn valid_suffix(suffix: &[u8]) -> bool {
    if valid_offset(suffix) {
        return true;
    }
    let [b'.', fractional_and_offset @ ..] = suffix else {
        return false;
    };

    let (fraction, offset) = if let Some(fraction) = fractional_and_offset.strip_suffix(b"Z") {
        (fraction, b"Z".as_slice())
    } else if fractional_and_offset.len() > 6 {
        fractional_and_offset.split_at(fractional_and_offset.len() - 6)
    } else {
        return false;
    };

    (1..=9).contains(&fraction.len())
        && fraction.iter().all(u8::is_ascii_digit)
        && valid_offset(offset)
}

fn valid_offset(offset: &[u8]) -> bool {
    if offset == b"Z" {
        return true;
    }
    let &[b'+' | b'-', h0, h1, b':', m0, m1] = offset else {
        return false;
    };
    matches!(
        (two_digits(h0, h1), two_digits(m0, m1)),
        (Some(0..=23), Some(0..=59))
    )
}

fn two_digits(a: u8, b: u8) -> Option<u8> {
    let tens = a.checked_sub(b'0').filter(|digit| *digit <= 9)?;
    let ones = b.checked_sub(b'0').filter(|digit| *digit <= 9)?;
    Some(tens * 10 + ones)
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn offsets_normalize_to_the_same_utc_instant() {
        let utc: KnowledgeTime = "2024-03-10T06:05:00Z".parse().unwrap();
        let offset: KnowledgeTime = "2024-03-10T02:05:00-04:00".parse().unwrap();
        assert_eq!(utc, offset);
        assert_eq!(offset.to_string(), "2024-03-10T06:05:00Z");
    }

    #[test]
    fn text_requires_seconds_offset_and_strict_separators() {
        for bad in [
            "2024-03-10",
            "2024-03-10T06:05Z",
            "2024-03-10T06:05:00",
            "2024-03-10t06:05:00z",
            "2024-03-10T24:00:00Z",
            "2024-03-10T23:60:00Z",
            "2016-12-31T23:59:60Z",
            "2024-03-10T06:05:00-04",
            "2024-03-10T06:05:00+24:00",
            "2024-03-10T06:05:00-25:59",
            "2024-03-10T06:05:00+23:60",
            "2024-03-10T06:05:00Z[UTC]",
            "2024-03-10T06:05:00.1234567890Z",
        ] {
            assert!(bad.parse::<KnowledgeTime>().is_err(), "accepted {bad:?}");
        }
    }

    #[test]
    fn numeric_range_matches_four_digit_rfc3339_boundaries() {
        assert_eq!(KnowledgeTime::MIN.to_string(), "0001-01-01T00:00:00Z");
        assert_eq!(
            KnowledgeTime::MAX.to_string(),
            "9999-12-30T22:00:00.999999999Z"
        );
        assert!(
            KnowledgeTime::from_unix_nanoseconds(KnowledgeTime::MIN_UNIX_NANOSECONDS - 1).is_err()
        );
        assert!(
            KnowledgeTime::from_unix_nanoseconds(KnowledgeTime::MAX_UNIX_NANOSECONDS + 1).is_err()
        );

        let text_error = "9999-12-30T22:00:01Z".parse::<KnowledgeTime>().unwrap_err();
        assert!(matches!(
            text_error,
            InvalidKnowledgeTime::TextOutOfRange { .. }
        ));
        assert!(matches!(
            "9999-02-30T00:00:00Z".parse::<KnowledgeTime>(),
            Err(InvalidKnowledgeTime::InvalidText { .. })
        ));
    }

    #[test]
    fn utc_date_handles_offset_rollover_leap_day_and_range_boundaries() {
        use crate::{CivilDate, Month};

        assert_eq!(
            KnowledgeTime::MIN.utc_date(),
            CivilDate::new(1, Month::JANUARY, 1).unwrap()
        );
        assert_eq!(
            KnowledgeTime::MAX.utc_date(),
            CivilDate::new(9999, Month::DECEMBER, 30).unwrap()
        );

        let rolled_forward: KnowledgeTime = "2024-02-28T23:30:00-02:00".parse().unwrap();
        assert_eq!(
            rolled_forward.utc_date(),
            CivilDate::new(2024, Month::FEBRUARY, 29).unwrap()
        );

        let rolled_backward: KnowledgeTime = "2024-03-01T00:30:00+02:00".parse().unwrap();
        assert_eq!(
            rolled_backward.utc_date(),
            CivilDate::new(2024, Month::FEBRUARY, 29).unwrap()
        );
    }

    #[test]
    fn rejected_text_diagnostics_are_bounded() {
        let oversized = "x".repeat(10_000);
        let error = oversized.parse::<KnowledgeTime>().unwrap_err();
        assert!(
            error.rejected_text().unwrap().chars().count()
                <= InvalidKnowledgeTime::MAX_DIAGNOSTIC_CHARS + 1
        );
        assert!(error.to_string().len() <= 512);
    }

    proptest! {
        #[test]
        fn numeric_text_and_json_round_trip(
            nanoseconds in KnowledgeTime::MIN_UNIX_NANOSECONDS
                ..=KnowledgeTime::MAX_UNIX_NANOSECONDS,
        ) {
            let knowledge_time = KnowledgeTime::from_unix_nanoseconds(nanoseconds).unwrap();
            let text = knowledge_time.to_string();
            prop_assert_eq!(text.parse::<KnowledgeTime>().unwrap(), knowledge_time);

            let json = serde_json::to_string(&knowledge_time).unwrap();
            prop_assert_eq!(
                serde_json::from_str::<KnowledgeTime>(&json).unwrap(),
                knowledge_time
            );
            prop_assert_eq!(json, format!("\"{text}\""));
        }
    }
}
