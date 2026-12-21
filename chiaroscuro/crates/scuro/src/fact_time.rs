use std::borrow::Cow;
use std::cmp::Ordering;
use std::fmt;
use std::str::FromStr;

use jiff::civil::Date as JiffDate;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use self::parser::parse_fact_time;
use crate::{CivilDate, Month};

mod parser;

/// Whether an economic time has a UTC designator or deliberately has no zone.
///
/// Local fact times are not assumed to be UTC. They compare only with other
/// local times; a timezone-aware ingestion edge must normalize fixed offsets to
/// UTC before constructing [`FactTime`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum FactTimeBasis {
    Local,
    Utc,
}

impl fmt::Display for FactTimeBasis {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Local => f.write_str("local"),
            Self::Utc => f.write_str("UTC"),
        }
    }
}

/// A nanosecond-resolution economic datetime with explicit zone presence.
///
/// Text is the canonical four-digit-year XBRL OIM shape
/// `YYYY-MM-DDTHH:MM:SS[.fraction][Z]`. A missing `Z` is meaningful local time,
/// not an invitation to apply the host timezone. Fixed-offset source values
/// are normalized to UTC by the ingestion edge; raw source text retains the
/// original offset.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FactTime {
    date: CivilDate,
    hour: u8,
    minute: u8,
    second: u8,
    nanosecond: u32,
    basis: FactTimeBasis,
}

impl FactTime {
    /// Construct an economic datetime from already validated civil components.
    ///
    /// # Errors
    /// Returns [`InvalidFactTime`] when a clock component is outside its civil
    /// range. Leap-second notation is not supported.
    pub const fn new(
        date: CivilDate,
        hour: u8,
        minute: u8,
        second: u8,
        nanosecond: u32,
        basis: FactTimeBasis,
    ) -> Result<Self, InvalidFactTime> {
        if hour > 23 {
            return Err(InvalidFactTime::HourOutOfRange { hour });
        }
        if minute > 59 {
            return Err(InvalidFactTime::MinuteOutOfRange { minute });
        }
        if second > 59 {
            return Err(InvalidFactTime::SecondOutOfRange { second });
        }
        if nanosecond > 999_999_999 {
            return Err(InvalidFactTime::NanosecondOutOfRange { nanosecond });
        }
        Ok(Self {
            date,
            hour,
            minute,
            second,
            nanosecond,
            basis,
        })
    }

    /// Midnight at the start of an unzoned civil date.
    #[must_use]
    pub const fn local_midnight(date: CivilDate) -> Self {
        Self {
            date,
            hour: 0,
            minute: 0,
            second: 0,
            nanosecond: 0,
            basis: FactTimeBasis::Local,
        }
    }

    /// Convert an unzoned XBRL `startDate` shorthand to its semantic endpoint.
    #[must_use]
    pub const fn from_xbrl_start_date(date: CivilDate) -> Self {
        Self::local_midnight(date)
    }

    /// Convert an unzoned XBRL `endDate` or `instant` date shorthand.
    ///
    /// XBRL interprets these date-only values as midnight at the end of the
    /// named date, represented as midnight at the start of the following date.
    ///
    /// # Errors
    /// Returns [`InvalidFactTime::EndDateOutOfRange`] when `date` is
    /// `9999-12-31`, whose following midnight is outside the supported
    /// four-digit-year range.
    pub fn from_xbrl_end_or_instant_date(date: CivilDate) -> Result<Self, InvalidFactTime> {
        let next = next_civil_date(date).ok_or(InvalidFactTime::EndDateOutOfRange { date })?;
        Ok(Self::local_midnight(next))
    }

    #[must_use]
    pub const fn date(self) -> CivilDate {
        self.date
    }

    #[must_use]
    pub const fn hour(self) -> u8 {
        self.hour
    }

    #[must_use]
    pub const fn minute(self) -> u8 {
        self.minute
    }

    #[must_use]
    pub const fn second(self) -> u8 {
        self.second
    }

    #[must_use]
    pub const fn nanosecond(self) -> u32 {
        self.nanosecond
    }

    #[must_use]
    pub const fn basis(self) -> FactTimeBasis {
        self.basis
    }

    /// Compare economic endpoints only when both use the same time basis.
    ///
    /// Local and UTC values are deliberately incomparable because the local
    /// value has no offset from which an instant could be inferred.
    #[must_use]
    pub fn checked_cmp(self, other: Self) -> Option<Ordering> {
        (self.basis == other.basis).then(|| self.components().cmp(&other.components()))
    }

    fn components(self) -> (CivilDate, u8, u8, u8, u32) {
        (
            self.date,
            self.hour,
            self.minute,
            self.second,
            self.nanosecond,
        )
    }
}

fn next_civil_date(date: CivilDate) -> Option<CivilDate> {
    let year = i16::try_from(date.year()).ok()?;
    let month = i8::try_from(date.month().number()).ok()?;
    let day = i8::try_from(date.day()).ok()?;
    let next = JiffDate::new(year, month, day).ok()?.tomorrow().ok()?;
    let year = u16::try_from(next.year()).ok()?;
    let month = Month::new(u8::try_from(next.month()).ok()?).ok()?;
    let day = u8::try_from(next.day()).ok()?;
    CivilDate::new(year, month, day).ok()
}

impl fmt::Display for FactTime {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "{}T{:02}:{:02}:{:02}",
            self.date, self.hour, self.minute, self.second
        )?;
        if self.nanosecond != 0 {
            let mut fraction = self.nanosecond;
            let mut width = 9;
            while fraction.is_multiple_of(10) {
                fraction /= 10;
                width -= 1;
            }
            write!(f, ".{fraction:0width$}")?;
        }
        if self.basis == FactTimeBasis::Utc {
            f.write_str("Z")?;
        }
        Ok(())
    }
}

impl FromStr for FactTime {
    type Err = InvalidFactTime;

    fn from_str(value: &str) -> Result<Self, Self::Err> {
        parse_fact_time(value).ok_or_else(|| InvalidFactTime::invalid_text(value))
    }
}

impl Serialize for FactTime {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.collect_str(self)
    }
}

impl<'de> Deserialize<'de> for FactTime {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        value.parse().map_err(serde::de::Error::custom)
    }
}

/// Why an economic datetime could not be represented.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFactTime {
    #[error("fact-time hour {hour} is outside 0 through 23")]
    HourOutOfRange { hour: u8 },
    #[error("fact-time minute {minute} is outside 0 through 59")]
    MinuteOutOfRange { minute: u8 },
    #[error("fact-time second {second} is outside 0 through 59")]
    SecondOutOfRange { second: u8 },
    #[error("fact-time nanosecond {nanosecond} is outside 0 through 999999999")]
    NanosecondOutOfRange { nanosecond: u32 },
    #[error("XBRL end or instant date {date} has no following four-digit-year midnight")]
    EndDateOutOfRange { date: CivilDate },
    #[error("invalid fact time {value:?}: expected canonical YYYY-MM-DDTHH:MM:SS[.fraction][Z]")]
    InvalidText { value: String },
}

impl InvalidFactTime {
    const MAX_DIAGNOSTIC_CHARS: usize = 64;

    fn invalid_text(value: &str) -> Self {
        let mut kept: String = value.chars().take(Self::MAX_DIAGNOSTIC_CHARS).collect();
        if value.chars().nth(Self::MAX_DIAGNOSTIC_CHARS).is_some() {
            kept.push('…');
        }
        Self::InvalidText { value: kept }
    }

    /// Rejected text when canonical parsing failed.
    #[must_use]
    pub fn rejected_text(&self) -> Option<&str> {
        match self {
            Self::InvalidText { value } => Some(value),
            _ => None,
        }
    }
}

/// A non-zero half-open interval between comparable economic endpoints.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FactDuration {
    start: FactTime,
    end: FactTime,
}

impl FactDuration {
    /// Construct a half-open interval `[start, end)`.
    ///
    /// # Errors
    /// Returns [`InvalidFactDuration`] when the endpoints use different time
    /// bases or `end` does not succeed `start`.
    pub fn new(start: FactTime, end: FactTime) -> Result<Self, InvalidFactDuration> {
        if start.basis() != end.basis() {
            return Err(InvalidFactDuration::MixedTimeBasis {
                start: start.basis(),
                end: end.basis(),
            });
        }
        if start.checked_cmp(end) != Some(Ordering::Less) {
            return Err(InvalidFactDuration::NonPositive { start, end });
        }
        Ok(Self { start, end })
    }

    #[must_use]
    pub const fn start(self) -> FactTime {
        self.start
    }

    #[must_use]
    pub const fn end(self) -> FactTime {
        self.end
    }

    #[must_use]
    pub const fn basis(self) -> FactTimeBasis {
        self.start.basis()
    }
}

impl Serialize for FactDuration {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        FactDurationRepr {
            start: self.start,
            end: self.end,
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for FactDuration {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = FactDurationRepr::deserialize(deserializer)?;
        Self::new(repr.start, repr.end).map_err(serde::de::Error::custom)
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct FactDurationRepr {
    start: FactTime,
    end: FactTime,
}

/// Why a fact duration could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFactDuration {
    #[error("fact duration mixes {start} start time with {end} end time")]
    MixedTimeBasis {
        start: FactTimeBasis,
        end: FactTimeBasis,
    },
    #[error("fact duration end {end} does not succeed start {start}")]
    NonPositive { start: FactTime, end: FactTime },
}

/// The economic applicability of a reported fact.
///
/// Instant and duration are distinct variants rather than a nullable start.
/// `Forever` preserves the XBRL duration period with no finite endpoints.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(
    tag = "kind",
    content = "value",
    rename_all = "snake_case",
    deny_unknown_fields
)]
pub enum FactPeriod {
    Instant(FactTime),
    Duration(FactDuration),
    Forever,
}

impl FactPeriod {
    #[must_use]
    pub const fn instant(at: FactTime) -> Self {
        Self::Instant(at)
    }

    /// Construct a finite duration period.
    ///
    /// # Errors
    /// Returns [`InvalidFactDuration`] under the same conditions as
    /// [`FactDuration::new`].
    pub fn duration(start: FactTime, end: FactTime) -> Result<Self, InvalidFactDuration> {
        FactDuration::new(start, end).map(Self::Duration)
    }

    #[must_use]
    pub const fn forever() -> Self {
        Self::Forever
    }
}

#[cfg(test)]
mod tests;
