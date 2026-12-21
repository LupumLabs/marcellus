use std::cmp::Ordering;

use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::{CivilDate, Month};

mod calendar;

pub use calendar::{FiscalCalendar, FiscalCalendarError};

/// A closed fiscal reporting interval and the fiscal year-end in force.
///
/// Both endpoints are included. Construction rejects a start after the end;
/// one-day periods remain representable because short transition periods are
/// legitimate accounting records. Chronological ordering compares the end
/// date first, then the start and fiscal year-end to produce a total order.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub struct FiscalPeriod {
    start: CivilDate,
    end: CivilDate,
    fiscal_year_end: Month,
}

impl FiscalPeriod {
    /// Construct a closed fiscal reporting interval.
    ///
    /// # Errors
    /// Returns [`InvalidFiscalPeriod`] if `start` succeeds `end`.
    pub fn new(
        start: CivilDate,
        end: CivilDate,
        fiscal_year_end: Month,
    ) -> Result<Self, InvalidFiscalPeriod> {
        if start > end {
            Err(InvalidFiscalPeriod { start, end })
        } else {
            Ok(Self {
                start,
                end,
                fiscal_year_end,
            })
        }
    }

    #[must_use]
    pub const fn start(self) -> CivilDate {
        self.start
    }

    #[must_use]
    pub const fn end(self) -> CivilDate {
        self.end
    }

    #[must_use]
    pub const fn fiscal_year_end(self) -> Month {
        self.fiscal_year_end
    }
}

impl Ord for FiscalPeriod {
    fn cmp(&self, other: &Self) -> Ordering {
        (self.end, self.start, self.fiscal_year_end).cmp(&(
            other.end,
            other.start,
            other.fiscal_year_end,
        ))
    }
}

impl PartialOrd for FiscalPeriod {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Serialize for FiscalPeriod {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        FiscalPeriodRepr {
            start: self.start,
            end: self.end,
            fiscal_year_end: self.fiscal_year_end,
        }
        .serialize(serializer)
    }
}

impl<'de> Deserialize<'de> for FiscalPeriod {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = FiscalPeriodRepr::deserialize(deserializer)?;
        Self::new(repr.start, repr.end, repr.fiscal_year_end).map_err(serde::de::Error::custom)
    }
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct FiscalPeriodRepr {
    start: CivilDate,
    end: CivilDate,
    fiscal_year_end: Month,
}

/// A fiscal interval whose start succeeds its end.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("invalid fiscal period: start {start} succeeds end {end}")]
pub struct InvalidFiscalPeriod {
    start: CivilDate,
    end: CivilDate,
}

impl InvalidFiscalPeriod {
    #[must_use]
    pub const fn start(self) -> CivilDate {
        self.start
    }

    #[must_use]
    pub const fn end(self) -> CivilDate {
        self.end
    }
}

/// How a fiscal period advances a validated [`FiscalCalendar`].
///
/// A year-end change must use [`FiscalCalendarAdvance::YearEndChanged`]. The
/// calendar rejects both an unmarked change and a change marker whose month did
/// not change, preserving the transition in memory and serialized data.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(
    tag = "transition",
    content = "period",
    rename_all = "snake_case",
    deny_unknown_fields
)]
pub enum FiscalCalendarAdvance {
    Continuing(FiscalPeriod),
    YearEndChanged(FiscalPeriod),
}

impl FiscalCalendarAdvance {
    #[must_use]
    pub const fn period(self) -> FiscalPeriod {
        match self {
            Self::Continuing(period) | Self::YearEndChanged(period) => period,
        }
    }
}

#[cfg(test)]
mod tests;
