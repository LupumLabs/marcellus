use std::fmt;
use std::iter;

use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::{FiscalCalendarAdvance, FiscalPeriod};
use crate::{CivilDate, Month};

/// A non-empty, chronological, bounded sequence of fiscal periods.
///
/// Periods are closed intervals and therefore must advance with
/// `next.start() > previous.end()`. Gaps are allowed because a panel may omit a
/// filing. Fiscal year-end changes require an explicit
/// [`FiscalCalendarAdvance::YearEndChanged`] marker. At most 512 periods are
/// retained, comfortably above a century of quarterly reports while bounding
/// deserialization and model input growth.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FiscalCalendar {
    first: FiscalPeriod,
    #[serde(rename = "advances")]
    rest: Vec<FiscalCalendarAdvance>,
}

impl FiscalCalendar {
    pub const MAX_PERIODS: usize = 512;

    #[must_use]
    pub const fn new(first: FiscalPeriod) -> Self {
        Self {
            first,
            rest: Vec::new(),
        }
    }

    /// Construct a calendar from its first period and explicit advances.
    ///
    /// # Errors
    /// Returns [`FiscalCalendarError`] at the first chronology, transition, or
    /// capacity violation.
    pub fn try_from_advances(
        first: FiscalPeriod,
        advances: impl IntoIterator<Item = FiscalCalendarAdvance>,
    ) -> Result<Self, FiscalCalendarError> {
        let mut calendar = Self::new(first);
        for advance in advances {
            calendar.try_push(advance)?;
        }
        Ok(calendar)
    }

    /// Append one validated calendar transition.
    ///
    /// Failure leaves the calendar unchanged.
    ///
    /// # Errors
    /// Returns [`FiscalCalendarError`] if the period overlaps or precedes the
    /// current tail, the year-end transition marker is inconsistent, or the
    /// calendar already holds [`FiscalCalendar::MAX_PERIODS`] periods.
    pub fn try_push(&mut self, advance: FiscalCalendarAdvance) -> Result<(), FiscalCalendarError> {
        if self.period_count() == Self::MAX_PERIODS {
            return Err(FiscalCalendarError::TooManyPeriods {
                maximum: Self::MAX_PERIODS,
            });
        }

        let previous = self.last();
        let next = advance.period();
        if next.start() <= previous.end() {
            return Err(FiscalCalendarError::PeriodNotAfterPrevious {
                previous_end: previous.end(),
                next_start: next.start(),
            });
        }

        match advance {
            FiscalCalendarAdvance::Continuing(_) => {
                if next.fiscal_year_end() != previous.fiscal_year_end() {
                    return Err(FiscalCalendarError::UndeclaredYearEndChange {
                        previous: previous.fiscal_year_end(),
                        next: next.fiscal_year_end(),
                    });
                }
            }
            FiscalCalendarAdvance::YearEndChanged(_) => {
                if next.fiscal_year_end() == previous.fiscal_year_end() {
                    return Err(FiscalCalendarError::UnchangedYearEnd {
                        year_end: next.fiscal_year_end(),
                    });
                }
            }
        }

        self.rest.push(advance);
        Ok(())
    }

    #[must_use]
    pub const fn first(&self) -> FiscalPeriod {
        self.first
    }

    #[must_use]
    pub fn last(&self) -> FiscalPeriod {
        self.rest
            .last()
            .map_or(self.first, |advance| advance.period())
    }

    #[must_use]
    pub fn period_count(&self) -> usize {
        self.rest.len() + 1
    }

    #[must_use = "iterators are lazy and do nothing unless consumed"]
    pub fn periods(&self) -> impl DoubleEndedIterator<Item = FiscalPeriod> + '_ {
        iter::once(self.first).chain(self.rest.iter().map(|advance| advance.period()))
    }
}

impl<'de> Deserialize<'de> for FiscalCalendar {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = FiscalCalendarRepr::deserialize(deserializer)?;
        Self::try_from_advances(repr.first, repr.advances.0).map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct FiscalCalendarRepr {
    first: FiscalPeriod,
    advances: BoundedAdvances,
}

struct BoundedAdvances(Vec<FiscalCalendarAdvance>);

impl<'de> Deserialize<'de> for BoundedAdvances {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_seq(BoundedAdvancesVisitor)
    }
}

struct BoundedAdvancesVisitor;

impl<'de> Visitor<'de> for BoundedAdvancesVisitor {
    type Value = BoundedAdvances;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "at most {} fiscal calendar advances",
            FiscalCalendar::MAX_PERIODS - 1
        )
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let maximum = FiscalCalendar::MAX_PERIODS - 1;
        let capacity = sequence.size_hint().unwrap_or(0).min(maximum);
        let mut advances = Vec::with_capacity(capacity);
        while let Some(advance) = sequence.next_element()? {
            if advances.len() == maximum {
                return Err(A::Error::custom(format_args!(
                    "fiscal calendar exceeds {} periods",
                    FiscalCalendar::MAX_PERIODS
                )));
            }
            advances.push(advance);
        }
        Ok(BoundedAdvances(advances))
    }
}

/// Why a fiscal period could not advance a [`FiscalCalendar`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum FiscalCalendarError {
    #[error(
        "fiscal period starts {next_start}, not after the previous closed period ending {previous_end}"
    )]
    PeriodNotAfterPrevious {
        previous_end: CivilDate,
        next_start: CivilDate,
    },
    #[error("fiscal year-end changed from {previous} to {next} without a transition marker")]
    UndeclaredYearEndChange { previous: Month, next: Month },
    #[error("fiscal year-end transition marker did not change month {year_end}")]
    UnchangedYearEnd { year_end: Month },
    #[error("fiscal calendar exceeds its {maximum}-period capacity")]
    TooManyPeriods { maximum: usize },
}
