use serde::Serialize;

use super::{
    MAX_ANNUAL_PERIOD_DAYS, MIN_ANNUAL_PERIOD_DAYS, inclusive_period_days,
    is_annual_period_duration,
};
use crate::{CivilDate, Currency, EconomicPeriod, Money, MoneyError, Month};

/// Trailing-twelve-month flow derived from a prior full fiscal year and two
/// aligned year-to-date interim observations (`FY_prev + YTD_curr - YTD_prev`).
///
/// Implements Graham and Dodd's calendar-alignment procedure (Ch. 49, p. 656)
/// while rejecting short or extended prior fiscal years, misaligned interim
/// boundaries, overlapping windows, or mixed currencies.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct TrailingTwelveMonthFlow {
    prior_full_year_period: EconomicPeriod,
    prior_ytd_period: EconomicPeriod,
    current_ytd_period: EconomicPeriod,
    derived_period: EconomicPeriod,
    prior_full_year_amount: Money,
    prior_ytd_amount: Money,
    current_ytd_amount: Money,
    ttm_amount: Money,
}

impl TrailingTwelveMonthFlow {
    /// Construct an aligned trailing-twelve-month flow.
    ///
    /// Calendar invariants:
    /// * `prior_full_year_period` spans an annual reporting duration
    ///   ([`MIN_ANNUAL_PERIOD_DAYS`]..=[`MAX_ANNUAL_PERIOD_DAYS`] inclusive days).
    /// * `prior_ytd_period` starts on `prior_full_year_period.start()` and ends
    ///   strictly before `prior_full_year_period.end()`.
    /// * `current_ytd_period` starts on the calendar day immediately following
    ///   `prior_full_year_period.end()`.
    /// * `current_ytd_period.end()` falls exactly one calendar year after
    ///   `prior_ytd_period.end()`: month-end dates align to the corresponding
    ///   month-end in the following year (including leap-year Feb 28/29), while
    ///   non-month-end dates require the exact same calendar month and day.
    ///
    /// # Errors
    /// Returns [`InvalidTrailingTwelveMonthFlow`] when calendar alignment or
    /// exact single-currency arithmetic fails.
    pub fn try_new(
        prior_full_year_period: EconomicPeriod,
        prior_full_year_amount: Money,
        prior_ytd_period: EconomicPeriod,
        prior_ytd_amount: Money,
        current_ytd_period: EconomicPeriod,
        current_ytd_amount: Money,
    ) -> Result<Self, InvalidTrailingTwelveMonthFlow> {
        let full_year_days = inclusive_period_days(prior_full_year_period);
        if !is_annual_period_duration(full_year_days) {
            return Err(InvalidTrailingTwelveMonthFlow::InvalidFullYearDuration {
                period: prior_full_year_period,
                days: full_year_days,
            });
        }

        if prior_ytd_period.start() != prior_full_year_period.start()
            || prior_ytd_period.end() >= prior_full_year_period.end()
        {
            return Err(InvalidTrailingTwelveMonthFlow::PriorYtdNotProperPrefix {
                prior_full_year: prior_full_year_period,
                prior_ytd: prior_ytd_period,
            });
        }

        let Some(expected_current_start) = prior_full_year_period.end().next_day() else {
            return Err(InvalidTrailingTwelveMonthFlow::CalendarRangeExceeded);
        };
        if current_ytd_period.start() != expected_current_start {
            return Err(InvalidTrailingTwelveMonthFlow::NonContiguousFiscalYear {
                prior_full_year_end: prior_full_year_period.end(),
                current_ytd_start: current_ytd_period.start(),
            });
        }

        let Some(expected_interim_end) = next_year_aligned_end(prior_ytd_period.end()) else {
            return Err(InvalidTrailingTwelveMonthFlow::CalendarRangeExceeded);
        };
        if current_ytd_period.end() != expected_interim_end {
            return Err(InvalidTrailingTwelveMonthFlow::UnalignedInterimEnd {
                prior_ytd_end: prior_ytd_period.end(),
                current_ytd_end: current_ytd_period.end(),
            });
        }

        let Some(derived_start) = prior_ytd_period.end().next_day() else {
            return Err(InvalidTrailingTwelveMonthFlow::CalendarRangeExceeded);
        };
        let derived_period = EconomicPeriod::new(derived_start, current_ytd_period.end())
            .map_err(|_| InvalidTrailingTwelveMonthFlow::CalendarRangeExceeded)?;

        let ttm_amount = Money::checked_sum(
            prior_full_year_amount,
            [current_ytd_amount, -prior_ytd_amount],
        )?;

        Ok(Self {
            prior_full_year_period,
            prior_ytd_period,
            current_ytd_period,
            derived_period,
            prior_full_year_amount,
            prior_ytd_amount,
            current_ytd_amount,
            ttm_amount,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.ttm_amount.currency()
    }

    #[must_use]
    pub const fn prior_full_year_period(self) -> EconomicPeriod {
        self.prior_full_year_period
    }

    #[must_use]
    pub const fn prior_ytd_period(self) -> EconomicPeriod {
        self.prior_ytd_period
    }

    #[must_use]
    pub const fn current_ytd_period(self) -> EconomicPeriod {
        self.current_ytd_period
    }

    #[must_use]
    pub const fn derived_period(self) -> EconomicPeriod {
        self.derived_period
    }

    #[must_use]
    pub const fn prior_full_year_amount(self) -> Money {
        self.prior_full_year_amount
    }

    #[must_use]
    pub const fn prior_ytd_amount(self) -> Money {
        self.prior_ytd_amount
    }

    #[must_use]
    pub const fn current_ytd_amount(self) -> Money {
        self.current_ytd_amount
    }

    #[must_use]
    pub const fn ttm_amount(self) -> Money {
        self.ttm_amount
    }
}

/// Why a trailing-twelve-month flow could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidTrailingTwelveMonthFlow {
    #[error(
        "prior full-year period {period:?} spans {days} inclusive days; expected {MIN_ANNUAL_PERIOD_DAYS}..={MAX_ANNUAL_PERIOD_DAYS}"
    )]
    InvalidFullYearDuration { period: EconomicPeriod, days: i64 },
    #[error(
        "prior YTD period {prior_ytd:?} must start with and end strictly inside prior full year {prior_full_year:?}"
    )]
    PriorYtdNotProperPrefix {
        prior_full_year: EconomicPeriod,
        prior_ytd: EconomicPeriod,
    },
    #[error(
        "current YTD start {current_ytd_start} must immediately follow prior full year end {prior_full_year_end}"
    )]
    NonContiguousFiscalYear {
        prior_full_year_end: CivilDate,
        current_ytd_start: CivilDate,
    },
    #[error(
        "current YTD end {current_ytd_end} does not align one calendar year after prior YTD end {prior_ytd_end}"
    )]
    UnalignedInterimEnd {
        prior_ytd_end: CivilDate,
        current_ytd_end: CivilDate,
    },
    #[error("derived trailing-twelve-month calendar range exceeded civil date bounds")]
    CalendarRangeExceeded,
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

const fn is_leap_year(year: u16) -> bool {
    (year.is_multiple_of(4) && !year.is_multiple_of(100)) || year.is_multiple_of(400)
}

const fn days_in_month(year: u16, month: Month) -> u8 {
    match month.number() {
        1 | 3 | 5 | 7 | 8 | 10 | 12 => 31,
        4 | 6 | 9 | 11 => 30,
        2 => {
            if is_leap_year(year) {
                29
            } else {
                28
            }
        }
        _ => unreachable!(),
    }
}

fn next_year_aligned_end(prior_end: CivilDate) -> Option<CivilDate> {
    let next_year = prior_end.year().checked_add(1)?;
    let month = prior_end.month();
    let target_day = if prior_end.day() == days_in_month(prior_end.year(), month) {
        days_in_month(next_year, month)
    } else {
        prior_end.day()
    };
    CivilDate::new(next_year, month, target_day).ok()
}
