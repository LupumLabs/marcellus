use serde::{Deserialize, Deserializer, Serialize};

use crate::CivilDate;

/// Inclusive lower endpoint of an economic-validity range.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(
    tag = "kind",
    content = "date",
    rename_all = "snake_case",
    deny_unknown_fields
)]
pub enum EconomicValidityStart {
    Unbounded,
    Inclusive(CivilDate),
}

/// Exclusive upper endpoint of an economic-validity range.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(
    tag = "kind",
    content = "date",
    rename_all = "snake_case",
    deny_unknown_fields
)]
pub enum EconomicValidityEnd {
    Unbounded,
    Exclusive(CivilDate),
}

/// A non-empty half-open economic date range.
///
/// Knowledge time is deliberately absent. This range answers when an assertion
/// applies economically, not when the assertion became known.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct EconomicValidity {
    start: EconomicValidityStart,
    end: EconomicValidityEnd,
}

impl EconomicValidity {
    /// Construct a half-open economic-validity range.
    ///
    /// # Errors
    /// Returns [`InvalidEconomicValidity`] when both endpoints are finite and
    /// the exclusive end does not succeed the inclusive start.
    pub fn new(
        start: EconomicValidityStart,
        end: EconomicValidityEnd,
    ) -> Result<Self, InvalidEconomicValidity> {
        match (start, end) {
            (
                EconomicValidityStart::Inclusive(finite_start),
                EconomicValidityEnd::Exclusive(finite_end),
            ) if finite_start >= finite_end => {
                return Err(InvalidEconomicValidity::NonPositive {
                    start: finite_start,
                    end: finite_end,
                });
            }
            (EconomicValidityStart::Unbounded, EconomicValidityEnd::Exclusive(finite_end))
                if is_minimum_date(finite_end) =>
            {
                return Err(InvalidEconomicValidity::EmptyBeforeMinimum { end: finite_end });
            }
            _ => {}
        }
        Ok(Self { start, end })
    }

    #[must_use]
    pub const fn unbounded() -> Self {
        Self {
            start: EconomicValidityStart::Unbounded,
            end: EconomicValidityEnd::Unbounded,
        }
    }

    #[must_use]
    pub const fn starting_at(start: CivilDate) -> Self {
        Self {
            start: EconomicValidityStart::Inclusive(start),
            end: EconomicValidityEnd::Unbounded,
        }
    }

    /// Construct a range containing every representable date before `end`.
    ///
    /// # Errors
    /// Returns [`InvalidEconomicValidity`] when `end` is the minimum
    /// representable [`CivilDate`].
    pub fn ending_before(end: CivilDate) -> Result<Self, InvalidEconomicValidity> {
        Self::new(
            EconomicValidityStart::Unbounded,
            EconomicValidityEnd::Exclusive(end),
        )
    }

    /// Construct a finite half-open range `[start, end)`.
    ///
    /// # Errors
    /// Returns [`InvalidEconomicValidity`] when `end` does not succeed `start`.
    pub fn between(start: CivilDate, end: CivilDate) -> Result<Self, InvalidEconomicValidity> {
        Self::new(
            EconomicValidityStart::Inclusive(start),
            EconomicValidityEnd::Exclusive(end),
        )
    }

    #[must_use]
    pub const fn start(self) -> EconomicValidityStart {
        self.start
    }

    #[must_use]
    pub const fn end(self) -> EconomicValidityEnd {
        self.end
    }

    #[must_use]
    pub fn contains_date(self, date: CivilDate) -> bool {
        let after_start = match self.start {
            EconomicValidityStart::Unbounded => true,
            EconomicValidityStart::Inclusive(start) => start <= date,
        };
        let before_end = match self.end {
            EconomicValidityEnd::Unbounded => true,
            EconomicValidityEnd::Exclusive(end) => date < end,
        };
        after_start && before_end
    }

    /// Test whether a non-empty closed source period is wholly contained.
    ///
    /// Reversed source endpoints are not a period and return `false`.
    #[must_use]
    pub fn contains_closed_period(self, start: CivilDate, end: CivilDate) -> bool {
        start <= end && self.contains_date(start) && self.contains_date(end)
    }
}

fn is_minimum_date(date: CivilDate) -> bool {
    date.year() == 1 && date.month() == crate::Month::JANUARY && date.day() == 1
}

impl<'de> Deserialize<'de> for EconomicValidity {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = EconomicValidityRepr::deserialize(deserializer)?;
        Self::new(repr.start, repr.end).map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EconomicValidityRepr {
    start: EconomicValidityStart,
    end: EconomicValidityEnd,
}

/// Why an economic-validity range could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEconomicValidity {
    #[error("economic-validity end {end} does not succeed start {start}")]
    NonPositive { start: CivilDate, end: CivilDate },
    #[error("economic-validity range before minimum civil date {end} is empty")]
    EmptyBeforeMinimum { end: CivilDate },
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::Month;
    use proptest::prelude::*;

    fn date(year: u16, month: Month, day: u8) -> CivilDate {
        CivilDate::new(year, month, day).unwrap()
    }

    #[test]
    fn finite_ranges_are_non_empty_and_half_open() {
        let start = date(2020, Month::JANUARY, 1);
        let boundary = date(2021, Month::JANUARY, 1);
        let next = date(2022, Month::JANUARY, 1);
        let first = EconomicValidity::between(start, boundary).unwrap();
        let second = EconomicValidity::between(boundary, next).unwrap();

        assert!(first.contains_date(start));
        assert!(!first.contains_date(boundary));
        assert!(second.contains_date(boundary));
        assert_eq!(
            EconomicValidity::between(start, start),
            Err(InvalidEconomicValidity::NonPositive { start, end: start })
        );
        assert!(EconomicValidity::between(boundary, start).is_err());
    }

    #[test]
    fn unbounded_endpoints_have_no_sentinel_dates() {
        let boundary = date(2020, Month::JANUARY, 1);
        let before = date(2019, Month::DECEMBER, 31);
        let after = date(2020, Month::JANUARY, 2);

        assert!(EconomicValidity::unbounded().contains_closed_period(before, after));
        assert!(EconomicValidity::starting_at(boundary).contains_date(after));
        assert!(!EconomicValidity::starting_at(boundary).contains_date(before));
        let ending_before = EconomicValidity::ending_before(boundary).unwrap();
        assert!(ending_before.contains_date(before));
        assert!(!ending_before.contains_date(boundary));
    }

    #[test]
    fn every_constructible_range_contains_a_representable_date() {
        let minimum = date(1, Month::JANUARY, 1);
        assert_eq!(
            EconomicValidity::ending_before(minimum),
            Err(InvalidEconomicValidity::EmptyBeforeMinimum { end: minimum })
        );
        assert_eq!(
            EconomicValidity::new(
                EconomicValidityStart::Unbounded,
                EconomicValidityEnd::Exclusive(minimum),
            ),
            Err(InvalidEconomicValidity::EmptyBeforeMinimum { end: minimum })
        );
        assert!(EconomicValidity::starting_at(minimum).contains_date(minimum));
        assert!(EconomicValidity::unbounded().contains_date(minimum));
    }

    #[test]
    fn closed_period_containment_checks_both_endpoints() {
        let validity =
            EconomicValidity::between(date(2020, Month::JANUARY, 1), date(2021, Month::JANUARY, 1))
                .unwrap();

        assert!(validity.contains_closed_period(
            date(2020, Month::JANUARY, 1),
            date(2020, Month::DECEMBER, 31),
        ));
        assert!(
            !validity.contains_closed_period(
                date(2020, Month::JANUARY, 1),
                date(2021, Month::JANUARY, 1),
            )
        );
        assert!(!validity.contains_closed_period(
            date(2020, Month::DECEMBER, 31),
            date(2020, Month::JANUARY, 1),
        ));
    }

    #[test]
    fn deserialization_revalidates_endpoint_order() {
        let validity =
            EconomicValidity::between(date(2020, Month::JANUARY, 1), date(2021, Month::JANUARY, 1))
                .unwrap();
        let json = serde_json::to_string(&validity).unwrap();
        assert_eq!(
            serde_json::from_str::<EconomicValidity>(&json).unwrap(),
            validity
        );
        assert!(
            serde_json::from_str::<EconomicValidity>(
                r#"{"start":{"kind":"inclusive","date":"2021-01-01"},"end":{"kind":"exclusive","date":"2020-01-01"}}"#,
            )
            .is_err()
        );
        assert!(
            serde_json::from_str::<EconomicValidity>(
                r#"{"start":{"kind":"unbounded"},"end":{"kind":"exclusive","date":"0001-01-01"}}"#,
            )
            .is_err()
        );
    }

    proptest! {
        #[test]
        fn finite_range_membership_matches_half_open_order(
            start_day in 1u8..=26,
            end_day in 2u8..=27,
            candidate_day in 1u8..=28,
        ) {
            prop_assume!(start_day < end_day);
            let start = date(2020, Month::JANUARY, start_day);
            let end = date(2020, Month::JANUARY, end_day);
            let candidate = date(2020, Month::JANUARY, candidate_day);
            let validity = EconomicValidity::between(start, end).unwrap();

            prop_assert_eq!(
                validity.contains_date(candidate),
                start <= candidate && candidate < end,
            );

            let json = serde_json::to_string(&validity).unwrap();
            prop_assert_eq!(
                serde_json::from_str::<EconomicValidity>(&json).unwrap(),
                validity,
            );
        }
    }
}
