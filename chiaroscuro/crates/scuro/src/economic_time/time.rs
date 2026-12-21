use serde::{Deserialize, Deserializer, Serialize};

use crate::{CivilDate, MetricTemporalShape};

/// A validated non-empty closed economic interval.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct EconomicPeriod {
    start: CivilDate,
    end: CivilDate,
}

impl EconomicPeriod {
    /// Construct a closed economic interval.
    ///
    /// # Errors
    /// Returns [`InvalidEconomicPeriod`] when `end` precedes `start`.
    pub fn new(start: CivilDate, end: CivilDate) -> Result<Self, InvalidEconomicPeriod> {
        if start > end {
            return Err(InvalidEconomicPeriod::Reversed { start, end });
        }
        Ok(Self { start, end })
    }

    #[must_use]
    pub const fn start(self) -> CivilDate {
        self.start
    }

    #[must_use]
    pub const fn end(self) -> CivilDate {
        self.end
    }
}

impl<'de> Deserialize<'de> for EconomicPeriod {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = EconomicPeriodRepr::deserialize(deserializer)?;
        Self::new(repr.start, repr.end).map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EconomicPeriodRepr {
    start: CivilDate,
    end: CivilDate,
}

/// Why a closed economic interval could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEconomicPeriod {
    #[error("economic period ends {end} before it starts {start}")]
    Reversed { start: CivilDate, end: CivilDate },
}

/// Exact economic time assigned to one source observation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum EconomicTime {
    Instant {
        date: CivilDate,
    },
    Duration {
        #[serde(flatten)]
        period: EconomicPeriod,
    },
}

impl EconomicTime {
    #[must_use]
    pub const fn instant(date: CivilDate) -> Self {
        Self::Instant { date }
    }

    /// Construct an exact closed duration.
    ///
    /// # Errors
    /// Returns [`InvalidEconomicPeriod`] when `end` precedes `start`.
    pub fn duration(start: CivilDate, end: CivilDate) -> Result<Self, InvalidEconomicPeriod> {
        match EconomicPeriod::new(start, end) {
            Ok(period) => Ok(Self::Duration { period }),
            Err(error) => Err(error),
        }
    }

    #[must_use]
    pub const fn temporal_shape(self) -> MetricTemporalShape {
        match self {
            Self::Instant { .. } => MetricTemporalShape::Instant,
            Self::Duration { .. } => MetricTemporalShape::Duration,
        }
    }

    #[must_use]
    pub const fn end(self) -> CivilDate {
        match self {
            Self::Instant { date } => date,
            Self::Duration { period } => period.end(),
        }
    }

    #[must_use]
    pub const fn instant_date(self) -> Option<CivilDate> {
        match self {
            Self::Instant { date } => Some(date),
            Self::Duration { .. } => None,
        }
    }

    #[must_use]
    pub const fn period(self) -> Option<EconomicPeriod> {
        match self {
            Self::Instant { .. } => None,
            Self::Duration { period } => Some(period),
        }
    }
}
