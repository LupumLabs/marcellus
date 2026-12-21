use std::borrow::Cow;
use std::mem;

use serde::{Deserialize, Deserializer, Serialize};

use crate::{CivilDate, Currency, PeriodRatePolicyId};

use super::RequiredFxConversion;

/// Opaque identity of one FX observation series.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct FxSeriesId(Box<str>);

impl FxSeriesId {
    pub const MAX_BYTES: usize = 256;

    /// Construct a bounded, non-blank series identity.
    ///
    /// # Errors
    /// Returns [`InvalidFxSeriesId`] when `value` is blank or oversized.
    pub fn new(value: &str) -> Result<Self, InvalidFxSeriesId> {
        if value.trim().is_empty() {
            return Err(InvalidFxSeriesId::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidFxSeriesId::TooLong {
                length: value.len(),
                maximum: Self::MAX_BYTES,
            });
        }
        Ok(Self(value.into()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl<'de> Deserialize<'de> for FxSeriesId {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why an FX series identity could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFxSeriesId {
    #[error("FX series identity must not be blank")]
    Empty,
    #[error("FX series identity is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
}

/// Validated exact closed period and its aggregation-policy identity.
///
/// ```compile_fail
/// use scuro::{CivilDate, FxRatePeriod, PeriodRatePolicyId};
///
/// let start: CivilDate = "2025-12-31".parse().unwrap();
/// let end: CivilDate = "2025-01-01".parse().unwrap();
/// let rate_policy = PeriodRatePolicyId::new("daily-mean-v1").unwrap();
/// let _ = FxRatePeriod { start, end, rate_policy };
/// ```
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct FxRatePeriod {
    start: CivilDate,
    end: CivilDate,
    rate_policy: PeriodRatePolicyId,
}

impl FxRatePeriod {
    /// Construct an exact closed-period rate coordinate.
    ///
    /// # Errors
    /// Returns [`InvalidFxRateBasis`] when `end` precedes `start`.
    pub fn new(
        start: CivilDate,
        end: CivilDate,
        rate_policy: PeriodRatePolicyId,
    ) -> Result<Self, InvalidFxRateBasis> {
        if start > end {
            return Err(InvalidFxRateBasis::ReversedPeriod { start, end });
        }
        Ok(Self {
            start,
            end,
            rate_policy,
        })
    }

    #[must_use]
    pub const fn start(&self) -> CivilDate {
        self.start
    }

    #[must_use]
    pub const fn end(&self) -> CivilDate {
        self.end
    }

    #[must_use]
    pub const fn rate_policy(&self) -> &PeriodRatePolicyId {
        &self.rate_policy
    }
}

impl<'de> Deserialize<'de> for FxRatePeriod {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = FxRatePeriodRepr::deserialize(deserializer)?;
        Self::new(repr.start, repr.end, repr.rate_policy).map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
struct FxRatePeriodRepr {
    start: CivilDate,
    end: CivilDate,
    rate_policy: PeriodRatePolicyId,
}

/// Temporal basis and exact economic coordinate of one FX rate.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum FxRateBasis {
    InstantClosing {
        date: CivilDate,
    },
    ExactPeriod {
        #[serde(flatten)]
        period: FxRatePeriod,
    },
}

impl FxRateBasis {
    #[must_use]
    pub const fn instant_closing(date: CivilDate) -> Self {
        Self::InstantClosing { date }
    }

    /// Construct an exact closed-period rate coordinate.
    ///
    /// # Errors
    /// Returns [`InvalidFxRateBasis`] when `end` precedes `start`.
    pub fn exact_period(
        start: CivilDate,
        end: CivilDate,
        rate_policy: PeriodRatePolicyId,
    ) -> Result<Self, InvalidFxRateBasis> {
        FxRatePeriod::new(start, end, rate_policy).map(|period| Self::ExactPeriod { period })
    }

    #[must_use]
    pub const fn closing_date(&self) -> Option<CivilDate> {
        match self {
            Self::InstantClosing { date } => Some(*date),
            Self::ExactPeriod { .. } => None,
        }
    }

    #[must_use]
    pub const fn exact_period_dates(&self) -> Option<(CivilDate, CivilDate)> {
        match self {
            Self::InstantClosing { .. } => None,
            Self::ExactPeriod { period } => Some((period.start(), period.end())),
        }
    }

    #[must_use]
    pub const fn rate_policy(&self) -> Option<&PeriodRatePolicyId> {
        match self {
            Self::InstantClosing { .. } => None,
            Self::ExactPeriod { period } => Some(period.rate_policy()),
        }
    }

    fn retained_bytes(&self) -> usize {
        match self {
            Self::InstantClosing { .. } => 0,
            Self::ExactPeriod { period } => period.rate_policy().as_str().len(),
        }
    }
}

/// Why an FX temporal basis could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFxRateBasis {
    #[error("FX period ends {end} before it starts {start}")]
    ReversedPeriod { start: CivilDate, end: CivilDate },
}

/// Directional identity of one exact FX observation stream.
///
/// A rate is target-currency units per one source-currency unit. Equal
/// currencies are excluded because identity conversion consults no FX series.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(deny_unknown_fields)]
pub struct FxRateCoordinate {
    series: FxSeriesId,
    source: Currency,
    target: Currency,
    basis: FxRateBasis,
}

impl FxRateCoordinate {
    /// Construct a directional rate coordinate.
    ///
    /// # Errors
    /// Returns [`InvalidFxRateCoordinate`] when source and target are equal.
    pub fn new(
        series: FxSeriesId,
        source: Currency,
        target: Currency,
        basis: FxRateBasis,
    ) -> Result<Self, InvalidFxRateCoordinate> {
        if source == target {
            return Err(InvalidFxRateCoordinate::Identity { currency: source });
        }
        Ok(Self {
            series,
            source,
            target,
            basis,
        })
    }

    pub(super) fn for_required(
        series: FxSeriesId,
        required: RequiredFxConversion<'_, '_, '_>,
    ) -> Self {
        let source = required.source();
        Self {
            series,
            source: source.money().currency(),
            target: required.target(),
            basis: source.resolution().fx_basis(),
        }
    }

    /// Construct a directional closing-rate coordinate.
    ///
    /// # Errors
    /// Returns [`InvalidFxRateCoordinate`] when source and target are equal.
    pub fn instant_closing(
        series: FxSeriesId,
        source: Currency,
        target: Currency,
        date: CivilDate,
    ) -> Result<Self, InvalidFxRateCoordinate> {
        Self::new(series, source, target, FxRateBasis::instant_closing(date))
    }

    /// Construct a directional exact-period rate coordinate.
    ///
    /// # Errors
    /// Returns [`InvalidFxRateCoordinate`] for an identity pair or reversed
    /// period.
    pub fn exact_period(
        series: FxSeriesId,
        source: Currency,
        target: Currency,
        start: CivilDate,
        end: CivilDate,
        rate_policy: PeriodRatePolicyId,
    ) -> Result<Self, InvalidFxRateCoordinate> {
        let basis = FxRateBasis::exact_period(start, end, rate_policy).map_err(
            |InvalidFxRateBasis::ReversedPeriod { start, end }| {
                InvalidFxRateCoordinate::ReversedPeriod { start, end }
            },
        )?;
        Self::new(series, source, target, basis)
    }

    #[must_use]
    pub const fn series(&self) -> &FxSeriesId {
        &self.series
    }

    #[must_use]
    pub const fn source(&self) -> Currency {
        self.source
    }

    #[must_use]
    pub const fn target(&self) -> Currency {
        self.target
    }

    #[must_use]
    pub const fn basis(&self) -> &FxRateBasis {
        &self.basis
    }

    pub(super) fn retained_bytes(&self) -> usize {
        mem::size_of::<Self>() + self.heap_bytes()
    }

    pub(crate) fn heap_bytes(&self) -> usize {
        self.series.as_str().len() + self.basis.retained_bytes()
    }
}

impl<'de> Deserialize<'de> for FxRateCoordinate {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = FxRateCoordinateRepr::deserialize(deserializer)?;
        Self::new(repr.series, repr.source, repr.target, repr.basis)
            .map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct FxRateCoordinateRepr {
    series: FxSeriesId,
    source: Currency,
    target: Currency,
    basis: FxRateBasis,
}

/// Why a directional FX coordinate could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFxRateCoordinate {
    #[error("FX rate coordinate cannot convert {currency} to itself")]
    Identity { currency: Currency },
    #[error("FX period ends {end} before it starts {start}")]
    ReversedPeriod { start: CivilDate, end: CivilDate },
}
