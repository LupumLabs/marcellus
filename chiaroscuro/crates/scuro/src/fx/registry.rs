use std::fmt;
use std::mem;

use serde::de::{SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use crate::KnowledgeTime;

use super::{FxRateCoordinate, FxRateError, FxRateStream, SelectedFxRate, selection};

/// Canonical bounded exact-coordinate FX rate registry.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct FxRates {
    streams: Box<[FxRateStream]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for FxRates {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FxRates")
            .field("streams", &self.streams.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl FxRates {
    pub const MAX_STREAMS: usize = 65_536;
    pub const MAX_RETAINED_BYTES: usize = 128 * 1_024 * 1_024;

    /// Validate and canonicalize exact-coordinate FX streams.
    ///
    /// # Errors
    /// Returns [`InvalidFxRates`] for an empty, oversized, or duplicate table.
    pub fn try_new(
        streams: impl IntoIterator<Item = FxRateStream>,
    ) -> Result<Self, InvalidFxRates> {
        Self::try_new_with_limits(streams, Self::MAX_STREAMS, Self::MAX_RETAINED_BYTES)
    }

    pub(super) fn try_new_with_limits(
        streams: impl IntoIterator<Item = FxRateStream>,
        maximum_streams: usize,
        maximum_retained_bytes: usize,
    ) -> Result<Self, InvalidFxRates> {
        let streams = streams.into_iter();
        let mut retained_bytes = mem::size_of::<Self>();
        let mut collected = Vec::with_capacity(streams.size_hint().0.min(maximum_streams));
        for stream in streams {
            if collected.len() == maximum_streams {
                return Err(InvalidFxRates::TooManyStreams {
                    maximum: maximum_streams,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(stream.retained_bytes())
                .filter(|bytes| *bytes <= maximum_retained_bytes)
                .ok_or(InvalidFxRates::TooManyBytes {
                    maximum: maximum_retained_bytes,
                })?;
            collected.push(stream);
        }
        if collected.is_empty() {
            return Err(InvalidFxRates::Empty);
        }
        collected.sort_unstable_by(|left, right| left.coordinate().cmp(right.coordinate()));
        if let Some(duplicate) = collected
            .windows(2)
            .find(|pair| pair[0].coordinate() == pair[1].coordinate())
        {
            return Err(InvalidFxRates::DuplicateCoordinate {
                coordinate: duplicate[0].coordinate().clone(),
            });
        }
        Ok(Self {
            streams: collected.into_boxed_slice(),
            retained_bytes,
        })
    }

    pub fn streams(&self) -> std::slice::Iter<'_, FxRateStream> {
        self.streams.iter()
    }

    pub(super) fn stream_for(&self, coordinate: &FxRateCoordinate) -> Option<&FxRateStream> {
        self.streams
            .binary_search_by(|stream| stream.coordinate().cmp(coordinate))
            .ok()
            .map(|index| &self.streams[index])
    }

    /// Select the exact directional rate known at `as_of`.
    ///
    /// # Errors
    /// Returns [`FxRateError`] for a missing coordinate, unavailable revision,
    /// or selected withdrawal. Opposite-direction rates are never consulted.
    pub fn rate_at(
        &self,
        coordinate: &FxRateCoordinate,
        as_of: KnowledgeTime,
    ) -> Result<SelectedFxRate<'_>, FxRateError> {
        selection::select(self, coordinate, as_of)
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

impl<'de> Deserialize<'de> for FxRates {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let streams = BoundedStreams::deserialize(deserializer)?;
        Self::try_new(streams.0).map_err(serde::de::Error::custom)
    }
}

struct BoundedStreams(Vec<FxRateStream>);

impl<'de> Deserialize<'de> for BoundedStreams {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_seq(BoundedStreamsVisitor)
    }
}

struct BoundedStreamsVisitor;

impl<'de> Visitor<'de> for BoundedStreamsVisitor {
    type Value = BoundedStreams;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "at most {} FX streams retaining at most {} bytes",
            FxRates::MAX_STREAMS,
            FxRates::MAX_RETAINED_BYTES,
        )
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let mut streams =
            Vec::with_capacity(sequence.size_hint().unwrap_or(0).min(FxRates::MAX_STREAMS));
        let mut retained_bytes = 0usize;
        while let Some(stream) = sequence.next_element::<FxRateStream>()? {
            if streams.len() == FxRates::MAX_STREAMS {
                return Err(serde::de::Error::custom(format_args!(
                    "FX rate registry exceeds its {}-stream capacity",
                    FxRates::MAX_STREAMS,
                )));
            }
            retained_bytes = retained_bytes
                .checked_add(stream.retained_bytes())
                .filter(|bytes| *bytes <= FxRates::MAX_RETAINED_BYTES)
                .ok_or_else(|| {
                    serde::de::Error::custom(format_args!(
                        "FX rate registry exceeds its {}-byte capacity",
                        FxRates::MAX_RETAINED_BYTES,
                    ))
                })?;
            streams.push(stream);
        }
        Ok(BoundedStreams(streams))
    }
}

/// Why streams could not form one canonical bounded FX registry.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFxRates {
    #[error("FX rates require at least one revision stream")]
    Empty,
    #[error("FX rates exceed their {maximum}-stream capacity")]
    TooManyStreams { maximum: usize },
    #[error("FX rates exceed their {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("FX rates repeat exact coordinate {coordinate:?}")]
    DuplicateCoordinate { coordinate: FxRateCoordinate },
}
