use std::fmt;
use std::mem;

use serde::de::{SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::{
    CurrencyResolutionCoordinate, CurrencyResolutionCoordinateRef, CurrencyResolutionError,
    CurrencyResolutionStream, ResolvedCurrency, resolution,
};
use crate::TimedMonetaryObservation;

/// Canonical bounded currency-resolution streams for normalization profiles.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct CurrencyResolutions {
    streams: Box<[CurrencyResolutionStream]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for CurrencyResolutions {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("CurrencyResolutions")
            .field("streams", &self.streams.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl CurrencyResolutions {
    pub const MAX_STREAMS: usize = 65_536;
    pub const MAX_RETAINED_BYTES: usize = 128 * 1_024 * 1_024;

    /// Validate and canonicalize exact-coordinate resolution streams.
    ///
    /// # Errors
    /// Returns [`InvalidCurrencyResolutions`] for empty, oversized, or
    /// duplicate source coordinates.
    pub fn try_new(
        streams: impl IntoIterator<Item = CurrencyResolutionStream>,
    ) -> Result<Self, InvalidCurrencyResolutions> {
        Self::try_new_with_limits(streams, Self::MAX_STREAMS, Self::MAX_RETAINED_BYTES)
    }

    pub(super) fn try_new_with_limits(
        streams: impl IntoIterator<Item = CurrencyResolutionStream>,
        maximum_streams: usize,
        maximum_retained_bytes: usize,
    ) -> Result<Self, InvalidCurrencyResolutions> {
        let streams = streams.into_iter();
        let mut retained_bytes = mem::size_of::<Self>();
        let mut collected = Vec::with_capacity(streams.size_hint().0.min(maximum_streams));
        for stream in streams {
            if collected.len() == maximum_streams {
                return Err(InvalidCurrencyResolutions::TooManyStreams {
                    maximum: maximum_streams,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(stream.retained_bytes())
                .filter(|bytes| *bytes <= maximum_retained_bytes)
                .ok_or(InvalidCurrencyResolutions::TooManyBytes {
                    maximum: maximum_retained_bytes,
                })?;
            collected.push(stream);
        }
        if collected.is_empty() {
            return Err(InvalidCurrencyResolutions::Empty);
        }
        collected.sort_unstable_by(|left, right| left.coordinate().cmp(right.coordinate()));
        if let Some(duplicate) = collected
            .windows(2)
            .find(|pair| pair[0].coordinate() == pair[1].coordinate())
        {
            return Err(InvalidCurrencyResolutions::DuplicateCoordinate {
                coordinate: duplicate[0].coordinate().clone(),
            });
        }

        Ok(Self {
            streams: collected.into_boxed_slice(),
            retained_bytes,
        })
    }

    pub fn streams(&self) -> std::slice::Iter<'_, CurrencyResolutionStream> {
        self.streams.iter()
    }

    pub(super) fn stream_for(
        &self,
        coordinate: CurrencyResolutionCoordinateRef<'_>,
    ) -> Option<&CurrencyResolutionStream> {
        self.streams
            .binary_search_by(|stream| stream.coordinate().cmp_ref(coordinate))
            .ok()
            .map(|index| &self.streams[index])
    }

    /// Resolve currency for a monetary observation with selected economic time.
    ///
    /// # Errors
    /// Returns [`CurrencyResolutionError`] when the selected revision cannot
    /// resolve the observation's complete economic time at the shared cutoff.
    pub fn resolve<'resolutions, 'profile, 'observation>(
        &'resolutions self,
        timed: TimedMonetaryObservation<'profile, 'observation>,
    ) -> Result<ResolvedCurrency<'resolutions, 'profile, 'observation>, CurrencyResolutionError>
    {
        resolution::resolve(self, timed)
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

impl<'de> Deserialize<'de> for CurrencyResolutions {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let streams = BoundedStreams::deserialize(deserializer)?;
        Self::try_new(streams.0).map_err(serde::de::Error::custom)
    }
}

struct BoundedStreams(Vec<CurrencyResolutionStream>);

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
            "at most {} currency-resolution streams retaining at most {} bytes",
            CurrencyResolutions::MAX_STREAMS,
            CurrencyResolutions::MAX_RETAINED_BYTES,
        )
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let mut streams = Vec::with_capacity(
            sequence
                .size_hint()
                .unwrap_or(0)
                .min(CurrencyResolutions::MAX_STREAMS),
        );
        let mut retained_bytes = 0usize;
        while let Some(stream) = sequence.next_element::<CurrencyResolutionStream>()? {
            if streams.len() == CurrencyResolutions::MAX_STREAMS {
                return Err(serde::de::Error::custom(format_args!(
                    "currency-resolution sequence exceeds its {}-stream capacity",
                    CurrencyResolutions::MAX_STREAMS,
                )));
            }
            retained_bytes = retained_bytes
                .checked_add(stream.retained_bytes())
                .filter(|bytes| *bytes <= CurrencyResolutions::MAX_RETAINED_BYTES)
                .ok_or_else(|| {
                    serde::de::Error::custom(format_args!(
                        "currency-resolution sequence exceeds its {}-byte capacity",
                        CurrencyResolutions::MAX_RETAINED_BYTES,
                    ))
                })?;
            streams.push(stream);
        }
        Ok(BoundedStreams(streams))
    }
}

/// Why streams could not form one canonical bounded resolution registry.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCurrencyResolutions {
    #[error("currency resolutions require at least one revision stream")]
    Empty,
    #[error("currency resolutions exceed their {maximum}-stream capacity")]
    TooManyStreams { maximum: usize },
    #[error("currency resolutions exceed their {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("currency resolutions repeat exact source coordinate {coordinate:?}")]
    DuplicateCoordinate {
        coordinate: CurrencyResolutionCoordinate,
    },
}
