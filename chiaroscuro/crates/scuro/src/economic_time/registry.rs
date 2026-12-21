use std::fmt;
use std::mem;

use serde::de::{SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::{
    EconomicTimeCoordinate, EconomicTimeCoordinateRef, EconomicTimeResolutionError,
    EconomicTimeStream, ResolvedEconomicTime, resolution,
};
use crate::{KnowledgeTime, MappedObservation};

/// Canonical bounded economic-time streams for one normalization profile.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct EconomicTimes {
    streams: Box<[EconomicTimeStream]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for EconomicTimes {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("EconomicTimes")
            .field("streams", &self.streams.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl EconomicTimes {
    pub const MAX_STREAMS: usize = 65_536;
    pub const MAX_RETAINED_BYTES: usize = 128 * 1_024 * 1_024;

    /// Validate and canonicalize exact-source economic-time streams.
    ///
    /// # Errors
    /// Returns [`InvalidEconomicTimes`] for an empty, oversized, or duplicate
    /// stream collection.
    pub fn try_new(
        streams: impl IntoIterator<Item = EconomicTimeStream>,
    ) -> Result<Self, InvalidEconomicTimes> {
        Self::try_new_with_limits(streams, Self::MAX_STREAMS, Self::MAX_RETAINED_BYTES)
    }

    pub(super) fn try_new_with_limits(
        streams: impl IntoIterator<Item = EconomicTimeStream>,
        maximum_streams: usize,
        maximum_retained_bytes: usize,
    ) -> Result<Self, InvalidEconomicTimes> {
        let streams = streams.into_iter();
        let mut retained_bytes = mem::size_of::<Self>();
        let mut collected = Vec::with_capacity(streams.size_hint().0.min(maximum_streams));
        for stream in streams {
            if collected.len() == maximum_streams {
                return Err(InvalidEconomicTimes::TooManyStreams {
                    maximum: maximum_streams,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(stream.retained_bytes())
                .filter(|bytes| *bytes <= maximum_retained_bytes)
                .ok_or(InvalidEconomicTimes::TooManyBytes {
                    maximum: maximum_retained_bytes,
                })?;
            collected.push(stream);
        }
        if collected.is_empty() {
            return Err(InvalidEconomicTimes::Empty);
        }
        collected.sort_unstable_by(|left, right| left.coordinate().cmp(right.coordinate()));
        if let Some(duplicate) = collected
            .windows(2)
            .find(|pair| pair[0].coordinate() == pair[1].coordinate())
        {
            return Err(InvalidEconomicTimes::DuplicateCoordinate {
                coordinate: duplicate[0].coordinate().clone(),
            });
        }
        Ok(Self {
            streams: collected.into_boxed_slice(),
            retained_bytes,
        })
    }

    pub fn streams(&self) -> std::slice::Iter<'_, EconomicTimeStream> {
        self.streams.iter()
    }

    pub(super) fn stream_for(
        &self,
        coordinate: EconomicTimeCoordinateRef<'_>,
    ) -> Option<&EconomicTimeStream> {
        self.streams
            .binary_search_by(|stream| stream.coordinate().cmp_ref(coordinate))
            .ok()
            .map(|index| &self.streams[index])
    }

    /// Resolve exact economic time for one mapped source observation.
    ///
    /// # Errors
    /// Returns [`EconomicTimeResolutionError`] when source and policy evidence
    /// cannot produce one causal, shape-compatible exact time.
    pub fn resolve<'profile, 'observation>(
        &'profile self,
        mapped: MappedObservation<'profile, 'observation>,
        as_of: KnowledgeTime,
    ) -> Result<ResolvedEconomicTime<'profile, 'observation>, EconomicTimeResolutionError> {
        resolution::resolve(self, mapped, as_of)
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

impl<'de> Deserialize<'de> for EconomicTimes {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let streams = BoundedStreams::deserialize(deserializer)?;
        Self::try_new(streams.0).map_err(serde::de::Error::custom)
    }
}

struct BoundedStreams(Vec<EconomicTimeStream>);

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
            "at most {} economic-time streams retaining at most {} bytes",
            EconomicTimes::MAX_STREAMS,
            EconomicTimes::MAX_RETAINED_BYTES,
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
                .min(EconomicTimes::MAX_STREAMS),
        );
        let mut retained_bytes = 0usize;
        while let Some(stream) = sequence.next_element::<EconomicTimeStream>()? {
            if streams.len() == EconomicTimes::MAX_STREAMS {
                return Err(serde::de::Error::custom(format_args!(
                    "economic-time stream sequence exceeds its {}-stream capacity",
                    EconomicTimes::MAX_STREAMS,
                )));
            }
            retained_bytes = retained_bytes
                .checked_add(stream.retained_bytes())
                .filter(|bytes| *bytes <= EconomicTimes::MAX_RETAINED_BYTES)
                .ok_or_else(|| {
                    serde::de::Error::custom(format_args!(
                        "economic-time stream sequence exceeds its {}-byte capacity",
                        EconomicTimes::MAX_RETAINED_BYTES,
                    ))
                })?;
            streams.push(stream);
        }
        Ok(BoundedStreams(streams))
    }
}

/// Why streams could not form one canonical bounded economic-time registry.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEconomicTimes {
    #[error("economic times require at least one revision stream")]
    Empty,
    #[error("economic times exceed their {maximum}-stream capacity")]
    TooManyStreams { maximum: usize },
    #[error("economic times exceed their {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("economic times repeat exact source coordinate {coordinate:?}")]
    DuplicateCoordinate { coordinate: EconomicTimeCoordinate },
}
