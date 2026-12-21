use std::fmt;
use std::mem;

use serde::de::{SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::{EconomicTimeCoordinate, EconomicTimeRevision};
use crate::KnowledgeTime;

/// Bounded immutable revisions for one exact source coordinate.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct EconomicTimeStream {
    coordinate: EconomicTimeCoordinate,
    revisions: Box<[EconomicTimeRevision]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for EconomicTimeStream {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("EconomicTimeStream")
            .field("coordinate", &self.coordinate)
            .field("revisions", &self.revisions.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl EconomicTimeStream {
    pub const MAX_REVISIONS: usize = 256;
    pub const MAX_RETAINED_BYTES: usize = 2 * 1_024 * 1_024;

    /// Validate and canonicalize one revision stream.
    ///
    /// # Errors
    /// Returns [`InvalidEconomicTimeStream`] for an empty, oversized, or
    /// equal-time revision sequence.
    pub fn try_new(
        coordinate: EconomicTimeCoordinate,
        revisions: impl IntoIterator<Item = EconomicTimeRevision>,
    ) -> Result<Self, InvalidEconomicTimeStream> {
        Self::try_new_with_limits(
            coordinate,
            revisions,
            Self::MAX_REVISIONS,
            Self::MAX_RETAINED_BYTES,
        )
    }

    pub(super) fn try_new_with_limits(
        coordinate: EconomicTimeCoordinate,
        revisions: impl IntoIterator<Item = EconomicTimeRevision>,
        maximum_revisions: usize,
        maximum_retained_bytes: usize,
    ) -> Result<Self, InvalidEconomicTimeStream> {
        let revisions = revisions.into_iter();
        let mut retained_bytes = mem::size_of::<Self>()
            .checked_add(coordinate.retained_bytes())
            .ok_or(InvalidEconomicTimeStream::TooManyBytes {
                maximum: maximum_retained_bytes,
            })?;
        let mut collected = Vec::with_capacity(revisions.size_hint().0.min(maximum_revisions));
        for revision in revisions {
            if collected.len() == maximum_revisions {
                return Err(InvalidEconomicTimeStream::TooManyRevisions {
                    maximum: maximum_revisions,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(revision.retained_bytes())
                .filter(|bytes| *bytes <= maximum_retained_bytes)
                .ok_or(InvalidEconomicTimeStream::TooManyBytes {
                    maximum: maximum_retained_bytes,
                })?;
            collected.push(revision);
        }
        if collected.is_empty() {
            return Err(InvalidEconomicTimeStream::Empty);
        }
        collected.sort_unstable_by_key(EconomicTimeRevision::known_at);
        if let Some(tied) = collected
            .windows(2)
            .find(|pair| pair[0].known_at() == pair[1].known_at())
        {
            return Err(InvalidEconomicTimeStream::AmbiguousRevision {
                known_at: tied[0].known_at(),
            });
        }
        Ok(Self {
            coordinate,
            revisions: collected.into_boxed_slice(),
            retained_bytes,
        })
    }

    #[must_use]
    pub const fn coordinate(&self) -> &EconomicTimeCoordinate {
        &self.coordinate
    }

    pub fn revisions(&self) -> std::slice::Iter<'_, EconomicTimeRevision> {
        self.revisions.iter()
    }

    #[must_use]
    pub fn latest_known_at(&self, as_of: KnowledgeTime) -> EconomicTimeSelection<'_> {
        let end = self
            .revisions
            .partition_point(|revision| revision.known_at() <= as_of);
        if end == 0 {
            EconomicTimeSelection::Unavailable { as_of }
        } else {
            EconomicTimeSelection::Available(EconomicTimeAt {
                coordinate: &self.coordinate,
                revision: &self.revisions[end - 1],
                as_of,
            })
        }
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

impl<'de> Deserialize<'de> for EconomicTimeStream {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = EconomicTimeStreamRepr::deserialize(deserializer)?;
        Self::try_new(repr.coordinate, repr.revisions.0).map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EconomicTimeStreamRepr {
    coordinate: EconomicTimeCoordinate,
    revisions: BoundedRevisions,
}

struct BoundedRevisions(Vec<EconomicTimeRevision>);

impl<'de> Deserialize<'de> for BoundedRevisions {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_seq(BoundedRevisionsVisitor)
    }
}

struct BoundedRevisionsVisitor;

impl<'de> Visitor<'de> for BoundedRevisionsVisitor {
    type Value = BoundedRevisions;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "at most {} economic-time revisions retaining at most {} bytes",
            EconomicTimeStream::MAX_REVISIONS,
            EconomicTimeStream::MAX_RETAINED_BYTES,
        )
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let mut revisions = Vec::with_capacity(
            sequence
                .size_hint()
                .unwrap_or(0)
                .min(EconomicTimeStream::MAX_REVISIONS),
        );
        let mut retained_bytes = 0usize;
        while let Some(revision) = sequence.next_element::<EconomicTimeRevision>()? {
            if revisions.len() == EconomicTimeStream::MAX_REVISIONS {
                return Err(serde::de::Error::custom(format_args!(
                    "economic-time revision sequence exceeds its {}-revision capacity",
                    EconomicTimeStream::MAX_REVISIONS,
                )));
            }
            retained_bytes = retained_bytes
                .checked_add(revision.retained_bytes())
                .filter(|bytes| *bytes <= EconomicTimeStream::MAX_RETAINED_BYTES)
                .ok_or_else(|| {
                    serde::de::Error::custom(format_args!(
                        "economic-time revision sequence exceeds its {}-byte capacity",
                        EconomicTimeStream::MAX_RETAINED_BYTES,
                    ))
                })?;
            revisions.push(revision);
        }
        Ok(BoundedRevisions(revisions))
    }
}

/// Why revisions could not form one causal economic-time stream.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEconomicTimeStream {
    #[error("economic-time stream requires at least one revision")]
    Empty,
    #[error("economic-time stream exceeds its {maximum}-revision capacity")]
    TooManyRevisions { maximum: usize },
    #[error("economic-time stream exceeds its {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("economic-time stream has tied revisions at {known_at}")]
    AmbiguousRevision { known_at: KnowledgeTime },
}

/// Result of cutoff selection within one economic-time stream.
#[derive(Debug, Clone, Copy)]
pub enum EconomicTimeSelection<'stream> {
    Unavailable { as_of: KnowledgeTime },
    Available(EconomicTimeAt<'stream>),
}

impl EconomicTimeSelection<'_> {
    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        match self {
            Self::Unavailable { as_of } => as_of,
            Self::Available(selected) => selected.as_of,
        }
    }
}

/// Borrowed latest-known economic-time revision and its cutoff.
#[derive(Clone, Copy)]
pub struct EconomicTimeAt<'stream> {
    coordinate: &'stream EconomicTimeCoordinate,
    revision: &'stream EconomicTimeRevision,
    as_of: KnowledgeTime,
}

impl fmt::Debug for EconomicTimeAt<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("EconomicTimeAt")
            .field("coordinate", &self.coordinate)
            .field("revision", &self.revision)
            .field("as_of", &self.as_of)
            .finish()
    }
}

impl<'stream> EconomicTimeAt<'stream> {
    #[must_use]
    pub const fn coordinate(self) -> &'stream EconomicTimeCoordinate {
        self.coordinate
    }

    #[must_use]
    pub const fn revision(self) -> &'stream EconomicTimeRevision {
        self.revision
    }

    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        self.as_of
    }
}
