use std::fmt;
use std::mem;

use serde::de::{SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::{FxRateCoordinate, FxRateRevision};
use crate::KnowledgeTime;

/// Bounded immutable revisions for one exact FX coordinate.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct FxRateStream {
    coordinate: FxRateCoordinate,
    revisions: Box<[FxRateRevision]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for FxRateStream {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FxRateStream")
            .field("coordinate", &self.coordinate)
            .field("revisions", &self.revisions.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl FxRateStream {
    pub const MAX_REVISIONS: usize = 256;
    pub const MAX_RETAINED_BYTES: usize = 2 * 1_024 * 1_024;

    /// Validate and canonicalize one FX revision stream.
    ///
    /// # Errors
    /// Returns [`InvalidFxRateStream`] for an empty, oversized, or tied stream.
    pub fn try_new(
        coordinate: FxRateCoordinate,
        revisions: impl IntoIterator<Item = FxRateRevision>,
    ) -> Result<Self, InvalidFxRateStream> {
        Self::try_new_with_limits(
            coordinate,
            revisions,
            Self::MAX_REVISIONS,
            Self::MAX_RETAINED_BYTES,
        )
    }

    pub(super) fn try_new_with_limits(
        coordinate: FxRateCoordinate,
        revisions: impl IntoIterator<Item = FxRateRevision>,
        maximum_revisions: usize,
        maximum_retained_bytes: usize,
    ) -> Result<Self, InvalidFxRateStream> {
        let revisions = revisions.into_iter();
        let mut retained_bytes = mem::size_of::<Self>()
            .checked_add(coordinate.retained_bytes())
            .ok_or(InvalidFxRateStream::TooManyBytes {
                maximum: maximum_retained_bytes,
            })?;
        let mut collected = Vec::with_capacity(revisions.size_hint().0.min(maximum_revisions));
        for revision in revisions {
            if collected.len() == maximum_revisions {
                return Err(InvalidFxRateStream::TooManyRevisions {
                    maximum: maximum_revisions,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(revision.retained_bytes())
                .filter(|bytes| *bytes <= maximum_retained_bytes)
                .ok_or(InvalidFxRateStream::TooManyBytes {
                    maximum: maximum_retained_bytes,
                })?;
            collected.push(revision);
        }
        if collected.is_empty() {
            return Err(InvalidFxRateStream::Empty);
        }
        collected.sort_unstable_by_key(FxRateRevision::known_at);
        if let Some(tied) = collected
            .windows(2)
            .find(|pair| pair[0].known_at() == pair[1].known_at())
        {
            return Err(InvalidFxRateStream::AmbiguousRevision {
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
    pub const fn coordinate(&self) -> &FxRateCoordinate {
        &self.coordinate
    }

    pub fn revisions(&self) -> std::slice::Iter<'_, FxRateRevision> {
        self.revisions.iter()
    }

    #[must_use]
    pub fn latest_known_at(&self, as_of: KnowledgeTime) -> FxRateSelection<'_> {
        let end = self
            .revisions
            .partition_point(|revision| revision.known_at() <= as_of);
        if end == 0 {
            FxRateSelection::Unavailable { as_of }
        } else {
            FxRateSelection::Available(FxRateAt {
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

impl<'de> Deserialize<'de> for FxRateStream {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = FxRateStreamRepr::deserialize(deserializer)?;
        Self::try_new(repr.coordinate, repr.revisions.0).map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct FxRateStreamRepr {
    coordinate: FxRateCoordinate,
    revisions: BoundedRevisions,
}

struct BoundedRevisions(Vec<FxRateRevision>);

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
            "at most {} FX revisions retaining at most {} bytes",
            FxRateStream::MAX_REVISIONS,
            FxRateStream::MAX_RETAINED_BYTES,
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
                .min(FxRateStream::MAX_REVISIONS),
        );
        let mut retained_bytes = 0usize;
        while let Some(revision) = sequence.next_element::<FxRateRevision>()? {
            if revisions.len() == FxRateStream::MAX_REVISIONS {
                return Err(serde::de::Error::custom(format_args!(
                    "FX revision sequence exceeds its {}-revision capacity",
                    FxRateStream::MAX_REVISIONS,
                )));
            }
            retained_bytes = retained_bytes
                .checked_add(revision.retained_bytes())
                .filter(|bytes| *bytes <= FxRateStream::MAX_RETAINED_BYTES)
                .ok_or_else(|| {
                    serde::de::Error::custom(format_args!(
                        "FX revision sequence exceeds its {}-byte capacity",
                        FxRateStream::MAX_RETAINED_BYTES,
                    ))
                })?;
            revisions.push(revision);
        }
        Ok(BoundedRevisions(revisions))
    }
}

/// Why revisions could not form one selectable FX stream.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFxRateStream {
    #[error("FX rate stream requires at least one revision")]
    Empty,
    #[error("FX rate stream exceeds its {maximum}-revision capacity")]
    TooManyRevisions { maximum: usize },
    #[error("FX rate stream exceeds its {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("FX rate stream has tied revisions at {known_at}")]
    AmbiguousRevision { known_at: KnowledgeTime },
}

/// Result of causal selection within one FX stream.
#[derive(Debug, Clone, Copy)]
pub enum FxRateSelection<'stream> {
    Unavailable { as_of: KnowledgeTime },
    Available(FxRateAt<'stream>),
}

impl FxRateSelection<'_> {
    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        match self {
            Self::Unavailable { as_of } => as_of,
            Self::Available(rate) => rate.as_of,
        }
    }
}

/// Borrowed latest-known FX revision with its causal cutoff.
#[derive(Clone, Copy)]
pub struct FxRateAt<'stream> {
    coordinate: &'stream FxRateCoordinate,
    revision: &'stream FxRateRevision,
    as_of: KnowledgeTime,
}

impl fmt::Debug for FxRateAt<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FxRateAt")
            .field("coordinate", &self.coordinate)
            .field("revision", &self.revision)
            .field("as_of", &self.as_of)
            .finish()
    }
}

impl<'stream> FxRateAt<'stream> {
    #[must_use]
    pub const fn coordinate(self) -> &'stream FxRateCoordinate {
        self.coordinate
    }

    #[must_use]
    pub const fn revision(self) -> &'stream FxRateRevision {
        self.revision
    }

    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        self.as_of
    }
}
