use std::fmt;
use std::mem;

use serde::de::{SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::{CurrencyResolutionCoordinate, CurrencyResolutionRevision};
use crate::KnowledgeTime;

/// A bounded immutable revision stream for one exact source coordinate.
///
/// Revisions are canonicalized by knowledge time. Equal-time corrections are
/// rejected because input order is not precedence.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CurrencyResolutionStream {
    coordinate: CurrencyResolutionCoordinate,
    revisions: Box<[CurrencyResolutionRevision]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for CurrencyResolutionStream {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("CurrencyResolutionStream")
            .field("coordinate", &self.coordinate)
            .field("revisions", &self.revisions.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl CurrencyResolutionStream {
    pub const MAX_REVISIONS: usize = 256;
    pub const MAX_RETAINED_BYTES: usize = 2 * 1_024 * 1_024;

    /// Validate and canonicalize one currency-resolution revision stream.
    ///
    /// # Errors
    /// Returns [`InvalidCurrencyResolutionStream`] for an empty, oversized, or
    /// equal-time revision sequence.
    pub fn try_new(
        coordinate: CurrencyResolutionCoordinate,
        revisions: impl IntoIterator<Item = CurrencyResolutionRevision>,
    ) -> Result<Self, InvalidCurrencyResolutionStream> {
        Self::try_new_with_limit(
            coordinate,
            revisions,
            Self::MAX_RETAINED_BYTES,
            Self::MAX_REVISIONS,
        )
    }

    pub(super) fn try_new_with_limit(
        coordinate: CurrencyResolutionCoordinate,
        revisions: impl IntoIterator<Item = CurrencyResolutionRevision>,
        maximum_retained_bytes: usize,
        maximum_revisions: usize,
    ) -> Result<Self, InvalidCurrencyResolutionStream> {
        let revisions = revisions.into_iter();
        let mut retained_bytes = mem::size_of::<Self>()
            .checked_add(coordinate.retained_bytes())
            .ok_or(InvalidCurrencyResolutionStream::TooManyBytes {
                maximum: maximum_retained_bytes,
            })?;
        let mut collected = Vec::with_capacity(revisions.size_hint().0.min(maximum_revisions));
        for revision in revisions {
            if collected.len() == maximum_revisions {
                return Err(InvalidCurrencyResolutionStream::TooManyRevisions {
                    maximum: maximum_revisions,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(revision.retained_bytes())
                .filter(|bytes| *bytes <= maximum_retained_bytes)
                .ok_or(InvalidCurrencyResolutionStream::TooManyBytes {
                    maximum: maximum_retained_bytes,
                })?;
            collected.push(revision);
        }
        if collected.is_empty() {
            return Err(InvalidCurrencyResolutionStream::Empty);
        }
        collected.sort_unstable_by_key(CurrencyResolutionRevision::known_at);
        if let Some(tied) = collected
            .windows(2)
            .find(|pair| pair[0].known_at() == pair[1].known_at())
        {
            return Err(InvalidCurrencyResolutionStream::AmbiguousRevision {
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
    pub const fn coordinate(&self) -> &CurrencyResolutionCoordinate {
        &self.coordinate
    }

    pub fn revisions(&self) -> std::slice::Iter<'_, CurrencyResolutionRevision> {
        self.revisions.iter()
    }

    /// Select the unique latest revision known at `as_of`.
    #[must_use]
    pub fn latest_known_at(&self, as_of: KnowledgeTime) -> CurrencyResolutionSelection<'_> {
        let end = self
            .revisions
            .partition_point(|revision| revision.known_at() <= as_of);
        if end == 0 {
            CurrencyResolutionSelection::Unavailable { as_of }
        } else {
            CurrencyResolutionSelection::Available(CurrencyResolutionAt {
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

impl<'de> Deserialize<'de> for CurrencyResolutionStream {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = CurrencyResolutionStreamRepr::deserialize(deserializer)?;
        Self::try_new(repr.coordinate, repr.revisions.0).map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CurrencyResolutionStreamRepr {
    coordinate: CurrencyResolutionCoordinate,
    revisions: BoundedRevisions,
}

struct BoundedRevisions(Vec<CurrencyResolutionRevision>);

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
            "at most {} currency-resolution revisions retaining at most {} bytes",
            CurrencyResolutionStream::MAX_REVISIONS,
            CurrencyResolutionStream::MAX_RETAINED_BYTES,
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
                .min(CurrencyResolutionStream::MAX_REVISIONS),
        );
        let mut retained_bytes = 0usize;
        while let Some(revision) = sequence.next_element::<CurrencyResolutionRevision>()? {
            if revisions.len() == CurrencyResolutionStream::MAX_REVISIONS {
                return Err(serde::de::Error::custom(format_args!(
                    "currency-resolution revision sequence exceeds its {}-revision capacity",
                    CurrencyResolutionStream::MAX_REVISIONS,
                )));
            }
            retained_bytes = retained_bytes
                .checked_add(revision.retained_bytes())
                .filter(|bytes| *bytes <= CurrencyResolutionStream::MAX_RETAINED_BYTES)
                .ok_or_else(|| {
                    serde::de::Error::custom(format_args!(
                        "currency-resolution revision sequence exceeds its {}-byte capacity",
                        CurrencyResolutionStream::MAX_RETAINED_BYTES,
                    ))
                })?;
            revisions.push(revision);
        }
        Ok(BoundedRevisions(revisions))
    }
}

/// Why revisions could not form one causally selectable resolution stream.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCurrencyResolutionStream {
    #[error("currency-resolution stream requires at least one revision")]
    Empty,
    #[error("currency-resolution stream exceeds its {maximum}-revision capacity")]
    TooManyRevisions { maximum: usize },
    #[error("currency-resolution stream exceeds its {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("currency-resolution stream has tied revisions at {known_at}")]
    AmbiguousRevision { known_at: KnowledgeTime },
}

/// Result of cutoff selection within one currency-resolution stream.
#[derive(Debug, Clone, Copy)]
pub enum CurrencyResolutionSelection<'stream> {
    Unavailable { as_of: KnowledgeTime },
    Available(CurrencyResolutionAt<'stream>),
}

impl CurrencyResolutionSelection<'_> {
    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        match self {
            Self::Unavailable { as_of } => as_of,
            Self::Available(resolution) => resolution.as_of,
        }
    }
}

/// A borrowed latest-known revision with its causal cutoff.
#[derive(Clone, Copy)]
pub struct CurrencyResolutionAt<'stream> {
    coordinate: &'stream CurrencyResolutionCoordinate,
    revision: &'stream CurrencyResolutionRevision,
    as_of: KnowledgeTime,
}

impl fmt::Debug for CurrencyResolutionAt<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("CurrencyResolutionAt")
            .field("coordinate", &self.coordinate)
            .field("revision", &self.revision)
            .field("as_of", &self.as_of)
            .finish()
    }
}

impl<'stream> CurrencyResolutionAt<'stream> {
    #[must_use]
    pub const fn coordinate(self) -> &'stream CurrencyResolutionCoordinate {
        self.coordinate
    }

    #[must_use]
    pub const fn revision(self) -> &'stream CurrencyResolutionRevision {
        self.revision
    }

    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        self.as_of
    }
}
