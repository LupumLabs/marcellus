use std::fmt;
use std::mem;

use serde::de::{SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use crate::{KnowledgeTime, VendorEntityKey, VendorId};

use super::{EntityBindingId, EntityBindingRevision};

/// A bounded immutable revision stream for one vendor-scoped entity binding.
///
/// Revisions are canonicalized by knowledge time. Equal-time corrections are
/// rejected because input order is not a precedence rule.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct EntityBindingStream {
    vendor: VendorId,
    entity: VendorEntityKey,
    id: EntityBindingId,
    revisions: Box<[EntityBindingRevision]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for EntityBindingStream {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("EntityBindingStream")
            .field("vendor", &self.vendor)
            .field("entity", &self.entity)
            .field("id", &self.id)
            .field("revisions", &self.revisions.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl EntityBindingStream {
    pub const MAX_REVISIONS: usize = 256;
    pub const MAX_RETAINED_BYTES: usize = 2 * 1_024 * 1_024;

    /// Validate and canonicalize one entity-binding revision stream.
    ///
    /// # Errors
    /// Returns [`InvalidEntityBindingStream`] for an empty, oversized, or
    /// equal-time revision sequence.
    pub fn try_new(
        vendor: VendorId,
        entity: VendorEntityKey,
        id: EntityBindingId,
        revisions: impl IntoIterator<Item = EntityBindingRevision>,
    ) -> Result<Self, InvalidEntityBindingStream> {
        Self::try_new_with_limit(vendor, entity, id, revisions, Self::MAX_RETAINED_BYTES)
    }

    fn try_new_with_limit(
        vendor: VendorId,
        entity: VendorEntityKey,
        id: EntityBindingId,
        revisions: impl IntoIterator<Item = EntityBindingRevision>,
        maximum_retained_bytes: usize,
    ) -> Result<Self, InvalidEntityBindingStream> {
        let revisions = revisions.into_iter();
        let mut retained_bytes = mem::size_of::<Self>()
            .checked_add(vendor.as_str().len())
            .and_then(|bytes| bytes.checked_add(entity.as_str().len()))
            .and_then(|bytes| bytes.checked_add(id.as_str().len()))
            .ok_or(InvalidEntityBindingStream::TooManyBytes {
                maximum: maximum_retained_bytes,
            })?;
        let mut collected = Vec::with_capacity(revisions.size_hint().0.min(Self::MAX_REVISIONS));
        for revision in revisions {
            if collected.len() == Self::MAX_REVISIONS {
                return Err(InvalidEntityBindingStream::TooManyRevisions {
                    maximum: Self::MAX_REVISIONS,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(revision.retained_bytes())
                .filter(|bytes| *bytes <= maximum_retained_bytes)
                .ok_or(InvalidEntityBindingStream::TooManyBytes {
                    maximum: maximum_retained_bytes,
                })?;
            collected.push(revision);
        }
        if collected.is_empty() {
            return Err(InvalidEntityBindingStream::Empty);
        }
        collected.sort_unstable_by_key(EntityBindingRevision::known_at);
        if let Some(tied) = collected
            .windows(2)
            .find(|pair| pair[0].known_at() == pair[1].known_at())
        {
            return Err(InvalidEntityBindingStream::AmbiguousRevision {
                known_at: tied[0].known_at(),
            });
        }

        Ok(Self {
            vendor,
            entity,
            id,
            revisions: collected.into_boxed_slice(),
            retained_bytes,
        })
    }

    #[must_use]
    pub const fn vendor(&self) -> &VendorId {
        &self.vendor
    }

    #[must_use]
    pub const fn entity(&self) -> &VendorEntityKey {
        &self.entity
    }

    #[must_use]
    pub const fn id(&self) -> &EntityBindingId {
        &self.id
    }

    pub fn revisions(&self) -> std::slice::Iter<'_, EntityBindingRevision> {
        self.revisions.iter()
    }

    /// Select the unique latest revision known at `as_of`.
    #[must_use]
    pub fn latest_known_at(&self, as_of: KnowledgeTime) -> EntityBindingSelection<'_> {
        let end = self
            .revisions
            .partition_point(|revision| revision.known_at() <= as_of);
        if end == 0 {
            EntityBindingSelection::Unavailable { as_of }
        } else {
            EntityBindingSelection::Available(EntityBindingAt {
                stream: self,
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

impl<'de> Deserialize<'de> for EntityBindingStream {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = EntityBindingStreamRepr::deserialize(deserializer)?;
        Self::try_new(repr.vendor, repr.entity, repr.id, repr.revisions.0)
            .map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EntityBindingStreamRepr {
    vendor: VendorId,
    entity: VendorEntityKey,
    id: EntityBindingId,
    revisions: BoundedRevisions,
}

struct BoundedRevisions(Vec<EntityBindingRevision>);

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
            "at most {} entity-binding revisions retaining at most {} bytes",
            EntityBindingStream::MAX_REVISIONS,
            EntityBindingStream::MAX_RETAINED_BYTES,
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
                .min(EntityBindingStream::MAX_REVISIONS),
        );
        let mut retained_bytes = 0usize;
        while let Some(revision) = sequence.next_element::<EntityBindingRevision>()? {
            if revisions.len() == EntityBindingStream::MAX_REVISIONS {
                return Err(serde::de::Error::custom(format_args!(
                    "entity-binding revision sequence exceeds its {}-revision capacity",
                    EntityBindingStream::MAX_REVISIONS,
                )));
            }
            retained_bytes = retained_bytes
                .checked_add(revision.retained_bytes())
                .filter(|bytes| *bytes <= EntityBindingStream::MAX_RETAINED_BYTES)
                .ok_or_else(|| {
                    serde::de::Error::custom(format_args!(
                        "entity-binding revision sequence exceeds its {}-byte capacity",
                        EntityBindingStream::MAX_RETAINED_BYTES,
                    ))
                })?;
            revisions.push(revision);
        }
        Ok(BoundedRevisions(revisions))
    }
}

/// Why revisions could not form one causally selectable binding stream.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEntityBindingStream {
    #[error("entity-binding stream requires at least one revision")]
    Empty,
    #[error("entity-binding stream exceeds its {maximum}-revision capacity")]
    TooManyRevisions { maximum: usize },
    #[error("entity-binding stream exceeds its {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("entity-binding stream has tied revisions at {known_at}")]
    AmbiguousRevision { known_at: KnowledgeTime },
}

/// Result of cutoff selection within one entity-binding stream.
#[derive(Debug, Clone, Copy)]
pub enum EntityBindingSelection<'stream> {
    Unavailable { as_of: KnowledgeTime },
    Available(EntityBindingAt<'stream>),
}

impl EntityBindingSelection<'_> {
    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        match self {
            Self::Unavailable { as_of } => as_of,
            Self::Available(binding) => binding.as_of,
        }
    }
}

/// A borrowed latest-known revision with its causal cutoff.
#[derive(Clone, Copy)]
pub struct EntityBindingAt<'stream> {
    stream: &'stream EntityBindingStream,
    revision: &'stream EntityBindingRevision,
    as_of: KnowledgeTime,
}

impl fmt::Debug for EntityBindingAt<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("EntityBindingAt")
            .field("vendor", &self.stream.vendor())
            .field("entity", &self.stream.entity())
            .field("id", &self.stream.id())
            .field("revision", &self.revision)
            .field("as_of", &self.as_of)
            .finish()
    }
}

impl<'stream> EntityBindingAt<'stream> {
    #[must_use]
    pub const fn vendor(self) -> &'stream VendorId {
        self.stream.vendor()
    }

    #[must_use]
    pub const fn entity(self) -> &'stream VendorEntityKey {
        self.stream.entity()
    }

    #[must_use]
    pub const fn id(self) -> &'stream EntityBindingId {
        self.stream.id()
    }

    #[must_use]
    pub const fn revision(self) -> &'stream EntityBindingRevision {
        self.revision
    }

    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        self.as_of
    }
}
