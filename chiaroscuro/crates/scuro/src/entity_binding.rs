use std::cmp::Ordering;
use std::fmt;
use std::mem;

use serde::de::{SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use crate::{ResolvedEconomicTime, VendorEntityKey, VendorId};

mod resolution;
mod revision;
mod stream;

pub use resolution::{EntityBindingResolutionError, ResolvedEntityBinding};
pub use revision::{
    EntityBindingEvidence, EntityBindingId, EntityBindingPayload, EntityBindingRevision,
    InvalidEntityBindingEvidence, InvalidEntityBindingId,
};
pub use stream::{
    EntityBindingAt, EntityBindingSelection, EntityBindingStream, InvalidEntityBindingStream,
};

/// Canonical bounded entity-binding streams for normalization profiles.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct EntityBindings {
    streams: Box<[EntityBindingStream]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for EntityBindings {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("EntityBindings")
            .field("streams", &self.streams.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl EntityBindings {
    pub const MAX_STREAMS: usize = 4_096;
    pub const MAX_RETAINED_BYTES: usize = 64 * 1_024 * 1_024;

    /// Validate and canonicalize entity-binding streams.
    ///
    /// Stream identity is the complete `(vendor, entity, binding ID)`
    /// coordinate. Input order never establishes precedence.
    ///
    /// # Errors
    /// Returns [`InvalidEntityBindings`] for empty, oversized, or duplicate
    /// stream input.
    pub fn try_new(
        streams: impl IntoIterator<Item = EntityBindingStream>,
    ) -> Result<Self, InvalidEntityBindings> {
        Self::try_new_with_limit(streams, Self::MAX_RETAINED_BYTES)
    }

    fn try_new_with_limit(
        streams: impl IntoIterator<Item = EntityBindingStream>,
        maximum_retained_bytes: usize,
    ) -> Result<Self, InvalidEntityBindings> {
        let streams = streams.into_iter();
        let mut retained_bytes = mem::size_of::<Self>();
        let mut collected = Vec::with_capacity(streams.size_hint().0.min(Self::MAX_STREAMS));
        for stream in streams {
            if collected.len() == Self::MAX_STREAMS {
                return Err(InvalidEntityBindings::TooManyStreams {
                    maximum: Self::MAX_STREAMS,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(stream.retained_bytes())
                .filter(|bytes| *bytes <= maximum_retained_bytes)
                .ok_or(InvalidEntityBindings::TooManyBytes {
                    maximum: maximum_retained_bytes,
                })?;
            collected.push(stream);
        }
        if collected.is_empty() {
            return Err(InvalidEntityBindings::Empty);
        }
        collected.sort_unstable_by(stream_order);
        if let Some(duplicate) = collected
            .windows(2)
            .find(|pair| stream_order(&pair[0], &pair[1]).is_eq())
        {
            return Err(InvalidEntityBindings::DuplicateStream {
                vendor: duplicate[0].vendor().clone(),
                entity: duplicate[0].entity().clone(),
                id: duplicate[0].id().clone(),
            });
        }

        Ok(Self {
            streams: collected.into_boxed_slice(),
            retained_bytes,
        })
    }

    pub fn streams(&self) -> std::slice::Iter<'_, EntityBindingStream> {
        self.streams.iter()
    }

    /// Resolve one time-bound source observation to exactly one binding.
    ///
    /// # Errors
    /// Returns [`EntityBindingResolutionError`] when no selected binding
    /// contains the observation's complete economic time or more than one
    /// stream does.
    pub fn resolve<'bindings, 'profile, 'observation>(
        &'bindings self,
        resolved_time: ResolvedEconomicTime<'profile, 'observation>,
    ) -> Result<
        ResolvedEntityBinding<'bindings, 'profile, 'observation>,
        EntityBindingResolutionError,
    > {
        resolution::resolve(self, resolved_time)
    }

    fn streams_for<'bindings>(
        &'bindings self,
        vendor: &VendorId,
        entity: &VendorEntityKey,
    ) -> &'bindings [EntityBindingStream] {
        let start = self
            .streams
            .partition_point(|stream| source_order(stream, vendor, entity).is_lt());
        let end = self.streams[start..]
            .partition_point(|stream| source_order(stream, vendor, entity).is_eq());
        &self.streams[start..start + end]
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

impl<'de> Deserialize<'de> for EntityBindings {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let streams = BoundedStreams::deserialize(deserializer)?;
        Self::try_new(streams.0).map_err(serde::de::Error::custom)
    }
}

struct BoundedStreams(Vec<EntityBindingStream>);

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
            "at most {} entity-binding streams retaining at most {} bytes",
            EntityBindings::MAX_STREAMS,
            EntityBindings::MAX_RETAINED_BYTES,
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
                .min(EntityBindings::MAX_STREAMS),
        );
        let mut retained_bytes = 0usize;
        while let Some(stream) = sequence.next_element::<EntityBindingStream>()? {
            if streams.len() == EntityBindings::MAX_STREAMS {
                return Err(serde::de::Error::custom(format_args!(
                    "entity-binding sequence exceeds its {}-stream capacity",
                    EntityBindings::MAX_STREAMS,
                )));
            }
            retained_bytes = retained_bytes
                .checked_add(stream.retained_bytes())
                .filter(|bytes| *bytes <= EntityBindings::MAX_RETAINED_BYTES)
                .ok_or_else(|| {
                    serde::de::Error::custom(format_args!(
                        "entity-binding sequence exceeds its {}-byte capacity",
                        EntityBindings::MAX_RETAINED_BYTES,
                    ))
                })?;
            streams.push(stream);
        }
        Ok(BoundedStreams(streams))
    }
}

fn stream_order(left: &EntityBindingStream, right: &EntityBindingStream) -> Ordering {
    left.vendor()
        .cmp(right.vendor())
        .then_with(|| left.entity().cmp(right.entity()))
        .then_with(|| left.id().cmp(right.id()))
}

fn source_order(
    stream: &EntityBindingStream,
    vendor: &VendorId,
    entity: &VendorEntityKey,
) -> Ordering {
    stream
        .vendor()
        .cmp(vendor)
        .then_with(|| stream.entity().cmp(entity))
}

/// Why entity-binding streams could not form one canonical bounded table.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEntityBindings {
    #[error("entity bindings require at least one revision stream")]
    Empty,
    #[error("entity bindings exceed their {maximum}-stream capacity")]
    TooManyStreams { maximum: usize },
    #[error("entity bindings exceed their {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("entity bindings repeat stream {id:?} for vendor {vendor:?} entity {entity:?}")]
    DuplicateStream {
        vendor: VendorId,
        entity: VendorEntityKey,
        id: EntityBindingId,
    },
}

#[cfg(test)]
mod tests;
