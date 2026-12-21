use std::borrow::Cow;
use std::fmt;
use std::mem;

use serde::{Deserialize, Deserializer, Serialize};

use crate::{EconomicValidity, FirmId, KnowledgeTime};

/// Opaque identity of one entity-binding revision stream.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct EntityBindingId(Box<str>);

impl EntityBindingId {
    /// Maximum retained identity length in bytes.
    pub const MAX_BYTES: usize = 256;

    /// Construct a bounded, non-empty stream identity.
    ///
    /// # Errors
    /// Returns [`InvalidEntityBindingId`] when `value` is empty or oversized.
    pub fn new(value: &str) -> Result<Self, InvalidEntityBindingId> {
        if value.is_empty() {
            return Err(InvalidEntityBindingId::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidEntityBindingId::TooLong {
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

impl<'de> Deserialize<'de> for EntityBindingId {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why an entity-binding stream identity could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEntityBindingId {
    #[error("entity-binding identity must not be empty")]
    Empty,
    #[error("entity-binding identity is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
}

/// Bounded opaque provenance for one binding revision.
///
/// The registry decides what this value identifies. It is retained for audit,
/// but it does not participate in stream identity or resolution precedence.
#[derive(Clone, PartialEq, Eq, Hash, Serialize)]
#[serde(transparent)]
pub struct EntityBindingEvidence(Box<str>);

impl EntityBindingEvidence {
    /// Maximum retained evidence length in bytes.
    pub const MAX_BYTES: usize = 4 * 1_024;

    /// Construct bounded, non-empty evidence provenance.
    ///
    /// # Errors
    /// Returns [`InvalidEntityBindingEvidence`] when `value` is empty or
    /// oversized.
    pub fn new(value: &str) -> Result<Self, InvalidEntityBindingEvidence> {
        if value.is_empty() {
            return Err(InvalidEntityBindingEvidence::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidEntityBindingEvidence::TooLong {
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

impl fmt::Debug for EntityBindingEvidence {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("EntityBindingEvidence")
            .field("bytes", &self.0.len())
            .finish_non_exhaustive()
    }
}

impl<'de> Deserialize<'de> for EntityBindingEvidence {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why entity-binding evidence could not be retained.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEntityBindingEvidence {
    #[error("entity-binding evidence must not be empty")]
    Empty,
    #[error("entity-binding evidence is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
}

/// The complete correction carried by one binding revision.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum EntityBindingPayload {
    Bind {
        firm: FirmId,
        validity: EconomicValidity,
    },
    Withdraw,
}

/// One immutable, evidence-backed entity-binding revision.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EntityBindingRevision {
    known_at: KnowledgeTime,
    evidence: EntityBindingEvidence,
    payload: EntityBindingPayload,
}

impl EntityBindingRevision {
    #[must_use]
    pub const fn new(
        known_at: KnowledgeTime,
        evidence: EntityBindingEvidence,
        payload: EntityBindingPayload,
    ) -> Self {
        Self {
            known_at,
            evidence,
            payload,
        }
    }

    #[must_use]
    pub fn bind(
        known_at: KnowledgeTime,
        evidence: EntityBindingEvidence,
        firm: FirmId,
        validity: EconomicValidity,
    ) -> Self {
        Self::new(
            known_at,
            evidence,
            EntityBindingPayload::Bind { firm, validity },
        )
    }

    #[must_use]
    pub const fn withdraw(known_at: KnowledgeTime, evidence: EntityBindingEvidence) -> Self {
        Self::new(known_at, evidence, EntityBindingPayload::Withdraw)
    }

    #[must_use]
    pub const fn known_at(&self) -> KnowledgeTime {
        self.known_at
    }

    #[must_use]
    pub const fn evidence(&self) -> &EntityBindingEvidence {
        &self.evidence
    }

    #[must_use]
    pub const fn payload(&self) -> &EntityBindingPayload {
        &self.payload
    }

    pub(crate) fn retained_bytes(&self) -> usize {
        mem::size_of::<Self>()
            + self.evidence.as_str().len()
            + match &self.payload {
                EntityBindingPayload::Bind { firm, .. } => firm.as_str().len(),
                EntityBindingPayload::Withdraw => 0,
            }
    }
}
