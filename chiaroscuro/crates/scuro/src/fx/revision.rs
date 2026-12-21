use std::borrow::Cow;
use std::fmt;
use std::mem;

use serde::{Deserialize, Deserializer, Serialize};

use super::FxRate;
use crate::KnowledgeTime;

/// Bounded opaque provenance for one FX revision.
#[derive(Clone, PartialEq, Eq, Hash, Serialize)]
#[serde(transparent)]
pub struct FxRateEvidence(Box<str>);

impl FxRateEvidence {
    pub const MAX_BYTES: usize = 4 * 1_024;

    /// Construct bounded, non-empty rate provenance.
    ///
    /// # Errors
    /// Returns [`InvalidFxRateEvidence`] when `value` is empty or oversized.
    pub fn new(value: &str) -> Result<Self, InvalidFxRateEvidence> {
        if value.is_empty() {
            return Err(InvalidFxRateEvidence::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidFxRateEvidence::TooLong {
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

impl fmt::Debug for FxRateEvidence {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FxRateEvidence")
            .field("bytes", &self.0.len())
            .finish_non_exhaustive()
    }
}

impl<'de> Deserialize<'de> for FxRateEvidence {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why FX evidence could not be retained.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFxRateEvidence {
    #[error("FX rate evidence must not be empty")]
    Empty,
    #[error("FX rate evidence is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
}

/// The correction carried by one FX rate revision.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum FxRatePayload {
    Set { rate: FxRate },
    Withdraw,
}

/// One immutable evidence-backed FX rate revision.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FxRateRevision {
    known_at: KnowledgeTime,
    evidence: FxRateEvidence,
    payload: FxRatePayload,
}

impl FxRateRevision {
    #[must_use]
    pub const fn set(known_at: KnowledgeTime, evidence: FxRateEvidence, rate: FxRate) -> Self {
        Self {
            known_at,
            evidence,
            payload: FxRatePayload::Set { rate },
        }
    }

    #[must_use]
    pub const fn withdraw(known_at: KnowledgeTime, evidence: FxRateEvidence) -> Self {
        Self {
            known_at,
            evidence,
            payload: FxRatePayload::Withdraw,
        }
    }

    #[must_use]
    pub const fn known_at(&self) -> KnowledgeTime {
        self.known_at
    }

    #[must_use]
    pub const fn evidence(&self) -> &FxRateEvidence {
        &self.evidence
    }

    #[must_use]
    pub const fn payload(&self) -> FxRatePayload {
        self.payload
    }

    pub(super) fn retained_bytes(&self) -> usize {
        mem::size_of::<Self>() + self.heap_bytes()
    }

    pub(crate) fn heap_bytes(&self) -> usize {
        self.evidence.as_str().len()
    }
}
