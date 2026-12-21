use std::borrow::Cow;
use std::fmt;
use std::mem;

use serde::{Deserialize, Deserializer, Serialize};

use super::EconomicTime;
use crate::KnowledgeTime;

/// Bounded opaque provenance for one economic-time revision.
#[derive(Clone, PartialEq, Eq, Hash, Serialize)]
#[serde(transparent)]
pub struct EconomicTimeEvidence(Box<str>);

impl EconomicTimeEvidence {
    pub const MAX_BYTES: usize = 4 * 1_024;

    /// Construct bounded non-empty provenance.
    ///
    /// # Errors
    /// Returns [`InvalidEconomicTimeEvidence`] when `value` is empty or
    /// oversized.
    pub fn new(value: &str) -> Result<Self, InvalidEconomicTimeEvidence> {
        if value.is_empty() {
            return Err(InvalidEconomicTimeEvidence::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidEconomicTimeEvidence::TooLong {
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

impl fmt::Debug for EconomicTimeEvidence {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("EconomicTimeEvidence")
            .field("bytes", &self.0.len())
            .finish_non_exhaustive()
    }
}

impl<'de> Deserialize<'de> for EconomicTimeEvidence {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why economic-time evidence could not be retained.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEconomicTimeEvidence {
    #[error("economic-time evidence must not be empty")]
    Empty,
    #[error("economic-time evidence is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
}

/// Complete correction carried by one economic-time revision.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum EconomicTimePayload {
    Set { time: EconomicTime },
    Withdraw,
}

/// One immutable evidence-backed economic-time revision.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EconomicTimeRevision {
    known_at: KnowledgeTime,
    evidence: EconomicTimeEvidence,
    payload: EconomicTimePayload,
}

impl EconomicTimeRevision {
    #[must_use]
    pub const fn set(
        known_at: KnowledgeTime,
        evidence: EconomicTimeEvidence,
        time: EconomicTime,
    ) -> Self {
        Self {
            known_at,
            evidence,
            payload: EconomicTimePayload::Set { time },
        }
    }

    #[must_use]
    pub const fn withdraw(known_at: KnowledgeTime, evidence: EconomicTimeEvidence) -> Self {
        Self {
            known_at,
            evidence,
            payload: EconomicTimePayload::Withdraw,
        }
    }

    #[must_use]
    pub const fn known_at(&self) -> KnowledgeTime {
        self.known_at
    }

    #[must_use]
    pub const fn evidence(&self) -> &EconomicTimeEvidence {
        &self.evidence
    }

    #[must_use]
    pub const fn payload(&self) -> EconomicTimePayload {
        self.payload
    }

    pub(crate) fn retained_bytes(&self) -> usize {
        mem::size_of::<Self>() + self.evidence.as_str().len()
    }
}
