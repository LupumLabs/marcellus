use std::borrow::Cow;
use std::fmt;
use std::mem;

use serde::{Deserialize, Deserializer, Serialize};

use crate::{Currency, EconomicValidity, KnowledgeTime};

/// Bounded opaque provenance for one currency-resolution revision.
#[derive(Clone, PartialEq, Eq, Hash, Serialize)]
#[serde(transparent)]
pub struct CurrencyResolutionEvidence(Box<str>);

impl CurrencyResolutionEvidence {
    /// Maximum retained evidence length in bytes.
    pub const MAX_BYTES: usize = 4 * 1_024;

    /// Construct bounded, non-empty resolution provenance.
    ///
    /// # Errors
    /// Returns [`InvalidCurrencyResolutionEvidence`] when `value` is empty or
    /// oversized.
    pub fn new(value: &str) -> Result<Self, InvalidCurrencyResolutionEvidence> {
        if value.is_empty() {
            return Err(InvalidCurrencyResolutionEvidence::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidCurrencyResolutionEvidence::TooLong {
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

impl fmt::Debug for CurrencyResolutionEvidence {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("CurrencyResolutionEvidence")
            .field("bytes", &self.0.len())
            .finish_non_exhaustive()
    }
}

impl<'de> Deserialize<'de> for CurrencyResolutionEvidence {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why currency-resolution evidence could not be retained.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCurrencyResolutionEvidence {
    #[error("currency-resolution evidence must not be empty")]
    Empty,
    #[error("currency-resolution evidence is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
}

/// The complete correction carried by one currency-resolution revision.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum CurrencyResolutionPayload {
    Resolve {
        currency: Currency,
        validity: EconomicValidity,
    },
    Withdraw,
}

/// One immutable, evidence-backed currency-resolution revision.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CurrencyResolutionRevision {
    known_at: KnowledgeTime,
    evidence: CurrencyResolutionEvidence,
    payload: CurrencyResolutionPayload,
}

impl CurrencyResolutionRevision {
    #[must_use]
    pub const fn new(
        known_at: KnowledgeTime,
        evidence: CurrencyResolutionEvidence,
        payload: CurrencyResolutionPayload,
    ) -> Self {
        Self {
            known_at,
            evidence,
            payload,
        }
    }

    #[must_use]
    pub const fn resolve(
        known_at: KnowledgeTime,
        evidence: CurrencyResolutionEvidence,
        currency: Currency,
        validity: EconomicValidity,
    ) -> Self {
        Self::new(
            known_at,
            evidence,
            CurrencyResolutionPayload::Resolve { currency, validity },
        )
    }

    #[must_use]
    pub const fn withdraw(known_at: KnowledgeTime, evidence: CurrencyResolutionEvidence) -> Self {
        Self::new(known_at, evidence, CurrencyResolutionPayload::Withdraw)
    }

    #[must_use]
    pub const fn known_at(&self) -> KnowledgeTime {
        self.known_at
    }

    #[must_use]
    pub const fn evidence(&self) -> &CurrencyResolutionEvidence {
        &self.evidence
    }

    #[must_use]
    pub const fn payload(&self) -> &CurrencyResolutionPayload {
        &self.payload
    }

    pub(crate) fn retained_bytes(&self) -> usize {
        mem::size_of::<Self>() + self.evidence.as_str().len()
    }
}
