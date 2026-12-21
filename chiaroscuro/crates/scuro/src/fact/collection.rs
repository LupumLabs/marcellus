use std::fmt;
use std::hash::{Hash, Hasher};
use std::mem;

use serde::Serialize;
use sha2::{Digest, Sha256};

use crate::{FilingFactId, ValidatedRecord};

use super::{ReportedFact, ValidatedFact};

/// A bounded, occurrence-unique collection of validated fact records.
///
/// Facts are stored in durable-ID order. Construction is the collection-level
/// joint that proves sibling occurrence uniqueness and aggregate retention
/// bounds before temporal views can resolve IDs. Each member retains its raw
/// candidate and semantic result.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct SemanticFactCollection {
    records: Box<[ValidatedFact]>,
    retained_bytes: usize,
    #[serde(skip)]
    identity: SemanticFactCollectionId,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub(crate) struct SemanticFactCollectionId([u8; 32]);

impl fmt::Debug for SemanticFactCollection {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("SemanticFactCollection")
            .field("facts", &self.records.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl SemanticFactCollection {
    /// Maximum fact occurrences retained by one collection.
    pub const MAX_FACTS: usize = 131_072;
    /// Maximum fact payload retained by one collection.
    pub const MAX_RETAINED_BYTES: usize = 128 * 1_024 * 1_024;

    /// Validate collection-level invariants over DTS-validated fact records.
    ///
    /// # Errors
    /// Returns [`InvalidSemanticFactCollection`] when a resource bound is
    /// exceeded or one package repeats an occurrence ID.
    pub fn try_from_records(
        records: impl IntoIterator<Item = ValidatedFact>,
    ) -> Result<Self, InvalidSemanticFactCollection> {
        let records = records.into_iter();
        let mut canonical = Vec::with_capacity(records.size_hint().0.min(Self::MAX_FACTS));
        let mut retained_bytes = 0usize;
        for record in records {
            if canonical.len() == Self::MAX_FACTS {
                return Err(InvalidSemanticFactCollection::TooManyFacts {
                    maximum: Self::MAX_FACTS,
                });
            }
            let record_bytes = mem::size_of::<ValidatedFact>()
                .saturating_add(record.raw().heap_bytes())
                .saturating_add(record.value().heap_bytes());
            retained_bytes = retained_bytes
                .checked_add(record_bytes)
                .filter(|bytes| *bytes <= Self::MAX_RETAINED_BYTES)
                .ok_or(InvalidSemanticFactCollection::TooManyBytes {
                    maximum: Self::MAX_RETAINED_BYTES,
                })?;
            canonical.push(record);
        }

        canonical.sort_unstable_by(|left, right| left.value().id().cmp(right.value().id()));
        if canonical
            .windows(2)
            .any(|pair| pair[0].value().id() == pair[1].value().id())
        {
            return Err(InvalidSemanticFactCollection::DuplicateOccurrence);
        }
        let identity = semantic_collection_identity(&canonical);
        Ok(Self {
            records: canonical.into_boxed_slice(),
            retained_bytes,
            identity,
        })
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.records.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.records.is_empty()
    }

    pub fn records(&self) -> std::slice::Iter<'_, ValidatedFact> {
        self.records.iter()
    }

    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &ReportedFact> + ExactSizeIterator + '_ {
        self.records.iter().map(ValidatedRecord::value)
    }

    #[must_use]
    pub fn get(&self, id: &FilingFactId) -> Option<&ReportedFact> {
        self.records
            .binary_search_by(|record| record.value().id().cmp(id))
            .ok()
            .map(|index| self.records[index].value())
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }

    #[must_use]
    pub(crate) const fn identity(&self) -> SemanticFactCollectionId {
        self.identity
    }
}

fn semantic_collection_identity(records: &[ValidatedFact]) -> SemanticFactCollectionId {
    let mut hasher = CollectionIdentityHasher(Sha256::new());
    hasher.write(b"scuro-semantic-fact-collection-v1\0");
    records.len().hash(&mut hasher);
    for record in records {
        record.value().hash(&mut hasher);
    }
    SemanticFactCollectionId(hasher.0.finalize().into())
}

struct CollectionIdentityHasher(Sha256);

impl Hasher for CollectionIdentityHasher {
    fn finish(&self) -> u64 {
        let digest = self.0.clone().finalize();
        u64::from_le_bytes(digest[..8].try_into().expect("SHA-256 has eight bytes"))
    }

    fn write(&mut self, bytes: &[u8]) {
        self.0.update(bytes);
    }
}

/// Why a semantic fact collection could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSemanticFactCollection {
    #[error("semantic fact collection exceeds its {maximum}-fact capacity")]
    TooManyFacts { maximum: usize },
    #[error("semantic fact collection exceeds its {maximum}-byte payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("semantic fact collection repeats an occurrence ID within one filing package")]
    DuplicateOccurrence,
}
