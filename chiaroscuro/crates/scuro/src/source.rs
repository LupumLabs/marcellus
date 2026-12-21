mod coordinates;
mod document;
mod provenance;
#[cfg(test)]
mod tests;

pub use coordinates::{
    ExternalResourceUri, ExternalRetrievalUri, InvalidExternalResourceUri,
    InvalidSourcePackagePath, SourceDocumentLocator, SourcePackagePath,
};
pub use document::{DigestAlgorithm, InvalidSourceDocument, SourceDocument, SourceDocumentDigest};
pub use provenance::{
    InvalidSourceSpan, RawRecord, SourceSpan, ValidatedRecord, ValidationFailure,
};

use std::fmt;
use std::ops::Range;

use serde::{Serialize, Serializer};
use sha2::{Digest as _, Sha256};

const SHA256_BYTES: usize = 32;
const MANIFEST_MAGIC: &[u8] = b"scuro-source-package\0";
const MANIFEST_VERSION: u8 = 1;

/// The verified identity of one canonical manifest entry.
///
/// A document ID is meaningful only with its package identity. The manifest
/// index keeps per-record provenance compact while the digest binds the index
/// to exact bytes. It can only be minted by [`SourcePackage`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct SourceDocumentId {
    package: SourcePackageId,
    manifest_index: u32,
    digest: SourceDocumentDigest,
    byte_length: u64,
}

impl SourceDocumentId {
    #[must_use]
    pub const fn package(self) -> SourcePackageId {
        self.package
    }

    #[must_use]
    pub const fn manifest_index(self) -> u32 {
        self.manifest_index
    }

    #[must_use]
    pub const fn digest(self) -> SourceDocumentDigest {
        self.digest
    }

    #[must_use]
    pub const fn byte_length(self) -> u64 {
        self.byte_length
    }
}

/// The content identity of a canonical source-package manifest.
///
/// Version 1 covers the primary package entry point plus the sorted locator,
/// byte length, digest algorithm, and digest of every package and captured DTS
/// document. It cannot be parsed or deserialized as verified provenance.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourcePackageId([u8; SHA256_BYTES]);

impl SourcePackageId {
    fn from_manifest(manifest: &[u8]) -> Self {
        Self(Sha256::digest(manifest).into())
    }

    #[must_use]
    pub const fn manifest_version(self) -> u8 {
        MANIFEST_VERSION
    }

    #[must_use]
    pub const fn algorithm(self) -> DigestAlgorithm {
        DigestAlgorithm::Sha256
    }

    #[must_use]
    pub const fn as_bytes(&self) -> &[u8; SHA256_BYTES] {
        &self.0
    }
}

impl fmt::Display for SourcePackageId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "manifest-v{}-", self.manifest_version())?;
        write_digest(f, self.algorithm(), &self.0)
    }
}

impl Serialize for SourcePackageId {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.collect_str(self)
    }
}

/// An immutable filing package plus the exact external DTS documents resolved
/// for it.
///
/// Documents are stored in locator order. The canonical manifest and package
/// identity are independent of discovery order. The primary entry point must
/// be a package document, not an externally retrieved resource.
pub struct SourcePackage {
    id: SourcePackageId,
    entry_point_index: u32,
    documents: Box<[SourceDocument]>,
}

impl fmt::Debug for SourcePackage {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let source_bytes: usize = self.documents.iter().map(SourceDocument::len).sum();
        f.debug_struct("SourcePackage")
            .field("id", &self.id)
            .field("entry_point_index", &self.entry_point_index)
            .field("document_count", &self.len())
            .field("source_bytes", &source_bytes)
            .finish()
    }
}

impl SourcePackage {
    /// Maximum documents retained in one source package, including external
    /// DTS resources.
    pub const MAX_DOCUMENTS: usize = 4_096;

    /// Maximum aggregate source bytes retained by one package.
    pub const MAX_BYTES: usize = 512 * 1024 * 1024;

    /// Canonical manifest format version used for [`SourcePackageId`].
    pub const MANIFEST_VERSION: u8 = MANIFEST_VERSION;

    /// Construct a source package around one primary entry point.
    ///
    /// Additional package documents and every externally resolved DTS resource
    /// must be supplied in `documents`. Discovery order is not retained.
    ///
    /// # Errors
    /// Returns [`InvalidSourcePackage`] when the primary entry point is
    /// external, a locator is duplicated, or a document or aggregate resource
    /// bound is exceeded.
    pub fn new(
        entry_point: SourceDocument,
        documents: impl IntoIterator<Item = SourceDocument>,
    ) -> Result<Self, InvalidSourcePackage> {
        if !matches!(entry_point.locator(), SourceDocumentLocator::Package(_)) {
            return Err(InvalidSourcePackage::ExternalEntryPoint);
        }
        let entry_locator = entry_point.locator().clone();
        let mut total_bytes = entry_point.len();
        if total_bytes > Self::MAX_BYTES {
            return Err(InvalidSourcePackage::TooManyBytes {
                maximum: Self::MAX_BYTES,
            });
        }
        let documents = documents.into_iter();
        let capacity = documents
            .size_hint()
            .0
            .saturating_add(1)
            .min(Self::MAX_DOCUMENTS);
        let mut canonical = Vec::with_capacity(capacity);
        canonical.push(entry_point);
        for document in documents {
            if canonical.len() == Self::MAX_DOCUMENTS {
                return Err(InvalidSourcePackage::TooManyDocuments {
                    maximum: Self::MAX_DOCUMENTS,
                });
            }
            total_bytes = total_bytes.checked_add(document.len()).ok_or(
                InvalidSourcePackage::TooManyBytes {
                    maximum: Self::MAX_BYTES,
                },
            )?;
            if total_bytes > Self::MAX_BYTES {
                return Err(InvalidSourcePackage::TooManyBytes {
                    maximum: Self::MAX_BYTES,
                });
            }
            canonical.push(document);
        }
        canonical.sort_unstable_by(|left, right| left.locator.cmp(&right.locator));
        if canonical
            .windows(2)
            .any(|pair| pair[0].locator == pair[1].locator)
        {
            return Err(InvalidSourcePackage::DuplicateLocator);
        }
        let entry_point_index =
            canonical.partition_point(|document| document.locator < entry_locator);
        let entry_point_index = u32::try_from(entry_point_index).map_err(|_| {
            InvalidSourcePackage::TooManyDocuments {
                maximum: Self::MAX_DOCUMENTS,
            }
        })?;
        let manifest = canonical_manifest_bytes(&entry_locator, &canonical);
        let id = SourcePackageId::from_manifest(&manifest);
        Ok(Self {
            id,
            entry_point_index,
            documents: canonical.into_boxed_slice(),
        })
    }

    #[must_use]
    pub const fn id(&self) -> SourcePackageId {
        self.id
    }

    #[must_use]
    pub fn entry_point(&self) -> SourceDocumentId {
        self.document_id_at(self.entry_point_index as usize)
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.documents.len()
    }

    #[must_use]
    pub const fn is_empty(&self) -> bool {
        false
    }

    pub fn documents(&self) -> std::slice::Iter<'_, SourceDocument> {
        self.documents.iter()
    }

    /// Resolve a canonical locator to its package-bound document identity.
    #[must_use]
    pub fn document_id(&self, locator: &SourceDocumentLocator) -> Option<SourceDocumentId> {
        self.documents
            .binary_search_by(|document| document.locator.cmp(locator))
            .ok()
            .map(|index| self.document_id_at(index))
    }

    /// Resolve a verified document identity against this package.
    #[must_use]
    pub fn document(&self, id: SourceDocumentId) -> Option<&SourceDocument> {
        if id.package != self.id {
            return None;
        }
        let index = usize::try_from(id.manifest_index).ok()?;
        let document = self.documents.get(index)?;
        (document.digest == id.digest && document.len() as u64 == id.byte_length)
            .then_some(document)
    }

    /// Bind a non-empty byte range to a verified source document.
    ///
    /// # Errors
    /// Returns [`InvalidSourceSpan`] when `document` does not belong to this
    /// package or the range is empty, reversed, or outside the document.
    pub fn span(
        &self,
        document: SourceDocumentId,
        range: Range<u64>,
    ) -> Result<SourceSpan, InvalidSourceSpan> {
        let Some(source) = self.document(document) else {
            return Err(InvalidSourceSpan::UnknownDocument);
        };
        if range.start >= range.end {
            return Err(InvalidSourceSpan::EmptyOrReversed {
                start: range.start,
                end: range.end,
            });
        }
        let length = source.len() as u64;
        if range.end > length {
            return Err(InvalidSourceSpan::OutOfBounds {
                end: range.end,
                document_length: length,
            });
        }
        Ok(SourceSpan {
            document,
            start: range.start,
            end: range.end,
        })
    }

    /// Resolve a source span to the exact retained bytes.
    #[must_use]
    pub fn bytes(&self, span: SourceSpan) -> Option<&[u8]> {
        let document = self.document(span.document)?;
        let start = usize::try_from(span.start).ok()?;
        let end = usize::try_from(span.end).ok()?;
        document.bytes().get(start..end)
    }

    /// Bind a parsed record to exact package bytes.
    ///
    /// # Errors
    /// Returns [`InvalidSourceSpan`] under the same conditions as [`Self::span`].
    pub fn raw_record<R>(
        &self,
        document: SourceDocumentId,
        range: Range<u64>,
        value: R,
    ) -> Result<RawRecord<R>, InvalidSourceSpan> {
        self.span(document, range)
            .map(|source| RawRecord { source, value })
    }

    fn document_id_at(&self, index: usize) -> SourceDocumentId {
        let document = &self.documents[index];
        SourceDocumentId {
            package: self.id,
            manifest_index: u32::try_from(index)
                .expect("the package document count is bounded below u32::MAX"),
            digest: document.digest,
            byte_length: document.len() as u64,
        }
    }
}

/// Why a source package could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSourcePackage {
    #[error("the primary source-package entry point must be a package document")]
    ExternalEntryPoint,
    #[error("source package exceeds its {maximum}-document capacity")]
    TooManyDocuments { maximum: usize },
    #[error("source package exceeds its {maximum}-byte aggregate capacity")]
    TooManyBytes { maximum: usize },
    #[error("source package contains the same canonical document locator more than once")]
    DuplicateLocator,
}

fn canonical_manifest_bytes(
    entry_point: &SourceDocumentLocator,
    documents: &[SourceDocument],
) -> Vec<u8> {
    let estimated = MANIFEST_MAGIC.len()
        + 2
        + locator_encoded_len(entry_point)
        + 4
        + documents
            .iter()
            .map(|document| locator_encoded_len(&document.locator) + 8 + 1 + SHA256_BYTES)
            .sum::<usize>();
    let mut manifest = Vec::with_capacity(estimated);
    manifest.extend_from_slice(MANIFEST_MAGIC);
    manifest.push(MANIFEST_VERSION);
    manifest.push(DigestAlgorithm::Sha256.manifest_tag());
    encode_locator(&mut manifest, entry_point);
    manifest.extend_from_slice(
        &u32::try_from(documents.len())
            .expect("the package document count is bounded below u32::MAX")
            .to_be_bytes(),
    );
    for document in documents {
        encode_locator(&mut manifest, &document.locator);
        manifest.extend_from_slice(&(document.len() as u64).to_be_bytes());
        manifest.push(document.digest.algorithm().manifest_tag());
        manifest.extend_from_slice(document.digest.as_bytes());
    }
    manifest
}

fn locator_encoded_len(locator: &SourceDocumentLocator) -> usize {
    let value = match locator {
        SourceDocumentLocator::Package(path) => path.as_str(),
        SourceDocumentLocator::External(uri) => uri.as_str(),
    };
    1 + 4 + value.len()
}

fn locator_len(locator: &SourceDocumentLocator) -> usize {
    match locator {
        SourceDocumentLocator::Package(path) => path.as_str().len(),
        SourceDocumentLocator::External(uri) => uri.as_str().len(),
    }
}

fn encode_locator(manifest: &mut Vec<u8>, locator: &SourceDocumentLocator) {
    let (tag, value) = match locator {
        SourceDocumentLocator::Package(path) => (1, path.as_str()),
        SourceDocumentLocator::External(uri) => (2, uri.as_str()),
    };
    manifest.push(tag);
    manifest.extend_from_slice(
        &u32::try_from(value.len())
            .expect("source locators are bounded below u32::MAX")
            .to_be_bytes(),
    );
    manifest.extend_from_slice(value.as_bytes());
}

fn write_digest(
    f: &mut fmt::Formatter<'_>,
    algorithm: DigestAlgorithm,
    bytes: &[u8; SHA256_BYTES],
) -> fmt::Result {
    write!(f, "{}:", algorithm.name())?;
    for byte in bytes {
        write!(f, "{byte:02x}")?;
    }
    Ok(())
}
