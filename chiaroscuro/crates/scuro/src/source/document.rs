use std::fmt;

use serde::{Serialize, Serializer};
use sha2::{Digest as _, Sha256};

use super::{
    ExternalResourceUri, ExternalRetrievalUri, SHA256_BYTES, SourceDocumentLocator,
    SourcePackagePath, locator_len, write_digest,
};

/// The algorithm carried by a source-content identity.
///
/// The discriminant is part of the canonical package-manifest format. Adding
/// an algorithm therefore does not reinterpret existing identities.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum DigestAlgorithm {
    /// SHA-256 as standardized by FIPS 180-4.
    Sha256,
}

impl DigestAlgorithm {
    pub(super) const fn manifest_tag(self) -> u8 {
        match self {
            Self::Sha256 => 1,
        }
    }

    pub(super) const fn name(self) -> &'static str {
        match self {
            Self::Sha256 => "sha256",
        }
    }
}

/// A SHA-256 identity minted from one immutable source document's bytes.
///
/// This value cannot be parsed or deserialized into a verified identity. A
/// [`SourceDocument`] computes it from owned bytes at construction.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourceDocumentDigest([u8; SHA256_BYTES]);

impl SourceDocumentDigest {
    pub(super) fn from_bytes(bytes: &[u8]) -> Self {
        Self(Sha256::digest(bytes).into())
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

impl fmt::Display for SourceDocumentDigest {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_digest(f, self.algorithm(), &self.0)
    }
}

impl Serialize for SourceDocumentDigest {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.collect_str(self)
    }
}

/// One immutable document retained by a source package.
///
/// Ownership of the byte buffer is unique and explicit. Construction computes
/// the digest; callers cannot attach a claimed digest to different bytes.
pub struct SourceDocument {
    pub(super) locator: SourceDocumentLocator,
    retrieval_uri: Option<ExternalRetrievalUri>,
    bytes: Box<[u8]>,
    pub(super) digest: SourceDocumentDigest,
}

impl fmt::Debug for SourceDocument {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let locator_kind = match self.locator {
            SourceDocumentLocator::Package(_) => "package",
            SourceDocumentLocator::External(_) => "external",
        };
        f.debug_struct("SourceDocument")
            .field("locator_kind", &locator_kind)
            .field("locator_bytes", &locator_len(&self.locator))
            .field(
                "retrieval_uri_bytes",
                &self.retrieval_uri.as_ref().map(|uri| uri.as_str().len()),
            )
            .field("digest", &self.digest)
            .field("byte_length", &self.len())
            .finish_non_exhaustive()
    }
}

impl SourceDocument {
    /// Maximum retained source-document size in bytes.
    pub const MAX_BYTES: usize = 64 * 1024 * 1024;

    /// Construct an immutable package document from its real bytes.
    ///
    /// # Errors
    /// Returns [`InvalidSourceDocument`] when the document exceeds the
    /// retained-byte bound.
    pub fn package(
        path: SourcePackagePath,
        bytes: Box<[u8]>,
    ) -> Result<Self, InvalidSourceDocument> {
        Self::from_parts(SourceDocumentLocator::Package(path), None, bytes)
    }

    /// Construct an immutable external DTS document and retain its acquisition
    /// URI separately from its credential-free resource coordinate.
    ///
    /// # Errors
    /// Returns [`InvalidSourceDocument`] when the resource and retrieval URI
    /// bases disagree or the document exceeds the retained-byte bound.
    pub fn external(
        resource_uri: ExternalResourceUri,
        retrieval_uri: ExternalRetrievalUri,
        bytes: Box<[u8]>,
    ) -> Result<Self, InvalidSourceDocument> {
        if resource_uri.base() != retrieval_uri.base() {
            return Err(InvalidSourceDocument::ExternalResourceMismatch);
        }
        let locator = SourceDocumentLocator::External(resource_uri);
        Self::from_parts(locator, Some(retrieval_uri), bytes)
    }

    fn from_parts(
        locator: SourceDocumentLocator,
        retrieval_uri: Option<ExternalRetrievalUri>,
        bytes: Box<[u8]>,
    ) -> Result<Self, InvalidSourceDocument> {
        if bytes.len() > Self::MAX_BYTES {
            return Err(InvalidSourceDocument::TooLarge {
                length: bytes.len(),
                maximum: Self::MAX_BYTES,
            });
        }
        let digest = SourceDocumentDigest::from_bytes(&bytes);
        Ok(Self {
            locator,
            retrieval_uri,
            bytes,
            digest,
        })
    }

    #[must_use]
    pub const fn locator(&self) -> &SourceDocumentLocator {
        &self.locator
    }

    /// Return sensitive external acquisition metadata when this is a captured
    /// DTS document.
    #[must_use]
    pub const fn retrieval_uri(&self) -> Option<&ExternalRetrievalUri> {
        self.retrieval_uri.as_ref()
    }

    #[must_use]
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    #[must_use]
    pub const fn digest(&self) -> SourceDocumentDigest {
        self.digest
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.bytes.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.bytes.is_empty()
    }
}

/// Why an immutable source document could not be retained.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSourceDocument {
    #[error("source document is {length} bytes; maximum is {maximum}")]
    TooLarge { length: usize, maximum: usize },
    #[error("external resource and retrieval URIs do not share a scheme, authority, and path")]
    ExternalResourceMismatch,
}
