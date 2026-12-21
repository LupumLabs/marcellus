use std::borrow::Cow;
use std::fmt;

use fluent_uri::Uri;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

/// A validated, package-relative source-document path.
///
/// `/` is the only separator. Absolute paths, empty components, `.` and `..`
/// are rejected so the value is independent of a host filesystem and cannot
/// express archive traversal.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct SourcePackagePath(Box<str>);

impl SourcePackagePath {
    /// Maximum retained path length in bytes.
    pub const MAX_BYTES: usize = 1_024;

    /// Construct a package-relative logical path.
    ///
    /// # Errors
    /// Returns [`InvalidSourcePackagePath`] unless `value` is non-empty,
    /// bounded, relative, and composed of safe non-empty `/`-separated
    /// components.
    pub fn new(value: &str) -> Result<Self, InvalidSourcePackagePath> {
        if value.is_empty() {
            return Err(InvalidSourcePackagePath::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidSourcePackagePath::TooLong {
                length: value.len(),
                maximum: Self::MAX_BYTES,
            });
        }
        if value.starts_with('/') {
            return Err(InvalidSourcePackagePath::Absolute);
        }
        if let Some((index, _)) = value
            .char_indices()
            .find(|(_, character)| character.is_control() || matches!(*character, '\\' | ':'))
        {
            return Err(InvalidSourcePackagePath::InvalidCharacter { index });
        }
        for (index, component) in path_components(value) {
            if component.is_empty() {
                return Err(InvalidSourcePackagePath::EmptyComponent { index });
            }
            if component == "." || component == ".." {
                return Err(InvalidSourcePackagePath::TraversalComponent { index });
            }
        }
        Ok(Self(value.into()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl fmt::Display for SourcePackagePath {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

impl Serialize for SourcePackagePath {
    fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
    where
        S: Serializer,
    {
        serializer.serialize_str(self.as_str())
    }
}

impl<'de> Deserialize<'de> for SourcePackagePath {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why a package-relative source path could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidSourcePackagePath {
    #[error("source package path must not be empty")]
    Empty,
    #[error("source package path is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
    #[error("source package path must be relative")]
    Absolute,
    #[error("source package path has a control character, backslash, or colon at byte {index}")]
    InvalidCharacter { index: usize },
    #[error("source package path has an empty component at byte {index}")]
    EmptyComponent { index: usize },
    #[error("source package path has a traversal component at byte {index}")]
    TraversalComponent { index: usize },
}

/// A credential-free absolute base URI for one external DTS resource.
///
/// This coordinate participates in package identity because relative DTS
/// references resolve against it. User information and fragments are excluded;
/// a caller-declared semantic query is retained. The scheme and authority host
/// are lowercased.
#[derive(Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ExternalResourceUri {
    value: Box<str>,
    base: Box<str>,
}

impl ExternalResourceUri {
    /// Maximum retained absolute URI length in bytes.
    pub const MAX_BYTES: usize = 4_096;

    /// Construct a bounded credential-free absolute RFC 3986 URI.
    ///
    /// # Errors
    /// Returns [`InvalidExternalResourceUri`] when `value` is not a bounded
    /// absolute URI or contains user information or a fragment. Query text is
    /// retained because it may select a distinct semantic resource; callers
    /// must exclude acquisition credentials from this value.
    pub fn new_credential_free(value: &str) -> Result<Self, InvalidExternalResourceUri> {
        let uri = parse_external_uri(value)?;
        if uri
            .authority()
            .is_some_and(|authority| authority.has_userinfo())
        {
            return Err(InvalidExternalResourceUri::Userinfo);
        }
        let base = canonical_base_uri(&uri);
        let mut canonical = base.clone();
        if let Some(query) = uri.query() {
            canonical.push('?');
            canonical.push_str(query.as_str());
        }
        Ok(Self {
            value: canonical.into_boxed_str(),
            base: base.into_boxed_str(),
        })
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.value
    }

    pub(super) fn base(&self) -> &str {
        &self.base
    }
}

impl fmt::Display for ExternalResourceUri {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_redacted_uri(f, self.as_str())
    }
}

impl fmt::Debug for ExternalResourceUri {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_redacted_uri(f, "ExternalResourceUri", self.as_str())
    }
}

/// The absolute URI used to retrieve one captured external DTS document.
///
/// User information and queries are retained as redacted acquisition metadata
/// but never participate in package identity. Full access is deliberately
/// limited to [`Self::as_str`].
#[derive(Clone, PartialEq, Eq)]
pub struct ExternalRetrievalUri {
    value: Box<str>,
    base: Box<str>,
}

impl ExternalRetrievalUri {
    /// Maximum retained absolute URI length in bytes.
    pub const MAX_BYTES: usize = ExternalResourceUri::MAX_BYTES;

    /// Construct bounded external retrieval metadata.
    ///
    /// # Errors
    /// Returns [`InvalidExternalResourceUri`] when `value` is not a bounded
    /// absolute RFC 3986 URI without a fragment.
    pub fn new(value: &str) -> Result<Self, InvalidExternalResourceUri> {
        let uri = parse_external_uri(value)?;
        let base = canonical_base_uri(&uri).into_boxed_str();
        let mut canonical = value.to_owned();
        canonical[..uri.scheme().as_str().len()].make_ascii_lowercase();
        Ok(Self {
            value: canonical.into_boxed_str(),
            base,
        })
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.value
    }

    pub(super) fn base(&self) -> &str {
        &self.base
    }
}

impl fmt::Display for ExternalRetrievalUri {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write_redacted_uri(f, self.as_str())
    }
}

impl fmt::Debug for ExternalRetrievalUri {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_redacted_uri(f, "ExternalRetrievalUri", self.as_str())
    }
}

impl<'de> Deserialize<'de> for ExternalRetrievalUri {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

impl<'de> Deserialize<'de> for ExternalResourceUri {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new_credential_free(&value).map_err(serde::de::Error::custom)
    }
}

/// Why an external DTS resource URI could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidExternalResourceUri {
    #[error("external resource URI must not be empty")]
    Empty,
    #[error("external resource URI is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
    #[error("external resource URI must be absolute")]
    Relative,
    #[error("external resource URI is not valid RFC 3986 syntax")]
    InvalidSyntax,
    #[error("external resource URI must not contain a fragment")]
    Fragment,
    #[error("stable external resource URI must not contain user information")]
    Userinfo,
}

/// The canonical acquisition coordinate of a source document.
///
/// Package paths and external DTS retrieval URIs remain nominally distinct.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum SourceDocumentLocator {
    /// A document received inside the official filing package.
    Package(SourcePackagePath),
    /// A DTS resource captured after resolving an external reference.
    External(ExternalResourceUri),
}

fn path_components(path: &str) -> impl Iterator<Item = (usize, &str)> {
    let mut offset = 0;
    path.split('/').map(move |component| {
        let index = offset;
        offset += component.len() + 1;
        (index, component)
    })
}

fn parse_external_uri(value: &str) -> Result<Uri<&str>, InvalidExternalResourceUri> {
    if value.is_empty() {
        return Err(InvalidExternalResourceUri::Empty);
    }
    if value.len() > ExternalResourceUri::MAX_BYTES {
        return Err(InvalidExternalResourceUri::TooLong {
            length: value.len(),
            maximum: ExternalResourceUri::MAX_BYTES,
        });
    }
    if !value.contains(':') {
        return Err(InvalidExternalResourceUri::Relative);
    }
    let uri = Uri::parse(value).map_err(|_| InvalidExternalResourceUri::InvalidSyntax)?;
    if uri.fragment().is_some() {
        return Err(InvalidExternalResourceUri::Fragment);
    }
    Ok(uri)
}

fn canonical_base_uri(uri: &Uri<&str>) -> String {
    let mut canonical = String::with_capacity(uri.as_str().len());
    canonical.push_str(&uri.scheme().as_str().to_ascii_lowercase());
    canonical.push(':');
    if let Some(authority) = uri.authority() {
        canonical.push_str("//");
        let host_start = canonical.len();
        canonical.push_str(authority.host());
        canonical[host_start..].make_ascii_lowercase();
        if let Some(port) = authority.port() {
            canonical.push(':');
            canonical.push_str(port.as_str());
        }
    }
    canonical.push_str(uri.path().as_str());
    canonical
}

fn write_redacted_uri(f: &mut fmt::Formatter<'_>, value: &str) -> fmt::Result {
    let scheme_length = value.find(':').unwrap_or_default();
    write!(
        f,
        "{}:<redacted:{} bytes>",
        &value[..scheme_length],
        value.len()
    )
}

fn debug_redacted_uri(f: &mut fmt::Formatter<'_>, type_name: &str, value: &str) -> fmt::Result {
    let scheme_length = value.find(':').unwrap_or_default();
    f.debug_struct(type_name)
        .field("scheme", &&value[..scheme_length])
        .field("bytes", &value.len())
        .finish_non_exhaustive()
}
