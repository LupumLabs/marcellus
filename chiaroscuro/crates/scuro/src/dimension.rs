use std::borrow::Cow;
use std::fmt;

use serde::{Deserialize, Deserializer, Serialize};

use crate::ConceptId;
use crate::expanded_name::{ExpandedName, InvalidExpandedName, is_xml_character};

mod set;

pub use set::{InvalidReportedDimensions, ReportedDimensions};

/// A taxonomy-defined dimension identified by expanded name.
///
/// This nominal wrapper keeps a dimension axis distinct from a fact concept
/// even though both are taxonomy concepts. The filing's discoverable taxonomy
/// set remains responsible for establishing that this name declares a valid
/// explicit or typed dimension.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct DimensionId(ExpandedName);

impl DimensionId {
    /// Maximum retained namespace URI length in bytes.
    pub const MAX_NAMESPACE_BYTES: usize = ExpandedName::MAX_NAMESPACE_BYTES;

    /// Maximum retained local-name length in bytes.
    pub const MAX_LOCAL_NAME_BYTES: usize = ExpandedName::MAX_LOCAL_NAME_BYTES;

    /// Construct a bounded expanded-name dimension axis.
    ///
    /// # Errors
    /// Returns [`InvalidExpandedName`] unless the namespace is bounded and
    /// non-empty and the local name is a bounded XML `NCName`.
    pub fn new(namespace_uri: &str, local_name: &str) -> Result<Self, InvalidExpandedName> {
        ExpandedName::new(namespace_uri, local_name).map(Self)
    }

    #[must_use]
    pub fn namespace_uri(&self) -> &str {
        self.0.namespace_uri()
    }

    #[must_use]
    pub fn local_name(&self) -> &str {
        self.0.local_name()
    }
}

impl fmt::Display for DimensionId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// A bounded value for an OIM-compatible simple typed dimension.
///
/// `nil` is distinct from an empty string. The value is the portable semantic
/// serialization emitted by taxonomy-aware ingestion, not the source XML
/// fragment. Validation against the dimension's XML Schema datatype belongs at
/// the package-bound fact-validation joint; this type enforces only the
/// context-independent representation and resource invariants.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct TypedDimensionValue(Option<Box<str>>);

impl TypedDimensionValue {
    /// Maximum retained non-nil value length in bytes.
    pub const MAX_BYTES: usize = 16_384;

    /// Construct a non-nil typed-dimension value.
    ///
    /// An empty string remains a present value. Use [`Self::nil`] for a nil
    /// value.
    ///
    /// # Errors
    /// Returns [`InvalidTypedDimensionValue`] when the value exceeds the byte
    /// bound or contains a character forbidden by XML 1.0.
    pub fn new(value: &str) -> Result<Self, InvalidTypedDimensionValue> {
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidTypedDimensionValue::TooLong {
                length: value.len(),
                maximum: Self::MAX_BYTES,
            });
        }
        if let Some((index, _)) = value
            .char_indices()
            .find(|(_, character)| !is_xml_character(*character))
        {
            return Err(InvalidTypedDimensionValue::InvalidCharacter { index });
        }
        Ok(Self(Some(value.into())))
    }

    /// Construct an explicitly nil typed-dimension value.
    #[must_use]
    pub const fn nil() -> Self {
        Self(None)
    }

    /// Return the non-nil value, or `None` for explicit nil.
    #[must_use]
    pub fn value(&self) -> Option<&str> {
        self.0.as_deref()
    }

    #[must_use]
    pub const fn is_nil(&self) -> bool {
        self.0.is_none()
    }
}

impl<'de> Deserialize<'de> for TypedDimensionValue {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        Option::<Cow<'de, str>>::deserialize(deserializer)?
            .map_or_else(|| Ok(Self::nil()), |value| Self::new(&value))
            .map_err(serde::de::Error::custom)
    }
}

/// Why a typed-dimension value could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidTypedDimensionValue {
    #[error("typed-dimension value is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
    #[error("typed-dimension value contains an XML-forbidden character at byte {index}")]
    InvalidCharacter { index: usize },
}

/// The reported value selected on a taxonomy-defined dimension.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum DimensionValue {
    /// An expanded-name taxonomy member.
    Explicit(ConceptId),
    /// A simple typed value under the source domain element, including nil.
    ///
    /// Retaining `domain` lets package-bound validation prove that the source
    /// used the taxonomy-declared typed-domain element.
    Typed {
        domain: ConceptId,
        value: TypedDimensionValue,
    },
}

/// One taxonomy-defined dimension reported on a fact.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DimensionAspect {
    dimension: DimensionId,
    value: DimensionValue,
}

impl DimensionAspect {
    /// Construct an explicit-member aspect.
    #[must_use]
    pub const fn explicit(dimension: DimensionId, member: ConceptId) -> Self {
        Self {
            dimension,
            value: DimensionValue::Explicit(member),
        }
    }

    /// Construct a typed-value aspect.
    #[must_use]
    pub const fn typed(
        dimension: DimensionId,
        domain: ConceptId,
        value: TypedDimensionValue,
    ) -> Self {
        Self {
            dimension,
            value: DimensionValue::Typed { domain, value },
        }
    }

    #[must_use]
    pub const fn dimension(&self) -> &DimensionId {
        &self.dimension
    }

    #[must_use]
    pub const fn value(&self) -> &DimensionValue {
        &self.value
    }
}

#[cfg(test)]
mod tests;
