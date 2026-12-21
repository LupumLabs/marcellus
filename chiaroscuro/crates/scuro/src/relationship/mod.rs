use std::borrow::Cow;
use std::fmt;

use fluent_uri::Uri;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use crate::expanded_name::{ExpandedName, InvalidExpandedName};
use crate::{ConceptId, DimensionId, SourceSpan};

mod arc;
mod concept;
mod network;
mod resource;
mod source;

pub use arc::{
    ArcAttributeName, ArcEquivalenceAttribute, ArcEquivalenceAttributes, ArcUse,
    InvalidArcAttributeName, InvalidArcEquivalenceAttributes, InvalidRelationshipPriority,
    RelationshipDisposition, RelationshipOrder, RelationshipPriority,
};
pub use concept::{
    CalculationNetwork, CalculationRelationship, CalculationWeight, DefinitionNetwork,
    DefinitionRelationship, DimensionalContextElement, DimensionalNetwork, DimensionalRelationship,
    HasHypercubeKind, InvalidCalculationWeight, PresentationNetwork, PresentationRelationship,
};
pub use network::{
    InvalidRelationshipNetwork, RelationshipNetwork, RelationshipNetworkId,
    ResourceRelationshipNetwork,
};
#[cfg(test)]
use resource::RelationshipText;
pub use resource::{
    FootnoteNetwork, FootnoteRelationship, FootnoteResource, FootnoteResourceId, FootnoteTarget,
    InvalidReferenceResource, InvalidRelationshipText, LabelNetwork, LabelRelationship,
    LabelResource, LabelResourceId, ReferenceNetwork, ReferencePart, ReferencePartName,
    ReferenceRelationship, ReferenceResource, ReferenceResourceId,
};
pub use source::{
    InvalidRelationshipSource, RelationshipCandidate, RelationshipOccurrence, RelationshipSource,
};

// Conservative allocator metadata and alignment charge for each owned buffer.
const ALLOCATION_OVERHEAD_BYTES: usize = 16;

macro_rules! impl_string_uri {
    ($type:ty) => {
        impl fmt::Display for $type {
            fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str(self.as_str())
            }
        }

        impl Serialize for $type {
            fn serialize<S>(&self, serializer: S) -> Result<S::Ok, S::Error>
            where
                S: Serializer,
            {
                serializer.serialize_str(self.as_str())
            }
        }

        impl<'de> Deserialize<'de> for $type {
            fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
            where
                D: Deserializer<'de>,
            {
                let value = Cow::<'de, str>::deserialize(deserializer)?;
                Self::new(&value).map_err(serde::de::Error::custom)
            }
        }
    };
}

/// A bounded absolute URI identifying an XBRL extended-link role.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct LinkRoleUri(RelationshipUri);

impl LinkRoleUri {
    /// Maximum retained URI length in bytes.
    pub const MAX_BYTES: usize = RelationshipUri::MAX_BYTES;

    /// Construct an absolute extended-link role URI.
    ///
    /// # Errors
    /// Returns [`InvalidRelationshipUri`] unless `value` is a bounded absolute
    /// RFC 3986 URI after XML whitespace trimming.
    pub fn new(value: &str) -> Result<Self, InvalidRelationshipUri> {
        RelationshipUri::new(value).map(Self)
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

impl_string_uri!(LinkRoleUri);

/// A bounded absolute URI identifying an XBRL arcrole.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ArcroleUri(RelationshipUri);

impl ArcroleUri {
    /// Maximum retained URI length in bytes.
    pub const MAX_BYTES: usize = RelationshipUri::MAX_BYTES;
    /// Standard XBRL presentation `parent-child` arcrole.
    pub const PARENT_CHILD: &'static str = "http://www.xbrl.org/2003/arcrole/parent-child";
    /// Standard XBRL 2.1 calculation `summation-item` arcrole.
    pub const SUMMATION_ITEM: &'static str = "http://www.xbrl.org/2003/arcrole/summation-item";
    /// XBRL Calculations 1.1 `summation-item` arcrole.
    pub const SUMMATION_ITEM_1_1: &'static str = "https://xbrl.org/2023/arcrole/summation-item";
    /// Standard XBRL definition `general-special` arcrole.
    pub const GENERAL_SPECIAL: &'static str = "http://www.xbrl.org/2003/arcrole/general-special";
    /// Standard XBRL definition `essence-alias` arcrole.
    pub const ESSENCE_ALIAS: &'static str = "http://www.xbrl.org/2003/arcrole/essence-alias";
    /// Standard XBRL definition `similar-tuples` arcrole.
    pub const SIMILAR_TUPLES: &'static str = "http://www.xbrl.org/2003/arcrole/similar-tuples";
    /// Standard XBRL definition `requires-element` arcrole.
    pub const REQUIRES_ELEMENT: &'static str = "http://www.xbrl.org/2003/arcrole/requires-element";
    /// Standard XBRL label `concept-label` arcrole.
    pub const CONCEPT_LABEL: &'static str = "http://www.xbrl.org/2003/arcrole/concept-label";
    /// Standard XBRL reference `concept-reference` arcrole.
    pub const CONCEPT_REFERENCE: &'static str =
        "http://www.xbrl.org/2003/arcrole/concept-reference";
    /// Standard XBRL footnote `fact-footnote` arcrole.
    pub const FACT_FOOTNOTE: &'static str = "http://www.xbrl.org/2003/arcrole/fact-footnote";
    /// Registered XBRL footnote `fact-explanatoryFact` arcrole.
    pub const FACT_EXPLANATORY_FACT: &'static str =
        "http://www.xbrl.org/2009/arcrole/fact-explanatoryFact";
    /// Standard XBRL Dimensions `all` arcrole.
    pub const DIMENSION_ALL: &'static str = "http://xbrl.org/int/dim/arcrole/all";
    /// Standard XBRL Dimensions `notAll` arcrole.
    pub const DIMENSION_NOT_ALL: &'static str = "http://xbrl.org/int/dim/arcrole/notAll";
    /// Standard XBRL Dimensions `hypercube-dimension` arcrole.
    pub const HYPERCUBE_DIMENSION: &'static str =
        "http://xbrl.org/int/dim/arcrole/hypercube-dimension";
    /// Standard XBRL Dimensions `dimension-domain` arcrole.
    pub const DIMENSION_DOMAIN: &'static str = "http://xbrl.org/int/dim/arcrole/dimension-domain";
    /// Standard XBRL Dimensions `domain-member` arcrole.
    pub const DOMAIN_MEMBER: &'static str = "http://xbrl.org/int/dim/arcrole/domain-member";
    /// Standard XBRL Dimensions `dimension-default` arcrole.
    pub const DIMENSION_DEFAULT: &'static str = "http://xbrl.org/int/dim/arcrole/dimension-default";

    /// Construct an absolute arcrole URI.
    ///
    /// # Errors
    /// Returns [`InvalidRelationshipUri`] unless `value` is a bounded absolute
    /// RFC 3986 URI after XML whitespace trimming.
    pub fn new(value: &str) -> Result<Self, InvalidRelationshipUri> {
        RelationshipUri::new(value).map(Self)
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

impl_string_uri!(ArcroleUri);

/// A bounded absolute URI identifying an XBRL resource role.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct ResourceRoleUri(RelationshipUri);

impl ResourceRoleUri {
    /// Maximum retained URI length in bytes.
    pub const MAX_BYTES: usize = RelationshipUri::MAX_BYTES;

    /// Construct an absolute resource role URI.
    ///
    /// # Errors
    /// Returns [`InvalidRelationshipUri`] unless `value` is a bounded absolute
    /// RFC 3986 URI after XML whitespace trimming.
    pub fn new(value: &str) -> Result<Self, InvalidRelationshipUri> {
        RelationshipUri::new(value).map(Self)
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        self.0.as_str()
    }
}

impl_string_uri!(ResourceRoleUri);

/// The expanded name of an XBRL extended-link element.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct LinkElementName(ExpandedName);

impl LinkElementName {
    /// Construct a bounded link-element expanded name.
    ///
    /// # Errors
    /// Returns [`InvalidExpandedName`] for an invalid namespace URI or local
    /// XML `NCName`.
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

impl fmt::Display for LinkElementName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// The expanded name of an XBRL arc element.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct ArcElementName(ExpandedName);

impl ArcElementName {
    /// Construct a bounded arc-element expanded name.
    ///
    /// # Errors
    /// Returns [`InvalidExpandedName`] for an invalid namespace URI or local
    /// XML `NCName`.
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

impl fmt::Display for ArcElementName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
struct RelationshipUri(Box<str>);

impl RelationshipUri {
    const MAX_BYTES: usize = 4_096;

    fn new(value: &str) -> Result<Self, InvalidRelationshipUri> {
        let value = value.trim_matches(is_xml_whitespace);
        if value.is_empty() {
            return Err(InvalidRelationshipUri::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidRelationshipUri::TooLong {
                length: value.len(),
                maximum: Self::MAX_BYTES,
            });
        }
        if value.chars().any(char::is_whitespace) {
            return Err(InvalidRelationshipUri::Whitespace);
        }
        if !value.contains(':') {
            return Err(InvalidRelationshipUri::Relative);
        }
        let _uri = Uri::parse(value).map_err(|_| InvalidRelationshipUri::InvalidSyntax)?;
        Ok(Self(value.into()))
    }

    fn as_str(&self) -> &str {
        &self.0
    }
}

/// Why an XBRL relationship URI could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidRelationshipUri {
    #[error("relationship URI must not be empty")]
    Empty,
    #[error("relationship URI is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
    #[error("relationship URI must be absolute")]
    Relative,
    #[error("relationship URI contains whitespace")]
    Whitespace,
    #[error("relationship URI is not valid RFC 3986 syntax")]
    InvalidSyntax,
}

/// The standard relationship families retained as distinct typed networks.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum RelationshipFamily {
    Presentation,
    Calculation,
    Definition,
    Dimensional,
    Label,
    Reference,
    Footnote,
}

mod sealed {
    pub trait Sealed {}
}

/// A closed payload family supported by [`RelationshipNetwork`].
///
/// This trait is sealed. It exists only to bind a payload type to a network
/// family and its arcrole constraints.
pub trait RelationshipKind: sealed::Sealed + Ord {
    #[doc(hidden)]
    const FAMILY: RelationshipFamily;

    #[doc(hidden)]
    fn accepts_network_arcrole(arcrole: &ArcroleUri) -> bool;

    #[doc(hidden)]
    fn accepts_arcrole(&self, arcrole: &ArcroleUri) -> bool {
        Self::accepts_network_arcrole(arcrole)
    }

    #[doc(hidden)]
    fn validate_arcrole(&self, arcrole: &ArcroleUri) -> Result<(), InvalidRelationshipNetwork> {
        if self.accepts_arcrole(arcrole) {
            Ok(())
        } else {
            Err(InvalidRelationshipNetwork::ArcroleMismatch {
                family: Self::FAMILY,
            })
        }
    }

    #[doc(hidden)]
    fn retained_relationship_bytes(&self) -> usize;

    #[doc(hidden)]
    fn represents_attribute(&self, _name: &ArcAttributeName) -> bool {
        false
    }
}

/// A closed relationship payload stored without an interned resource table.
pub trait StandaloneRelationshipKind: RelationshipKind {}

/// A closed relationship payload backed by a bounded interned resource table.
pub trait ResourceRelationshipKind: RelationshipKind {
    #[doc(hidden)]
    type Resource: Clone + PartialEq + Eq + Serialize;

    #[doc(hidden)]
    fn referenced_resource(&self) -> Option<SourceSpan>;

    #[doc(hidden)]
    fn resource_source(resource: &Self::Resource) -> SourceSpan;

    #[doc(hidden)]
    fn retained_resource_bytes(resource: &Self::Resource) -> usize;

    #[doc(hidden)]
    fn resource_components(resource: &Self::Resource) -> usize;
}

fn is_xml_whitespace(character: char) -> bool {
    matches!(character, ' ' | '\t' | '\r' | '\n')
}

fn family_accepts_arcrole(family: RelationshipFamily, arcrole: &ArcroleUri) -> bool {
    match standard_arcrole_family(arcrole.as_str()) {
        Some(standard_family) => standard_family == family,
        None => family != RelationshipFamily::Dimensional,
    }
}

fn standard_arcrole_family(value: &str) -> Option<RelationshipFamily> {
    match value {
        ArcroleUri::PARENT_CHILD => Some(RelationshipFamily::Presentation),
        ArcroleUri::SUMMATION_ITEM | ArcroleUri::SUMMATION_ITEM_1_1 => {
            Some(RelationshipFamily::Calculation)
        }
        ArcroleUri::GENERAL_SPECIAL
        | ArcroleUri::ESSENCE_ALIAS
        | ArcroleUri::SIMILAR_TUPLES
        | ArcroleUri::REQUIRES_ELEMENT => Some(RelationshipFamily::Definition),
        ArcroleUri::DIMENSION_ALL
        | ArcroleUri::DIMENSION_NOT_ALL
        | ArcroleUri::HYPERCUBE_DIMENSION
        | ArcroleUri::DIMENSION_DOMAIN
        | ArcroleUri::DOMAIN_MEMBER
        | ArcroleUri::DIMENSION_DEFAULT => Some(RelationshipFamily::Dimensional),
        ArcroleUri::CONCEPT_LABEL => Some(RelationshipFamily::Label),
        ArcroleUri::CONCEPT_REFERENCE => Some(RelationshipFamily::Reference),
        ArcroleUri::FACT_FOOTNOTE | ArcroleUri::FACT_EXPLANATORY_FACT => {
            Some(RelationshipFamily::Footnote)
        }
        _ => None,
    }
}

fn concept_bytes(concept: &ConceptId) -> usize {
    boxed_str_bytes(concept.namespace_uri()) + boxed_str_bytes(concept.local_name())
}

fn dimension_bytes(dimension: &DimensionId) -> usize {
    boxed_str_bytes(dimension.namespace_uri()) + boxed_str_bytes(dimension.local_name())
}

fn boxed_str_bytes(value: &str) -> usize {
    value.len() + ALLOCATION_OVERHEAD_BYTES
}

#[cfg(test)]
mod tests;
