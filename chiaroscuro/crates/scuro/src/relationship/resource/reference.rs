use std::fmt;
use std::mem::size_of;

use serde::{Deserialize, Serialize};

use super::{InvalidRelationshipText, RelationshipText};
use crate::expanded_name::{ExpandedName, InvalidExpandedName};
use crate::relationship::{
    ALLOCATION_OVERHEAD_BYTES, ArcroleUri, RelationshipFamily, RelationshipKind,
    ResourceRelationshipKind, ResourceRelationshipNetwork, ResourceRoleUri, concept_bytes,
    family_accepts_arcrole, sealed,
};
use crate::{ConceptId, SourceSpan};

/// The expanded name of one structured XBRL reference part.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct ReferencePartName(ExpandedName);

impl ReferencePartName {
    /// Construct a bounded reference-part expanded name.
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

impl fmt::Display for ReferencePartName {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Display::fmt(&self.0, f)
    }
}

/// One ordered structured part of an XBRL reference resource.
#[derive(Clone, PartialEq, Eq, Serialize, Deserialize)]
pub struct ReferencePart {
    name: ReferencePartName,
    value: RelationshipText,
}

impl ReferencePart {
    /// Construct a bounded reference part.
    ///
    /// # Errors
    /// Returns [`InvalidRelationshipText`] when `value` is oversized or
    /// contains a character XML cannot represent.
    pub fn new(name: ReferencePartName, value: &str) -> Result<Self, InvalidRelationshipText> {
        Ok(Self {
            name,
            value: RelationshipText::new(value)?,
        })
    }

    #[must_use]
    pub const fn name(&self) -> &ReferencePartName {
        &self.name
    }

    #[must_use]
    pub fn value(&self) -> &str {
        self.value.as_str()
    }
}

impl fmt::Debug for ReferencePart {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ReferencePart")
            .field("name", &self.name)
            .field("value_bytes", &self.value.as_str().len())
            .finish_non_exhaustive()
    }
}

/// A bounded ordered XBRL reference resource.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct ReferenceResource {
    source: SourceSpan,
    role: ResourceRoleUri,
    parts: Box<[ReferencePart]>,
}

impl ReferenceResource {
    /// Maximum structured parts retained in one reference resource.
    pub const MAX_PARTS: usize = 256;
    /// Maximum aggregate reference-part text retained in one resource.
    pub const MAX_TEXT_BYTES: usize = 256 * 1_024;

    /// Construct an ordered bounded reference resource.
    ///
    /// Part order and repeated part names are preserved because both may carry
    /// taxonomy-defined meaning.
    ///
    /// # Errors
    /// Returns [`InvalidReferenceResource`] when the part or aggregate text
    /// bound is exceeded.
    pub fn new(
        source: SourceSpan,
        role: ResourceRoleUri,
        parts: impl IntoIterator<Item = ReferencePart>,
    ) -> Result<Self, InvalidReferenceResource> {
        let parts = parts.into_iter();
        let capacity = parts.size_hint().0.min(Self::MAX_PARTS);
        let mut bounded = Vec::with_capacity(capacity);
        let mut text_bytes = 0_usize;
        for part in parts {
            if bounded.len() == Self::MAX_PARTS {
                return Err(InvalidReferenceResource::TooManyParts {
                    maximum: Self::MAX_PARTS,
                });
            }
            text_bytes = text_bytes.checked_add(part.value().len()).ok_or(
                InvalidReferenceResource::TooMuchText {
                    maximum: Self::MAX_TEXT_BYTES,
                },
            )?;
            if text_bytes > Self::MAX_TEXT_BYTES {
                return Err(InvalidReferenceResource::TooMuchText {
                    maximum: Self::MAX_TEXT_BYTES,
                });
            }
            bounded.push(part);
        }
        Ok(Self {
            source,
            role,
            parts: bounded.into_boxed_slice(),
        })
    }

    #[must_use]
    pub const fn id(&self) -> ReferenceResourceId {
        ReferenceResourceId(self.source)
    }

    #[must_use]
    pub const fn source(&self) -> SourceSpan {
        self.source
    }

    #[must_use]
    pub const fn role(&self) -> &ResourceRoleUri {
        &self.role
    }

    pub fn parts(&self) -> std::slice::Iter<'_, ReferencePart> {
        self.parts.iter()
    }
}

impl fmt::Debug for ReferenceResource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let text_bytes = self
            .parts
            .iter()
            .map(|part| part.value().len())
            .sum::<usize>();
        f.debug_struct("ReferenceResource")
            .field("source", &self.source)
            .field("role", &self.role)
            .field("parts", &self.parts.len())
            .field("text_bytes", &text_bytes)
            .finish_non_exhaustive()
    }
}

/// Package-bound identity of one interned reference resource.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct ReferenceResourceId(SourceSpan);

impl ReferenceResourceId {
    #[must_use]
    pub const fn source(self) -> SourceSpan {
        self.0
    }
}

/// Why a structured XBRL reference resource could not be retained.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidReferenceResource {
    #[error("reference resource exceeds its {maximum}-part capacity")]
    TooManyParts { maximum: usize },
    #[error("reference resource exceeds its {maximum}-byte aggregate text capacity")]
    TooMuchText { maximum: usize },
}

/// A concept-to-reference relationship.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct ReferenceRelationship {
    concept: ConceptId,
    reference: ReferenceResourceId,
}

impl ReferenceRelationship {
    #[must_use]
    pub const fn new(concept: ConceptId, reference: ReferenceResourceId) -> Self {
        Self { concept, reference }
    }

    #[must_use]
    pub const fn concept(&self) -> &ConceptId {
        &self.concept
    }

    #[must_use]
    pub const fn reference(&self) -> ReferenceResourceId {
        self.reference
    }
}

impl sealed::Sealed for ReferenceRelationship {}
impl RelationshipKind for ReferenceRelationship {
    const FAMILY: RelationshipFamily = RelationshipFamily::Reference;

    fn accepts_network_arcrole(arcrole: &ArcroleUri) -> bool {
        family_accepts_arcrole(Self::FAMILY, arcrole)
    }

    fn retained_relationship_bytes(&self) -> usize {
        concept_bytes(&self.concept) + size_of::<ReferenceResourceId>()
    }
}

impl ResourceRelationshipKind for ReferenceRelationship {
    type Resource = ReferenceResource;

    fn referenced_resource(&self) -> Option<SourceSpan> {
        Some(self.reference.source())
    }

    fn resource_source(resource: &Self::Resource) -> SourceSpan {
        resource.source()
    }

    fn retained_resource_bytes(resource: &Self::Resource) -> usize {
        resource.role.as_str().len()
            + resource
                .parts
                .iter()
                .map(|part| {
                    size_of::<ReferencePart>()
                        + 3 * ALLOCATION_OVERHEAD_BYTES
                        + part.name.namespace_uri().len()
                        + part.name.local_name().len()
                        + part.value().len()
                })
                .sum::<usize>()
    }

    fn resource_components(resource: &Self::Resource) -> usize {
        resource.parts.len() + 1
    }
}

/// A reference base set, including source and effective relationships.
pub type ReferenceNetwork = ResourceRelationshipNetwork<ReferenceRelationship>;
