use std::fmt;
use std::mem::size_of;

use serde::Serialize;

use super::{InvalidRelationshipText, RelationshipText};
use crate::relationship::{
    ArcroleUri, RelationshipFamily, RelationshipKind, ResourceRelationshipKind,
    ResourceRelationshipNetwork, ResourceRoleUri, concept_bytes, family_accepts_arcrole, sealed,
};
use crate::{ConceptId, LanguageTag, SourceSpan};

/// A bounded label resource linked to a taxonomy concept.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct LabelResource {
    source: SourceSpan,
    role: ResourceRoleUri,
    language: LanguageTag,
    text: RelationshipText,
}

impl LabelResource {
    /// Maximum retained label text in bytes.
    pub const MAX_TEXT_BYTES: usize = RelationshipText::MAX_BYTES;

    /// Construct a bounded label resource.
    ///
    /// # Errors
    /// Returns [`InvalidRelationshipText`] when `text` is oversized or
    /// contains a character XML cannot represent.
    pub fn new(
        source: SourceSpan,
        role: ResourceRoleUri,
        language: LanguageTag,
        text: &str,
    ) -> Result<Self, InvalidRelationshipText> {
        Ok(Self {
            source,
            role,
            language,
            text: RelationshipText::new(text)?,
        })
    }

    #[must_use]
    pub const fn id(&self) -> LabelResourceId {
        LabelResourceId(self.source)
    }

    #[must_use]
    pub const fn source(&self) -> SourceSpan {
        self.source
    }

    #[must_use]
    pub const fn role(&self) -> &ResourceRoleUri {
        &self.role
    }

    #[must_use]
    pub const fn language(&self) -> &LanguageTag {
        &self.language
    }

    #[must_use]
    pub fn text(&self) -> &str {
        self.text.as_str()
    }
}

impl fmt::Debug for LabelResource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("LabelResource")
            .field("source", &self.source)
            .field("role", &self.role)
            .field("language", &self.language)
            .field("text_bytes", &self.text.as_str().len())
            .finish_non_exhaustive()
    }
}

/// Package-bound identity of one interned label resource.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct LabelResourceId(SourceSpan);

impl LabelResourceId {
    #[must_use]
    pub const fn source(self) -> SourceSpan {
        self.0
    }
}

/// A concept-to-label relationship.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct LabelRelationship {
    concept: ConceptId,
    label: LabelResourceId,
}

impl LabelRelationship {
    #[must_use]
    pub const fn new(concept: ConceptId, label: LabelResourceId) -> Self {
        Self { concept, label }
    }

    #[must_use]
    pub const fn concept(&self) -> &ConceptId {
        &self.concept
    }

    #[must_use]
    pub const fn label(&self) -> LabelResourceId {
        self.label
    }
}

impl sealed::Sealed for LabelRelationship {}
impl RelationshipKind for LabelRelationship {
    const FAMILY: RelationshipFamily = RelationshipFamily::Label;

    fn accepts_network_arcrole(arcrole: &ArcroleUri) -> bool {
        family_accepts_arcrole(Self::FAMILY, arcrole)
    }

    fn retained_relationship_bytes(&self) -> usize {
        concept_bytes(&self.concept) + size_of::<LabelResourceId>()
    }
}

impl ResourceRelationshipKind for LabelRelationship {
    type Resource = LabelResource;

    fn referenced_resource(&self) -> Option<SourceSpan> {
        Some(self.label.source())
    }

    fn resource_source(resource: &Self::Resource) -> SourceSpan {
        resource.source()
    }

    fn retained_resource_bytes(resource: &Self::Resource) -> usize {
        resource.role.as_str().len()
            + resource.language.as_str().len()
            + resource.text.as_str().len()
    }

    fn resource_components(_resource: &Self::Resource) -> usize {
        1
    }
}

/// A label base set, including source and effective relationships.
pub type LabelNetwork = ResourceRelationshipNetwork<LabelRelationship>;
