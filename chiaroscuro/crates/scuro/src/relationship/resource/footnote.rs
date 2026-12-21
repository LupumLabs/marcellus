use std::fmt;
use std::mem::size_of;

use serde::Serialize;

use super::{InvalidRelationshipText, RelationshipText};
use crate::relationship::{
    ArcroleUri, InvalidRelationshipNetwork, RelationshipFamily, RelationshipKind,
    ResourceRelationshipKind, ResourceRelationshipNetwork, ResourceRoleUri, boxed_str_bytes,
    family_accepts_arcrole, sealed,
};
use crate::{FactOccurrenceId, LanguageTag, SourceSpan};

/// A bounded explanatory footnote resource.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct FootnoteResource {
    source: SourceSpan,
    role: ResourceRoleUri,
    language: LanguageTag,
    text: RelationshipText,
}

impl FootnoteResource {
    /// Maximum retained footnote text in bytes.
    pub const MAX_TEXT_BYTES: usize = RelationshipText::MAX_BYTES;

    /// Construct a bounded footnote resource.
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
    pub const fn id(&self) -> FootnoteResourceId {
        FootnoteResourceId(self.source)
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

impl fmt::Debug for FootnoteResource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FootnoteResource")
            .field("source", &self.source)
            .field("role", &self.role)
            .field("language", &self.language)
            .field("text_bytes", &self.text.as_str().len())
            .finish_non_exhaustive()
    }
}

/// Package-bound identity of one interned footnote resource.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct FootnoteResourceId(SourceSpan);

impl FootnoteResourceId {
    #[must_use]
    pub const fn source(self) -> SourceSpan {
        self.0
    }
}

/// The target of a fact footnote or explanatory-fact relationship.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
#[serde(tag = "kind", content = "value", rename_all = "snake_case")]
pub enum FootnoteTarget {
    Resource(FootnoteResourceId),
    Fact(FactOccurrenceId),
}

/// One relationship from a fact occurrence to explanatory material.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Serialize)]
pub struct FootnoteRelationship {
    fact: FactOccurrenceId,
    target: FootnoteTarget,
}

impl FootnoteRelationship {
    #[must_use]
    pub const fn new(fact: FactOccurrenceId, target: FootnoteTarget) -> Self {
        Self { fact, target }
    }

    #[must_use]
    pub const fn fact(&self) -> &FactOccurrenceId {
        &self.fact
    }

    #[must_use]
    pub const fn target(&self) -> &FootnoteTarget {
        &self.target
    }
}

impl sealed::Sealed for FootnoteRelationship {}
impl RelationshipKind for FootnoteRelationship {
    const FAMILY: RelationshipFamily = RelationshipFamily::Footnote;

    fn accepts_network_arcrole(arcrole: &ArcroleUri) -> bool {
        family_accepts_arcrole(Self::FAMILY, arcrole)
    }

    fn validate_arcrole(&self, arcrole: &ArcroleUri) -> Result<(), InvalidRelationshipNetwork> {
        if !self.accepts_arcrole(arcrole) {
            return Err(InvalidRelationshipNetwork::ArcroleMismatch {
                family: Self::FAMILY,
            });
        }
        let target_matches = match arcrole.as_str() {
            ArcroleUri::FACT_FOOTNOTE => matches!(self.target, FootnoteTarget::Resource(_)),
            ArcroleUri::FACT_EXPLANATORY_FACT => matches!(self.target, FootnoteTarget::Fact(_)),
            _ => true,
        };
        if !target_matches {
            return Err(InvalidRelationshipNetwork::FootnoteTargetMismatch);
        }
        Ok(())
    }

    fn retained_relationship_bytes(&self) -> usize {
        boxed_str_bytes(self.fact.as_str())
            + match &self.target {
                FootnoteTarget::Resource(_) => size_of::<FootnoteResourceId>(),
                FootnoteTarget::Fact(fact) => boxed_str_bytes(fact.as_str()),
            }
    }
}

impl ResourceRelationshipKind for FootnoteRelationship {
    type Resource = FootnoteResource;

    fn referenced_resource(&self) -> Option<SourceSpan> {
        match self.target {
            FootnoteTarget::Resource(resource) => Some(resource.source()),
            FootnoteTarget::Fact(_) => None,
        }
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

/// A footnote base set, including source and effective relationships.
pub type FootnoteNetwork = ResourceRelationshipNetwork<FootnoteRelationship>;
