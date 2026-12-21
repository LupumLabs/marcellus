use std::collections::BTreeMap;

use crate::relationship::{
    ArcEquivalenceAttributes, ArcUse, ArcroleUri, LinkRoleUri, RelationshipOrder,
    RelationshipPriority,
};
use crate::{ConceptPeriodType, LanguageUsage, SourceDocumentId, SourceSpan};

use super::DtsResolverError;

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub(super) struct NameKey {
    pub(super) namespace: Box<str>,
    pub(super) local: Box<str>,
}

impl NameKey {
    pub(super) fn new(namespace: &str, local: &str) -> Self {
        Self {
            namespace: namespace.into(),
            local: local.into(),
        }
    }

    pub(super) fn is(&self, namespace: &str, local: &str) -> bool {
        self.namespace.as_ref() == namespace && self.local.as_ref() == local
    }
}

#[derive(Debug, Clone)]
pub(super) struct RawType {
    pub(super) source: SourceSpan,
    pub(super) kind: SchemaTypeKind,
    pub(super) content_kind: Option<SchemaContentKind>,
    pub(super) base: Option<NameKey>,
    pub(super) derivation: Option<SchemaDerivation>,
    pub(super) final_derivations: FinalDerivations,
    pub(super) abstract_type: bool,
    pub(super) language_usage: Option<LanguageUsage>,
    pub(super) attribute_groups: Vec<NameKey>,
    pub(super) constrained: bool,
}

#[derive(Debug, Clone)]
pub(super) struct RawAttributeGroup {
    pub(super) source: SourceSpan,
    pub(super) references: Vec<NameKey>,
    pub(super) language_usage: Option<LanguageUsage>,
    pub(super) constrained: bool,
}

#[derive(Debug, Clone)]
pub(super) struct RawElement {
    pub(super) source: SourceSpan,
    pub(super) name: NameKey,
    pub(super) datatype: Option<NameKey>,
    pub(super) substitution_group: Option<NameKey>,
    pub(super) period_type: Option<ConceptPeriodType>,
    pub(super) abstract_item: bool,
    pub(super) nillable: bool,
    pub(super) typed_domain: Option<TargetRef>,
    pub(super) anonymous_type: bool,
    pub(super) block: ElementBlock,
    pub(super) final_derivations: FinalDerivations,
}

#[derive(Debug, Clone, Copy, Default)]
pub(super) struct ElementBlock {
    pub(super) substitution: bool,
    pub(super) derivations: FinalDerivations,
}

#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord)]
pub(super) struct TargetRef {
    pub(super) document: SourceDocumentId,
    pub(super) fragment: Option<Box<str>>,
}

#[derive(Debug, Clone)]
pub(super) struct LocatorTarget {
    pub(super) target: TargetRef,
    pub(super) source: SourceSpan,
}

#[derive(Debug, Clone)]
pub(super) struct RawArc {
    pub(super) source: SourceSpan,
    pub(super) link_role: LinkRoleUri,
    pub(super) arcrole: ArcroleUri,
    pub(super) from: Box<str>,
    pub(super) to: Box<str>,
    pub(super) arc_use: ArcUse,
    pub(super) priority: RelationshipPriority,
    pub(super) order: RelationshipOrder,
    pub(super) target_role: Option<LinkRoleUri>,
    pub(super) usable: bool,
    pub(super) equivalence_attributes: ArcEquivalenceAttributes,
}

#[derive(Debug, Clone)]
pub(super) struct RawExtendedLink {
    pub(super) role: LinkRoleUri,
    pub(super) locators: BTreeMap<Box<str>, Vec<LocatorTarget>>,
    pub(super) locator_count: usize,
    pub(super) arcs: Vec<RawArc>,
}

impl RawExtendedLink {
    pub(super) fn new(role: LinkRoleUri) -> Self {
        Self {
            role,
            locators: BTreeMap::new(),
            locator_count: 0,
            arcs: Vec::new(),
        }
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ReferenceKind {
    Schema,
    Linkbase,
}

#[derive(Debug, Clone)]
pub(super) struct DocumentReference {
    pub(super) target: TargetRef,
    pub(super) kind: ReferenceKind,
    pub(super) expected_namespace: Option<Box<str>>,
    pub(super) location: super::DtsLocation,
}

#[derive(Debug, Default)]
pub(super) struct ParsedDocument {
    pub(super) target_namespace: Option<Box<str>>,
    pub(super) references: Vec<DocumentReference>,
    pub(super) types: Vec<(NameKey, RawType)>,
    pub(super) attribute_groups: Vec<(NameKey, RawAttributeGroup)>,
    pub(super) elements: Vec<(RawElement, Option<Box<str>>)>,
    pub(super) links: Vec<RawExtendedLink>,
    pub(super) retained_bytes: usize,
}

#[derive(Debug)]
pub(super) struct XmlEventBudget {
    used: usize,
    maximum: usize,
}

impl XmlEventBudget {
    pub(super) const fn new(maximum: usize) -> Self {
        Self { used: 0, maximum }
    }

    pub(super) fn charge(&mut self) -> Result<(), DtsResolverError> {
        if self.used >= self.maximum {
            return Err(DtsResolverError::TooManyDtsXmlEvents {
                maximum: self.maximum,
            });
        }
        self.used += 1;
        Ok(())
    }
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum SchemaTypeKind {
    Simple,
    Complex,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum SchemaContentKind {
    Simple,
    Complex,
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum SchemaDerivation {
    Restriction,
    Extension,
}

#[derive(Debug, Clone, Copy, Default)]
pub(super) struct FinalDerivations {
    pub(super) restriction: bool,
    pub(super) extension: bool,
}

impl FinalDerivations {
    pub(super) const fn prohibits(self, derivation: SchemaDerivation) -> bool {
        match derivation {
            SchemaDerivation::Restriction => self.restriction,
            SchemaDerivation::Extension => self.extension,
        }
    }
}

#[derive(Debug, Clone, Copy)]
pub(super) enum FinalDerivationContext {
    Schema,
    SimpleType,
    ComplexType,
}
