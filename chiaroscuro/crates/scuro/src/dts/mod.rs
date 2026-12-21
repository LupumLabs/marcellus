use std::collections::BTreeMap;
use std::fmt;
use std::mem;

use crate::{
    Basis, ConceptId, InvalidDimensionDeclaration, InvalidTaxonomySet, LanguageUsage,
    SourceDocumentId, SourcePackage, SourceSpan, TaxonomySet,
};

mod concept_resolution;
mod dimensional;
mod discovery;
mod parser;
mod raw;
mod type_resolution;
pub(in crate::dts) use concept_resolution::{ElementKind, projected_datatype};

#[cfg(test)]
use dimensional::{DimensionEdges, DimensionalTraversalBudget, DomainEdge};
use discovery::DiscoveredDocuments;
#[cfg(test)]
use parser::{ElementContext, parse_document, preflight_attributes};
use raw::{NameKey, RawAttributeGroup, RawElement, RawExtendedLink, RawType};

const XML_SCHEMA_NS: &str = "http://www.w3.org/2001/XMLSchema";
const XML_SCHEMA_INSTANCE_NS: &str = "http://www.w3.org/2001/XMLSchema-instance";
const XBRL_INSTANCE_NS: &str = "http://www.xbrl.org/2003/instance";
const XBRL_LINK_NS: &str = "http://www.xbrl.org/2003/linkbase";
const XBRL_DIMENSIONS_NS: &str = "http://xbrl.org/2005/xbrldt";
const INLINE_XBRL_1_0_NS: &str = "http://www.xbrl.org/2008/inlineXBRL";
const INLINE_XBRL_1_1_NS: &str = "http://www.xbrl.org/2013/inlineXBRL";
const XHTML_NS: &str = "http://www.w3.org/1999/xhtml";
const XLINK_NS: &str = "http://www.w3.org/1999/xlink";
const XML_NS: &str = "http://www.w3.org/XML/1998/namespace";
const DEFAULT_LINK_ROLE: &str = "http://www.xbrl.org/2003/role/link";

/// Reporting policy supplied independently of DTS syntax.
///
/// The closed profile set prevents arbitrary basis strings from entering a
/// resolved taxonomy. Filing-system adapters remain responsible for selecting
/// the profile from trusted filing metadata rather than namespace heuristics.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum DtsResolverProfile {
    /// Filing-system metadata classifies the report under US GAAP.
    UsGaap,
    /// Filing-system metadata classifies the report under IFRS.
    Ifrs,
}

impl DtsResolverProfile {
    #[must_use]
    pub const fn basis(self) -> Basis {
        match self {
            Self::UsGaap => Basis::US_GAAP,
            Self::Ifrs => Basis::IFRS,
        }
    }
}

/// Deterministic, package-local discoverable-taxonomy-set resolver.
///
/// Resolution has no filesystem or network capability. Every schema and
/// linkbase reference must resolve to bytes already retained by the supplied
/// [`SourcePackage`]. XML DTDs and unbounded parser structures are rejected.
pub struct DtsResolver;

impl DtsResolver {
    /// Maximum XML nesting depth accepted in one DTS document.
    pub const MAX_XML_DEPTH: usize = 256;
    /// Maximum events parsed from one DTS document.
    pub const MAX_XML_EVENTS: usize = 2_000_000;
    /// Maximum events processed across both XML passes and all DTS documents.
    pub const MAX_DTS_XML_EVENTS: usize = 4_000_000;
    /// Maximum attributes accepted on one XML element.
    pub const MAX_ATTRIBUTES_PER_ELEMENT: usize = 256;
    /// Maximum encoded bytes accepted in one qualified XML name.
    pub const MAX_XML_NAME_BYTES: usize =
        ConceptId::MAX_NAMESPACE_BYTES + 1 + ConceptId::MAX_LOCAL_NAME_BYTES;
    /// Maximum decoded value retained from one XML attribute.
    pub const MAX_ATTRIBUTE_BYTES: usize = 4 * 1_024;
    /// Maximum decoded attribute bytes retained for one XML element.
    pub const MAX_ELEMENT_ATTRIBUTE_BYTES: usize = 64 * 1_024;
    /// Maximum distinct document references retained while discovering a DTS.
    pub const MAX_DOCUMENT_REFERENCES: usize = 16_384;
    /// Maximum raw schema components retained before semantic classification.
    pub const MAX_SCHEMA_COMPONENTS: usize = 524_288;
    /// Maximum aggregate temporary resolver state retained before minting.
    pub const MAX_RAW_RETAINED_BYTES: usize = 256 * 1_024 * 1_024;
    /// Maximum effective dimensional base sets retained while resolving.
    pub const MAX_DIMENSIONAL_BASE_SETS: usize = 65_536;
    /// Maximum effective dimensional relationships retained across the DTS.
    pub const MAX_DIMENSIONAL_RELATIONSHIPS: usize = 1_048_576;
    /// Maximum domain-traversal visits across all resolved dimensions.
    pub const MAX_DIMENSIONAL_TRAVERSAL_STEPS: usize = 4 * Self::MAX_DIMENSIONAL_RELATIONSHIPS;
    /// Maximum datatype-base visits while validating substitution groups.
    pub const MAX_TYPE_DERIVATION_STEPS: usize = 4 * Self::MAX_SCHEMA_COMPONENTS;

    /// Resolve fact-relevant declarations from immutable package bytes.
    ///
    /// # Errors
    /// Returns [`DtsResolverError`] when XML is malformed or unsupported, a
    /// reference escapes the captured package, schema declarations conflict,
    /// datatype inheritance is incomplete, or a dimensional domain is invalid.
    pub fn resolve(
        package: &SourcePackage,
        profile: DtsResolverProfile,
    ) -> Result<TaxonomySet, DtsResolverError> {
        ResolverState::index(DiscoveredDocuments::discover(package)?)?.resolve(profile)
    }
}

/// A bounded source coordinate for a DTS diagnostic.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct DtsLocation {
    document: SourceDocumentId,
    offset: u64,
}

impl DtsLocation {
    #[must_use]
    pub const fn document(self) -> SourceDocumentId {
        self.document
    }

    #[must_use]
    pub const fn offset(self) -> u64 {
        self.offset
    }
}

impl fmt::Display for DtsLocation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "document {} at byte {}",
            self.document.manifest_index(),
            self.offset
        )
    }
}

/// Why retained DTS bytes could not mint a trusted taxonomy projection.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum DtsResolverError {
    #[error("malformed XML at {location}")]
    MalformedXml { location: DtsLocation },
    #[error("DTS entry point discovers no XML Schema document")]
    NoDiscoverableSchema,
    #[error("DTD declarations are forbidden at {location}")]
    ForbiddenDoctype { location: DtsLocation },
    #[error("XML at {location} exceeds the {maximum}-level nesting limit")]
    XmlTooDeep {
        location: DtsLocation,
        maximum: usize,
    },
    #[error("XML document {document} exceeds the {maximum}-event limit")]
    TooManyXmlEvents { document: u32, maximum: usize },
    #[error("DTS exceeds the aggregate {maximum}-event processing limit")]
    TooManyDtsXmlEvents { maximum: usize },
    #[error("XML element at {location} exceeds the {maximum}-attribute limit")]
    TooManyAttributes {
        location: DtsLocation,
        maximum: usize,
    },
    #[error("XML attribute at {location} exceeds the {maximum}-byte value limit")]
    AttributeTooLong {
        location: DtsLocation,
        maximum: usize,
    },
    #[error("XML name at {location} exceeds the {maximum}-byte limit")]
    XmlNameTooLong {
        location: DtsLocation,
        maximum: usize,
    },
    #[error("XML name or attribute value is not valid UTF-8 at {location}")]
    InvalidUtf8 { location: DtsLocation },
    #[error("XML QName uses an unbound namespace prefix at {location}")]
    UnboundPrefix { location: DtsLocation },
    #[error("DTS reference is malformed or escapes the captured package at {location}")]
    InvalidReference { location: DtsLocation },
    #[error("DTS reference at {location} does not name a retained package document")]
    MissingReferencedDocument { location: DtsLocation },
    #[error("DTS exceeds the {maximum}-document-reference limit")]
    TooManyDocumentReferences { maximum: usize },
    #[error("DTS component reference at {location} has no fragment identifier")]
    MissingFragment { location: DtsLocation },
    #[error("DTS component reference at {location} names an unknown fragment")]
    UnknownFragment { location: DtsLocation },
    #[error("schema document at {location} has no target namespace")]
    MissingTargetNamespace { location: DtsLocation },
    #[error("schema declaration at {location} is incomplete or malformed")]
    InvalidSchemaDeclaration { location: DtsLocation },
    #[error("DTS repeats a schema component identity")]
    DuplicateSchemaComponent,
    #[error("DTS exceeds the {maximum}-raw-schema-component limit")]
    TooManySchemaComponents { maximum: usize },
    #[error("DTS resolver state exceeds the {maximum}-byte retention limit")]
    TooManyRawBytes { maximum: usize },
    #[error("DTS repeats an XML fragment identity in one document")]
    DuplicateFragment,
    #[error("schema datatype inheritance contains a cycle")]
    DatatypeCycle,
    #[error("schema substitution-group inheritance contains a cycle")]
    SubstitutionGroupCycle,
    #[error("schema substitution-group head cannot be verified")]
    UnresolvedSubstitutionGroup,
    #[error("an XBRL item datatype cannot be resolved")]
    UnresolvedDatatype,
    #[error("an XBRL item declaration has no period type")]
    MissingPeriodType,
    #[error("typed-domain reference does not resolve to a global element declaration")]
    InvalidTypedDomain,
    #[error("dimensional relationship at {location} is malformed or unsupported")]
    InvalidDimensionalRelationship { location: DtsLocation },
    #[error("dimensional domain traversal contains a cycle")]
    DimensionalDomainCycle,
    #[error("dimension has more than one effective default member")]
    ConflictingDimensionDefaults,
    #[error("typed dimension has an explicit-dimension relationship")]
    TypedDimensionHasExplicitRelationship,
    #[error("effective explicit member is absent or abstract")]
    InvalidExplicitMember,
    #[error("DTS exceeds the {maximum}-base-set dimensional limit")]
    TooManyDimensionalBaseSets { maximum: usize },
    #[error("DTS exceeds the {maximum}-relationship dimensional limit")]
    TooManyDimensionalRelationships { maximum: usize },
    #[error("DTS exceeds the aggregate {maximum}-step dimensional traversal limit")]
    TooManyDimensionalTraversalSteps { maximum: usize },
    #[error("DTS exceeds the aggregate {maximum}-step type derivation limit")]
    TooManyTypeDerivationSteps { maximum: usize },
    #[error("resolved dimension declaration is invalid: {0}")]
    InvalidDimension(#[from] InvalidDimensionDeclaration),
    #[error("resolved taxonomy set is invalid: {0}")]
    InvalidTaxonomy(#[from] InvalidTaxonomySet),
}

struct ResolverState<'a> {
    package: &'a SourcePackage,
    types: BTreeMap<NameKey, RawType>,
    attribute_groups: BTreeMap<NameKey, RawAttributeGroup>,
    elements: BTreeMap<NameKey, RawElement>,
    element_kinds: BTreeMap<NameKey, ElementKind>,
    fragments: BTreeMap<(SourceDocumentId, Box<str>), NameKey>,
    links: Vec<RawExtendedLink>,
    raw_retained_bytes: usize,
}

impl<'a> ResolverState<'a> {
    #[cfg(test)]
    fn new(package: &'a SourcePackage) -> Self {
        Self {
            package,
            types: BTreeMap::new(),
            attribute_groups: BTreeMap::new(),
            elements: BTreeMap::new(),
            element_kinds: BTreeMap::new(),
            fragments: BTreeMap::new(),
            links: Vec::new(),
            raw_retained_bytes: 0,
        }
    }

    fn index(discovered: DiscoveredDocuments<'a>) -> Result<Self, DtsResolverError> {
        let DiscoveredDocuments {
            package,
            mut documents,
            purposes,
            mut raw_retained_bytes,
        } = discovered;
        let indexing_bytes = documents
            .iter()
            .filter(|(document, _)| purposes[*document].admits_schema_components())
            .try_fold(0usize, |bytes, (_document, parsed)| {
                let group_bytes =
                    parsed
                        .attribute_groups
                        .iter()
                        .try_fold(bytes, |bytes, (name, _)| {
                            bytes
                                .checked_add(mem::size_of::<(NameKey, RawAttributeGroup)>())
                                .and_then(|bytes| bytes.checked_add(name_key_bytes(name)))
                        })?;
                let type_bytes =
                    parsed
                        .types
                        .iter()
                        .try_fold(group_bytes, |bytes, (name, _)| {
                            bytes
                                .checked_add(mem::size_of::<(NameKey, RawType)>())
                                .and_then(|bytes| bytes.checked_add(name_key_bytes(name)))
                        })?;
                parsed
                    .elements
                    .iter()
                    .try_fold(type_bytes, |bytes, (element, fragment)| {
                        let copies = 1 + usize::from(fragment.is_some());
                        bytes
                            .checked_add(mem::size_of::<(NameKey, RawElement)>())
                            .and_then(|bytes| {
                                bytes.checked_add(copies * name_key_bytes(&element.name))
                            })
                    })
            })
            .ok_or(DtsResolverError::TooManyRawBytes {
                maximum: DtsResolver::MAX_RAW_RETAINED_BYTES,
            })?;
        charge_raw_bytes(
            &mut raw_retained_bytes,
            indexing_bytes,
            DtsResolver::MAX_RAW_RETAINED_BYTES,
        )?;

        let mut state = Self {
            package,
            types: BTreeMap::new(),
            attribute_groups: BTreeMap::new(),
            elements: BTreeMap::new(),
            element_kinds: BTreeMap::new(),
            fragments: BTreeMap::new(),
            links: Vec::new(),
            raw_retained_bytes,
        };
        for (document, parsed) in &mut documents {
            if purposes[document].admits_schema_components() {
                for (name, group) in parsed.attribute_groups.drain(..) {
                    if state.attribute_groups.insert(name, group).is_some() {
                        return Err(DtsResolverError::DuplicateSchemaComponent);
                    }
                }
                parsed.attribute_groups.shrink_to_fit();
                for (name, datatype) in parsed.types.drain(..) {
                    if state.types.insert(name, datatype).is_some() {
                        return Err(DtsResolverError::DuplicateSchemaComponent);
                    }
                }
                parsed.types.shrink_to_fit();
                for (element, fragment) in parsed.elements.drain(..) {
                    let name = element.name.clone();
                    if state.elements.insert(name.clone(), element).is_some() {
                        return Err(DtsResolverError::DuplicateSchemaComponent);
                    }
                    if let Some(fragment) = fragment
                        && state
                            .fragments
                            .insert((*document, fragment), name)
                            .is_some()
                    {
                        return Err(DtsResolverError::DuplicateFragment);
                    }
                }
                parsed.elements.shrink_to_fit();
            }
            state.links.append(&mut parsed.links);
        }
        Ok(state)
    }

    fn resolve(mut self, profile: DtsResolverProfile) -> Result<TaxonomySet, DtsResolverError> {
        self.resolve_type_attribute_groups()?;
        self.validate_type_derivations()?;
        self.resolve_element_kinds()?;
        let networks = self.resolve_dimensional_networks()?;
        let concepts = self.resolve_concepts()?;
        let dimensions = self.resolve_dimensions(&concepts, &networks)?;
        TaxonomySet::try_new(self.package, profile.basis(), concepts, dimensions)
            .map_err(Into::into)
    }
}

fn name_key_bytes(name: &NameKey) -> usize {
    name.namespace.len() + name.local.len()
}

fn charge_raw_bytes(
    current: &mut usize,
    additional: usize,
    maximum: usize,
) -> Result<(), DtsResolverError> {
    *current = current
        .checked_add(additional)
        .filter(|bytes| *bytes <= maximum)
        .ok_or(DtsResolverError::TooManyRawBytes {
            maximum: DtsResolver::MAX_RAW_RETAINED_BYTES,
        })?;
    Ok(())
}

fn location_for_span(span: SourceSpan) -> DtsLocation {
    DtsLocation {
        document: span.document(),
        offset: span.start(),
    }
}

#[derive(Debug, Clone, Copy, Default)]
struct AttributeEffect {
    language_usage: Option<LanguageUsage>,
    constrained: bool,
}

fn merge_attribute_effect(
    language_usage: &mut Option<LanguageUsage>,
    constrained: &mut bool,
    effect: AttributeEffect,
    location: DtsLocation,
) -> Result<(), DtsResolverError> {
    if let Some(incoming) = effect.language_usage {
        match *language_usage {
            Some(existing) if existing != incoming => {
                return Err(DtsResolverError::InvalidSchemaDeclaration { location });
            }
            Some(_) => {}
            None => *language_usage = Some(incoming),
        }
    }
    *constrained |= effect.constrained;
    Ok(())
}

#[cfg(test)]
mod tests;
