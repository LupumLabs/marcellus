use std::fmt;

use crate::{
    FactKnowledgeTimes, InvalidSemanticFactCollection, SemanticFactCollection, SourceDocumentId,
    SourcePackage, SourcePackageId, TaxonomySet, ValidatedFact,
};

use super::{XmlArena, location, parse_arena};

/// A bounded streaming parser for XBRL and Inline XBRL entry points.
pub struct InstanceParser;

impl InstanceParser {
    pub const MAX_XML_DEPTH: usize = 256;
    pub const MAX_XML_EVENTS: usize = 2_000_000;
    pub const MAX_ELEMENTS: usize = 500_000;
    pub const MAX_ATTRIBUTES_PER_ELEMENT: usize = 128;
    pub const MAX_ATTRIBUTE_BYTES: usize = 64 * 1_024;
    pub const MAX_ELEMENT_ATTRIBUTE_BYTES: usize = 256 * 1_024;
    pub const MAX_XML_NAME_BYTES: usize =
        crate::ConceptId::MAX_NAMESPACE_BYTES + crate::ConceptId::MAX_LOCAL_NAME_BYTES + 1;
    pub const MAX_RETAINED_BYTES: usize = 128 * 1_024 * 1_024;
    pub const MAX_CONTEXTS: usize = SemanticFactCollection::MAX_FACTS;
    pub const MAX_UNITS: usize = SemanticFactCollection::MAX_FACTS;

    /// Parse the package entry point without granting DTS validation authority.
    ///
    /// # Errors
    /// Returns [`InstanceParseError`] for malformed, unsupported, ambiguous, or
    /// resource-exhausting input. Unsupported source features fail closed.
    pub fn parse(
        package: &SourcePackage,
        knowledge_times: FactKnowledgeTimes,
    ) -> Result<ParsedFactSet, InstanceParseError> {
        let document = package.entry_point();
        let bytes = package
            .document(document)
            .ok_or(InstanceParseError::MalformedXml {
                location: location(document, 0),
            })?
            .bytes();
        let arena = XmlArena::parse(document, bytes)?;
        parse_arena(package, document, &arena, knowledge_times)
    }

    /// Parse and DTS-validate one immutable filing package.
    ///
    /// # Errors
    /// Returns [`InstanceIngestionError`] when parsing, fact validation, or
    /// collection construction rejects the filing.
    pub fn parse_and_validate(
        package: &SourcePackage,
        taxonomy: &TaxonomySet,
        knowledge_times: FactKnowledgeTimes,
    ) -> Result<SemanticFactCollection, InstanceIngestionError> {
        Self::parse(package, knowledge_times)?
            .validate(taxonomy)
            .map_err(Into::into)
    }
}

/// Parser-minted fact candidates from one immutable package.
pub struct ParsedFactSet {
    pub(super) package: SourcePackageId,
    pub(super) candidates: Box<[crate::ParsedFactCandidate]>,
}

impl fmt::Debug for ParsedFactSet {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ParsedFactSet")
            .field("package", &self.package)
            .field("facts", &self.candidates.len())
            .finish_non_exhaustive()
    }
}

impl ParsedFactSet {
    #[must_use]
    pub const fn package(&self) -> SourcePackageId {
        self.package
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.candidates.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.candidates.is_empty()
    }

    /// Consume parser authority and validate every fact against one DTS.
    ///
    /// # Errors
    /// Returns [`InstanceValidationError`] on a package mismatch, the first
    /// invalid semantic fact, or a filing-level collection violation.
    pub fn validate(
        self,
        taxonomy: &TaxonomySet,
    ) -> Result<SemanticFactCollection, InstanceValidationError> {
        if self.package != taxonomy.package() {
            return Err(InstanceValidationError::TaxonomyPackageMismatch {
                instance: self.package,
                taxonomy: taxonomy.package(),
            });
        }
        let records = self
            .candidates
            .into_vec()
            .into_iter()
            .map(|candidate| candidate.validate_fact(taxonomy))
            .collect::<Result<Vec<ValidatedFact>, _>>()?;
        SemanticFactCollection::try_from_records(records).map_err(Into::into)
    }
}

/// A stable source coordinate for instance diagnostics.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct InstanceLocation {
    document: SourceDocumentId,
    offset: u64,
}

impl InstanceLocation {
    #[must_use]
    pub const fn document(self) -> SourceDocumentId {
        self.document
    }

    #[must_use]
    pub const fn offset(self) -> u64 {
        self.offset
    }

    pub(super) const fn new(document: SourceDocumentId, offset: u64) -> Self {
        Self { document, offset }
    }
}

impl fmt::Display for InstanceLocation {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "document {} offset {}",
            self.document.manifest_index(),
            self.offset
        )
    }
}

/// Which independently bounded parser resource was exhausted.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum InstanceResource {
    XmlEvents,
    XmlDepth,
    Elements,
    AttributesPerElement,
    AttributeBytes,
    RetainedBytes,
    Contexts,
    Units,
    Facts,
}

impl fmt::Display for InstanceResource {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::XmlEvents => "XML events",
            Self::XmlDepth => "XML depth",
            Self::Elements => "XML elements",
            Self::AttributesPerElement => "attributes per element",
            Self::AttributeBytes => "attribute bytes",
            Self::RetainedBytes => "retained parser bytes",
            Self::Contexts => "contexts",
            Self::Units => "units",
            Self::Facts => "facts",
        })
    }
}

/// An intentionally unsupported instance feature that cannot be ignored safely.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum UnsupportedInstanceFeature {
    Doctype,
    XmlBase,
    Fraction,
    InlineTransformation,
    InlineContinuation,
    EscapedInlineValue,
    Tuple,
    NestedFactMarkup,
    NonDimensionalContextContent,
    ComplexTypedDimension,
    DynamicInstanceType,
    UnmodeledAttribute,
    FootnoteRelationship,
    MisplacedInlineFact,
}

impl fmt::Display for UnsupportedInstanceFeature {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Doctype => "XML document type declaration",
            Self::XmlBase => "xml:base",
            Self::Fraction => "fraction fact",
            Self::InlineTransformation => "Inline XBRL transformation",
            Self::InlineContinuation => "Inline XBRL continuation",
            Self::EscapedInlineValue => "escaped Inline XBRL value",
            Self::Tuple => "XBRL tuple",
            Self::NestedFactMarkup => "nested fact markup",
            Self::NonDimensionalContextContent => "non-dimensional context content",
            Self::ComplexTypedDimension => "complex typed-dimension content",
            Self::DynamicInstanceType => "instance xsi:type override",
            Self::UnmodeledAttribute => "unmodeled instance attribute",
            Self::FootnoteRelationship => "unparsed fact-footnote relationship",
            Self::MisplacedInlineFact => "Inline XBRL fact in a metadata-only container",
        })
    }
}

/// Why source bytes could not be projected into parser-authorized candidates.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InstanceParseError {
    #[error("malformed instance XML at {location}")]
    MalformedXml { location: InstanceLocation },
    #[error("unbound namespace prefix at {location}")]
    UnboundPrefix { location: InstanceLocation },
    #[error("instance XML name exceeds {maximum} bytes at {location}")]
    XmlNameTooLong {
        location: InstanceLocation,
        maximum: usize,
    },
    #[error("instance {resource} exceeds its {maximum}-item capacity at {location}")]
    ResourceLimit {
        location: InstanceLocation,
        resource: InstanceResource,
        maximum: usize,
    },
    #[error("unsupported {feature} at {location}")]
    Unsupported {
        location: InstanceLocation,
        feature: UnsupportedInstanceFeature,
    },
    #[error("invalid instance structure at {location}")]
    InvalidStructure { location: InstanceLocation },
    #[error("invalid instance identifier at {location}")]
    InvalidIdentifier { location: InstanceLocation },
    #[error("invalid instance QName at {location}")]
    InvalidQName { location: InstanceLocation },
    #[error("invalid context at {location}")]
    InvalidContext { location: InstanceLocation },
    #[error("invalid unit at {location}")]
    InvalidUnit { location: InstanceLocation },
    #[error("invalid fact value or attributes at {location}")]
    InvalidFact { location: InstanceLocation },
    #[error("duplicate instance context ID {id:?}")]
    DuplicateContext { id: Box<str> },
    #[error("duplicate instance unit ID {id:?}")]
    DuplicateUnit { id: Box<str> },
    #[error("fact refers to an unknown context at {location}")]
    UnknownContext {
        location: InstanceLocation,
        reference: Box<str>,
    },
    #[error("numeric fact refers to an unknown unit at {location}")]
    UnknownUnit {
        location: InstanceLocation,
        reference: Box<str>,
    },
}

/// Why parsed candidates could not form a semantic filing collection.
#[derive(Debug, thiserror::Error)]
pub enum InstanceValidationError {
    #[error("instance and taxonomy set belong to different source packages")]
    TaxonomyPackageMismatch {
        instance: SourcePackageId,
        taxonomy: SourcePackageId,
    },
    #[error("parsed fact failed DTS validation")]
    Fact(#[from] crate::FactValidationFailure),
    #[error(transparent)]
    Collection(#[from] InvalidSemanticFactCollection),
}

/// Failure of the complete package-bytes-to-semantic-facts boundary.
#[derive(Debug, thiserror::Error)]
pub enum InstanceIngestionError {
    #[error(transparent)]
    Parse(#[from] InstanceParseError),
    #[error(transparent)]
    Validation(#[from] InstanceValidationError),
}
