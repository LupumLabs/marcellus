use std::collections::{BTreeMap, VecDeque};

use crate::{SourceDocumentId, SourcePackage};

use super::raw::{ParsedDocument, ReferenceKind, XmlEventBudget};
use super::{DtsResolver, DtsResolverError, parser::parse_document};

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) struct DiscoveryPurpose(u8);

impl DiscoveryPurpose {
    pub(super) const SCHEMA: Self = Self(1);
    const LINKBASE: Self = Self(2);
    const ENTRY_POINT: Self = Self(Self::SCHEMA.0 | Self::LINKBASE.0);

    const fn from_reference(kind: ReferenceKind) -> Self {
        match kind {
            ReferenceKind::Schema => Self::SCHEMA,
            ReferenceKind::Linkbase => Self::LINKBASE,
        }
    }

    const fn merged(self, other: Self) -> Self {
        Self(self.0 | other.0)
    }

    pub(super) const fn admits_schema_components(self) -> bool {
        self.0 & Self::SCHEMA.0 != 0
    }

    const fn follows(self, kind: ReferenceKind) -> bool {
        self.admits_schema_components() || matches!(kind, ReferenceKind::Linkbase)
    }
}

pub(super) struct DiscoveredDocuments<'a> {
    pub(super) package: &'a SourcePackage,
    pub(super) documents: BTreeMap<SourceDocumentId, ParsedDocument>,
    pub(super) purposes: BTreeMap<SourceDocumentId, DiscoveryPurpose>,
    pub(super) raw_retained_bytes: usize,
}

impl<'a> DiscoveredDocuments<'a> {
    pub(super) fn discover(package: &'a SourcePackage) -> Result<Self, DtsResolverError> {
        let mut state = DiscoveryState::new(package);
        state.discover()?;
        Ok(state.finish())
    }
}

pub(super) struct DiscoveryState<'a> {
    package: &'a SourcePackage,
    documents: BTreeMap<SourceDocumentId, ParsedDocument>,
    purposes: BTreeMap<SourceDocumentId, DiscoveryPurpose>,
    schema_component_count: usize,
    dimensional_relationship_count: usize,
    dimensional_locator_count: usize,
    document_reference_count: usize,
    raw_retained_bytes: usize,
    pub(super) xml_event_budget: XmlEventBudget,
}

impl<'a> DiscoveryState<'a> {
    pub(super) fn new(package: &'a SourcePackage) -> Self {
        Self {
            package,
            documents: BTreeMap::new(),
            purposes: BTreeMap::new(),
            schema_component_count: 0,
            dimensional_relationship_count: 0,
            dimensional_locator_count: 0,
            document_reference_count: 0,
            raw_retained_bytes: 0,
            xml_event_budget: XmlEventBudget::new(DtsResolver::MAX_DTS_XML_EVENTS),
        }
    }

    pub(super) fn discover(&mut self) -> Result<(), DtsResolverError> {
        let mut queue = VecDeque::from([self.package.entry_point()]);
        let mut requested =
            BTreeMap::from([(self.package.entry_point(), DiscoveryPurpose::ENTRY_POINT)]);
        let mut processed = BTreeMap::new();

        while let Some(document_id) = queue.pop_front() {
            let purpose = requested[&document_id];
            if processed.get(&document_id) == Some(&purpose) {
                continue;
            }
            if !self.documents.contains_key(&document_id) {
                let document = self
                    .package
                    .document(document_id)
                    .expect("queued document IDs are minted by this package");
                let remaining_raw_bytes = DtsResolver::MAX_RAW_RETAINED_BYTES
                    .checked_sub(self.raw_retained_bytes)
                    .expect("retained bytes never exceed the resolver limit");
                let parsed = parse_document(
                    self.package,
                    document_id,
                    document.bytes(),
                    remaining_raw_bytes,
                    &mut self.xml_event_budget,
                )?;
                self.charge_parsed_document(&parsed)?;
                self.documents.insert(document_id, parsed);
            }
            processed.insert(document_id, purpose);
            for reference in &self.documents[&document_id].references {
                if !purpose.follows(reference.kind) {
                    continue;
                }
                let target_purpose = DiscoveryPurpose::from_reference(reference.kind);
                let current = requested
                    .get(&reference.target.document)
                    .copied()
                    .unwrap_or(DiscoveryPurpose(0));
                let merged = current.merged(target_purpose);
                if merged != current {
                    requested.insert(reference.target.document, merged);
                    queue.push_back(reference.target.document);
                }
            }
        }

        self.purposes = processed;
        if !self.documents.iter().any(|(document_id, document)| {
            self.purposes[document_id].admits_schema_components()
                && document.target_namespace.is_some()
        }) {
            return Err(DtsResolverError::NoDiscoverableSchema);
        }
        self.validate_references()
    }

    pub(super) fn charge_parsed_document(
        &mut self,
        parsed: &ParsedDocument,
    ) -> Result<(), DtsResolverError> {
        self.document_reference_count = self
            .document_reference_count
            .checked_add(parsed.references.len())
            .filter(|count| *count <= DtsResolver::MAX_DOCUMENT_REFERENCES)
            .ok_or(DtsResolverError::TooManyDocumentReferences {
                maximum: DtsResolver::MAX_DOCUMENT_REFERENCES,
            })?;
        self.schema_component_count = self
            .schema_component_count
            .checked_add(parsed.types.len())
            .and_then(|count| count.checked_add(parsed.attribute_groups.len()))
            .and_then(|count| count.checked_add(parsed.elements.len()))
            .filter(|count| *count <= DtsResolver::MAX_SCHEMA_COMPONENTS)
            .ok_or(DtsResolverError::TooManySchemaComponents {
                maximum: DtsResolver::MAX_SCHEMA_COMPONENTS,
            })?;

        let relationships = parsed
            .links
            .iter()
            .map(|link| link.arcs.len())
            .sum::<usize>();
        self.dimensional_relationship_count = self
            .dimensional_relationship_count
            .checked_add(relationships)
            .filter(|count| *count <= DtsResolver::MAX_DIMENSIONAL_RELATIONSHIPS)
            .ok_or(DtsResolverError::TooManyDimensionalRelationships {
                maximum: DtsResolver::MAX_DIMENSIONAL_RELATIONSHIPS,
            })?;

        let locators = parsed
            .links
            .iter()
            .map(|link| link.locator_count)
            .sum::<usize>();
        self.dimensional_locator_count = self
            .dimensional_locator_count
            .checked_add(locators)
            .filter(|count| *count <= DtsResolver::MAX_DIMENSIONAL_RELATIONSHIPS)
            .ok_or(DtsResolverError::TooManyDimensionalRelationships {
                maximum: DtsResolver::MAX_DIMENSIONAL_RELATIONSHIPS,
            })?;

        let link_count = self
            .documents
            .values()
            .map(|document| document.links.len())
            .sum::<usize>()
            .checked_add(parsed.links.len())
            .ok_or(DtsResolverError::TooManyDimensionalBaseSets {
                maximum: DtsResolver::MAX_DIMENSIONAL_BASE_SETS,
            })?;
        if link_count > DtsResolver::MAX_DIMENSIONAL_BASE_SETS {
            return Err(DtsResolverError::TooManyDimensionalBaseSets {
                maximum: DtsResolver::MAX_DIMENSIONAL_BASE_SETS,
            });
        }

        self.raw_retained_bytes = self
            .raw_retained_bytes
            .checked_add(parsed.retained_bytes)
            .filter(|bytes| *bytes <= DtsResolver::MAX_RAW_RETAINED_BYTES)
            .ok_or(DtsResolverError::TooManyRawBytes {
                maximum: DtsResolver::MAX_RAW_RETAINED_BYTES,
            })?;
        Ok(())
    }

    fn validate_references(&self) -> Result<(), DtsResolverError> {
        for (document_id, parsed) in &self.documents {
            let purpose = self.purposes[document_id];
            for reference in &parsed.references {
                if !purpose.follows(reference.kind) {
                    continue;
                }
                let target = self.documents.get(&reference.target.document).ok_or(
                    DtsResolverError::MissingReferencedDocument {
                        location: reference.location,
                    },
                )?;
                if reference.kind == ReferenceKind::Schema {
                    let namespace = target.target_namespace.as_deref().ok_or(
                        DtsResolverError::MissingTargetNamespace {
                            location: reference.location,
                        },
                    )?;
                    if reference
                        .expected_namespace
                        .as_deref()
                        .is_some_and(|expected| expected != namespace)
                    {
                        return Err(DtsResolverError::InvalidSchemaDeclaration {
                            location: reference.location,
                        });
                    }
                }
            }
        }
        Ok(())
    }

    fn finish(self) -> DiscoveredDocuments<'a> {
        DiscoveredDocuments {
            package: self.package,
            documents: self.documents,
            purposes: self.purposes,
            raw_retained_bytes: self.raw_retained_bytes,
        }
    }
}
