use std::fmt;
use std::mem::size_of;

use rust_decimal::Decimal;
use serde::Serialize;

use crate::{SourcePackageId, SourceSpan};

mod classification;

use classification::classify_relationships;

use super::{
    ALLOCATION_OVERHEAD_BYTES, ArcElementName, ArcroleUri, LinkElementName, LinkRoleUri,
    RelationshipCandidate, RelationshipDisposition, RelationshipFamily, RelationshipKind,
    RelationshipOccurrence, ResourceRelationshipKind, StandaloneRelationshipKind,
};

/// Package-bound identity of one XBRL relationship base set.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
pub struct RelationshipNetworkId {
    package: SourcePackageId,
    family: RelationshipFamily,
    link_element: LinkElementName,
    arc_element: ArcElementName,
    link_role: LinkRoleUri,
    arcrole: ArcroleUri,
}

impl RelationshipNetworkId {
    #[must_use]
    pub const fn package(&self) -> SourcePackageId {
        self.package
    }

    #[must_use]
    pub const fn family(&self) -> RelationshipFamily {
        self.family
    }

    #[must_use]
    pub const fn link_element(&self) -> &LinkElementName {
        &self.link_element
    }

    #[must_use]
    pub const fn arc_element(&self) -> &ArcElementName {
        &self.arc_element
    }

    #[must_use]
    pub const fn link_role(&self) -> &LinkRoleUri {
        &self.link_role
    }

    #[must_use]
    pub const fn arcrole(&self) -> &ArcroleUri {
        &self.arcrole
    }
}

#[derive(Clone, PartialEq, Eq, Serialize)]
struct NetworkCore<R: RelationshipKind> {
    id: RelationshipNetworkId,
    relationships: Box<[RelationshipOccurrence<R>]>,
    retained_relationship_bytes: usize,
    equivalence_attribute_count: usize,
}

impl<R: RelationshipKind> NetworkCore<R> {
    const MAX_RELATIONSHIPS: usize = 262_144;
    const MAX_RELATIONSHIP_BYTES: usize = 16 * 1_024 * 1_024;
    const MAX_EQUIVALENCE_ATTRIBUTES: usize = 262_144;

    fn new(
        package: SourcePackageId,
        link_element: LinkElementName,
        arc_element: ArcElementName,
        link_role: LinkRoleUri,
        arcrole: ArcroleUri,
        relationships: impl IntoIterator<Item = RelationshipCandidate<R>>,
    ) -> Result<Self, InvalidRelationshipNetwork> {
        if !R::accepts_network_arcrole(&arcrole) {
            return Err(InvalidRelationshipNetwork::ArcroleMismatch { family: R::FAMILY });
        }
        let relationships = relationships.into_iter();
        let capacity = relationships.size_hint().0.min(Self::MAX_RELATIONSHIPS);
        let mut canonical = Vec::with_capacity(capacity);
        let mut retained_relationship_bytes = 0_usize;
        let mut equivalence_attribute_count = 0_usize;
        for candidate in relationships {
            if canonical.len() == Self::MAX_RELATIONSHIPS {
                return Err(InvalidRelationshipNetwork::TooManyRelationships {
                    maximum: Self::MAX_RELATIONSHIPS,
                });
            }
            validate_relationship_candidate(
                package,
                &arcrole,
                &candidate,
                &mut retained_relationship_bytes,
                &mut equivalence_attribute_count,
            )?;
            canonical.push(candidate.classify(RelationshipDisposition::Effective));
        }
        canonical.sort_unstable_by(|left, right| {
            source_occurrence_key(left).cmp(&source_occurrence_key(right))
        });
        if canonical
            .windows(2)
            .any(|pair| source_occurrence_key(&pair[0]) == source_occurrence_key(&pair[1]))
        {
            return Err(InvalidRelationshipNetwork::DuplicateOccurrence);
        }
        classify_relationships(&mut canonical);
        Ok(Self {
            id: RelationshipNetworkId {
                package,
                family: R::FAMILY,
                link_element,
                arc_element,
                link_role,
                arcrole,
            },
            relationships: canonical.into_boxed_slice(),
            retained_relationship_bytes,
            equivalence_attribute_count,
        })
    }

    fn effective_relationships(&self) -> impl Iterator<Item = &RelationshipOccurrence<R>> {
        self.relationships
            .iter()
            .filter(|relationship| relationship.disposition().is_effective())
    }
}

pub(super) fn validate_relationship_candidate<R: RelationshipKind>(
    package: SourcePackageId,
    arcrole: &ArcroleUri,
    candidate: &RelationshipCandidate<R>,
    retained_bytes: &mut usize,
    attribute_count: &mut usize,
) -> Result<(), InvalidRelationshipNetwork> {
    if candidate.source().arc().document().package() != package {
        return Err(InvalidRelationshipNetwork::MixedPackages);
    }
    candidate.relationship().validate_arcrole(arcrole)?;
    if candidate.equivalence_attributes().iter().any(|attribute| {
        candidate
            .relationship()
            .represents_attribute(attribute.name())
    }) {
        return Err(InvalidRelationshipNetwork::LiftedEquivalenceAttribute { family: R::FAMILY });
    }
    *attribute_count = attribute_count
        .checked_add(candidate.equivalence_attributes().len())
        .ok_or(InvalidRelationshipNetwork::TooManyEquivalenceAttributes {
            maximum: NetworkCore::<R>::MAX_EQUIVALENCE_ATTRIBUTES,
        })?;
    if *attribute_count > NetworkCore::<R>::MAX_EQUIVALENCE_ATTRIBUTES {
        return Err(InvalidRelationshipNetwork::TooManyEquivalenceAttributes {
            maximum: NetworkCore::<R>::MAX_EQUIVALENCE_ATTRIBUTES,
        });
    }
    let supporting_bytes = candidate
        .source()
        .supporting_spans()
        .len()
        .checked_mul(size_of::<SourceSpan>())
        .and_then(|bytes| bytes.checked_add(ALLOCATION_OVERHEAD_BYTES))
        .ok_or(InvalidRelationshipNetwork::TooManyRelationshipBytes {
            maximum: NetworkCore::<R>::MAX_RELATIONSHIP_BYTES,
        })?;
    let candidate_bytes = size_of::<RelationshipOccurrence<R>>()
        .checked_add(supporting_bytes)
        .and_then(|bytes| bytes.checked_add(candidate.priority().retained_bytes()))
        .and_then(|bytes| bytes.checked_add(candidate.relationship().retained_relationship_bytes()))
        .and_then(|bytes| bytes.checked_add(candidate.equivalence_attributes().retained_bytes()))
        .ok_or(InvalidRelationshipNetwork::TooManyRelationshipBytes {
            maximum: NetworkCore::<R>::MAX_RELATIONSHIP_BYTES,
        })?;
    *retained_bytes = retained_bytes.checked_add(candidate_bytes).ok_or(
        InvalidRelationshipNetwork::TooManyRelationshipBytes {
            maximum: NetworkCore::<R>::MAX_RELATIONSHIP_BYTES,
        },
    )?;
    if *retained_bytes > NetworkCore::<R>::MAX_RELATIONSHIP_BYTES {
        return Err(InvalidRelationshipNetwork::TooManyRelationshipBytes {
            maximum: NetworkCore::<R>::MAX_RELATIONSHIP_BYTES,
        });
    }
    Ok(())
}

/// One bounded XBRL base set whose relationships carry no owned resources.
///
/// Relationships are canonicalized by arc span and expansion index. The full
/// source set remains available; [`Self::effective_relationships`] is a view
/// over occurrences classified by XBRL priority and prohibition rules.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct RelationshipNetwork<R: StandaloneRelationshipKind> {
    core: NetworkCore<R>,
}

impl<R: StandaloneRelationshipKind> fmt::Debug for RelationshipNetwork<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_network(f, "RelationshipNetwork", &self.core)
    }
}

impl<R: StandaloneRelationshipKind> RelationshipNetwork<R> {
    /// Maximum relationships retained in one XBRL base set.
    pub const MAX_RELATIONSHIPS: usize = NetworkCore::<R>::MAX_RELATIONSHIPS;
    /// Maximum aggregate relationship payload retained by one base set.
    pub const MAX_RELATIONSHIP_BYTES: usize = NetworkCore::<R>::MAX_RELATIONSHIP_BYTES;
    /// Maximum additional equivalence attributes retained across one base set.
    pub const MAX_EQUIVALENCE_ATTRIBUTES: usize = NetworkCore::<R>::MAX_EQUIVALENCE_ATTRIBUTES;

    /// Construct a package-bound typed relationship network.
    ///
    /// # Errors
    /// Returns [`InvalidRelationshipNetwork`] when source evidence belongs to
    /// another package, occurrence coordinates repeat, the base set exceeds
    /// its bound, or a typed dimensional relationship contradicts `arcrole`.
    pub fn new(
        package: SourcePackageId,
        link_element: LinkElementName,
        arc_element: ArcElementName,
        link_role: LinkRoleUri,
        arcrole: ArcroleUri,
        relationships: impl IntoIterator<Item = RelationshipCandidate<R>>,
    ) -> Result<Self, InvalidRelationshipNetwork> {
        NetworkCore::new(
            package,
            link_element,
            arc_element,
            link_role,
            arcrole,
            relationships,
        )
        .map(|core| Self { core })
    }

    #[must_use]
    pub const fn id(&self) -> &RelationshipNetworkId {
        &self.core.id
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.core.relationships.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.relationships.is_empty()
    }

    #[must_use]
    pub const fn retained_relationship_bytes(&self) -> usize {
        self.core.retained_relationship_bytes
    }

    #[must_use]
    pub const fn equivalence_attribute_count(&self) -> usize {
        self.core.equivalence_attribute_count
    }

    pub fn source_relationships(&self) -> std::slice::Iter<'_, RelationshipOccurrence<R>> {
        self.core.relationships.iter()
    }

    pub fn effective_relationships(&self) -> impl Iterator<Item = &RelationshipOccurrence<R>> {
        self.core.effective_relationships()
    }
}

/// One bounded XBRL base set whose relationships reference interned resources.
///
/// Resource payloads serialize once in a canonical table. Relationship fan-out
/// repeats only a package-bound source-span ID.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct ResourceRelationshipNetwork<R: ResourceRelationshipKind> {
    core: NetworkCore<R>,
    resources: Box<[R::Resource]>,
    retained_resource_bytes: usize,
    resource_component_count: usize,
}

impl<R: ResourceRelationshipKind> fmt::Debug for ResourceRelationshipNetwork<R> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ResourceRelationshipNetwork")
            .field("id", &self.core.id)
            .field("source_relationships", &self.len())
            .field(
                "effective_relationships",
                &self.effective_relationships().count(),
            )
            .field(
                "retained_relationship_bytes",
                &self.core.retained_relationship_bytes,
            )
            .field("resources", &self.resources.len())
            .field("retained_resource_bytes", &self.retained_resource_bytes)
            .field("resource_components", &self.resource_component_count)
            .finish_non_exhaustive()
    }
}

impl<R: ResourceRelationshipKind> ResourceRelationshipNetwork<R> {
    /// Maximum relationships retained in one XBRL base set.
    pub const MAX_RELATIONSHIPS: usize = NetworkCore::<R>::MAX_RELATIONSHIPS;
    /// Maximum aggregate relationship payload retained by one base set.
    pub const MAX_RELATIONSHIP_BYTES: usize = NetworkCore::<R>::MAX_RELATIONSHIP_BYTES;
    /// Maximum additional equivalence attributes retained across one base set.
    pub const MAX_EQUIVALENCE_ATTRIBUTES: usize = NetworkCore::<R>::MAX_EQUIVALENCE_ATTRIBUTES;
    /// Maximum resources retained in one XBRL base set.
    pub const MAX_RESOURCES: usize = 65_536;
    /// Maximum aggregate resource payload retained and serialized by one base set.
    pub const MAX_RESOURCE_BYTES: usize = 16 * 1_024 * 1_024;
    /// Maximum nested resource components retained by one base set.
    pub const MAX_RESOURCE_COMPONENTS: usize = 262_144;

    /// Construct a package-bound relationship network with interned resources.
    ///
    /// # Errors
    /// Returns [`InvalidRelationshipNetwork`] under the ordinary base-set
    /// invariants, or when resources repeat, belong to another package, exceed
    /// aggregate bounds, or a relationship references an absent resource.
    pub fn new(
        package: SourcePackageId,
        link_element: LinkElementName,
        arc_element: ArcElementName,
        link_role: LinkRoleUri,
        arcrole: ArcroleUri,
        resources: impl IntoIterator<Item = R::Resource>,
        relationships: impl IntoIterator<Item = RelationshipCandidate<R>>,
    ) -> Result<Self, InvalidRelationshipNetwork> {
        let core = NetworkCore::new(
            package,
            link_element,
            arc_element,
            link_role,
            arcrole,
            relationships,
        )?;
        let resources = resources.into_iter();
        let capacity = resources.size_hint().0.min(Self::MAX_RESOURCES);
        let mut canonical = Vec::with_capacity(capacity);
        let mut retained_resource_bytes = 0_usize;
        let mut resource_component_count = 0_usize;
        for resource in resources {
            if canonical.len() == Self::MAX_RESOURCES {
                return Err(InvalidRelationshipNetwork::TooManyResources {
                    family: R::FAMILY,
                    maximum: Self::MAX_RESOURCES,
                });
            }
            if R::resource_source(&resource).document().package() != package {
                return Err(InvalidRelationshipNetwork::MixedPackages);
            }
            resource_component_count = resource_component_count
                .checked_add(R::resource_components(&resource))
                .ok_or(InvalidRelationshipNetwork::TooManyResourceComponents {
                    family: R::FAMILY,
                    maximum: Self::MAX_RESOURCE_COMPONENTS,
                })?;
            if resource_component_count > Self::MAX_RESOURCE_COMPONENTS {
                return Err(InvalidRelationshipNetwork::TooManyResourceComponents {
                    family: R::FAMILY,
                    maximum: Self::MAX_RESOURCE_COMPONENTS,
                });
            }
            let resource_bytes = size_of::<R::Resource>()
                .checked_add(4 * ALLOCATION_OVERHEAD_BYTES)
                .and_then(|bytes| bytes.checked_add(R::retained_resource_bytes(&resource)))
                .ok_or(InvalidRelationshipNetwork::TooManyResourceBytes {
                    family: R::FAMILY,
                    maximum: Self::MAX_RESOURCE_BYTES,
                })?;
            retained_resource_bytes = retained_resource_bytes.checked_add(resource_bytes).ok_or(
                InvalidRelationshipNetwork::TooManyResourceBytes {
                    family: R::FAMILY,
                    maximum: Self::MAX_RESOURCE_BYTES,
                },
            )?;
            if retained_resource_bytes > Self::MAX_RESOURCE_BYTES {
                return Err(InvalidRelationshipNetwork::TooManyResourceBytes {
                    family: R::FAMILY,
                    maximum: Self::MAX_RESOURCE_BYTES,
                });
            }
            canonical.push(resource);
        }
        canonical.sort_unstable_by_key(R::resource_source);
        if canonical
            .windows(2)
            .any(|pair| R::resource_source(&pair[0]) == R::resource_source(&pair[1]))
        {
            return Err(InvalidRelationshipNetwork::DuplicateResource { family: R::FAMILY });
        }
        for occurrence in &core.relationships {
            if let Some(source) = occurrence.relationship().referenced_resource()
                && canonical
                    .binary_search_by_key(&source, R::resource_source)
                    .is_err()
            {
                return Err(InvalidRelationshipNetwork::UnknownResource { family: R::FAMILY });
            }
        }
        Ok(Self {
            core,
            resources: canonical.into_boxed_slice(),
            retained_resource_bytes,
            resource_component_count,
        })
    }

    #[must_use]
    pub const fn id(&self) -> &RelationshipNetworkId {
        &self.core.id
    }

    #[must_use]
    pub fn len(&self) -> usize {
        self.core.relationships.len()
    }

    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.core.relationships.is_empty()
    }

    #[must_use]
    pub fn retained_resource_bytes(&self) -> usize {
        self.retained_resource_bytes
    }

    #[must_use]
    pub const fn retained_relationship_bytes(&self) -> usize {
        self.core.retained_relationship_bytes
    }

    #[must_use]
    pub const fn equivalence_attribute_count(&self) -> usize {
        self.core.equivalence_attribute_count
    }

    #[must_use]
    pub const fn resource_component_count(&self) -> usize {
        self.resource_component_count
    }

    pub fn source_relationships(&self) -> std::slice::Iter<'_, RelationshipOccurrence<R>> {
        self.core.relationships.iter()
    }

    pub fn effective_relationships(&self) -> impl Iterator<Item = &RelationshipOccurrence<R>> {
        self.core.effective_relationships()
    }

    pub fn resources(&self) -> std::slice::Iter<'_, R::Resource> {
        self.resources.iter()
    }

    #[must_use]
    pub fn resource(&self, source: SourceSpan) -> Option<&R::Resource> {
        self.resources
            .binary_search_by_key(&source, R::resource_source)
            .ok()
            .map(|index| &self.resources[index])
    }
}

/// Why an XBRL relationship base set could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidRelationshipNetwork {
    #[error("relationship network exceeds its {maximum}-relationship capacity")]
    TooManyRelationships { maximum: usize },
    #[error("relationship network exceeds its {maximum}-byte relationship payload capacity")]
    TooManyRelationshipBytes { maximum: usize },
    #[error("relationship network exceeds its {maximum}-equivalence-attribute capacity")]
    TooManyEquivalenceAttributes { maximum: usize },
    #[error("relationship network contains source evidence from another package")]
    MixedPackages,
    #[error("relationship network repeats an arc span and expansion index")]
    DuplicateOccurrence,
    #[error("{family:?} relationship payload does not match the network arcrole")]
    ArcroleMismatch { family: RelationshipFamily },
    #[error("Calculations 1.1 summation-item weight {weight} must be 1 or -1")]
    InvalidCalculationWeightForArcrole { weight: Decimal },
    #[error("footnote relationship target does not match its standard arcrole")]
    FootnoteTargetMismatch,
    #[error("{family:?} equivalence attributes repeat a field represented by the typed payload")]
    LiftedEquivalenceAttribute { family: RelationshipFamily },
    #[error("{family:?} relationship network exceeds its {maximum}-resource capacity")]
    TooManyResources {
        family: RelationshipFamily,
        maximum: usize,
    },
    #[error("{family:?} relationship network exceeds its {maximum}-byte resource capacity")]
    TooManyResourceBytes {
        family: RelationshipFamily,
        maximum: usize,
    },
    #[error("{family:?} relationship network exceeds its {maximum}-resource-component capacity")]
    TooManyResourceComponents {
        family: RelationshipFamily,
        maximum: usize,
    },
    #[error("{family:?} relationship network repeats a resource source span")]
    DuplicateResource { family: RelationshipFamily },
    #[error("{family:?} relationship references a resource absent from its intern table")]
    UnknownResource { family: RelationshipFamily },
}

fn debug_network<R: RelationshipKind>(
    f: &mut fmt::Formatter<'_>,
    name: &str,
    core: &NetworkCore<R>,
) -> fmt::Result {
    f.debug_struct(name)
        .field("id", &core.id)
        .field("source_relationships", &core.relationships.len())
        .field(
            "retained_relationship_bytes",
            &core.retained_relationship_bytes,
        )
        .field("equivalence_attributes", &core.equivalence_attribute_count)
        .field(
            "effective_relationships",
            &core.effective_relationships().count(),
        )
        .finish_non_exhaustive()
}

fn source_occurrence_key<R>(relationship: &RelationshipOccurrence<R>) -> (SourceSpan, u32) {
    (
        relationship.source().arc(),
        relationship.source().expansion_index(),
    )
}
