use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use super::raw::{LocatorTarget, NameKey, RawArc, RawElement, TargetRef};
use super::{
    DtsLocation, DtsResolver, DtsResolverError, ElementKind, ResolverState, XBRL_LINK_NS,
    charge_raw_bytes, location_for_span, name_key_bytes, projected_datatype,
};
use crate::relationship::{
    ArcroleUri, DimensionalNetwork, DimensionalRelationship, LinkElementName, LinkRoleUri,
    RelationshipCandidate, RelationshipSource,
};
use crate::{
    ConceptDeclaration, ConceptId, DatatypeId, DimensionDeclaration, DimensionId,
    InvalidTaxonomySet, TaxonomySet, TypedDimensionDatatype, TypedValueType,
};

impl ResolverState<'_> {
    fn concept_for_target(&self, target: &TargetRef) -> Result<ConceptId, DtsResolverError> {
        let fragment = target
            .fragment
            .as_ref()
            .ok_or(DtsResolverError::MissingFragment {
                location: DtsLocation {
                    document: target.document,
                    offset: 0,
                },
            })?;
        let name = self
            .fragments
            .get(&(target.document, fragment.clone()))
            .ok_or(DtsResolverError::UnknownFragment {
                location: DtsLocation {
                    document: target.document,
                    offset: 0,
                },
            })?;
        ConceptId::new(&name.namespace, &name.local).map_err(|_| {
            DtsResolverError::UnknownFragment {
                location: DtsLocation {
                    document: target.document,
                    offset: 0,
                },
            }
        })
    }

    pub(super) fn resolve_dimensional_networks(
        &mut self,
    ) -> Result<DimensionEdges, DtsResolverError> {
        let grouped = self.group_dimensional_candidates()?;
        self.collect_effective_dimension_edges(grouped)
    }

    pub(super) fn group_dimensional_candidates(
        &mut self,
    ) -> Result<CandidateGroups, DtsResolverError> {
        let mut grouped = CandidateGroups::new();
        let mut relationship_count = 0usize;
        let mut expanded_bytes = 0usize;
        let available_bytes = DtsResolver::MAX_RAW_RETAINED_BYTES
            .checked_sub(self.raw_retained_bytes)
            .expect("retained resolver bytes stay within the configured limit");
        for link in &self.links {
            for arc in &link.arcs {
                let from = link.locators.get(arc.from.as_ref()).ok_or(
                    DtsResolverError::InvalidDimensionalRelationship {
                        location: location_for_span(arc.source),
                    },
                )?;
                let to = link.locators.get(arc.to.as_ref()).ok_or(
                    DtsResolverError::InvalidDimensionalRelationship {
                        location: location_for_span(arc.source),
                    },
                )?;
                let expansion_count = from.len().checked_mul(to.len()).ok_or(
                    DtsResolverError::TooManyDimensionalRelationships {
                        maximum: DtsResolver::MAX_DIMENSIONAL_RELATIONSHIPS,
                    },
                )?;
                let expanded_total = relationship_count
                    .checked_add(expansion_count)
                    .filter(|count| *count <= DtsResolver::MAX_DIMENSIONAL_RELATIONSHIPS)
                    .ok_or(DtsResolverError::TooManyDimensionalRelationships {
                        maximum: DtsResolver::MAX_DIMENSIONAL_RELATIONSHIPS,
                    })?;
                let key = (arc.link_role.clone(), arc.arcrole.clone());
                if !grouped.contains_key(&key)
                    && grouped.len() == DtsResolver::MAX_DIMENSIONAL_BASE_SETS
                {
                    return Err(DtsResolverError::TooManyDimensionalBaseSets {
                        maximum: DtsResolver::MAX_DIMENSIONAL_BASE_SETS,
                    });
                }
                let group = grouped.entry(key).or_default();
                if group
                    .candidates
                    .len()
                    .checked_add(expansion_count)
                    .is_none_or(|count| count > DimensionalNetwork::MAX_RELATIONSHIPS)
                {
                    return Err(DtsResolverError::TooManyDimensionalRelationships {
                        maximum: DimensionalNetwork::MAX_RELATIONSHIPS,
                    });
                }
                let mut expansion_index = relationship_count;
                for source in from {
                    for target in to {
                        let candidate =
                            self.build_dimensional_candidate(arc, source, target, expansion_index)?;
                        let previous_group_bytes = group.retained_bytes;
                        candidate
                            .charge_network_budget(
                                self.package.id(),
                                &arc.arcrole,
                                &mut group.retained_bytes,
                                &mut group.equivalence_attribute_count,
                            )
                            .map_err(|_| invalid_dimensional_arc(arc))?;
                        let candidate_bytes = group.retained_bytes - previous_group_bytes;
                        expanded_bytes = expanded_bytes
                            .checked_add(candidate_bytes.checked_mul(2).ok_or(
                                DtsResolverError::TooManyRawBytes {
                                    maximum: DtsResolver::MAX_RAW_RETAINED_BYTES,
                                },
                            )?)
                            .filter(|bytes| *bytes <= available_bytes)
                            .ok_or(DtsResolverError::TooManyRawBytes {
                                maximum: DtsResolver::MAX_RAW_RETAINED_BYTES,
                            })?;
                        group.candidates.push(candidate);
                        expansion_index += 1;
                    }
                }
                relationship_count = expanded_total;
            }
        }
        self.raw_retained_bytes += expanded_bytes;
        Ok(grouped)
    }

    fn build_dimensional_candidate(
        &self,
        arc: &RawArc,
        source: &LocatorTarget,
        target: &LocatorTarget,
        expansion_index: usize,
    ) -> Result<RelationshipCandidate<DimensionalRelationship>, DtsResolverError> {
        let expansion_index = u32::try_from(expansion_index).map_err(|_| {
            DtsResolverError::TooManyDimensionalRelationships {
                maximum: DtsResolver::MAX_DIMENSIONAL_RELATIONSHIPS,
            }
        })?;
        let source_kind = self.element_kind_for_target(&source.target)?;
        let target_kind = self.element_kind_for_target(&target.target)?;
        let source_concept = self.concept_for_target(&source.target)?;
        let target_concept = self.concept_for_target(&target.target)?;
        let relationship = dimensional_payload(
            arc,
            source_kind,
            target_kind,
            source_concept,
            target_concept,
        )?;
        let mut supporting = vec![source.source];
        if target.source != source.source {
            supporting.push(target.source);
        }
        let relationship_source = RelationshipSource::new(arc.source, expansion_index, supporting)
            .map_err(|_| invalid_dimensional_arc(arc))?;
        Ok(RelationshipCandidate::new(
            relationship_source,
            arc.arc_use,
            arc.priority.clone(),
            arc.order,
            arc.equivalence_attributes.clone(),
            relationship,
        ))
    }

    fn collect_effective_dimension_edges(
        &self,
        grouped: CandidateGroups,
    ) -> Result<DimensionEdges, DtsResolverError> {
        let link_element = LinkElementName::new(XBRL_LINK_NS, "definitionLink")
            .expect("the standard expanded name is valid");
        let arc_element = crate::ArcElementName::new(XBRL_LINK_NS, "definitionArc")
            .expect("the standard expanded name is valid");
        let mut edges = DimensionEdges::default();
        for ((role, arcrole), group) in grouped {
            let network = DimensionalNetwork::new(
                self.package.id(),
                link_element.clone(),
                arc_element.clone(),
                role.clone(),
                arcrole,
                group.candidates,
            )
            .map_err(|_| DtsResolverError::InvalidDimensionalRelationship {
                location: DtsLocation {
                    document: self.package.entry_point(),
                    offset: 0,
                },
            })?;
            for occurrence in network.effective_relationships() {
                match occurrence.relationship() {
                    DimensionalRelationship::DimensionDomain {
                        dimension,
                        domain,
                        usable,
                        target_role,
                    } => {
                        edges.dimensions_with_domains.insert(dimension.clone());
                        edges
                            .dimension_domains
                            .entry(dimension.clone())
                            .or_default()
                            .push(DomainEdge {
                                target: domain.clone(),
                                usable: *usable,
                                target_role: target_role.as_ref().map_or_else(
                                    || role.as_str().into(),
                                    |role| role.as_str().into(),
                                ),
                            });
                    }
                    DimensionalRelationship::DomainMember {
                        domain,
                        member,
                        usable,
                        target_role,
                    } => edges
                        .domain_members
                        .entry((role.as_str().into(), domain.clone()))
                        .or_default()
                        .push(DomainEdge {
                            target: member.clone(),
                            usable: *usable,
                            target_role: target_role
                                .as_ref()
                                .map_or_else(|| role.as_str().into(), |role| role.as_str().into()),
                        }),
                    DimensionalRelationship::DimensionDefault { dimension, member } => {
                        match edges.defaults.get(dimension) {
                            Some(existing) if existing != member => {
                                return Err(DtsResolverError::ConflictingDimensionDefaults);
                            }
                            Some(_) => {}
                            None => {
                                edges.defaults.insert(dimension.clone(), member.clone());
                            }
                        }
                    }
                    DimensionalRelationship::HasHypercube { .. }
                    | DimensionalRelationship::HypercubeDimension { .. } => {}
                }
            }
        }
        Ok(edges)
    }

    pub(super) fn resolve_dimensions(
        &mut self,
        concepts: &[ConceptDeclaration],
        edges: &DimensionEdges,
    ) -> Result<Vec<DimensionDeclaration>, DtsResolverError> {
        let concepts = concepts
            .iter()
            .map(|declaration| (declaration.concept(), declaration))
            .collect::<BTreeMap<_, _>>();
        let dimension_elements = self
            .elements
            .values()
            .filter(|element| self.element_kind(&element.name) == ElementKind::Dimension)
            .collect::<Vec<_>>();
        charge_dimension_projection_headers(
            &mut self.raw_retained_bytes,
            &dimension_elements,
            self.types.keys(),
        )?;
        let mut dimensions = Vec::new();
        let mut typed_value_types = BTreeMap::new();
        let mut traversal_budget =
            DimensionalTraversalBudget::new(DtsResolver::MAX_DIMENSIONAL_TRAVERSAL_STEPS);
        for element in dimension_elements {
            let dimension = DimensionId::new(&element.name.namespace, &element.name.local)
                .map_err(|_| DtsResolverError::InvalidTypedDomain)?;
            if let Some(target) = &element.typed_domain {
                if edges.dimensions_with_domains.contains(&dimension)
                    || edges.defaults.contains_key(&dimension)
                {
                    return Err(DtsResolverError::TypedDimensionHasExplicitRelationship);
                }
                let name = self.name_for_target(target)?;
                let domain = self
                    .elements
                    .get(name)
                    .ok_or(DtsResolverError::InvalidTypedDomain)?;
                if domain.abstract_item {
                    return Err(DtsResolverError::InvalidTypedDomain);
                }
                let datatype = projected_datatype(domain)?;
                self.require_concrete_declared_type(domain, datatype)?;
                charge_raw_bytes(
                    &mut self.raw_retained_bytes,
                    name_key_bytes(datatype),
                    DtsResolver::MAX_RAW_RETAINED_BYTES,
                )?;
                let datatype_id = DatatypeId::new(&datatype.namespace, &datatype.local)
                    .map_err(|_| DtsResolverError::UnresolvedDatatype)?;
                let domain_id = ConceptId::new(&domain.name.namespace, &domain.name.local)
                    .map_err(|_| DtsResolverError::InvalidTypedDomain)?;
                dimensions.push(DimensionDeclaration::typed(
                    element.source,
                    domain.source,
                    dimension,
                    domain_id,
                    TypedDimensionDatatype::new(
                        datatype_id,
                        self.typed_value_type(datatype, &mut typed_value_types)?,
                    ),
                    domain.nillable,
                ));
                continue;
            }

            let mut members = BTreeSet::new();
            let mut active = BTreeSet::new();
            let mut completed = BTreeSet::new();
            if let Some(roots) = edges.dimension_domains.get(&dimension) {
                for root in roots {
                    Self::collect_domain_members(
                        root,
                        edges,
                        &concepts,
                        &mut active,
                        &mut completed,
                        &mut members,
                        &mut traversal_budget,
                    )?;
                }
            }
            charge_explicit_member_projection(
                &mut self.raw_retained_bytes,
                &members,
                edges.defaults.get(&dimension),
            )?;
            dimensions.push(DimensionDeclaration::try_explicit(
                element.source,
                dimension.clone(),
                members.into_iter().cloned(),
                edges.defaults.get(&dimension).cloned(),
            )?);
        }
        Ok(dimensions)
    }

    fn name_for_target(&self, target: &TargetRef) -> Result<&NameKey, DtsResolverError> {
        let fragment = target
            .fragment
            .as_ref()
            .ok_or(DtsResolverError::InvalidTypedDomain)?;
        self.fragments
            .get(&(target.document, fragment.clone()))
            .ok_or(DtsResolverError::InvalidTypedDomain)
    }

    fn element_kind_for_target(&self, target: &TargetRef) -> Result<ElementKind, DtsResolverError> {
        let name = self.name_for_target(target).map_err(|_| {
            DtsResolverError::InvalidDimensionalRelationship {
                location: DtsLocation {
                    document: target.document,
                    offset: 0,
                },
            }
        })?;
        Ok(self.element_kind(name))
    }

    pub(super) fn collect_domain_members<'edge>(
        edge: &'edge DomainEdge,
        edges: &'edge DimensionEdges,
        concepts: &BTreeMap<&ConceptId, &ConceptDeclaration>,
        active: &mut BTreeSet<(Box<str>, ConceptId)>,
        completed: &mut BTreeSet<(Box<str>, ConceptId)>,
        members: &mut BTreeSet<&'edge ConceptId>,
        traversal_budget: &mut DimensionalTraversalBudget,
    ) -> Result<(), DtsResolverError> {
        enum Visit<'a> {
            Enter(&'a DomainEdge),
            Exit((Box<str>, ConceptId)),
        }

        let mut work = vec![Visit::Enter(edge)];
        while let Some(visit) = work.pop() {
            match visit {
                Visit::Enter(edge) => {
                    traversal_budget.charge()?;
                    if edge.usable {
                        let declaration = concepts
                            .get(&edge.target)
                            .ok_or(DtsResolverError::InvalidExplicitMember)?;
                        if declaration.is_abstract() {
                            return Err(DtsResolverError::InvalidExplicitMember);
                        }
                        members.insert(&edge.target);
                    }
                    let state = (edge.target_role.clone(), edge.target.clone());
                    if completed.contains(&state) {
                        continue;
                    }
                    if !active.insert(state.clone()) {
                        return Err(DtsResolverError::DimensionalDomainCycle);
                    }
                    work.push(Visit::Exit(state.clone()));
                    if let Some(children) = edges.domain_members.get(&state) {
                        work.extend(children.iter().rev().map(Visit::Enter));
                    }
                }
                Visit::Exit(state) => {
                    active.remove(&state);
                    completed.insert(state);
                }
            }
        }
        Ok(())
    }
}

fn charge_dimension_projection_headers<'a>(
    retained_bytes: &mut usize,
    elements: &[&RawElement],
    mut type_names: impl Iterator<Item = &'a NameKey>,
) -> Result<(), DtsResolverError> {
    if elements.len() > TaxonomySet::MAX_DIMENSIONS {
        return Err(InvalidTaxonomySet::TooManyDimensions {
            maximum: TaxonomySet::MAX_DIMENSIONS,
        }
        .into());
    }
    let bytes = elements
        .iter()
        .try_fold(0usize, |bytes, element| {
            bytes
                .checked_add(mem::size_of::<DimensionDeclaration>())
                .and_then(|bytes| bytes.checked_add(name_key_bytes(&element.name)))
        })
        .and_then(|bytes| {
            type_names.try_fold(bytes, |bytes, name| {
                bytes
                    .checked_add(mem::size_of::<(
                        NameKey,
                        Result<TypedValueType, DtsResolverError>,
                    )>())
                    .and_then(|bytes| bytes.checked_add(name_key_bytes(name)))
            })
        })
        .ok_or(DtsResolverError::TooManyRawBytes {
            maximum: DtsResolver::MAX_RAW_RETAINED_BYTES,
        })?;
    charge_raw_bytes(retained_bytes, bytes, DtsResolver::MAX_RAW_RETAINED_BYTES)
}

fn charge_explicit_member_projection(
    retained_bytes: &mut usize,
    members: &BTreeSet<&ConceptId>,
    default: Option<&ConceptId>,
) -> Result<(), DtsResolverError> {
    let bytes = members
        .iter()
        .try_fold(0usize, |bytes, member| {
            bytes
                .checked_add(mem::size_of::<ConceptId>())
                .and_then(|bytes| {
                    bytes.checked_add(member.namespace_uri().len() + member.local_name().len())
                })
        })
        .and_then(|bytes| {
            default.map_or(Some(bytes), |member| {
                bytes.checked_add(member.namespace_uri().len() + member.local_name().len())
            })
        })
        .ok_or(DtsResolverError::TooManyRawBytes {
            maximum: DtsResolver::MAX_RAW_RETAINED_BYTES,
        })?;
    charge_raw_bytes(retained_bytes, bytes, DtsResolver::MAX_RAW_RETAINED_BYTES)
}

#[derive(Debug, Clone)]
pub(super) struct DomainEdge {
    pub(super) target: ConceptId,
    pub(super) usable: bool,
    pub(super) target_role: Box<str>,
}

pub(super) struct DimensionalTraversalBudget {
    used: usize,
    maximum: usize,
}

impl DimensionalTraversalBudget {
    pub(super) const fn new(maximum: usize) -> Self {
        Self { used: 0, maximum }
    }

    fn charge(&mut self) -> Result<(), DtsResolverError> {
        if self.used >= self.maximum {
            return Err(DtsResolverError::TooManyDimensionalTraversalSteps {
                maximum: self.maximum,
            });
        }
        self.used += 1;
        Ok(())
    }
}

#[derive(Debug, Default)]
pub(super) struct DimensionEdges {
    pub(super) dimension_domains: BTreeMap<DimensionId, Vec<DomainEdge>>,
    pub(super) dimensions_with_domains: BTreeSet<DimensionId>,
    pub(super) domain_members: BTreeMap<(Box<str>, ConceptId), Vec<DomainEdge>>,
    pub(super) defaults: BTreeMap<DimensionId, ConceptId>,
}

#[derive(Default)]
pub(super) struct CandidateGroup {
    candidates: Vec<RelationshipCandidate<DimensionalRelationship>>,
    retained_bytes: usize,
    equivalence_attribute_count: usize,
}

type CandidateGroups = BTreeMap<(LinkRoleUri, ArcroleUri), CandidateGroup>;

fn dimensional_payload(
    arc: &RawArc,
    source_kind: ElementKind,
    target_kind: ElementKind,
    source: ConceptId,
    target: ConceptId,
) -> Result<DimensionalRelationship, DtsResolverError> {
    let valid_kinds = match arc.arcrole.as_str() {
        ArcroleUri::DIMENSION_DOMAIN | ArcroleUri::DIMENSION_DEFAULT => {
            source_kind == ElementKind::Dimension && target_kind == ElementKind::Item
        }
        ArcroleUri::DOMAIN_MEMBER => {
            source_kind == ElementKind::Item && target_kind == ElementKind::Item
        }
        _ => false,
    };
    if !valid_kinds {
        return Err(invalid_dimensional_arc(arc));
    }
    match arc.arcrole.as_str() {
        ArcroleUri::DIMENSION_DOMAIN => Ok(DimensionalRelationship::dimension_domain(
            dimension_from_concept(&source, arc)?,
            target,
            arc.usable,
            arc.target_role.clone(),
        )),
        ArcroleUri::DOMAIN_MEMBER => Ok(DimensionalRelationship::domain_member(
            source,
            target,
            arc.usable,
            arc.target_role.clone(),
        )),
        ArcroleUri::DIMENSION_DEFAULT => Ok(DimensionalRelationship::dimension_default(
            dimension_from_concept(&source, arc)?,
            target,
        )),
        _ => Err(invalid_dimensional_arc(arc)),
    }
}

fn dimension_from_concept(
    concept: &ConceptId,
    arc: &RawArc,
) -> Result<DimensionId, DtsResolverError> {
    DimensionId::new(concept.namespace_uri(), concept.local_name())
        .map_err(|_| invalid_dimensional_arc(arc))
}

fn invalid_dimensional_arc(arc: &RawArc) -> DtsResolverError {
    DtsResolverError::InvalidDimensionalRelationship {
        location: location_for_span(arc.source),
    }
}
