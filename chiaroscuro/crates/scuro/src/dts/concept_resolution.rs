use std::collections::{BTreeMap, BTreeSet};
use std::mem;

use super::raw::{NameKey, RawElement};
use super::{
    DtsResolver, DtsResolverError, ResolverState, XBRL_DIMENSIONS_NS, XBRL_INSTANCE_NS,
    XML_SCHEMA_NS, charge_raw_bytes, location_for_span, name_key_bytes,
};
use crate::{
    ConceptDeclaration, ConceptId, DatatypeId, FactDatatype, FactValueType, InvalidTaxonomySet,
    TaxonomySet,
};

impl ResolverState<'_> {
    pub(super) fn resolve_concepts(&mut self) -> Result<Vec<ConceptDeclaration>, DtsResolverError> {
        let mut concept_count = 0usize;
        let mut projection_bytes = 0usize;
        for element in self.elements.values() {
            if self.element_kind(&element.name) != ElementKind::Item {
                continue;
            }
            concept_count =
                concept_count
                    .checked_add(1)
                    .ok_or(InvalidTaxonomySet::TooManyConcepts {
                        maximum: TaxonomySet::MAX_CONCEPTS,
                    })?;
            let datatype = projected_datatype(element)?;
            projection_bytes = projection_bytes
                .checked_add(mem::size_of::<ConceptDeclaration>())
                .and_then(|bytes| bytes.checked_add(name_key_bytes(&element.name)))
                .and_then(|bytes| bytes.checked_add(name_key_bytes(datatype)))
                .ok_or(DtsResolverError::TooManyRawBytes {
                    maximum: DtsResolver::MAX_RAW_RETAINED_BYTES,
                })?;
        }
        if concept_count > TaxonomySet::MAX_CONCEPTS {
            return Err(InvalidTaxonomySet::TooManyConcepts {
                maximum: TaxonomySet::MAX_CONCEPTS,
            }
            .into());
        }
        projection_bytes = self
            .types
            .keys()
            .try_fold(projection_bytes, |bytes, name| {
                bytes
                    .checked_add(mem::size_of::<(
                        NameKey,
                        Result<FactValueType, DtsResolverError>,
                    )>())
                    .and_then(|bytes| bytes.checked_add(name_key_bytes(name)))
            })
            .ok_or(DtsResolverError::TooManyRawBytes {
                maximum: DtsResolver::MAX_RAW_RETAINED_BYTES,
            })?;
        charge_raw_bytes(
            &mut self.raw_retained_bytes,
            projection_bytes,
            DtsResolver::MAX_RAW_RETAINED_BYTES,
        )?;
        let mut concepts = Vec::new();
        let mut value_types = BTreeMap::new();
        for element in self.elements.values() {
            if self.element_kind(&element.name) != ElementKind::Item {
                continue;
            }
            let datatype = projected_datatype(element)?;
            self.require_concrete_declared_type(element, datatype)?;
            let value_type = self.fact_value_type(datatype, &mut value_types)?;
            let datatype_id = DatatypeId::new(&datatype.namespace, &datatype.local)
                .map_err(|_| DtsResolverError::UnresolvedDatatype)?;
            let concept = ConceptId::new(&element.name.namespace, &element.name.local)
                .map_err(|_| DtsResolverError::DuplicateSchemaComponent)?;
            concepts.push(ConceptDeclaration::new(
                element.source,
                concept,
                FactDatatype::new(datatype_id, value_type),
                element
                    .period_type
                    .ok_or(DtsResolverError::MissingPeriodType)?,
                element.abstract_item,
                element.nillable,
            ));
        }
        Ok(concepts)
    }

    pub(super) fn require_concrete_declared_type(
        &self,
        element: &RawElement,
        datatype: &NameKey,
    ) -> Result<(), DtsResolverError> {
        if !element.abstract_item
            && self
                .types
                .get(datatype)
                .is_some_and(|datatype| datatype.abstract_type)
        {
            return Err(DtsResolverError::InvalidSchemaDeclaration {
                location: location_for_span(element.source),
            });
        }
        Ok(())
    }

    pub(super) fn resolve_element_kinds(&mut self) -> Result<(), DtsResolverError> {
        let classification_bytes = self.elements.keys().try_fold(0usize, |bytes, name| {
            bytes
                .checked_add(mem::size_of::<(NameKey, ElementKind)>())
                .and_then(|bytes| bytes.checked_add(name_key_bytes(name)))
        });
        charge_raw_bytes(
            &mut self.raw_retained_bytes,
            classification_bytes.ok_or(DtsResolverError::TooManyRawBytes {
                maximum: DtsResolver::MAX_RAW_RETAINED_BYTES,
            })?,
            DtsResolver::MAX_RAW_RETAINED_BYTES,
        )?;
        let mut type_derivation_steps = 0usize;
        for name in self.elements.keys() {
            if self.element_kinds.contains_key(name) {
                continue;
            }
            let mut current = name;
            let mut path = Vec::new();
            let mut visiting = BTreeSet::new();
            let kind = loop {
                if let Some(kind) = self.element_kinds.get(current) {
                    break *kind;
                }
                if current.is(XBRL_INSTANCE_NS, "item") {
                    if !self.standard_substitution_head_is_verified(current) {
                        return Err(DtsResolverError::UnresolvedSubstitutionGroup);
                    }
                    break ElementKind::Item;
                }
                if current.is(XBRL_DIMENSIONS_NS, "dimensionItem") {
                    if !self.standard_substitution_head_is_verified(current) {
                        return Err(DtsResolverError::UnresolvedSubstitutionGroup);
                    }
                    let declaration = &self.elements[current];
                    self.validate_substitution_edge(
                        declaration,
                        declaration
                            .substitution_group
                            .as_ref()
                            .expect("verified dimensions heads name xbrli:item"),
                        &mut type_derivation_steps,
                    )?;
                    break ElementKind::Dimension;
                }
                if current.is(XBRL_INSTANCE_NS, "tuple")
                    || current.is(XBRL_DIMENSIONS_NS, "hypercubeItem")
                {
                    if !self.standard_substitution_head_is_verified(current) {
                        return Err(DtsResolverError::UnresolvedSubstitutionGroup);
                    }
                    if current.is(XBRL_DIMENSIONS_NS, "hypercubeItem") {
                        let declaration = &self.elements[current];
                        self.validate_substitution_edge(
                            declaration,
                            declaration
                                .substitution_group
                                .as_ref()
                                .expect("verified dimensions heads name xbrli:item"),
                            &mut type_derivation_steps,
                        )?;
                    }
                    break ElementKind::Other;
                }
                if !visiting.insert(current) {
                    return Err(DtsResolverError::SubstitutionGroupCycle);
                }
                path.push(current);
                let Some(element) = self.elements.get(current) else {
                    break ElementKind::Other;
                };
                let Some(next) = element.substitution_group.as_ref() else {
                    break ElementKind::Other;
                };
                self.validate_substitution_edge(element, next, &mut type_derivation_steps)?;
                current = next;
            };
            for name in path {
                self.element_kinds.insert(name.clone(), kind);
            }
        }
        Ok(())
    }

    fn validate_substitution_edge(
        &self,
        member: &RawElement,
        head_name: &NameKey,
        type_derivation_steps: &mut usize,
    ) -> Result<(), DtsResolverError> {
        let invalid = || DtsResolverError::InvalidSchemaDeclaration {
            location: location_for_span(member.source),
        };
        let head = self.elements.get(head_name).ok_or_else(invalid)?;
        if head.block.substitution {
            return Err(invalid());
        }
        let member_type = projected_datatype(member).map_err(|_| invalid())?;
        let head_type = projected_datatype(head).map_err(|_| invalid())?;
        if member_type == head_type {
            return Ok(());
        }
        if head_type.is(XML_SCHEMA_NS, "anyType") {
            if head.block.derivations.restriction
                || head.block.derivations.extension
                || head.final_derivations.restriction
                || head.final_derivations.extension
            {
                return Err(invalid());
            }
            return Ok(());
        }

        let mut current = member_type;
        let mut visiting = BTreeSet::new();
        loop {
            if *type_derivation_steps >= DtsResolver::MAX_TYPE_DERIVATION_STEPS {
                return Err(DtsResolverError::TooManyTypeDerivationSteps {
                    maximum: DtsResolver::MAX_TYPE_DERIVATION_STEPS,
                });
            }
            *type_derivation_steps += 1;
            if !visiting.insert(current) {
                return Err(DtsResolverError::DatatypeCycle);
            }
            let datatype = self.types.get(current).ok_or_else(invalid)?;
            let derivation = datatype.derivation.ok_or_else(invalid)?;
            if head.block.derivations.prohibits(derivation)
                || head.final_derivations.prohibits(derivation)
            {
                return Err(invalid());
            }
            current = datatype.base.as_ref().ok_or_else(invalid)?;
            if current == head_type {
                return Ok(());
            }
        }
    }

    pub(super) fn element_kind(&self, name: &NameKey) -> ElementKind {
        self.element_kinds
            .get(name)
            .copied()
            .unwrap_or(ElementKind::Other)
    }

    fn standard_substitution_head_is_verified(&self, name: &NameKey) -> bool {
        let Some(declaration) = self.elements.get(name) else {
            return false;
        };
        if !declaration.abstract_item {
            return false;
        }
        if name.is(XBRL_INSTANCE_NS, "item") || name.is(XBRL_INSTANCE_NS, "tuple") {
            let named_any_type = declaration
                .datatype
                .as_ref()
                .is_some_and(|datatype| datatype.is(XML_SCHEMA_NS, "anyType"));
            return declaration.substitution_group.is_none() && named_any_type;
        }
        declaration
            .substitution_group
            .as_ref()
            .is_some_and(|head| head.is(XBRL_INSTANCE_NS, "item"))
            && declaration
                .datatype
                .as_ref()
                .is_some_and(|datatype| datatype.is(XBRL_INSTANCE_NS, "stringItemType"))
    }
}

pub(super) fn projected_datatype(element: &RawElement) -> Result<&NameKey, DtsResolverError> {
    if element.anonymous_type {
        return Err(DtsResolverError::InvalidSchemaDeclaration {
            location: location_for_span(element.source),
        });
    }
    element
        .datatype
        .as_ref()
        .ok_or(DtsResolverError::UnresolvedDatatype)
}

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ElementKind {
    Item,
    Dimension,
    Other,
}
