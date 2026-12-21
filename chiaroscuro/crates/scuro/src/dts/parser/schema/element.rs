use std::mem;

use quick_xml::reader::NsReader;

use super::super::DocumentParseState;
use super::super::lexical::{
    OwnedAttribute, attribute, parse_element_block, parse_final_derivations, qname_attribute,
    trim_xml_whitespace, xml_bool,
};
use super::super::references::resolve_reference;
use crate::dts::raw::{FinalDerivationContext, NameKey, RawElement};
use crate::dts::{
    DtsLocation, DtsResolver, DtsResolverError, XBRL_DIMENSIONS_NS, XBRL_INSTANCE_NS,
    XML_SCHEMA_NS, charge_raw_bytes, location_for_span, name_key_bytes,
};
use crate::expanded_name::validate_ncname;
use crate::{ConceptId, ConceptPeriodType, SourceSpan};

pub(super) fn parse_nested_global_element_event(
    state: &mut DocumentParseState<'_>,
    name: &NameKey,
    source: SourceSpan,
    element_depth: usize,
) -> Result<(), DtsResolverError> {
    if name.namespace.as_ref() != XML_SCHEMA_NS
        || matches!(
            name.local.as_ref(),
            "annotation" | "documentation" | "appinfo"
        )
    {
        return Ok(());
    }
    let element = &mut state
        .parsed
        .elements
        .last_mut()
        .expect("an open global element was retained")
        .0;
    if state.depth == element_depth + 1
        && matches!(name.local.as_ref(), "simpleType" | "complexType")
        && element.datatype.is_none()
        && !element.anonymous_type
    {
        element.anonymous_type = true;
        return Ok(());
    }
    if element.anonymous_type && state.depth > element_depth + 1 {
        return Ok(());
    }
    Err(DtsResolverError::InvalidSchemaDeclaration {
        location: location_for_span(source),
    })
}

pub(super) fn parse_global_element(
    state: &mut DocumentParseState<'_>,
    reader: &NsReader<&[u8]>,
    attributes: &[OwnedAttribute],
    source: SourceSpan,
) -> Result<(), DtsResolverError> {
    let location = location_for_span(source);
    let target_namespace = state
        .parsed
        .target_namespace
        .as_deref()
        .ok_or(DtsResolverError::MissingTargetNamespace { location })?;
    let local = attribute(attributes, "", "name")
        .ok_or(DtsResolverError::InvalidSchemaDeclaration { location })?;
    if attribute(attributes, "", "fixed").is_some()
        || attribute(attributes, "", "default").is_some()
    {
        return Err(DtsResolverError::InvalidSchemaDeclaration { location });
    }
    ConceptId::new(target_namespace, local)
        .map_err(|_| DtsResolverError::InvalidSchemaDeclaration { location })?;
    let datatype = qname_attribute(
        state.document,
        &state.schema.permitted_component_namespaces,
        reader,
        attributes,
        "",
        "type",
        source.start(),
    )?;
    let substitution_group = qname_attribute(
        state.document,
        &state.schema.permitted_component_namespaces,
        reader,
        attributes,
        "",
        "substitutionGroup",
        source.start(),
    )?;
    let period_type =
        match attribute(attributes, XBRL_INSTANCE_NS, "periodType").map(trim_xml_whitespace) {
            Some("instant") => Some(ConceptPeriodType::Instant),
            Some("duration") => Some(ConceptPeriodType::Duration),
            Some(_) => return Err(DtsResolverError::InvalidSchemaDeclaration { location }),
            None => None,
        };
    let abstract_item = xml_bool(attribute(attributes, "", "abstract"), false)
        .ok_or(DtsResolverError::InvalidSchemaDeclaration { location })?;
    let nillable = xml_bool(attribute(attributes, "", "nillable"), false)
        .ok_or(DtsResolverError::InvalidSchemaDeclaration { location })?;
    let block = attribute(attributes, "", "block")
        .map(|value| parse_element_block(value, location))
        .transpose()?
        .unwrap_or(state.schema.block_default);
    let final_derivations = attribute(attributes, "", "final")
        .map(|value| parse_final_derivations(value, FinalDerivationContext::ComplexType, location))
        .transpose()?
        .unwrap_or(state.schema.final_default);
    let typed_domain = attribute(attributes, XBRL_DIMENSIONS_NS, "typedDomainRef")
        .map(trim_xml_whitespace)
        .map(|reference| resolve_reference(state.package, state.document, reference, location))
        .transpose()?;
    if state.parsed.types.len() + state.parsed.attribute_groups.len() + state.parsed.elements.len()
        == DtsResolver::MAX_SCHEMA_COMPONENTS
    {
        return Err(DtsResolverError::TooManySchemaComponents {
            maximum: DtsResolver::MAX_SCHEMA_COMPONENTS,
        });
    }
    let id = validated_schema_id(attributes, location)?;
    let name = NameKey::new(target_namespace, local);
    let bytes = mem::size_of::<RawElement>()
        + name_key_bytes(&name)
        + datatype.as_ref().map_or(0, name_key_bytes)
        + substitution_group.as_ref().map_or(0, name_key_bytes)
        + typed_domain
            .as_ref()
            .and_then(|target| target.fragment.as_deref())
            .map_or(0, str::len)
        + id.as_deref().map_or(0, str::len);
    charge_raw_bytes(
        &mut state.parsed.retained_bytes,
        bytes,
        state.retained_byte_limit,
    )?;
    state.parsed.elements.push((
        RawElement {
            source,
            name,
            datatype,
            substitution_group,
            period_type,
            abstract_item,
            nillable,
            typed_domain,
            anonymous_type: false,
            block,
            final_derivations,
        },
        id,
    ));
    state.schema.open_global_element_depth = Some(state.depth);
    Ok(())
}

fn validated_schema_id(
    attributes: &[OwnedAttribute],
    location: DtsLocation,
) -> Result<Option<Box<str>>, DtsResolverError> {
    attribute(attributes, "", "id")
        .map(trim_xml_whitespace)
        .map(|id| {
            if id.len() > ConceptId::MAX_LOCAL_NAME_BYTES || validate_ncname(id).is_err() {
                return Err(DtsResolverError::InvalidSchemaDeclaration { location });
            }
            Ok(Box::<str>::from(id))
        })
        .transpose()
}
