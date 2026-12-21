use std::collections::BTreeSet;
use std::mem;

use quick_xml::reader::NsReader;

use super::DocumentParseState;
use super::lexical::{
    OwnedAttribute, attribute, parse_element_block, parse_final_derivations, qname_attribute,
    trim_xml_whitespace,
};
use crate::dts::raw::{ElementBlock, FinalDerivationContext, FinalDerivations, NameKey};
use crate::dts::{
    AttributeEffect, DtsLocation, DtsResolverError, XBRL_INSTANCE_NS, XML_NS, XML_SCHEMA_NS,
    charge_raw_bytes, location_for_span,
};
use crate::{ConceptId, LanguageUsage, SourceDocumentId, SourceSpan};

mod attribute_group;
mod element;
mod types;

pub(super) struct SchemaParseState {
    open_type: Option<types::OpenType>,
    open_attribute_group: Option<attribute_group::OpenAttributeGroup>,
    open_global_element_depth: Option<usize>,
    permitted_component_namespaces: BTreeSet<Box<str>>,
    final_default: FinalDerivations,
    block_default: ElementBlock,
}

impl SchemaParseState {
    pub(super) fn new() -> Self {
        Self {
            open_type: None,
            open_attribute_group: None,
            open_global_element_depth: None,
            permitted_component_namespaces: BTreeSet::new(),
            final_default: FinalDerivations::default(),
            block_default: ElementBlock::default(),
        }
    }

    pub(super) fn is_complete(&self) -> bool {
        self.open_type.is_none()
            && self.open_attribute_group.is_none()
            && self.open_global_element_depth.is_none()
    }
}

pub(super) fn permit_component_namespace(
    state: &mut DocumentParseState<'_>,
    namespace: &str,
) -> Result<(), DtsResolverError> {
    if namespace == XML_SCHEMA_NS
        || state
            .schema
            .permitted_component_namespaces
            .contains(namespace)
    {
        return Ok(());
    }
    charge_raw_bytes(
        &mut state.parsed.retained_bytes,
        mem::size_of::<Box<str>>() + namespace.len(),
        state.retained_byte_limit,
    )?;
    state
        .schema
        .permitted_component_namespaces
        .insert(namespace.into());
    Ok(())
}

pub(super) fn initialize_schema_root(
    state: &mut DocumentParseState<'_>,
    attributes: &[OwnedAttribute],
    location: DtsLocation,
) -> Result<(), DtsResolverError> {
    state.schema.final_default = attribute(attributes, "", "finalDefault")
        .map(|value| parse_final_derivations(value, FinalDerivationContext::Schema, location))
        .transpose()?
        .unwrap_or_default();
    state.schema.block_default = attribute(attributes, "", "blockDefault")
        .map(|value| parse_element_block(value, location))
        .transpose()?
        .unwrap_or_default();
    let namespace = attribute(attributes, "", "targetNamespace");
    if namespace.is_some_and(|namespace| {
        namespace.is_empty()
            || namespace.len() > ConceptId::MAX_NAMESPACE_BYTES
            || namespace
                .chars()
                .any(|character| character.is_control() || character.is_whitespace())
    }) {
        return Err(DtsResolverError::InvalidSchemaDeclaration { location });
    }
    charge_raw_bytes(
        &mut state.parsed.retained_bytes,
        namespace.map_or(0, str::len),
        state.retained_byte_limit,
    )?;
    if let Some(namespace) = namespace {
        permit_component_namespace(state, namespace)?;
    }
    state.parsed.target_namespace = namespace.map(Into::into);
    Ok(())
}

pub(super) fn close_current(state: &mut DocumentParseState<'_>) -> Result<(), DtsResolverError> {
    if state.schema.open_global_element_depth == Some(state.depth) {
        state.schema.open_global_element_depth = None;
    }
    if state
        .schema
        .open_type
        .as_ref()
        .is_some_and(|open| open.depth == state.depth)
    {
        let complete = state.schema.open_type.take().expect("checked above");
        types::push_raw_type(&mut state.parsed, complete, state.retained_byte_limit)?;
    }
    if state
        .schema
        .open_attribute_group
        .as_ref()
        .is_some_and(|open| open.depth == state.depth)
    {
        let complete = state
            .schema
            .open_attribute_group
            .take()
            .expect("checked above");
        attribute_group::push_raw_attribute_group(
            &mut state.parsed,
            complete,
            state.retained_byte_limit,
        )?;
    }
    Ok(())
}

pub(super) fn parse_schema_event(
    state: &mut DocumentParseState<'_>,
    reader: &NsReader<&[u8]>,
    name: &NameKey,
    attributes: &[OwnedAttribute],
    source: SourceSpan,
) -> Result<(), DtsResolverError> {
    if let Some(element_depth) = state.schema.open_global_element_depth
        && state.depth > element_depth
    {
        return element::parse_nested_global_element_event(state, name, source, element_depth);
    }
    if state.depth == 2 && name.is(XML_SCHEMA_NS, "element") {
        return element::parse_global_element(state, reader, attributes, source);
    }
    if state.depth == 2 && name.is(XML_SCHEMA_NS, "attributeGroup") {
        return attribute_group::open_schema_attribute_group(state, attributes, source);
    }
    if state.schema.open_attribute_group.is_some() {
        return attribute_group::parse_schema_attribute_group_event(
            state, reader, name, attributes, source,
        );
    }
    types::parse_schema_type_event(state, reader, name, attributes, source)
}

pub(super) fn parse_attribute_effect(
    owner_namespace: &str,
    document: SourceDocumentId,
    permitted_component_namespaces: &BTreeSet<Box<str>>,
    reader: &NsReader<&[u8]>,
    attributes: &[OwnedAttribute],
    source: SourceSpan,
) -> Result<AttributeEffect, DtsResolverError> {
    let location = location_for_span(source);
    let reference = qname_attribute(
        document,
        permitted_component_namespaces,
        reader,
        attributes,
        "",
        "ref",
        source.start(),
    )?;
    let local = attribute(attributes, "", "name");
    if reference.is_some() == local.is_some() {
        return Err(DtsResolverError::InvalidSchemaDeclaration { location });
    }
    let usage = match attribute(attributes, "", "use").map(trim_xml_whitespace) {
        None | Some("optional") => LanguageUsage::Optional,
        Some("required") => LanguageUsage::Required,
        Some("prohibited") => LanguageUsage::Forbidden,
        Some(_) => return Err(DtsResolverError::InvalidSchemaDeclaration { location }),
    };
    let is_xml_language = reference
        .as_ref()
        .is_some_and(|reference| reference.is(XML_NS, "lang"));
    let modeled_xbrl_attribute = owner_namespace == XBRL_INSTANCE_NS
        && reference.as_ref().map_or_else(
            || local.is_some_and(is_modeled_xbrl_attribute),
            |reference| {
                reference.namespace.as_ref() == XBRL_INSTANCE_NS
                    && is_modeled_xbrl_attribute(&reference.local)
            },
        );
    let has_value_constraint = attribute(attributes, "", "fixed").is_some()
        || attribute(attributes, "", "default").is_some();
    Ok(AttributeEffect {
        language_usage: is_xml_language.then_some(usage),
        constrained: has_value_constraint
            || (usage == LanguageUsage::Required && !is_xml_language && !modeled_xbrl_attribute),
    })
}

fn is_modeled_xbrl_attribute(local: &str) -> bool {
    matches!(
        local,
        "contextRef" | "unitRef" | "precision" | "decimals" | "id"
    )
}
