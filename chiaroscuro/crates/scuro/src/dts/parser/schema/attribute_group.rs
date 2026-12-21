use std::mem;

use quick_xml::reader::NsReader;

use super::super::DocumentParseState;
use super::super::lexical::{OwnedAttribute, attribute, qname_attribute};
use super::parse_attribute_effect;
use crate::dts::raw::{NameKey, ParsedDocument, RawAttributeGroup};
use crate::dts::{
    DtsResolver, DtsResolverError, XML_SCHEMA_NS, charge_raw_bytes, location_for_span,
    merge_attribute_effect, name_key_bytes,
};
use crate::{DatatypeId, LanguageUsage, SourceSpan};

#[derive(Debug)]
pub(super) struct OpenAttributeGroup {
    pub(super) depth: usize,
    source: SourceSpan,
    name: NameKey,
    references: Vec<NameKey>,
    language_usage: Option<LanguageUsage>,
    constrained: bool,
}

pub(super) fn push_raw_attribute_group(
    parsed: &mut ParsedDocument,
    complete: OpenAttributeGroup,
    retained_byte_limit: usize,
) -> Result<(), DtsResolverError> {
    if parsed.types.len() + parsed.attribute_groups.len() + parsed.elements.len()
        == DtsResolver::MAX_SCHEMA_COMPONENTS
    {
        return Err(DtsResolverError::TooManySchemaComponents {
            maximum: DtsResolver::MAX_SCHEMA_COMPONENTS,
        });
    }
    let bytes = mem::size_of::<RawAttributeGroup>()
        + name_key_bytes(&complete.name)
        + complete
            .references
            .iter()
            .map(name_key_bytes)
            .sum::<usize>();
    charge_raw_bytes(&mut parsed.retained_bytes, bytes, retained_byte_limit)?;
    parsed.attribute_groups.push((
        complete.name,
        RawAttributeGroup {
            source: complete.source,
            references: complete.references,
            language_usage: complete.language_usage,
            constrained: complete.constrained,
        },
    ));
    Ok(())
}

pub(super) fn open_schema_attribute_group(
    state: &mut DocumentParseState<'_>,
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
    DatatypeId::new(target_namespace, local)
        .map_err(|_| DtsResolverError::InvalidSchemaDeclaration { location })?;
    state.schema.open_attribute_group = Some(OpenAttributeGroup {
        depth: state.depth,
        source,
        name: NameKey::new(target_namespace, local),
        references: Vec::new(),
        language_usage: None,
        constrained: false,
    });
    Ok(())
}

pub(super) fn parse_schema_attribute_group_event(
    state: &mut DocumentParseState<'_>,
    reader: &NsReader<&[u8]>,
    name: &NameKey,
    attributes: &[OwnedAttribute],
    source: SourceSpan,
) -> Result<(), DtsResolverError> {
    let location = location_for_span(source);
    let open = state
        .schema
        .open_attribute_group
        .as_mut()
        .expect("callers check the group is open");
    if state.depth != open.depth + 1 {
        return Ok(());
    }
    if name.is(XML_SCHEMA_NS, "attribute") {
        let effect = parse_attribute_effect(
            &open.name.namespace,
            state.document,
            &state.schema.permitted_component_namespaces,
            reader,
            attributes,
            source,
        )?;
        merge_attribute_effect(
            &mut open.language_usage,
            &mut open.constrained,
            effect,
            location,
        )?;
    } else if name.is(XML_SCHEMA_NS, "attributeGroup") {
        let reference = qname_attribute(
            state.document,
            &state.schema.permitted_component_namespaces,
            reader,
            attributes,
            "",
            "ref",
            source.start(),
        )?
        .ok_or(DtsResolverError::InvalidSchemaDeclaration { location })?;
        if open.references.len() == DtsResolver::MAX_SCHEMA_COMPONENTS {
            return Err(DtsResolverError::TooManySchemaComponents {
                maximum: DtsResolver::MAX_SCHEMA_COMPONENTS,
            });
        }
        charge_raw_bytes(
            &mut state.parsed.retained_bytes,
            name_key_bytes(&reference),
            state.retained_byte_limit,
        )?;
        open.references.push(reference);
    } else if name.namespace.as_ref() == XML_SCHEMA_NS
        && !matches!(
            name.local.as_ref(),
            "annotation" | "documentation" | "appinfo" | "anyAttribute"
        )
    {
        return Err(DtsResolverError::InvalidSchemaDeclaration { location });
    }
    Ok(())
}
