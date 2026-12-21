use std::collections::BTreeSet;
use std::mem;

use quick_xml::reader::NsReader;

use super::super::DocumentParseState;
use super::super::lexical::{
    OwnedAttribute, attribute, parse_final_derivations, qname_attribute, xml_bool,
};
use super::parse_attribute_effect;
use crate::dts::raw::{
    FinalDerivationContext, FinalDerivations, NameKey, ParsedDocument, RawType, SchemaContentKind,
    SchemaDerivation, SchemaTypeKind,
};
use crate::dts::{
    DtsResolver, DtsResolverError, XML_SCHEMA_NS, charge_raw_bytes, location_for_span,
    name_key_bytes,
};
use crate::{DatatypeId, LanguageUsage, SourceDocumentId, SourceSpan};

#[derive(Debug)]
pub(super) struct OpenType {
    pub(super) depth: usize,
    source: SourceSpan,
    name: NameKey,
    kind: SchemaTypeKind,
    base: Option<NameKey>,
    content: Option<(usize, SchemaContentKind)>,
    derivation: Option<(usize, SchemaDerivation)>,
    final_derivations: FinalDerivations,
    abstract_type: bool,
    language_usage: Option<LanguageUsage>,
    attribute_groups: Vec<NameKey>,
    constrained: bool,
}

pub(super) fn push_raw_type(
    parsed: &mut ParsedDocument,
    complete: OpenType,
    retained_byte_limit: usize,
) -> Result<(), DtsResolverError> {
    if parsed.types.len() + parsed.attribute_groups.len() + parsed.elements.len()
        == DtsResolver::MAX_SCHEMA_COMPONENTS
    {
        return Err(DtsResolverError::TooManySchemaComponents {
            maximum: DtsResolver::MAX_SCHEMA_COMPONENTS,
        });
    }
    let bytes = mem::size_of::<RawType>()
        + name_key_bytes(&complete.name)
        + complete.base.as_ref().map_or(0, name_key_bytes)
        + complete
            .attribute_groups
            .iter()
            .map(name_key_bytes)
            .sum::<usize>();
    charge_raw_bytes(&mut parsed.retained_bytes, bytes, retained_byte_limit)?;
    parsed.types.push((
        complete.name,
        RawType {
            source: complete.source,
            kind: complete.kind,
            content_kind: complete.content.map(|(_, kind)| kind),
            base: complete.base,
            derivation: complete.derivation.map(|(_, derivation)| derivation),
            final_derivations: complete.final_derivations,
            abstract_type: complete.abstract_type,
            language_usage: complete.language_usage,
            attribute_groups: complete.attribute_groups,
            constrained: complete.constrained,
        },
    ));
    Ok(())
}

pub(super) fn parse_schema_type_event(
    state: &mut DocumentParseState<'_>,
    reader: &NsReader<&[u8]>,
    name: &NameKey,
    attributes: &[OwnedAttribute],
    source: SourceSpan,
) -> Result<(), DtsResolverError> {
    let location = location_for_span(source);
    if state.depth == 2
        && (name.is(XML_SCHEMA_NS, "simpleType") || name.is(XML_SCHEMA_NS, "complexType"))
    {
        let target_namespace = state
            .parsed
            .target_namespace
            .as_deref()
            .ok_or(DtsResolverError::MissingTargetNamespace { location })?;
        state.schema.open_type = Some(parse_open_schema_type(
            state.depth,
            source,
            target_namespace,
            name,
            attributes,
            state.schema.final_default,
        )?);
    } else if let Some(mut open) = state.schema.open_type.take() {
        let result =
            parse_open_schema_type_event(state, &mut open, reader, name, attributes, source);
        state.schema.open_type = Some(open);
        result?;
    }
    Ok(())
}

fn parse_open_schema_type_event(
    state: &mut DocumentParseState<'_>,
    open: &mut OpenType,
    reader: &NsReader<&[u8]>,
    name: &NameKey,
    attributes: &[OwnedAttribute],
    source: SourceSpan,
) -> Result<(), DtsResolverError> {
    let location = location_for_span(source);
    let depth = state.depth;
    if name.is(XML_SCHEMA_NS, "simpleContent") || name.is(XML_SCHEMA_NS, "complexContent") {
        let content_kind = if name.local.as_ref() == "simpleContent" {
            SchemaContentKind::Simple
        } else {
            SchemaContentKind::Complex
        };
        if open.kind != SchemaTypeKind::Complex
            || depth != open.depth + 1
            || open.content.replace((depth, content_kind)).is_some()
        {
            return Err(DtsResolverError::InvalidSchemaDeclaration { location });
        }
        if content_kind == SchemaContentKind::Complex {
            open.constrained = true;
        }
    } else if name.is(XML_SCHEMA_NS, "restriction") || name.is(XML_SCHEMA_NS, "extension") {
        let correctly_positioned = match open.kind {
            SchemaTypeKind::Simple => {
                name.local.as_ref() == "restriction" && depth == open.depth + 1
            }
            SchemaTypeKind::Complex => open
                .content
                .is_some_and(|(content_depth, _)| depth == content_depth + 1),
        };
        if !correctly_positioned || open.derivation.is_some() {
            return Err(DtsResolverError::InvalidSchemaDeclaration { location });
        }
        open.base = Some(
            qname_attribute(
                state.document,
                &state.schema.permitted_component_namespaces,
                reader,
                attributes,
                "",
                "base",
                source.start(),
            )?
            .ok_or(DtsResolverError::InvalidSchemaDeclaration { location })?,
        );
        open.derivation = Some((
            depth,
            if name.local.as_ref() == "restriction" {
                SchemaDerivation::Restriction
            } else {
                SchemaDerivation::Extension
            },
        ));
    } else if open
        .derivation
        .is_some_and(|(derivation_depth, _)| depth == derivation_depth + 1)
    {
        if name.is(XML_SCHEMA_NS, "attribute") {
            parse_type_attribute(
                open,
                state.document,
                &state.schema.permitted_component_namespaces,
                reader,
                attributes,
                source,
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
            if open.attribute_groups.len() == DtsResolver::MAX_SCHEMA_COMPONENTS {
                return Err(DtsResolverError::TooManySchemaComponents {
                    maximum: DtsResolver::MAX_SCHEMA_COMPONENTS,
                });
            }
            charge_raw_bytes(
                &mut state.parsed.retained_bytes,
                name_key_bytes(&reference),
                state.retained_byte_limit,
            )?;
            open.attribute_groups.push(reference);
        } else if constrains_atomic_value(name) {
            open.constrained = true;
        }
    }
    Ok(())
}

fn parse_type_attribute(
    open: &mut OpenType,
    document: SourceDocumentId,
    permitted_component_namespaces: &BTreeSet<Box<str>>,
    reader: &NsReader<&[u8]>,
    attributes: &[OwnedAttribute],
    source: SourceSpan,
) -> Result<(), DtsResolverError> {
    let location = location_for_span(source);
    let effect = parse_attribute_effect(
        &open.name.namespace,
        document,
        permitted_component_namespaces,
        reader,
        attributes,
        source,
    )?;
    if let Some(language_usage) = effect.language_usage
        && open.language_usage.replace(language_usage).is_some()
    {
        return Err(DtsResolverError::InvalidSchemaDeclaration { location });
    }
    open.constrained |= effect.constrained;
    Ok(())
}

fn constrains_atomic_value(name: &NameKey) -> bool {
    name.namespace.as_ref() == XML_SCHEMA_NS
        && matches!(
            name.local.as_ref(),
            "length"
                | "minLength"
                | "maxLength"
                | "pattern"
                | "enumeration"
                | "whiteSpace"
                | "maxInclusive"
                | "maxExclusive"
                | "minInclusive"
                | "minExclusive"
                | "totalDigits"
                | "fractionDigits"
                | "minScale"
                | "maxScale"
                | "explicitTimezone"
                | "assert"
                | "assertion"
                | "simpleType"
                | "list"
                | "union"
        )
}

fn parse_open_schema_type(
    depth: usize,
    source: SourceSpan,
    target_namespace: &str,
    name: &NameKey,
    attributes: &[OwnedAttribute],
    schema_final_default: FinalDerivations,
) -> Result<OpenType, DtsResolverError> {
    let location = location_for_span(source);
    let local = attribute(attributes, "", "name")
        .ok_or(DtsResolverError::InvalidSchemaDeclaration { location })?;
    DatatypeId::new(target_namespace, local)
        .map_err(|_| DtsResolverError::InvalidSchemaDeclaration { location })?;
    let kind = if name.local.as_ref() == "simpleType" {
        SchemaTypeKind::Simple
    } else {
        SchemaTypeKind::Complex
    };
    let abstract_type = match kind {
        SchemaTypeKind::Simple if attribute(attributes, "", "abstract").is_some() => {
            return Err(DtsResolverError::InvalidSchemaDeclaration { location });
        }
        SchemaTypeKind::Simple => false,
        SchemaTypeKind::Complex => xml_bool(attribute(attributes, "", "abstract"), false)
            .ok_or(DtsResolverError::InvalidSchemaDeclaration { location })?,
    };
    let final_context = match kind {
        SchemaTypeKind::Simple => FinalDerivationContext::SimpleType,
        SchemaTypeKind::Complex => FinalDerivationContext::ComplexType,
    };
    let final_derivations = attribute(attributes, "", "final")
        .map(|value| parse_final_derivations(value, final_context, location))
        .transpose()?
        .unwrap_or(schema_final_default);
    Ok(OpenType {
        depth,
        source,
        name: NameKey::new(target_namespace, local),
        kind,
        base: None,
        content: None,
        derivation: None,
        final_derivations,
        abstract_type,
        language_usage: None,
        attribute_groups: Vec::new(),
        constrained: false,
    })
}
