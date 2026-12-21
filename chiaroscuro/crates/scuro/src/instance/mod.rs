mod api;
mod facts;
mod resources;
mod xml;

pub use api::{
    InstanceIngestionError, InstanceLocation, InstanceParseError, InstanceParser, InstanceResource,
    InstanceValidationError, ParsedFactSet, UnsupportedInstanceFeature,
};

use crate::expanded_name::validate_ncname;
use crate::{FactKnowledgeTimes, FactOccurrenceId, SourceDocumentId, SourcePackage};

use facts::parse_candidates;
use resources::parse_resources;
use xml::{Node, XmlArena};

const XBRLI_NS: &str = "http://www.xbrl.org/2003/instance";
const XBRLDI_NS: &str = "http://xbrl.org/2006/xbrldi";
const LINK_NS: &str = "http://www.xbrl.org/2003/linkbase";
const XSI_NS: &str = "http://www.w3.org/2001/XMLSchema-instance";
const XML_NS: &str = "http://www.w3.org/XML/1998/namespace";
const XHTML_NS: &str = "http://www.w3.org/1999/xhtml";
const IX_10_NS: &str = "http://www.xbrl.org/2008/inlineXBRL";
const IX_11_NS: &str = "http://www.xbrl.org/2013/inlineXBRL";

fn parse_arena(
    package: &SourcePackage,
    document: SourceDocumentId,
    arena: &XmlArena,
    knowledge_times: FactKnowledgeTimes,
) -> Result<ParsedFactSet, InstanceParseError> {
    let root = arena.node(arena.root);
    let inline = if root.name.is(XBRLI_NS, "xbrl") {
        false
    } else if root.name.is(XHTML_NS, "html") {
        true
    } else {
        return Err(InstanceParseError::InvalidStructure {
            location: root.location(document),
        });
    };
    if !inline && root.has_non_whitespace_text() {
        return Err(InstanceParseError::InvalidStructure {
            location: root.location(document),
        });
    }
    if inline {
        validate_inline_hierarchy(arena, document)?;
    }

    let (contexts, units) = parse_resources(arena, document, inline)?;
    let candidates = parse_candidates(
        package,
        document,
        arena,
        &contexts,
        &units,
        knowledge_times,
        inline,
    )?;
    Ok(ParsedFactSet {
        package: package.id(),
        candidates: candidates.into_boxed_slice(),
    })
}

fn validate_inline_hierarchy(
    arena: &XmlArena,
    document: SourceDocumentId,
) -> Result<(), InstanceParseError> {
    for (index, node) in arena.descendants(arena.root) {
        if node.name.is_inline("resources") || node.name.is_inline("references") {
            let valid_parent = node
                .parent
                .is_some_and(|parent| arena.node(parent).name.is_inline("header"));
            if !valid_parent {
                return Err(InstanceParseError::InvalidStructure {
                    location: arena.node(index).location(document),
                });
            }
        }
    }
    Ok(())
}

fn ensure_attributes(
    node: &Node,
    document: SourceDocumentId,
    allowed: &[(&str, &str)],
) -> Result<(), InstanceParseError> {
    if node.attributes.iter().all(|attribute| {
        allowed.iter().any(|(namespace, local)| {
            attribute.name.namespace.as_ref() == *namespace
                && attribute.name.local.as_ref() == *local
        })
    }) {
        Ok(())
    } else {
        Err(InstanceParseError::Unsupported {
            location: node.location(document),
            feature: UnsupportedInstanceFeature::UnmodeledAttribute,
        })
    }
}

fn required_id(node: &Node, document: SourceDocumentId) -> Result<Box<str>, InstanceParseError> {
    let id = node
        .attribute("", "id")
        .ok_or(InstanceParseError::InvalidIdentifier {
            location: node.location(document),
        })?;
    let id = trim_xml_whitespace(id);
    validate_ncname(id).map_err(|_| InstanceParseError::InvalidIdentifier {
        location: node.location(document),
    })?;
    if id.len() > FactOccurrenceId::MAX_BYTES {
        return Err(InstanceParseError::InvalidIdentifier {
            location: node.location(document),
        });
    }
    Ok(id.into())
}

fn xml_bool(
    value: Option<&str>,
    default: bool,
    location: InstanceLocation,
) -> Result<bool, InstanceParseError> {
    match value.map(trim_xml_whitespace) {
        None => Ok(default),
        Some("true" | "1") => Ok(true),
        Some("false" | "0") => Ok(false),
        Some(_) => Err(InstanceParseError::InvalidStructure { location }),
    }
}

fn trim_xml_whitespace(value: &str) -> &str {
    value.trim_matches(|character| matches!(character, ' ' | '\t' | '\n' | '\r'))
}

fn collapse_xml_whitespace(value: &str) -> String {
    value
        .split([' ', '\t', '\n', '\r'])
        .filter(|part| !part.is_empty())
        .collect::<Vec<_>>()
        .join(" ")
}

const fn location(document: SourceDocumentId, offset: u64) -> InstanceLocation {
    InstanceLocation::new(document, offset)
}

const fn limit(
    document: SourceDocumentId,
    offset: u64,
    resource: InstanceResource,
    maximum: usize,
) -> InstanceParseError {
    InstanceParseError::ResourceLimit {
        location: location(document, offset),
        resource,
        maximum,
    }
}
