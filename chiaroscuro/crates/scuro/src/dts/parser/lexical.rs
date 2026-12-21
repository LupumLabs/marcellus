use std::collections::BTreeSet;

use quick_xml::events::BytesStart;
use quick_xml::name::{QName, ResolveResult};
use quick_xml::reader::NsReader;

use super::super::raw::{ElementBlock, FinalDerivationContext, FinalDerivations, NameKey};
use super::super::{DtsLocation, DtsResolver, DtsResolverError, XML_NS, XML_SCHEMA_NS};
use super::xml_admission::validate_raw_xml_name;
use crate::expanded_name::validate_ncname;
use crate::{ConceptId, SourceDocumentId};

#[derive(Debug)]
pub(super) struct OwnedAttribute {
    pub(super) namespace: Box<str>,
    pub(super) local: Box<str>,
    pub(super) value: Box<str>,
}

pub(super) fn resolved_element_name(
    reader: &NsReader<&[u8]>,
    element: &BytesStart<'_>,
    document: SourceDocumentId,
    offset: u64,
) -> Result<NameKey, DtsResolverError> {
    validate_raw_xml_name(element.name().as_ref(), document, offset)?;
    let (namespace, local) = reader.resolver().resolve_element(element.name());
    resolved_name(&namespace, local.as_ref(), document, offset)
}

pub(super) fn decoded_attributes(
    reader: &NsReader<&[u8]>,
    element: &BytesStart<'_>,
    document: SourceDocumentId,
    offset: u64,
) -> Result<Vec<OwnedAttribute>, DtsResolverError> {
    let mut decoded = Vec::new();
    let mut decoded_bytes = 0usize;
    let mut attribute_count = 0usize;
    for candidate in element.attributes().with_checks(true) {
        attribute_count += 1;
        if attribute_count > DtsResolver::MAX_ATTRIBUTES_PER_ELEMENT {
            return Err(DtsResolverError::TooManyAttributes {
                location: DtsLocation { document, offset },
                maximum: DtsResolver::MAX_ATTRIBUTES_PER_ELEMENT,
            });
        }
        let candidate = candidate.map_err(|_| DtsResolverError::MalformedXml {
            location: DtsLocation { document, offset },
        })?;
        validate_raw_xml_name(candidate.key.as_ref(), document, offset)?;
        if candidate.value.as_ref().len() > DtsResolver::MAX_ATTRIBUTE_BYTES {
            return Err(DtsResolverError::AttributeTooLong {
                location: DtsLocation { document, offset },
                maximum: DtsResolver::MAX_ATTRIBUTE_BYTES,
            });
        }
        let value = candidate
            .decode_and_unescape_value(reader.decoder())
            .map_err(|_| DtsResolverError::InvalidUtf8 {
                location: DtsLocation { document, offset },
            })?;
        if value.len() > DtsResolver::MAX_ATTRIBUTE_BYTES {
            return Err(DtsResolverError::AttributeTooLong {
                location: DtsLocation { document, offset },
                maximum: DtsResolver::MAX_ATTRIBUTE_BYTES,
            });
        }
        decoded_bytes = decoded_bytes
            .checked_add(candidate.key.as_ref().len())
            .and_then(|bytes| bytes.checked_add(value.len()))
            .filter(|bytes| *bytes <= DtsResolver::MAX_ELEMENT_ATTRIBUTE_BYTES)
            .ok_or(DtsResolverError::AttributeTooLong {
                location: DtsLocation { document, offset },
                maximum: DtsResolver::MAX_ELEMENT_ATTRIBUTE_BYTES,
            })?;
        if candidate.key.as_namespace_binding().is_some() {
            continue;
        }
        let (namespace, local) = reader.resolver().resolve_attribute(candidate.key);
        let name = resolved_name(&namespace, local.as_ref(), document, offset)?;
        if decoded.iter().any(|attribute: &OwnedAttribute| {
            attribute.namespace == name.namespace && attribute.local == name.local
        }) {
            return Err(DtsResolverError::MalformedXml {
                location: DtsLocation { document, offset },
            });
        }
        decoded.push(OwnedAttribute {
            namespace: name.namespace,
            local: name.local,
            value: value.into_owned().into_boxed_str(),
        });
    }
    Ok(decoded)
}

fn resolved_name(
    namespace: &ResolveResult<'_>,
    local: &[u8],
    document: SourceDocumentId,
    offset: u64,
) -> Result<NameKey, DtsResolverError> {
    let location = DtsLocation { document, offset };
    let namespace = match namespace {
        ResolveResult::Bound(namespace) => std::str::from_utf8(namespace.as_ref())
            .map_err(|_| DtsResolverError::InvalidUtf8 { location })?,
        ResolveResult::Unbound => "",
        ResolveResult::Unknown(_) => {
            return Err(DtsResolverError::UnboundPrefix { location });
        }
    };
    let local =
        std::str::from_utf8(local).map_err(|_| DtsResolverError::InvalidUtf8 { location })?;
    if namespace.len() > ConceptId::MAX_NAMESPACE_BYTES
        || local.len() > ConceptId::MAX_LOCAL_NAME_BYTES
    {
        return Err(DtsResolverError::XmlNameTooLong {
            location,
            maximum: DtsResolver::MAX_XML_NAME_BYTES,
        });
    }
    Ok(NameKey {
        namespace: namespace.into(),
        local: local.into(),
    })
}

pub(super) fn attribute<'a>(
    attributes: &'a [OwnedAttribute],
    namespace: &str,
    local: &str,
) -> Option<&'a str> {
    attributes
        .iter()
        .find(|attribute| {
            attribute.namespace.as_ref() == namespace && attribute.local.as_ref() == local
        })
        .map(|attribute| attribute.value.as_ref())
}

pub(super) fn qname_attribute(
    document: SourceDocumentId,
    permitted_component_namespaces: &BTreeSet<Box<str>>,
    reader: &NsReader<&[u8]>,
    attributes: &[OwnedAttribute],
    namespace: &str,
    local: &str,
    offset: u64,
) -> Result<Option<NameKey>, DtsResolverError> {
    let Some(value) = attribute(attributes, namespace, local) else {
        return Ok(None);
    };
    let value = trim_xml_whitespace(value);
    let valid_qname = value.split_once(':').map_or_else(
        || validate_ncname(value).is_ok(),
        |(prefix, local)| {
            !local.contains(':')
                && validate_ncname(prefix).is_ok()
                && validate_ncname(local).is_ok()
        },
    );
    if !valid_qname {
        return Err(DtsResolverError::InvalidSchemaDeclaration {
            location: DtsLocation { document, offset },
        });
    }
    let (namespace, local) = reader.resolver().resolve(QName(value.as_bytes()), true);
    let name = resolved_name(&namespace, local.as_ref(), document, offset)?;
    if name.namespace.as_ref() != XML_SCHEMA_NS
        && name.namespace.as_ref() != XML_NS
        && !permitted_component_namespaces.contains(&name.namespace)
    {
        return Err(DtsResolverError::InvalidSchemaDeclaration {
            location: DtsLocation { document, offset },
        });
    }
    Ok(Some(name))
}

pub(super) fn xml_bool(value: Option<&str>, default: bool) -> Option<bool> {
    match value.map(trim_xml_whitespace) {
        None => Some(default),
        Some("true" | "1") => Some(true),
        Some("false" | "0") => Some(false),
        Some(_) => None,
    }
}

pub(super) fn parse_final_derivations(
    value: &str,
    context: FinalDerivationContext,
    location: DtsLocation,
) -> Result<FinalDerivations, DtsResolverError> {
    let value = trim_xml_whitespace(value);
    if value == "#all" {
        return Ok(FinalDerivations {
            restriction: true,
            extension: true,
        });
    }
    let mut final_derivations = FinalDerivations::default();
    for token in value.split_ascii_whitespace() {
        let permitted = match token {
            "restriction" => {
                final_derivations.restriction = true;
                true
            }
            "extension" if !matches!(context, FinalDerivationContext::SimpleType) => {
                final_derivations.extension = true;
                true
            }
            "list" | "union" if !matches!(context, FinalDerivationContext::ComplexType) => true,
            _ => false,
        };
        if !permitted {
            return Err(DtsResolverError::InvalidSchemaDeclaration { location });
        }
    }
    Ok(final_derivations)
}

pub(super) fn parse_element_block(
    value: &str,
    location: DtsLocation,
) -> Result<ElementBlock, DtsResolverError> {
    let value = trim_xml_whitespace(value);
    if value == "#all" {
        return Ok(ElementBlock {
            substitution: true,
            derivations: FinalDerivations {
                restriction: true,
                extension: true,
            },
        });
    }
    let mut block = ElementBlock::default();
    for token in value.split_ascii_whitespace() {
        match token {
            "substitution" => block.substitution = true,
            "restriction" => block.derivations.restriction = true,
            "extension" => block.derivations.extension = true,
            _ => return Err(DtsResolverError::InvalidSchemaDeclaration { location }),
        }
    }
    Ok(block)
}

pub(super) fn trim_xml_whitespace(value: &str) -> &str {
    value.trim_matches(|character| matches!(character, ' ' | '\t' | '\n' | '\r'))
}
