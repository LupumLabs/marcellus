use quick_xml::escape::resolve_xml_entity;
use quick_xml::events::{BytesRef, BytesStart, Event};
use quick_xml::name::{QName, ResolveResult};
use quick_xml::reader::{NsReader, Reader};

use super::{Attribute, Name};
use crate::SourceDocumentId;
use crate::expanded_name::{is_xml_character, validate_ncname};
use crate::instance::{
    InstanceParseError, InstanceParser, InstanceResource, XBRLDI_NS, limit, location,
    trim_xml_whitespace,
};

pub(super) fn resolve_reference(
    reference: &BytesRef<'_>,
    document: SourceDocumentId,
    offset: u64,
) -> Result<String, InstanceParseError> {
    if let Some(character) =
        reference
            .resolve_char_ref()
            .map_err(|_| InstanceParseError::MalformedXml {
                location: location(document, offset),
            })?
    {
        if !is_xml_character(character) {
            return Err(InstanceParseError::MalformedXml {
                location: location(document, offset),
            });
        }
        return Ok(character.to_string());
    }
    let name = reference
        .decode()
        .map_err(|_| InstanceParseError::MalformedXml {
            location: location(document, offset),
        })?;
    resolve_xml_entity(&name)
        .map(str::to_owned)
        .ok_or(InstanceParseError::MalformedXml {
            location: location(document, offset),
        })
}

pub(super) fn preflight(
    document: SourceDocumentId,
    bytes: &[u8],
) -> Result<(), InstanceParseError> {
    let mut reader = Reader::from_reader(bytes);
    let mut buffer = Vec::new();
    let mut events = 0usize;
    loop {
        charge_event(document, reader.buffer_position(), &mut events)?;
        let offset = reader.buffer_position();
        let event =
            reader
                .read_event_into(&mut buffer)
                .map_err(|_| InstanceParseError::MalformedXml {
                    location: location(document, reader.error_position()),
                })?;
        match event {
            Event::Start(element) | Event::Empty(element) => {
                validate_raw_name(document, offset, element.name().as_ref())?;
                validate_raw_attributes(&reader, &element, document, offset)?;
            }
            Event::Eof => break,
            Event::Decl(_)
            | Event::PI(_)
            | Event::End(_)
            | Event::Text(_)
            | Event::CData(_)
            | Event::Comment(_)
            | Event::DocType(_)
            | Event::GeneralRef(_) => {}
        }
        buffer.clear();
    }
    Ok(())
}

fn validate_raw_attributes(
    reader: &Reader<&[u8]>,
    element: &BytesStart<'_>,
    document: SourceDocumentId,
    offset: u64,
) -> Result<(), InstanceParseError> {
    let mut count = 0usize;
    let mut bytes = 0usize;
    for candidate in element.attributes().with_checks(true) {
        count += 1;
        if count > InstanceParser::MAX_ATTRIBUTES_PER_ELEMENT {
            return Err(limit(
                document,
                offset,
                InstanceResource::AttributesPerElement,
                InstanceParser::MAX_ATTRIBUTES_PER_ELEMENT,
            ));
        }
        let candidate = candidate.map_err(|_| InstanceParseError::MalformedXml {
            location: location(document, offset),
        })?;
        validate_raw_name(document, offset, candidate.key.as_ref())?;
        if candidate.value.len() > InstanceParser::MAX_ATTRIBUTE_BYTES {
            return Err(limit(
                document,
                offset,
                InstanceResource::AttributeBytes,
                InstanceParser::MAX_ATTRIBUTE_BYTES,
            ));
        }
        let value = candidate
            .decode_and_unescape_value(reader.decoder())
            .map_err(|_| InstanceParseError::MalformedXml {
                location: location(document, offset),
            })?;
        bytes = bytes
            .checked_add(candidate.key.as_ref().len())
            .and_then(|size| size.checked_add(value.len()))
            .filter(|size| *size <= InstanceParser::MAX_ELEMENT_ATTRIBUTE_BYTES)
            .ok_or_else(|| {
                limit(
                    document,
                    offset,
                    InstanceResource::AttributeBytes,
                    InstanceParser::MAX_ELEMENT_ATTRIBUTE_BYTES,
                )
            })?;
    }
    Ok(())
}

pub(super) fn decoded_attributes(
    reader: &NsReader<&[u8]>,
    element: &BytesStart<'_>,
    element_name: &Name,
    document: SourceDocumentId,
    offset: u64,
) -> Result<Vec<Attribute>, InstanceParseError> {
    let mut attributes = Vec::new();
    for candidate in element.attributes().with_checks(true) {
        let candidate = candidate.map_err(|_| InstanceParseError::MalformedXml {
            location: location(document, offset),
        })?;
        if candidate.key.as_namespace_binding().is_some() {
            continue;
        }
        let (namespace, local) = reader.resolver().resolve_attribute(candidate.key);
        let name = resolved_name(&namespace, local.as_ref(), document, offset)?;
        let value = candidate
            .decode_and_unescape_value(reader.decoder())
            .map_err(|_| InstanceParseError::MalformedXml {
                location: location(document, offset),
            })?
            .into_owned();
        let qname = (name.namespace.is_empty()
            && ((element_name.is_inline("nonFraction") || element_name.is_inline("nonNumeric"))
                && name.local.as_ref() == "name"
                || (element_name.is(XBRLDI_NS, "explicitMember")
                    || element_name.is(XBRLDI_NS, "typedMember"))
                    && name.local.as_ref() == "dimension"))
            .then(|| resolve_qname(reader, trim_xml_whitespace(&value), document, offset))
            .transpose()?;
        if attributes.iter().any(|attribute: &Attribute| {
            attribute.name.namespace == name.namespace && attribute.name.local == name.local
        }) {
            return Err(InstanceParseError::MalformedXml {
                location: location(document, offset),
            });
        }
        attributes.push(Attribute {
            name,
            value: value.into_boxed_str(),
            qname,
        });
    }
    Ok(attributes)
}

pub(super) fn resolved_element_name(
    reader: &NsReader<&[u8]>,
    element: &BytesStart<'_>,
    document: SourceDocumentId,
    offset: u64,
) -> Result<Name, InstanceParseError> {
    validate_raw_name(document, offset, element.name().as_ref())?;
    let (namespace, local) = reader.resolver().resolve_element(element.name());
    resolved_name(&namespace, local.as_ref(), document, offset)
}

pub(super) fn resolve_qname(
    reader: &NsReader<&[u8]>,
    value: &str,
    document: SourceDocumentId,
    offset: u64,
) -> Result<Name, InstanceParseError> {
    let valid = value.split_once(':').map_or_else(
        || validate_ncname(value).is_ok(),
        |(prefix, local)| {
            !local.contains(':')
                && validate_ncname(prefix).is_ok()
                && validate_ncname(local).is_ok()
        },
    );
    if !valid {
        return Err(InstanceParseError::InvalidQName {
            location: location(document, offset),
        });
    }
    let (namespace, local) = reader.resolver().resolve(QName(value.as_bytes()), true);
    let name = resolved_name(&namespace, local.as_ref(), document, offset)?;
    if name.namespace.is_empty() {
        return Err(InstanceParseError::InvalidQName {
            location: location(document, offset),
        });
    }
    Ok(name)
}

fn resolved_name(
    namespace: &ResolveResult<'_>,
    local: &[u8],
    document: SourceDocumentId,
    offset: u64,
) -> Result<Name, InstanceParseError> {
    let namespace = match namespace {
        ResolveResult::Bound(namespace) => {
            std::str::from_utf8(namespace.as_ref()).map_err(|_| {
                InstanceParseError::MalformedXml {
                    location: location(document, offset),
                }
            })?
        }
        ResolveResult::Unbound => "",
        ResolveResult::Unknown(_) => {
            return Err(InstanceParseError::UnboundPrefix {
                location: location(document, offset),
            });
        }
    };
    let local = std::str::from_utf8(local).map_err(|_| InstanceParseError::MalformedXml {
        location: location(document, offset),
    })?;
    if namespace.len() + local.len() + 1 > InstanceParser::MAX_XML_NAME_BYTES {
        return Err(InstanceParseError::XmlNameTooLong {
            location: location(document, offset),
            maximum: InstanceParser::MAX_XML_NAME_BYTES,
        });
    }
    Ok(Name {
        namespace: namespace.into(),
        local: local.into(),
    })
}

fn validate_raw_name(
    document: SourceDocumentId,
    offset: u64,
    name: &[u8],
) -> Result<(), InstanceParseError> {
    if name.len() > InstanceParser::MAX_XML_NAME_BYTES {
        return Err(InstanceParseError::XmlNameTooLong {
            location: location(document, offset),
            maximum: InstanceParser::MAX_XML_NAME_BYTES,
        });
    }
    Ok(())
}

pub(super) fn charge_event(
    document: SourceDocumentId,
    offset: u64,
    events: &mut usize,
) -> Result<(), InstanceParseError> {
    if *events == InstanceParser::MAX_XML_EVENTS {
        return Err(limit(
            document,
            offset,
            InstanceResource::XmlEvents,
            InstanceParser::MAX_XML_EVENTS,
        ));
    }
    *events += 1;
    Ok(())
}

pub(super) fn charge_retained(
    document: SourceDocumentId,
    offset: u64,
    retained: &mut usize,
    bytes: usize,
) -> Result<(), InstanceParseError> {
    *retained = retained
        .checked_add(bytes)
        .filter(|size| *size <= InstanceParser::MAX_RETAINED_BYTES)
        .ok_or_else(|| {
            limit(
                document,
                offset,
                InstanceResource::RetainedBytes,
                InstanceParser::MAX_RETAINED_BYTES,
            )
        })?;
    Ok(())
}
