use quick_xml::events::{BytesStart, Event};
use quick_xml::reader::Reader;

use super::super::raw::XmlEventBudget;
use super::super::{DtsLocation, DtsResolver, DtsResolverError};
use crate::SourceDocumentId;

pub(in crate::dts) fn preflight_attributes(
    document: SourceDocumentId,
    bytes: &[u8],
    event_budget: &mut XmlEventBudget,
) -> Result<(), DtsResolverError> {
    let mut reader = Reader::from_reader(bytes);
    let mut buffer = Vec::new();
    let mut events = 0usize;
    loop {
        charge_xml_event(document, &mut events, event_budget)?;
        let offset = reader.buffer_position();
        let event =
            reader
                .read_event_into(&mut buffer)
                .map_err(|_| DtsResolverError::MalformedXml {
                    location: DtsLocation {
                        document,
                        offset: reader.error_position(),
                    },
                })?;
        match event {
            Event::Start(element) | Event::Empty(element) => {
                validate_raw_xml_name(element.name().as_ref(), document, offset)?;
                validate_raw_attribute_bounds(&reader, &element, document, offset)?;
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

pub(super) fn charge_xml_event(
    document: SourceDocumentId,
    document_events: &mut usize,
    event_budget: &mut XmlEventBudget,
) -> Result<(), DtsResolverError> {
    if *document_events == DtsResolver::MAX_XML_EVENTS {
        return Err(DtsResolverError::TooManyXmlEvents {
            document: document.manifest_index(),
            maximum: DtsResolver::MAX_XML_EVENTS,
        });
    }
    event_budget.charge()?;
    *document_events += 1;
    Ok(())
}

fn validate_raw_attribute_bounds(
    reader: &Reader<&[u8]>,
    element: &BytesStart<'_>,
    document: SourceDocumentId,
    offset: u64,
) -> Result<(), DtsResolverError> {
    let location = DtsLocation { document, offset };
    let mut count = 0usize;
    let mut bytes = 0usize;
    for candidate in element.attributes().with_checks(true) {
        count = count
            .checked_add(1)
            .ok_or(DtsResolverError::TooManyAttributes {
                location,
                maximum: DtsResolver::MAX_ATTRIBUTES_PER_ELEMENT,
            })?;
        if count > DtsResolver::MAX_ATTRIBUTES_PER_ELEMENT {
            return Err(DtsResolverError::TooManyAttributes {
                location,
                maximum: DtsResolver::MAX_ATTRIBUTES_PER_ELEMENT,
            });
        }
        let candidate = candidate.map_err(|_| DtsResolverError::MalformedXml { location })?;
        validate_raw_xml_name(candidate.key.as_ref(), document, offset)?;
        if candidate.value.as_ref().len() > DtsResolver::MAX_ATTRIBUTE_BYTES {
            return Err(DtsResolverError::AttributeTooLong {
                location,
                maximum: DtsResolver::MAX_ATTRIBUTE_BYTES,
            });
        }
        let value = candidate
            .decode_and_unescape_value(reader.decoder())
            .map_err(|_| DtsResolverError::InvalidUtf8 { location })?;
        if value.len() > DtsResolver::MAX_ATTRIBUTE_BYTES {
            return Err(DtsResolverError::AttributeTooLong {
                location,
                maximum: DtsResolver::MAX_ATTRIBUTE_BYTES,
            });
        }
        bytes = bytes
            .checked_add(candidate.key.as_ref().len())
            .and_then(|bytes| bytes.checked_add(value.len()))
            .filter(|bytes| *bytes <= DtsResolver::MAX_ELEMENT_ATTRIBUTE_BYTES)
            .ok_or(DtsResolverError::AttributeTooLong {
                location,
                maximum: DtsResolver::MAX_ELEMENT_ATTRIBUTE_BYTES,
            })?;
    }
    Ok(())
}

pub(super) fn validate_raw_xml_name(
    name: &[u8],
    document: SourceDocumentId,
    offset: u64,
) -> Result<(), DtsResolverError> {
    if name.len() > DtsResolver::MAX_XML_NAME_BYTES {
        return Err(DtsResolverError::XmlNameTooLong {
            location: DtsLocation { document, offset },
            maximum: DtsResolver::MAX_XML_NAME_BYTES,
        });
    }
    Ok(())
}
