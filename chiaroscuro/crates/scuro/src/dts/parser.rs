use std::mem;

use quick_xml::events::{BytesStart, Event};
use quick_xml::reader::NsReader;

use super::raw::{NameKey, ParsedDocument, RawExtendedLink, XmlEventBudget};
use super::{
    DtsLocation, DtsResolver, DtsResolverError, INLINE_XBRL_1_0_NS, INLINE_XBRL_1_1_NS,
    XBRL_INSTANCE_NS, XBRL_LINK_NS, XML_NS, XML_SCHEMA_NS, charge_raw_bytes, name_key_bytes,
};
use crate::{SourceDocumentId, SourcePackage};

mod lexical;
mod linkbase;
mod references;
mod schema;
mod xml_admission;

use lexical::{attribute, decoded_attributes, resolved_element_name};
use linkbase::parse_linkbase_event;
use references::parse_references;
use schema::{
    SchemaParseState, close_current as close_schema, initialize_schema_root, parse_schema_event,
};
use xml_admission::charge_xml_event;
pub(super) use xml_admission::preflight_attributes;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ElementContext {
    Schema,
    Annotation,
    Appinfo,
    Linkbase,
    Xbrl,
    InlineHeader,
    InlineReferences,
    Other,
}

struct DocumentParseState<'a> {
    package: &'a SourcePackage,
    document: SourceDocumentId,
    parsed: ParsedDocument,
    depth: usize,
    root: Option<NameKey>,
    schema: SchemaParseState,
    open_link: Option<(usize, RawExtendedLink)>,
    contexts: Vec<ElementContext>,
    retained_byte_limit: usize,
}

impl<'a> DocumentParseState<'a> {
    fn new(
        package: &'a SourcePackage,
        document: SourceDocumentId,
        retained_byte_limit: usize,
    ) -> Result<Self, DtsResolverError> {
        let initial_retained_bytes = mem::size_of::<ParsedDocument>()
            + DtsResolver::MAX_XML_DEPTH * mem::size_of::<ElementContext>();
        if initial_retained_bytes > retained_byte_limit {
            return Err(DtsResolverError::TooManyRawBytes {
                maximum: DtsResolver::MAX_RAW_RETAINED_BYTES,
            });
        }
        Ok(Self {
            package,
            document,
            parsed: ParsedDocument {
                retained_bytes: initial_retained_bytes,
                ..ParsedDocument::default()
            },
            depth: 0,
            root: None,
            schema: SchemaParseState::new(),
            open_link: None,
            contexts: Vec::with_capacity(DtsResolver::MAX_XML_DEPTH),
            retained_byte_limit,
        })
    }

    fn close_current(&mut self) -> Result<(), DtsResolverError> {
        close_schema(self)?;
        if self
            .open_link
            .as_ref()
            .is_some_and(|(link_depth, _)| *link_depth == self.depth)
        {
            if self.parsed.links.len() == DtsResolver::MAX_DIMENSIONAL_BASE_SETS {
                return Err(DtsResolverError::TooManyDimensionalBaseSets {
                    maximum: DtsResolver::MAX_DIMENSIONAL_BASE_SETS,
                });
            }
            self.parsed
                .links
                .push(self.open_link.take().expect("checked above").1);
        }
        Ok(())
    }
}

pub(super) fn parse_document(
    package: &SourcePackage,
    document: SourceDocumentId,
    bytes: &[u8],
    retained_byte_limit: usize,
    event_budget: &mut XmlEventBudget,
) -> Result<ParsedDocument, DtsResolverError> {
    preflight_attributes(document, bytes, event_budget)?;
    let mut reader = NsReader::from_reader(bytes);
    reader.config_mut().check_end_names = true;
    let mut buffer = Vec::new();
    let mut state = DocumentParseState::new(package, document, retained_byte_limit)?;
    let mut events = 0usize;

    loop {
        charge_xml_event(document, &mut events, event_budget)?;
        let start = reader.buffer_position();
        let event =
            reader
                .read_event_into(&mut buffer)
                .map_err(|_| DtsResolverError::MalformedXml {
                    location: DtsLocation {
                        document,
                        offset: reader.error_position(),
                    },
                })?;
        let end = reader.buffer_position();
        let empty_event = matches!(&event, Event::Empty(_));
        match event {
            Event::Start(element) | Event::Empty(element) => {
                parse_start_event(&mut state, &reader, &element, start, end, empty_event)?;
            }
            Event::End(_) => {
                if state.depth == 0 {
                    return Err(DtsResolverError::MalformedXml {
                        location: DtsLocation {
                            document,
                            offset: start,
                        },
                    });
                }
                state.close_current()?;
                state.contexts.pop().ok_or(DtsResolverError::MalformedXml {
                    location: DtsLocation {
                        document,
                        offset: start,
                    },
                })?;
                state.depth = state.depth.saturating_sub(1);
            }
            Event::DocType(_) => {
                return Err(DtsResolverError::ForbiddenDoctype {
                    location: DtsLocation {
                        document,
                        offset: start,
                    },
                });
            }
            Event::Eof => {
                validate_document_end(&state, start)?;
                break;
            }
            Event::Text(text) if state.depth == 0 => {
                if text
                    .as_ref()
                    .iter()
                    .any(|byte| !matches!(*byte, b' ' | b'\t' | b'\n' | b'\r'))
                {
                    return Err(DtsResolverError::MalformedXml {
                        location: DtsLocation {
                            document,
                            offset: start,
                        },
                    });
                }
            }
            Event::CData(_) | Event::GeneralRef(_) if state.depth == 0 => {
                return Err(DtsResolverError::MalformedXml {
                    location: DtsLocation {
                        document,
                        offset: start,
                    },
                });
            }
            Event::Decl(_)
            | Event::PI(_)
            | Event::Text(_)
            | Event::CData(_)
            | Event::Comment(_)
            | Event::GeneralRef(_) => {}
        }
        buffer.clear();
    }
    Ok(state.parsed)
}

fn validate_document_end(
    state: &DocumentParseState<'_>,
    offset: u64,
) -> Result<(), DtsResolverError> {
    if state.root.is_none()
        || state.depth != 0
        || !state.contexts.is_empty()
        || !state.schema.is_complete()
        || state.open_link.is_some()
    {
        return Err(DtsResolverError::MalformedXml {
            location: DtsLocation {
                document: state.document,
                offset,
            },
        });
    }
    Ok(())
}

fn parse_start_event(
    state: &mut DocumentParseState<'_>,
    reader: &NsReader<&[u8]>,
    element: &BytesStart<'_>,
    start: u64,
    end: u64,
    empty: bool,
) -> Result<(), DtsResolverError> {
    let location = DtsLocation {
        document: state.document,
        offset: start,
    };
    if state.depth == 0 && state.root.is_some() {
        return Err(DtsResolverError::MalformedXml { location });
    }
    state.depth = state
        .depth
        .checked_add(1)
        .filter(|depth| *depth <= DtsResolver::MAX_XML_DEPTH)
        .ok_or(DtsResolverError::XmlTooDeep {
            location,
            maximum: DtsResolver::MAX_XML_DEPTH,
        })?;
    let name = resolved_element_name(reader, element, state.document, start)?;
    let attributes = decoded_attributes(reader, element, state.document, start)?;
    if attribute(&attributes, XML_NS, "base").is_some() {
        return Err(DtsResolverError::InvalidReference { location });
    }
    let source = state
        .package
        .span(state.document, start..end)
        .map_err(|_| DtsResolverError::MalformedXml { location })?;
    if state.root.is_none() {
        charge_raw_bytes(
            &mut state.parsed.retained_bytes,
            name_key_bytes(&name),
            state.retained_byte_limit,
        )?;
        state.root = Some(name.clone());
        if name.is(XML_SCHEMA_NS, "schema") {
            initialize_schema_root(state, &attributes, location)?;
        }
    }
    parse_references(state, &name, &attributes, source)?;
    if state
        .root
        .as_ref()
        .is_some_and(|root| root.is(XML_SCHEMA_NS, "schema"))
    {
        parse_schema_event(state, reader, &name, &attributes, source)?;
    }
    parse_linkbase_event(state, &name, &attributes, source)?;
    state.contexts.push(element_context(&name));
    if empty {
        state.close_current()?;
        state
            .contexts
            .pop()
            .expect("current context was just pushed");
        state.depth -= 1;
    }
    Ok(())
}

fn element_context(name: &NameKey) -> ElementContext {
    if name.is(XML_SCHEMA_NS, "schema") {
        ElementContext::Schema
    } else if name.is(XML_SCHEMA_NS, "annotation") {
        ElementContext::Annotation
    } else if name.is(XML_SCHEMA_NS, "appinfo") {
        ElementContext::Appinfo
    } else if name.is(XBRL_LINK_NS, "linkbase") {
        ElementContext::Linkbase
    } else if name.is(XBRL_INSTANCE_NS, "xbrl") {
        ElementContext::Xbrl
    } else if is_inline_xbrl_element(name, "header") {
        ElementContext::InlineHeader
    } else if is_inline_xbrl_element(name, "references") {
        ElementContext::InlineReferences
    } else {
        ElementContext::Other
    }
}

fn is_inline_xbrl_element(name: &NameKey, local: &str) -> bool {
    matches!(
        name.namespace.as_ref(),
        INLINE_XBRL_1_0_NS | INLINE_XBRL_1_1_NS
    ) && name.local.as_ref() == local
}
