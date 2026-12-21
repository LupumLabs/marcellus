use quick_xml::events::Event;
use quick_xml::reader::NsReader;

use crate::SourceDocumentId;

use super::{
    IX_10_NS, IX_11_NS, InstanceLocation, InstanceParseError, UnsupportedInstanceFeature, location,
    trim_xml_whitespace,
};

mod admission;
mod builder;

use admission::{charge_event, preflight, resolve_reference};
use builder::ArenaBuilder;

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Name {
    pub(super) namespace: Box<str>,
    pub(super) local: Box<str>,
}

impl Name {
    pub(super) fn is(&self, namespace: &str, local: &str) -> bool {
        self.namespace.as_ref() == namespace && self.local.as_ref() == local
    }

    pub(super) fn is_inline(&self, local: &str) -> bool {
        matches!(self.namespace.as_ref(), IX_10_NS | IX_11_NS) && self.local.as_ref() == local
    }
}

#[derive(Debug)]
pub(super) struct Attribute {
    pub(super) name: Name,
    value: Box<str>,
    qname: Option<Name>,
}

#[derive(Debug)]
enum Content {
    Text(Box<str>),
    Child(usize),
}

#[derive(Debug)]
pub(super) struct Node {
    pub(super) name: Name,
    pub(super) attributes: Box<[Attribute]>,
    content: Vec<Content>,
    pub(super) qname_text: Option<Name>,
    pub(super) parent: Option<usize>,
    pub(super) start: u64,
    pub(super) end: u64,
}

impl Node {
    pub(super) fn location(&self, document: SourceDocumentId) -> InstanceLocation {
        InstanceLocation::new(document, self.start)
    }

    pub(super) fn attribute(&self, namespace: &str, local: &str) -> Option<&str> {
        self.attributes
            .iter()
            .find(|attribute| attribute.name.is(namespace, local))
            .map(|attribute| attribute.value.as_ref())
    }

    pub(super) fn qname_attribute(&self, local: &str) -> Option<&Name> {
        self.attributes
            .iter()
            .find(|attribute| attribute.name.is("", local))
            .and_then(|attribute| attribute.qname.as_ref())
    }

    pub(super) fn child_indices(&self) -> impl Iterator<Item = usize> + '_ {
        self.content.iter().filter_map(|content| match content {
            Content::Child(index) => Some(*index),
            Content::Text(_) => None,
        })
    }

    pub(super) fn has_non_whitespace_text(&self) -> bool {
        self.content.iter().any(|content| match content {
            Content::Text(text) => !trim_xml_whitespace(text).is_empty(),
            Content::Child(_) => false,
        })
    }
}

pub(super) struct XmlArena {
    nodes: Vec<Node>,
    pub(super) root: usize,
}

impl XmlArena {
    pub(super) fn parse(
        document: SourceDocumentId,
        bytes: &[u8],
    ) -> Result<Self, InstanceParseError> {
        preflight(document, bytes)?;
        let mut reader = NsReader::from_reader(bytes);
        reader.config_mut().check_end_names = true;
        let mut buffer = Vec::new();
        let mut builder = ArenaBuilder::new(document);
        let mut events = 0usize;

        loop {
            charge_event(document, reader.buffer_position(), &mut events)?;
            let start = reader.buffer_position();
            let event = reader.read_event_into(&mut buffer).map_err(|_| {
                InstanceParseError::MalformedXml {
                    location: location(document, reader.error_position()),
                }
            })?;
            let end = reader.buffer_position();
            let empty = matches!(&event, Event::Empty(_));
            match event {
                Event::Start(element) | Event::Empty(element) => {
                    builder.push_element(&reader, &element, start, end, empty)?;
                }
                Event::End(_) => builder.close_element(&reader, start, end)?,
                Event::Text(text) => {
                    let decoded = text
                        .decode()
                        .map_err(|_| InstanceParseError::MalformedXml {
                            location: location(document, start),
                        })?;
                    builder.push_text(decoded.into_owned(), start)?;
                }
                Event::CData(text) => {
                    if !builder.has_open_element() {
                        return Err(InstanceParseError::MalformedXml {
                            location: location(document, start),
                        });
                    }
                    let decoded = text
                        .decode()
                        .map_err(|_| InstanceParseError::MalformedXml {
                            location: location(document, start),
                        })?;
                    builder.push_text(decoded.into_owned(), start)?;
                }
                Event::DocType(_) => {
                    return Err(InstanceParseError::Unsupported {
                        location: location(document, start),
                        feature: UnsupportedInstanceFeature::Doctype,
                    });
                }
                Event::Eof => break,
                Event::GeneralRef(reference) => {
                    if !builder.has_open_element() {
                        return Err(InstanceParseError::MalformedXml {
                            location: location(document, start),
                        });
                    }
                    let text = resolve_reference(&reference, document, start)?;
                    builder.push_text(text, start)?;
                }
                Event::Decl(_) | Event::PI(_) | Event::Comment(_) => {}
            }
            buffer.clear();
        }
        builder.finish(reader.buffer_position())
    }

    pub(super) fn node(&self, index: usize) -> &Node {
        &self.nodes[index]
    }

    pub(super) fn child_nodes(&self, index: usize) -> impl Iterator<Item = (usize, &Node)> {
        self.node(index)
            .child_indices()
            .map(|child| (child, self.node(child)))
    }

    pub(super) fn descendants(&self, root: usize) -> Descendants<'_> {
        Descendants {
            arena: self,
            stack: vec![root],
        }
    }

    pub(super) fn text(&self, index: usize) -> String {
        let mut output = String::new();
        self.push_text(index, &mut output);
        output
    }

    fn push_text(&self, index: usize, output: &mut String) {
        for content in &self.node(index).content {
            match content {
                Content::Text(text) => output.push_str(text),
                Content::Child(child) if self.node(*child).name.is_inline("exclude") => {}
                Content::Child(child) => self.push_text(*child, output),
            }
        }
    }

    pub(super) fn has_valid_inline_resources_parent(&self, index: usize) -> bool {
        self.node(index)
            .parent
            .and_then(|resources| {
                self.node(resources)
                    .name
                    .is_inline("resources")
                    .then_some(resources)
            })
            .and_then(|resources| self.node(resources).parent)
            .is_some_and(|header| self.node(header).name.is_inline("header"))
    }

    pub(super) fn has_inline_fact_ancestor(&self, mut index: usize) -> bool {
        while let Some(parent) = self.node(index).parent {
            let name = &self.node(parent).name;
            if name.is_inline("nonFraction")
                || name.is_inline("nonNumeric")
                || name.is_inline("fraction")
                || name.is_inline("tuple")
            {
                return true;
            }
            index = parent;
        }
        false
    }

    pub(super) fn has_inline_metadata_ancestor(&self, mut index: usize) -> bool {
        while let Some(parent) = self.node(index).parent {
            let name = &self.node(parent).name;
            if name.is_inline("resources") || name.is_inline("references") {
                return true;
            }
            index = parent;
        }
        false
    }

    pub(super) fn inherited_attribute(
        &self,
        mut index: usize,
        namespace: &str,
        local: &str,
    ) -> Option<&str> {
        loop {
            let node = self.node(index);
            if let Some(value) = node.attribute(namespace, local) {
                return Some(value);
            }
            index = node.parent?;
        }
    }
}

pub(super) struct Descendants<'a> {
    arena: &'a XmlArena,
    stack: Vec<usize>,
}

impl<'a> Iterator for Descendants<'a> {
    type Item = (usize, &'a Node);

    fn next(&mut self) -> Option<Self::Item> {
        let index = self.stack.pop()?;
        let node = self.arena.node(index);
        let children = node.child_indices().collect::<Vec<_>>();
        self.stack.extend(children.into_iter().rev());
        Some((index, node))
    }
}
