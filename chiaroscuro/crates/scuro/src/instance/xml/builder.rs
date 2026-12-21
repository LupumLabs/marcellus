use std::mem;

use quick_xml::events::BytesStart;
use quick_xml::reader::NsReader;

use super::admission::{charge_retained, decoded_attributes, resolve_qname, resolved_element_name};
use super::{Attribute, Content, Name, Node, XmlArena};
use crate::SourceDocumentId;
use crate::instance::{
    InstanceParseError, InstanceParser, InstanceResource, UnsupportedInstanceFeature, XBRLDI_NS,
    XBRLI_NS, XML_NS, XSI_NS, limit, location, trim_xml_whitespace,
};

pub(super) struct ArenaBuilder {
    document: SourceDocumentId,
    nodes: Vec<Node>,
    stack: Vec<usize>,
    root: Option<usize>,
    retained: usize,
}

impl ArenaBuilder {
    pub(super) fn new(document: SourceDocumentId) -> Self {
        Self {
            document,
            nodes: Vec::new(),
            stack: Vec::with_capacity(InstanceParser::MAX_XML_DEPTH),
            root: None,
            retained: 0,
        }
    }

    pub(super) fn has_open_element(&self) -> bool {
        !self.stack.is_empty()
    }

    pub(super) fn push_element(
        &mut self,
        reader: &NsReader<&[u8]>,
        element: &BytesStart<'_>,
        start: u64,
        end: u64,
        empty: bool,
    ) -> Result<(), InstanceParseError> {
        if self.stack.len() == InstanceParser::MAX_XML_DEPTH {
            return Err(limit(
                self.document,
                start,
                InstanceResource::XmlDepth,
                InstanceParser::MAX_XML_DEPTH,
            ));
        }
        if self.nodes.len() == InstanceParser::MAX_ELEMENTS {
            return Err(limit(
                self.document,
                start,
                InstanceResource::Elements,
                InstanceParser::MAX_ELEMENTS,
            ));
        }
        let name = resolved_element_name(reader, element, self.document, start)?;
        let attributes = decoded_attributes(reader, element, &name, self.document, start)?;
        if attributes
            .iter()
            .any(|attribute| attribute.name.is(XML_NS, "base"))
        {
            return Err(InstanceParseError::Unsupported {
                location: location(self.document, start),
                feature: UnsupportedInstanceFeature::XmlBase,
            });
        }
        if attributes
            .iter()
            .any(|attribute| attribute.name.is(XSI_NS, "type"))
        {
            return Err(InstanceParseError::Unsupported {
                location: location(self.document, start),
                feature: UnsupportedInstanceFeature::DynamicInstanceType,
            });
        }
        let retained = retained_node_bytes(&name, &attributes);
        charge_retained(self.document, start, &mut self.retained, retained)?;
        let index = self.nodes.len();
        let parent = self.stack.last().copied();
        self.nodes.push(Node {
            name,
            attributes: attributes.into_boxed_slice(),
            content: Vec::new(),
            qname_text: None,
            parent,
            start,
            end: if empty { end } else { 0 },
        });
        if let Some(parent) = parent {
            charge_retained(
                self.document,
                start,
                &mut self.retained,
                2 * mem::size_of::<Content>(),
            )?;
            self.nodes[parent].content.push(Content::Child(index));
        } else if self.root.replace(index).is_some() {
            return Err(InstanceParseError::MalformedXml {
                location: location(self.document, start),
            });
        }
        if !empty {
            self.stack.push(index);
        }
        Ok(())
    }

    pub(super) fn close_element(
        &mut self,
        reader: &NsReader<&[u8]>,
        start: u64,
        end: u64,
    ) -> Result<(), InstanceParseError> {
        let Some(index) = self.stack.last().copied() else {
            return Err(InstanceParseError::MalformedXml {
                location: location(self.document, start),
            });
        };
        if self.nodes[index].name.is(XBRLI_NS, "measure")
            || self.nodes[index].name.is(XBRLDI_NS, "explicitMember")
        {
            let mut text = String::new();
            for content in &self.nodes[index].content {
                if let Content::Text(part) = content {
                    text.push_str(part);
                }
            }
            let name = resolve_qname(
                reader,
                trim_xml_whitespace(&text),
                self.document,
                self.nodes[index].start,
            )?;
            charge_retained(
                self.document,
                self.nodes[index].start,
                &mut self.retained,
                name.namespace.len() + name.local.len(),
            )?;
            self.nodes[index].qname_text = Some(name);
        }
        self.nodes[index].end = end;
        self.stack.pop();
        Ok(())
    }

    pub(super) fn push_text(&mut self, text: String, start: u64) -> Result<(), InstanceParseError> {
        let Some(index) = self.stack.last().copied() else {
            return if trim_xml_whitespace(&text).is_empty() {
                Ok(())
            } else {
                Err(InstanceParseError::MalformedXml {
                    location: location(self.document, start),
                })
            };
        };
        if text.is_empty() {
            return Ok(());
        }
        charge_retained(self.document, start, &mut self.retained, text.len())?;
        charge_retained(
            self.document,
            start,
            &mut self.retained,
            2 * mem::size_of::<Content>(),
        )?;
        self.nodes[index]
            .content
            .push(Content::Text(text.into_boxed_str()));
        Ok(())
    }

    pub(super) fn finish(self, offset: u64) -> Result<XmlArena, InstanceParseError> {
        if !self.stack.is_empty() {
            return Err(InstanceParseError::MalformedXml {
                location: location(self.document, offset),
            });
        }
        let root = self.root.ok_or(InstanceParseError::MalformedXml {
            location: location(self.document, 0),
        })?;
        Ok(XmlArena {
            nodes: self.nodes,
            root,
        })
    }
}

fn retained_node_bytes(name: &Name, attributes: &[Attribute]) -> usize {
    2 * mem::size_of::<Node>()
        + name.namespace.len()
        + name.local.len()
        + attributes
            .iter()
            .map(|attribute| {
                2 * mem::size_of::<Attribute>()
                    + attribute.name.namespace.len()
                    + attribute.name.local.len()
                    + attribute.value.len()
                    + attribute
                        .qname
                        .as_ref()
                        .map_or(0, |name| name.namespace.len() + name.local.len())
            })
            .sum::<usize>()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{SourceDocument, SourcePackage, SourcePackagePath};
    use quick_xml::events::Event;

    #[test]
    fn resolved_qname_payload_is_inside_the_arena_budget() {
        let xml = r#"<xbrli:measure xmlns:xbrli="http://www.xbrl.org/2003/instance">xbrli:pure</xbrli:measure>"#;
        let package = SourcePackage::new(
            SourceDocument::package(
                SourcePackagePath::new("report.xml").unwrap(),
                xml.as_bytes().into(),
            )
            .unwrap(),
            [],
        )
        .unwrap();
        let document = package.entry_point();
        let mut reader = NsReader::from_reader(xml.as_bytes());
        let mut buffer = Vec::new();
        let mut builder = ArenaBuilder::new(document);

        let start = reader.buffer_position();
        let Event::Start(element) = reader.read_event_into(&mut buffer).unwrap() else {
            panic!("fixture must begin with measure");
        };
        let end = reader.buffer_position();
        builder
            .push_element(&reader, &element, start, end, false)
            .unwrap();
        buffer.clear();

        let start = reader.buffer_position();
        let Event::Text(text) = reader.read_event_into(&mut buffer).unwrap() else {
            panic!("fixture must contain QName text");
        };
        builder
            .push_text(text.decode().unwrap().into_owned(), start)
            .unwrap();
        buffer.clear();

        let qname_bytes = XBRLI_NS.len() + "pure".len();
        builder.retained = InstanceParser::MAX_RETAINED_BYTES - qname_bytes + 1;
        let start = reader.buffer_position();
        let Event::End(_) = reader.read_event_into(&mut buffer).unwrap() else {
            panic!("fixture must end measure");
        };
        let end = reader.buffer_position();

        assert!(matches!(
            builder.close_element(&reader, start, end),
            Err(InstanceParseError::ResourceLimit {
                resource: InstanceResource::RetainedBytes,
                ..
            })
        ));
    }
}
