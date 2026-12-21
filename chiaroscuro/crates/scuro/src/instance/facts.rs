use std::collections::BTreeSet;
use std::mem;

use rust_decimal::Decimal;

use crate::expanded_name::validate_ncname;
use crate::{
    ConceptId, FactCandidate, FactKnowledgeTimes, FactOccurrenceId, LanguageTag,
    NonNumericFactValue, ParsedFactCandidate, RawRecord, ReportedAccuracy, ReportedFactValue,
    ReportedNumber, SemanticFactCollection, SourceDocumentId, SourcePackage,
};

use super::resources::{Contexts, Units};
use super::xml::{Node, XmlArena};
use super::{
    InstanceParseError, InstanceResource, LINK_NS, UnsupportedInstanceFeature, XBRLI_NS, XML_NS,
    XSI_NS, ensure_attributes, limit, trim_xml_whitespace, xml_bool,
};

struct OccurrenceIds {
    explicit: BTreeSet<Box<str>>,
    assigned: BTreeSet<Box<str>>,
}

impl OccurrenceIds {
    fn new(explicit: BTreeSet<Box<str>>) -> Self {
        Self {
            explicit,
            assigned: BTreeSet::new(),
        }
    }

    fn for_fact(
        &mut self,
        node: &Node,
        document: SourceDocumentId,
    ) -> Result<FactOccurrenceId, InstanceParseError> {
        if let Some(id) = node.attribute("", "id").map(trim_xml_whitespace) {
            let occurrence =
                FactOccurrenceId::new(id).map_err(|_| InstanceParseError::InvalidIdentifier {
                    location: node.location(document),
                })?;
            self.assigned.insert(id.into());
            return Ok(occurrence);
        }

        let base = format!("scuro_f_{}_{}", document.manifest_index(), node.start);
        for suffix in 0..=SemanticFactCollection::MAX_FACTS {
            let candidate = if suffix == 0 {
                base.clone()
            } else {
                format!("{base}_{suffix}")
            };
            if !self.explicit.contains(candidate.as_str())
                && self.assigned.insert(candidate.clone().into_boxed_str())
            {
                return FactOccurrenceId::new(&candidate).map_err(|_| {
                    InstanceParseError::InvalidIdentifier {
                        location: node.location(document),
                    }
                });
            }
        }
        Err(limit(
            document,
            node.start,
            InstanceResource::Facts,
            SemanticFactCollection::MAX_FACTS,
        ))
    }
}

fn collect_explicit_fact_ids(
    arena: &XmlArena,
    inline: bool,
    document: SourceDocumentId,
) -> Result<BTreeSet<Box<str>>, InstanceParseError> {
    let mut explicit = BTreeSet::new();
    let nodes: Box<dyn Iterator<Item = &Node>> = if inline {
        Box::new(arena.descendants(arena.root).filter_map(|(_, node)| {
            (node.name.is_inline("nonFraction") || node.name.is_inline("nonNumeric"))
                .then_some(node)
        }))
    } else {
        Box::new(
            arena
                .child_nodes(arena.root)
                .filter_map(|(_, node)| node.attribute("", "contextRef").is_some().then_some(node)),
        )
    };
    for node in nodes {
        let Some(id) = node.attribute("", "id").map(trim_xml_whitespace) else {
            continue;
        };
        FactOccurrenceId::new(id).map_err(|_| InstanceParseError::InvalidIdentifier {
            location: node.location(document),
        })?;
        explicit.insert(id.into());
    }
    Ok(explicit)
}

pub(super) fn parse_candidates(
    package: &SourcePackage,
    document: SourceDocumentId,
    arena: &XmlArena,
    contexts: &Contexts,
    units: &Units,
    knowledge_times: FactKnowledgeTimes,
    inline: bool,
) -> Result<Vec<ParsedFactCandidate>, InstanceParseError> {
    let mut candidates = Vec::new();
    let mut candidate_bytes = 0usize;
    let explicit_ids = collect_explicit_fact_ids(arena, inline, document)?;
    let mut occurrence_ids = OccurrenceIds::new(explicit_ids);
    if inline {
        for (index, node) in arena.descendants(arena.root) {
            if node.name.is_inline("fraction") {
                return Err(InstanceParseError::Unsupported {
                    location: node.location(document),
                    feature: UnsupportedInstanceFeature::Fraction,
                });
            }
            if node.name.is_inline("tuple") {
                return Err(InstanceParseError::Unsupported {
                    location: node.location(document),
                    feature: UnsupportedInstanceFeature::Tuple,
                });
            }
            if node.name.is_inline("continuation") {
                return Err(InstanceParseError::Unsupported {
                    location: node.location(document),
                    feature: UnsupportedInstanceFeature::InlineContinuation,
                });
            }
            if node.name.is_inline("footnote") || node.name.is_inline("relationship") {
                return Err(InstanceParseError::Unsupported {
                    location: node.location(document),
                    feature: UnsupportedInstanceFeature::FootnoteRelationship,
                });
            }
            if node.name.is_inline("nonFraction") || node.name.is_inline("nonNumeric") {
                if arena.has_inline_metadata_ancestor(index) {
                    return Err(InstanceParseError::Unsupported {
                        location: node.location(document),
                        feature: UnsupportedInstanceFeature::MisplacedInlineFact,
                    });
                }
                if arena.has_inline_fact_ancestor(index) {
                    return Err(InstanceParseError::Unsupported {
                        location: node.location(document),
                        feature: UnsupportedInstanceFeature::Tuple,
                    });
                }
                push_fact(
                    package,
                    document,
                    arena,
                    index,
                    node,
                    contexts,
                    units,
                    knowledge_times,
                    true,
                    &mut candidates,
                    &mut candidate_bytes,
                    &mut occurrence_ids,
                )?;
            }
        }
    } else {
        for (index, node) in arena.child_nodes(arena.root) {
            if node.attribute("", "contextRef").is_some() {
                push_fact(
                    package,
                    document,
                    arena,
                    index,
                    node,
                    contexts,
                    units,
                    knowledge_times,
                    false,
                    &mut candidates,
                    &mut candidate_bytes,
                    &mut occurrence_ids,
                )?;
            } else if !node.name.is(XBRLI_NS, "context")
                && !node.name.is(XBRLI_NS, "unit")
                && node.name.namespace.as_ref() != LINK_NS
            {
                return Err(InstanceParseError::Unsupported {
                    location: node.location(document),
                    feature: UnsupportedInstanceFeature::Tuple,
                });
            } else if node.name.is(LINK_NS, "footnoteLink") {
                return Err(InstanceParseError::Unsupported {
                    location: node.location(document),
                    feature: UnsupportedInstanceFeature::FootnoteRelationship,
                });
            }
        }
    }
    Ok(candidates)
}

#[allow(clippy::too_many_arguments)]
fn push_fact(
    package: &SourcePackage,
    document: SourceDocumentId,
    arena: &XmlArena,
    index: usize,
    node: &Node,
    contexts: &Contexts,
    units: &Units,
    knowledge_times: FactKnowledgeTimes,
    inline: bool,
    candidates: &mut Vec<ParsedFactCandidate>,
    candidate_bytes: &mut usize,
    occurrence_ids: &mut OccurrenceIds,
) -> Result<(), InstanceParseError> {
    if candidates.len() == SemanticFactCollection::MAX_FACTS {
        return Err(limit(
            document,
            node.start,
            InstanceResource::Facts,
            SemanticFactCollection::MAX_FACTS,
        ));
    }
    let allowed = if inline {
        INLINE_FACT_ATTRIBUTES
    } else {
        PLAIN_FACT_ATTRIBUTES
    };
    ensure_attributes(node, document, allowed)?;
    if node.attribute("", "continuedAt").is_some() {
        return Err(InstanceParseError::Unsupported {
            location: node.location(document),
            feature: UnsupportedInstanceFeature::InlineContinuation,
        });
    }
    if node.attribute("", "format").is_some() {
        return Err(InstanceParseError::Unsupported {
            location: node.location(document),
            feature: UnsupportedInstanceFeature::InlineTransformation,
        });
    }
    if inline && xml_bool(node.attribute("", "escape"), false, node.location(document))? {
        return Err(InstanceParseError::Unsupported {
            location: node.location(document),
            feature: UnsupportedInstanceFeature::EscapedInlineValue,
        });
    }
    let concept_name = if inline {
        node.qname_attribute("name")
            .ok_or(InstanceParseError::InvalidQName {
                location: node.location(document),
            })?
    } else {
        &node.name
    };
    let concept = ConceptId::new(&concept_name.namespace, &concept_name.local).map_err(|_| {
        InstanceParseError::InvalidFact {
            location: node.location(document),
        }
    })?;
    let context_ref = required_ref(node, "contextRef", document)?;
    let context = contexts
        .get(context_ref)
        .ok_or_else(|| InstanceParseError::UnknownContext {
            location: node.location(document),
            reference: context_ref.into(),
        })?;
    let value = parse_fact_value(arena, index, node, units, document, inline)?;

    let occurrence = occurrence_ids.for_fact(node, document)?;
    let candidate = FactCandidate::new(
        occurrence,
        concept,
        context.entity.clone(),
        context.period,
        context.dimensions.clone(),
        value,
        knowledge_times,
    );
    *candidate_bytes = candidate_bytes
        .checked_add(mem::size_of::<ParsedFactCandidate>())
        .and_then(|bytes| bytes.checked_add(candidate.heap_bytes()))
        .filter(|bytes| *bytes <= SemanticFactCollection::MAX_RETAINED_BYTES)
        .ok_or_else(|| {
            limit(
                document,
                node.start,
                InstanceResource::RetainedBytes,
                SemanticFactCollection::MAX_RETAINED_BYTES,
            )
        })?;
    let raw: RawRecord<FactCandidate> = package
        .raw_record(document, node.start..node.end, candidate)
        .map_err(|_| InstanceParseError::MalformedXml {
            location: node.location(document),
        })?;
    candidates.push(ParsedFactCandidate::from_raw(raw));
    Ok(())
}

fn parse_fact_value(
    arena: &XmlArena,
    index: usize,
    node: &Node,
    units: &Units,
    document: SourceDocumentId,
    inline: bool,
) -> Result<ReportedFactValue, InstanceParseError> {
    let nil = xml_bool(
        node.attribute(XSI_NS, "nil"),
        false,
        node.location(document),
    )?;
    let numeric = if inline {
        node.name.is_inline("nonFraction")
    } else {
        node.attribute("", "unitRef").is_some()
    };
    if numeric {
        parse_numeric_value(arena, index, node, units, document, inline, nil)
    } else {
        parse_non_numeric_value(arena, index, node, document, inline, nil)
    }
}

fn parse_numeric_value(
    arena: &XmlArena,
    index: usize,
    node: &Node,
    units: &Units,
    document: SourceDocumentId,
    inline: bool,
    nil: bool,
) -> Result<ReportedFactValue, InstanceParseError> {
    if !inline && node.child_indices().next().is_some() {
        return Err(InstanceParseError::Unsupported {
            location: node.location(document),
            feature: UnsupportedInstanceFeature::NestedFactMarkup,
        });
    }
    if !inline && (node.attribute("", "scale").is_some() || node.attribute("", "sign").is_some()) {
        return Err(InstanceParseError::InvalidFact {
            location: node.location(document),
        });
    }
    let unit_ref = required_ref(node, "unitRef", document)?;
    let unit = units
        .get(unit_ref)
        .ok_or_else(|| InstanceParseError::UnknownUnit {
            location: node.location(document),
            reference: unit_ref.into(),
        })?;
    let (accuracy, scale, negative) = parse_numeric_metadata(node, document)?;
    let value = if nil {
        ensure_empty_fact(arena, index, document)?;
        None
    } else {
        let accuracy = accuracy.ok_or(InstanceParseError::InvalidFact {
            location: node.location(document),
        })?;
        let text = arena.text(index);
        let mut number = Decimal::from_str_exact(trim_xml_whitespace(&text)).map_err(|_| {
            InstanceParseError::InvalidFact {
                location: node.location(document),
            }
        })?;
        if let Some(scale) = scale {
            number = checked_scale(number, scale).ok_or(InstanceParseError::InvalidFact {
                location: node.location(document),
            })?;
        }
        if negative {
            if number < Decimal::ZERO {
                return Err(InstanceParseError::InvalidFact {
                    location: node.location(document),
                });
            }
            number = -number;
        }
        Some(ReportedNumber::new(number, accuracy))
    };
    Ok(ReportedFactValue::numeric(unit.clone(), value))
}

fn parse_non_numeric_value(
    arena: &XmlArena,
    index: usize,
    node: &Node,
    document: SourceDocumentId,
    inline: bool,
    nil: bool,
) -> Result<ReportedFactValue, InstanceParseError> {
    if node.attribute("", "unitRef").is_some()
        || node.attribute("", "decimals").is_some()
        || node.attribute("", "precision").is_some()
        || node.attribute("", "scale").is_some()
        || node.attribute("", "sign").is_some()
    {
        return Err(InstanceParseError::InvalidFact {
            location: node.location(document),
        });
    }
    let language = arena
        .inherited_attribute(index, XML_NS, "lang")
        .filter(|value| !trim_xml_whitespace(value).is_empty())
        .map(LanguageTag::new)
        .transpose()
        .map_err(|_| InstanceParseError::InvalidFact {
            location: node.location(document),
        })?;
    let value = if nil {
        ensure_empty_fact(arena, index, document)?;
        None
    } else {
        if !inline && node.child_indices().next().is_some() {
            return Err(InstanceParseError::Unsupported {
                location: node.location(document),
                feature: UnsupportedInstanceFeature::NestedFactMarkup,
            });
        }
        Some(NonNumericFactValue::new(&arena.text(index)).map_err(|_| {
            InstanceParseError::InvalidFact {
                location: node.location(document),
            }
        })?)
    };
    Ok(ReportedFactValue::non_numeric(language, value))
}

const PLAIN_FACT_ATTRIBUTES: &[(&str, &str)] = &[
    ("", "id"),
    ("", "contextRef"),
    ("", "unitRef"),
    ("", "decimals"),
    ("", "precision"),
    (XSI_NS, "nil"),
    (XML_NS, "lang"),
];

const INLINE_FACT_ATTRIBUTES: &[(&str, &str)] = &[
    ("", "id"),
    ("", "name"),
    ("", "contextRef"),
    ("", "unitRef"),
    ("", "decimals"),
    ("", "precision"),
    ("", "scale"),
    ("", "sign"),
    ("", "format"),
    ("", "continuedAt"),
    ("", "escape"),
    (XSI_NS, "nil"),
    (XML_NS, "lang"),
];

fn required_ref<'a>(
    node: &'a Node,
    local: &str,
    document: SourceDocumentId,
) -> Result<&'a str, InstanceParseError> {
    let value = node.attribute("", local).map(trim_xml_whitespace).ok_or(
        InstanceParseError::InvalidIdentifier {
            location: node.location(document),
        },
    )?;
    validate_ncname(value).map_err(|_| InstanceParseError::InvalidIdentifier {
        location: node.location(document),
    })?;
    if value.len() > FactOccurrenceId::MAX_BYTES {
        return Err(InstanceParseError::InvalidIdentifier {
            location: node.location(document),
        });
    }
    Ok(value)
}

fn parse_numeric_metadata(
    node: &Node,
    document: SourceDocumentId,
) -> Result<(Option<ReportedAccuracy>, Option<i32>, bool), InstanceParseError> {
    let accuracy = match (
        node.attribute("", "decimals"),
        node.attribute("", "precision"),
    ) {
        (None, None) => None,
        (Some(value), None) => Some(
            ReportedAccuracy::from_xbrl_decimals(trim_xml_whitespace(value)).map_err(|_| {
                InstanceParseError::InvalidFact {
                    location: node.location(document),
                }
            })?,
        ),
        (None, Some(value)) => Some(
            ReportedAccuracy::from_xbrl_precision(trim_xml_whitespace(value)).map_err(|_| {
                InstanceParseError::InvalidFact {
                    location: node.location(document),
                }
            })?,
        ),
        _ => {
            return Err(InstanceParseError::InvalidFact {
                location: node.location(document),
            });
        }
    };
    let scale = node
        .attribute("", "scale")
        .map(trim_xml_whitespace)
        .map(str::parse::<i32>)
        .transpose()
        .map_err(|_| InstanceParseError::InvalidFact {
            location: node.location(document),
        })?;
    let negative = match node.attribute("", "sign").map(trim_xml_whitespace) {
        None => false,
        Some("-") => true,
        Some(_) => {
            return Err(InstanceParseError::InvalidFact {
                location: node.location(document),
            });
        }
    };
    Ok((accuracy, scale, negative))
}

fn checked_scale(value: Decimal, scale: i32) -> Option<Decimal> {
    const MAX_NONZERO_SCALE_STEPS: u32 = 57;
    if value.is_zero() {
        return Some(value);
    }
    let magnitude = scale.unsigned_abs();
    if magnitude > MAX_NONZERO_SCALE_STEPS {
        return None;
    }
    let mut scaled = value;
    for _ in 0..magnitude {
        let previous = scaled;
        scaled = if scale >= 0 {
            let next = previous.checked_mul(Decimal::TEN)?;
            if next.checked_div(Decimal::TEN) != Some(previous) {
                return None;
            }
            next
        } else {
            let next = previous.checked_div(Decimal::TEN)?;
            if next.checked_mul(Decimal::TEN) != Some(previous) {
                return None;
            }
            next
        };
    }
    Some(scaled)
}

fn ensure_empty_fact(
    arena: &XmlArena,
    index: usize,
    document: SourceDocumentId,
) -> Result<(), InstanceParseError> {
    if trim_xml_whitespace(&arena.text(index)).is_empty()
        && arena.node(index).child_indices().next().is_none()
    {
        Ok(())
    } else {
        Err(InstanceParseError::InvalidFact {
            location: arena.node(index).location(document),
        })
    }
}
