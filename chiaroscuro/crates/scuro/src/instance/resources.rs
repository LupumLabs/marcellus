use std::collections::BTreeMap;
use std::str::FromStr;

use crate::{
    CivilDate, ConceptId, DimensionAspect, DimensionId, FactPeriod, FactTime, KnowledgeTime,
    MeasureId, ReportedDimensions, ReportedEntityId, SourceDocumentId, TypedDimensionValue,
    UnitExpr,
};

use super::xml::{Node, XmlArena};
use super::{
    InstanceParseError, InstanceParser, InstanceResource, UnsupportedInstanceFeature, XBRLDI_NS,
    XBRLI_NS, XSI_NS, collapse_xml_whitespace, ensure_attributes, limit, required_id,
    trim_xml_whitespace, xml_bool,
};

pub(super) struct Context {
    pub(super) entity: ReportedEntityId,
    pub(super) period: FactPeriod,
    pub(super) dimensions: ReportedDimensions,
}

pub(super) type Contexts = BTreeMap<Box<str>, Context>;
pub(super) type Units = BTreeMap<Box<str>, UnitExpr>;

pub(super) fn parse_resources(
    arena: &XmlArena,
    document: SourceDocumentId,
    inline: bool,
) -> Result<(Contexts, Units), InstanceParseError> {
    let mut contexts = BTreeMap::new();
    let mut units = BTreeMap::new();
    for (index, node) in arena.descendants(arena.root) {
        if node.name.is(XBRLI_NS, "context") {
            if (inline && !arena.has_valid_inline_resources_parent(index))
                || (!inline && node.parent != Some(arena.root))
            {
                return Err(InstanceParseError::InvalidStructure {
                    location: node.location(document),
                });
            }
            if contexts.len() == InstanceParser::MAX_CONTEXTS {
                return Err(limit(
                    document,
                    node.start,
                    InstanceResource::Contexts,
                    InstanceParser::MAX_CONTEXTS,
                ));
            }
            let id = required_id(node, document)?;
            let context = parse_context(arena, index, document)?;
            if contexts.insert(id.clone(), context).is_some() {
                return Err(InstanceParseError::DuplicateContext { id });
            }
        } else if node.name.is(XBRLI_NS, "unit") {
            if (inline && !arena.has_valid_inline_resources_parent(index))
                || (!inline && node.parent != Some(arena.root))
            {
                return Err(InstanceParseError::InvalidStructure {
                    location: node.location(document),
                });
            }
            if units.len() == InstanceParser::MAX_UNITS {
                return Err(limit(
                    document,
                    node.start,
                    InstanceResource::Units,
                    InstanceParser::MAX_UNITS,
                ));
            }
            let id = required_id(node, document)?;
            let unit = parse_unit(arena, index, document)?;
            if units.insert(id.clone(), unit).is_some() {
                return Err(InstanceParseError::DuplicateUnit { id });
            }
        }
    }
    Ok((contexts, units))
}

fn parse_context(
    arena: &XmlArena,
    index: usize,
    document: SourceDocumentId,
) -> Result<Context, InstanceParseError> {
    let node = arena.node(index);
    ensure_attributes(node, document, &[("", "id")])?;
    if node.has_non_whitespace_text() {
        return Err(InstanceParseError::InvalidContext {
            location: node.location(document),
        });
    }
    let context_children = arena.child_nodes(index).collect::<Vec<_>>();
    let (entity_index, period_index, scenario_index) = match context_children.as_slice() {
        [(entity, entity_node), (period, period_node)]
            if entity_node.name.is(XBRLI_NS, "entity")
                && period_node.name.is(XBRLI_NS, "period") =>
        {
            (*entity, *period, None)
        }
        [
            (entity, entity_node),
            (period, period_node),
            (scenario, scenario_node),
        ] if entity_node.name.is(XBRLI_NS, "entity")
            && period_node.name.is(XBRLI_NS, "period")
            && scenario_node.name.is(XBRLI_NS, "scenario") =>
        {
            (*entity, *period, Some(*scenario))
        }
        _ => {
            return Err(InstanceParseError::InvalidContext {
                location: node.location(document),
            });
        }
    };
    let entity_children = arena.child_nodes(entity_index).collect::<Vec<_>>();
    let (identifier_index, segment_index) = match entity_children.as_slice() {
        [(identifier, identifier_node)] if identifier_node.name.is(XBRLI_NS, "identifier") => {
            (*identifier, None)
        }
        [(identifier, identifier_node), (segment, segment_node)]
            if identifier_node.name.is(XBRLI_NS, "identifier")
                && segment_node.name.is(XBRLI_NS, "segment") =>
        {
            (*identifier, Some(*segment))
        }
        _ => {
            return Err(InstanceParseError::InvalidContext {
                location: arena.node(entity_index).location(document),
            });
        }
    };
    let identifier = arena.node(identifier_index);
    let entity_node = arena.node(entity_index);
    ensure_attributes(entity_node, document, &[])?;
    ensure_attributes(identifier, document, &[("", "scheme")])?;
    if entity_node.has_non_whitespace_text() || identifier.child_indices().next().is_some() {
        return Err(InstanceParseError::InvalidContext {
            location: identifier.location(document),
        });
    }
    let scheme = identifier
        .attribute("", "scheme")
        .ok_or(InstanceParseError::InvalidContext {
            location: identifier.location(document),
        })?;
    let scheme = collapse_xml_whitespace(scheme);
    let identifier_text = arena.text(identifier_index);
    let entity = ReportedEntityId::new(&scheme, &identifier_text).map_err(|_| {
        InstanceParseError::InvalidContext {
            location: identifier.location(document),
        }
    })?;
    let period = parse_period(arena, period_index, document)?;
    let mut aspects = Vec::new();
    if let Some(segment) = segment_index {
        parse_dimensions(arena, segment, document, &mut aspects)?;
    }
    if let Some(scenario) = scenario_index {
        parse_dimensions(arena, scenario, document, &mut aspects)?;
    }
    let dimensions = ReportedDimensions::try_from_aspects(aspects).map_err(|_| {
        InstanceParseError::InvalidContext {
            location: node.location(document),
        }
    })?;
    Ok(Context {
        entity,
        period,
        dimensions,
    })
}

fn parse_dimensions(
    arena: &XmlArena,
    container: usize,
    document: SourceDocumentId,
    aspects: &mut Vec<DimensionAspect>,
) -> Result<(), InstanceParseError> {
    let container_node = arena.node(container);
    ensure_attributes(container_node, document, &[])?;
    if container_node.has_non_whitespace_text() {
        return Err(InstanceParseError::InvalidContext {
            location: container_node.location(document),
        });
    }
    for (index, node) in arena.child_nodes(container) {
        ensure_attributes(node, document, &[("", "dimension")])?;
        let dimension =
            node.qname_attribute("dimension")
                .ok_or(InstanceParseError::InvalidQName {
                    location: node.location(document),
                })?;
        let dimension = DimensionId::new(&dimension.namespace, &dimension.local).map_err(|_| {
            InstanceParseError::InvalidContext {
                location: node.location(document),
            }
        })?;
        if node.name.is(XBRLDI_NS, "explicitMember") {
            if node.child_indices().next().is_some() {
                return Err(InstanceParseError::InvalidContext {
                    location: node.location(document),
                });
            }
            let member = node
                .qname_text
                .as_ref()
                .ok_or(InstanceParseError::InvalidQName {
                    location: node.location(document),
                })?;
            let member = ConceptId::new(&member.namespace, &member.local).map_err(|_| {
                InstanceParseError::InvalidContext {
                    location: node.location(document),
                }
            })?;
            aspects.push(DimensionAspect::explicit(dimension, member));
        } else if node.name.is(XBRLDI_NS, "typedMember") {
            if node.has_non_whitespace_text() {
                return Err(InstanceParseError::InvalidContext {
                    location: node.location(document),
                });
            }
            let children = node.child_indices().collect::<Vec<_>>();
            let [domain] = children.as_slice() else {
                return Err(InstanceParseError::Unsupported {
                    location: node.location(document),
                    feature: UnsupportedInstanceFeature::ComplexTypedDimension,
                });
            };
            let domain_node = arena.node(*domain);
            ensure_attributes(domain_node, document, &[(XSI_NS, "nil")])?;
            if domain_node.child_indices().next().is_some() {
                return Err(InstanceParseError::Unsupported {
                    location: domain_node.location(document),
                    feature: UnsupportedInstanceFeature::ComplexTypedDimension,
                });
            }
            let value = if xml_bool(
                domain_node.attribute(XSI_NS, "nil"),
                false,
                domain_node.location(document),
            )? {
                if domain_node.has_non_whitespace_text() {
                    return Err(InstanceParseError::InvalidContext {
                        location: domain_node.location(document),
                    });
                }
                TypedDimensionValue::nil()
            } else {
                TypedDimensionValue::new(&arena.text(*domain)).map_err(|_| {
                    InstanceParseError::InvalidContext {
                        location: domain_node.location(document),
                    }
                })?
            };
            let domain = ConceptId::new(&domain_node.name.namespace, &domain_node.name.local)
                .map_err(|_| InstanceParseError::InvalidContext {
                    location: domain_node.location(document),
                })?;
            aspects.push(DimensionAspect::typed(dimension, domain, value));
        } else {
            return Err(InstanceParseError::Unsupported {
                location: node.location(document),
                feature: UnsupportedInstanceFeature::NonDimensionalContextContent,
            });
        }
        if aspects.len() > ReportedDimensions::MAX_DIMENSIONS {
            return Err(InstanceParseError::InvalidContext {
                location: node.location(document),
            });
        }
        let _ = index;
    }
    Ok(())
}

fn parse_period(
    arena: &XmlArena,
    index: usize,
    document: SourceDocumentId,
) -> Result<FactPeriod, InstanceParseError> {
    let children = arena.child_nodes(index).collect::<Vec<_>>();
    let period_node = arena.node(index);
    ensure_attributes(period_node, document, &[])?;
    if period_node.has_non_whitespace_text() {
        return Err(InstanceParseError::InvalidContext {
            location: period_node.location(document),
        });
    }
    match children.as_slice() {
        [(instant, node)] if node.name.is(XBRLI_NS, "instant") => {
            parse_end_time(arena, *instant, document).map(FactPeriod::instant)
        }
        [(forever, node)] if node.name.is(XBRLI_NS, "forever") => {
            ensure_attributes(node, document, &[])?;
            if node.child_indices().next().is_some() {
                return Err(InstanceParseError::InvalidContext {
                    location: node.location(document),
                });
            }
            if !trim_xml_whitespace(&arena.text(*forever)).is_empty() {
                return Err(InstanceParseError::InvalidContext {
                    location: node.location(document),
                });
            }
            Ok(FactPeriod::forever())
        }
        [(start, start_node), (end, end_node)]
            if start_node.name.is(XBRLI_NS, "startDate")
                && end_node.name.is(XBRLI_NS, "endDate") =>
        {
            let start = parse_start_time(arena, *start, document)?;
            let end = parse_end_time(arena, *end, document)?;
            FactPeriod::duration(start, end).map_err(|_| InstanceParseError::InvalidContext {
                location: arena.node(index).location(document),
            })
        }
        _ => Err(InstanceParseError::InvalidContext {
            location: arena.node(index).location(document),
        }),
    }
}

fn parse_start_time(
    arena: &XmlArena,
    index: usize,
    document: SourceDocumentId,
) -> Result<FactTime, InstanceParseError> {
    parse_time(arena, index, document, false)
}

fn parse_end_time(
    arena: &XmlArena,
    index: usize,
    document: SourceDocumentId,
) -> Result<FactTime, InstanceParseError> {
    parse_time(arena, index, document, true)
}

fn parse_time(
    arena: &XmlArena,
    index: usize,
    document: SourceDocumentId,
    end_or_instant: bool,
) -> Result<FactTime, InstanceParseError> {
    let node = arena.node(index);
    ensure_attributes(node, document, &[])?;
    if node.child_indices().next().is_some() {
        return Err(InstanceParseError::InvalidContext {
            location: node.location(document),
        });
    }
    let text = arena.text(index);
    let value = trim_xml_whitespace(&text);
    if let Ok(date) = CivilDate::from_str(value) {
        return if end_or_instant {
            FactTime::from_xbrl_end_or_instant_date(date)
        } else {
            Ok(FactTime::from_xbrl_start_date(date))
        }
        .map_err(|_| InstanceParseError::InvalidContext {
            location: node.location(document),
        });
    }
    FactTime::from_str(value)
        .ok()
        .or_else(|| {
            KnowledgeTime::from_str(value)
                .ok()
                .and_then(|time| FactTime::from_str(&time.to_string()).ok())
        })
        .ok_or(InstanceParseError::InvalidContext {
            location: node.location(document),
        })
}

fn parse_unit(
    arena: &XmlArena,
    index: usize,
    document: SourceDocumentId,
) -> Result<UnitExpr, InstanceParseError> {
    let children = arena.child_nodes(index).collect::<Vec<_>>();
    let unit_node = arena.node(index);
    ensure_attributes(unit_node, document, &[("", "id")])?;
    if unit_node.has_non_whitespace_text() {
        return Err(InstanceParseError::InvalidUnit {
            location: unit_node.location(document),
        });
    }
    if children
        .iter()
        .all(|(_, node)| node.name.is(XBRLI_NS, "measure"))
        && !children.is_empty()
    {
        let measures = children
            .iter()
            .map(|(_, node)| measure(node, document))
            .collect::<Result<Vec<_>, _>>()?;
        return UnitExpr::try_from_factors(measures, []).map_err(|_| {
            InstanceParseError::InvalidUnit {
                location: arena.node(index).location(document),
            }
        });
    }
    let [(divide, divide_node)] = children.as_slice() else {
        return Err(InstanceParseError::InvalidUnit {
            location: arena.node(index).location(document),
        });
    };
    if !divide_node.name.is(XBRLI_NS, "divide") {
        return Err(InstanceParseError::InvalidUnit {
            location: divide_node.location(document),
        });
    }
    ensure_attributes(divide_node, document, &[])?;
    if divide_node.has_non_whitespace_text() {
        return Err(InstanceParseError::InvalidUnit {
            location: divide_node.location(document),
        });
    }
    let parts = arena.child_nodes(*divide).collect::<Vec<_>>();
    let [(numerator, numerator_node), (denominator, denominator_node)] = parts.as_slice() else {
        return Err(InstanceParseError::InvalidUnit {
            location: divide_node.location(document),
        });
    };
    if !numerator_node.name.is(XBRLI_NS, "unitNumerator")
        || !denominator_node.name.is(XBRLI_NS, "unitDenominator")
    {
        return Err(InstanceParseError::InvalidUnit {
            location: divide_node.location(document),
        });
    }
    for part in [numerator, denominator] {
        let node = arena.node(*part);
        ensure_attributes(node, document, &[])?;
        if node.has_non_whitespace_text() {
            return Err(InstanceParseError::InvalidUnit {
                location: node.location(document),
            });
        }
    }
    let numerators = arena
        .child_nodes(*numerator)
        .map(|(_, node)| measure(node, document))
        .collect::<Result<Vec<_>, _>>()?;
    let denominators = arena
        .child_nodes(*denominator)
        .map(|(_, node)| measure(node, document))
        .collect::<Result<Vec<_>, _>>()?;
    if numerators.is_empty() || denominators.is_empty() {
        return Err(InstanceParseError::InvalidUnit {
            location: divide_node.location(document),
        });
    }
    UnitExpr::try_from_factors(numerators, denominators).map_err(|_| {
        InstanceParseError::InvalidUnit {
            location: arena.node(index).location(document),
        }
    })
}

fn measure(node: &Node, document: SourceDocumentId) -> Result<MeasureId, InstanceParseError> {
    ensure_attributes(node, document, &[])?;
    if !node.name.is(XBRLI_NS, "measure") || node.child_indices().next().is_some() {
        return Err(InstanceParseError::InvalidUnit {
            location: node.location(document),
        });
    }
    let name = node
        .qname_text
        .as_ref()
        .ok_or(InstanceParseError::InvalidQName {
            location: node.location(document),
        })?;
    MeasureId::new(&name.namespace, &name.local).map_err(|_| InstanceParseError::InvalidUnit {
        location: node.location(document),
    })
}
