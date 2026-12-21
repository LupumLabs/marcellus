use std::mem;
use std::str::FromStr;

use rust_decimal::Decimal;

use super::lexical::{OwnedAttribute, attribute, trim_xml_whitespace, xml_bool};
use super::references::resolve_reference;
use super::{DocumentParseState, ElementContext};
use crate::dts::raw::{LocatorTarget, NameKey, RawArc, RawExtendedLink};
use crate::dts::{
    DEFAULT_LINK_ROLE, DtsLocation, DtsResolver, DtsResolverError, XBRL_DIMENSIONS_NS,
    XBRL_LINK_NS, XLINK_NS, charge_raw_bytes, location_for_span,
};
use crate::expanded_name::validate_nmtoken;
use crate::relationship::{
    ArcAttributeName, ArcEquivalenceAttribute, ArcEquivalenceAttributes, ArcUse, ArcroleUri,
    LinkRoleUri, RelationshipOrder, RelationshipPriority,
};
use crate::{ConceptId, SourceSpan};

pub(super) fn parse_linkbase_event(
    state: &mut DocumentParseState<'_>,
    name: &NameKey,
    attributes: &[OwnedAttribute],
    source: SourceSpan,
) -> Result<(), DtsResolverError> {
    let location = location_for_span(source);
    let xlink_type = attribute(attributes, XLINK_NS, "type").map(trim_xml_whitespace);
    let arcrole = attribute(attributes, XLINK_NS, "arcrole").map(trim_xml_whitespace);
    let direct_link_child = state
        .open_link
        .as_ref()
        .is_some_and(|(link_depth, _)| state.depth == link_depth + 1);
    if xlink_type == Some("arc")
        && arcrole.is_some_and(is_dimensional_arcrole)
        && (!name.is(XBRL_LINK_NS, "definitionArc") || !direct_link_child)
    {
        return Err(DtsResolverError::InvalidDimensionalRelationship { location });
    }
    if name.is(XBRL_LINK_NS, "definitionLink") {
        let permitted_parent = state.contexts.as_slice() == [ElementContext::Linkbase]
            || state.contexts.as_slice()
                == [
                    ElementContext::Schema,
                    ElementContext::Annotation,
                    ElementContext::Appinfo,
                    ElementContext::Linkbase,
                ];
        if !permitted_parent || state.open_link.is_some() || xlink_type != Some("extended") {
            return Err(DtsResolverError::InvalidDimensionalRelationship { location });
        }
        let role = LinkRoleUri::new(
            attribute(attributes, XLINK_NS, "role").map_or(DEFAULT_LINK_ROLE, trim_xml_whitespace),
        )
        .map_err(|_| DtsResolverError::InvalidDimensionalRelationship { location })?;
        charge_raw_bytes(
            &mut state.parsed.retained_bytes,
            mem::size_of::<RawExtendedLink>() + role.as_str().len(),
            state.retained_byte_limit,
        )?;
        state.open_link = Some((state.depth, RawExtendedLink::new(role)));
        return Ok(());
    }

    if name.is(XBRL_LINK_NS, "loc") {
        if state.open_link.is_some() && !direct_link_child {
            return Err(DtsResolverError::InvalidDimensionalRelationship { location });
        }
        return parse_link_locator(state, attributes, source);
    }
    if !name.is(XBRL_LINK_NS, "definitionArc") {
        return Ok(());
    }
    if state.open_link.is_none() {
        return Ok(());
    }
    if !direct_link_child {
        return Err(DtsResolverError::InvalidDimensionalRelationship { location });
    }
    parse_dimensional_arc(state, attributes, source)
}

fn is_dimensional_arcrole(value: &str) -> bool {
    matches!(
        value,
        ArcroleUri::DIMENSION_ALL
            | ArcroleUri::DIMENSION_NOT_ALL
            | ArcroleUri::HYPERCUBE_DIMENSION
            | ArcroleUri::DIMENSION_DOMAIN
            | ArcroleUri::DOMAIN_MEMBER
            | ArcroleUri::DIMENSION_DEFAULT
    )
}

fn parse_link_locator(
    state: &mut DocumentParseState<'_>,
    attributes: &[OwnedAttribute],
    source: SourceSpan,
) -> Result<(), DtsResolverError> {
    let location = location_for_span(source);
    if state.open_link.is_none() {
        return Ok(());
    }
    if attribute(attributes, XLINK_NS, "type").map(trim_xml_whitespace) != Some("locator") {
        return Err(DtsResolverError::InvalidDimensionalRelationship { location });
    }
    let label = attribute(attributes, XLINK_NS, "label")
        .map(trim_xml_whitespace)
        .ok_or(DtsResolverError::InvalidDimensionalRelationship { location })?;
    if label.len() > ConceptId::MAX_LOCAL_NAME_BYTES || validate_nmtoken(label).is_err() {
        return Err(DtsResolverError::InvalidDimensionalRelationship { location });
    }
    let href = attribute(attributes, XLINK_NS, "href")
        .map(trim_xml_whitespace)
        .ok_or(DtsResolverError::InvalidDimensionalRelationship { location })?;
    let target = resolve_reference(state.package, state.document, href, location)?;
    if state
        .open_link
        .as_ref()
        .expect("checked above")
        .1
        .locator_count
        == DtsResolver::MAX_DIMENSIONAL_RELATIONSHIPS
    {
        return Err(DtsResolverError::TooManyDimensionalRelationships {
            maximum: DtsResolver::MAX_DIMENSIONAL_RELATIONSHIPS,
        });
    }
    charge_raw_bytes(
        &mut state.parsed.retained_bytes,
        mem::size_of::<LocatorTarget>()
            + label.len()
            + target.fragment.as_deref().map_or(0, str::len),
        state.retained_byte_limit,
    )?;
    let link = &mut state.open_link.as_mut().expect("checked above").1;
    link.locator_count += 1;
    link.locators
        .entry(label.into())
        .or_default()
        .push(LocatorTarget { target, source });
    Ok(())
}

fn parse_dimensional_arc(
    state: &mut DocumentParseState<'_>,
    attributes: &[OwnedAttribute],
    source: SourceSpan,
) -> Result<(), DtsResolverError> {
    let location = location_for_span(source);
    if attribute(attributes, XLINK_NS, "type").map(trim_xml_whitespace) != Some("arc") {
        return Err(DtsResolverError::InvalidDimensionalRelationship { location });
    }
    let arcrole_value = attribute(attributes, XLINK_NS, "arcrole")
        .map(trim_xml_whitespace)
        .ok_or(DtsResolverError::InvalidDimensionalRelationship { location })?;
    if !matches!(
        arcrole_value,
        ArcroleUri::DIMENSION_DOMAIN | ArcroleUri::DOMAIN_MEMBER | ArcroleUri::DIMENSION_DEFAULT
    ) {
        return Ok(());
    }
    let arcrole = ArcroleUri::new(arcrole_value)
        .map_err(|_| DtsResolverError::InvalidDimensionalRelationship { location })?;
    let from = attribute(attributes, XLINK_NS, "from")
        .map(trim_xml_whitespace)
        .ok_or(DtsResolverError::InvalidDimensionalRelationship { location })?;
    let to = attribute(attributes, XLINK_NS, "to")
        .map(trim_xml_whitespace)
        .ok_or(DtsResolverError::InvalidDimensionalRelationship { location })?;
    if from.len() > ConceptId::MAX_LOCAL_NAME_BYTES
        || to.len() > ConceptId::MAX_LOCAL_NAME_BYTES
        || validate_nmtoken(from).is_err()
        || validate_nmtoken(to).is_err()
    {
        return Err(DtsResolverError::InvalidDimensionalRelationship { location });
    }
    let arc_use = match attribute(attributes, "", "use").map(trim_xml_whitespace) {
        None | Some("optional") => ArcUse::Optional,
        Some("prohibited") => ArcUse::Prohibited,
        Some(_) => {
            return Err(DtsResolverError::InvalidDimensionalRelationship { location });
        }
    };
    let priority = attribute(attributes, "", "priority")
        .map_or_else(
            || Ok(RelationshipPriority::default()),
            RelationshipPriority::new,
        )
        .map_err(|_| DtsResolverError::InvalidDimensionalRelationship { location })?;
    let order = attribute(attributes, "", "order")
        .map_or_else(
            || Ok(RelationshipOrder::default()),
            |value| {
                Decimal::from_str(value.trim_ascii())
                    .map(RelationshipOrder::new)
                    .map_err(|_| ())
            },
        )
        .map_err(|()| DtsResolverError::InvalidDimensionalRelationship { location })?;
    let target_role = attribute(attributes, XBRL_DIMENSIONS_NS, "targetRole")
        .map(trim_xml_whitespace)
        .map(LinkRoleUri::new)
        .transpose()
        .map_err(|_| DtsResolverError::InvalidDimensionalRelationship { location })?;
    let usable = xml_bool(attribute(attributes, XBRL_DIMENSIONS_NS, "usable"), true)
        .ok_or(DtsResolverError::InvalidDimensionalRelationship { location })?;
    if arcrole_value == ArcroleUri::DIMENSION_DEFAULT
        && (target_role.is_some() || attribute(attributes, XBRL_DIMENSIONS_NS, "usable").is_some())
    {
        return Err(DtsResolverError::InvalidDimensionalRelationship { location });
    }
    let equivalence_attributes = parse_arc_equivalence_attributes(attributes, location)?;
    let link = &state.open_link.as_ref().expect("checked by caller").1;
    if link.arcs.len() == DtsResolver::MAX_DIMENSIONAL_RELATIONSHIPS {
        return Err(DtsResolverError::TooManyDimensionalRelationships {
            maximum: DtsResolver::MAX_DIMENSIONAL_RELATIONSHIPS,
        });
    }
    let arc = RawArc {
        source,
        link_role: link.role.clone(),
        arcrole,
        from: from.into(),
        to: to.into(),
        arc_use,
        priority,
        order,
        target_role,
        usable,
        equivalence_attributes,
    };
    charge_raw_bytes(
        &mut state.parsed.retained_bytes,
        raw_arc_bytes(&arc),
        state.retained_byte_limit,
    )?;
    let link = &mut state.open_link.as_mut().expect("checked by caller").1;
    link.arcs.push(arc);
    Ok(())
}

fn raw_arc_bytes(arc: &RawArc) -> usize {
    mem::size_of::<RawArc>()
        + arc.link_role.as_str().len()
        + arc.arcrole.as_str().len()
        + arc.from.len()
        + arc.to.len()
        + arc.priority.as_str().len()
        + arc
            .target_role
            .as_ref()
            .map_or(0, |role| role.as_str().len())
        + arc
            .equivalence_attributes
            .iter()
            .map(|attribute| {
                attribute.name().namespace_uri().len()
                    + attribute.name().local_name().len()
                    + attribute.value().len()
            })
            .sum::<usize>()
}

fn parse_arc_equivalence_attributes(
    attributes: &[OwnedAttribute],
    location: DtsLocation,
) -> Result<ArcEquivalenceAttributes, DtsResolverError> {
    let mut retained = Vec::new();
    for attribute in attributes {
        let namespace = attribute.namespace.as_ref();
        let local = attribute.local.as_ref();
        if namespace == XLINK_NS
            || (namespace.is_empty() && matches!(local, "use" | "priority" | "order"))
            || (namespace == XBRL_DIMENSIONS_NS && matches!(local, "targetRole" | "usable"))
        {
            continue;
        }
        if namespace.is_empty() && local != "id" {
            return Err(DtsResolverError::InvalidDimensionalRelationship { location });
        }
        let value = if namespace.is_empty() && local == "id" {
            attribute
                .value
                .split_ascii_whitespace()
                .collect::<Vec<_>>()
                .join(" ")
        } else {
            attribute.value.to_string()
        };
        let name = ArcAttributeName::new(namespace, local)
            .map_err(|_| DtsResolverError::InvalidDimensionalRelationship { location })?;
        retained.push(
            ArcEquivalenceAttribute::new(name, &value)
                .map_err(|_| DtsResolverError::InvalidDimensionalRelationship { location })?,
        );
    }
    ArcEquivalenceAttributes::try_from_attributes(retained)
        .map_err(|_| DtsResolverError::InvalidDimensionalRelationship { location })
}
