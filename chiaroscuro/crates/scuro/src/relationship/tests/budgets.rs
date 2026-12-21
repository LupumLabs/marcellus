use super::*;

#[test]
fn aggregate_accounting_charges_minimal_component_overhead() {
    let attributes = (0..ArcEquivalenceAttributes::MAX_ATTRIBUTES).map(|index| {
        let name =
            ArcAttributeName::new("https://example.com/arc", &format!("attribute{index}")).unwrap();
        ArcEquivalenceAttribute::new(name, "").unwrap()
    });
    let attributes = ArcEquivalenceAttributes::try_from_attributes(attributes).unwrap();
    assert!(
        attributes.retained_bytes()
            >= ArcEquivalenceAttributes::MAX_ATTRIBUTES
                * (size_of::<ArcEquivalenceAttribute>() + 3 * ALLOCATION_OVERHEAD_BYTES)
    );

    let package = package(b"reference");
    let source = package.span(package.entry_point(), 0..1).unwrap();
    let parts = (0..ReferenceResource::MAX_PARTS).map(|index| {
        let name = ReferencePartName::new("https://example.com/reference", &format!("Part{index}"))
            .unwrap();
        ReferencePart::new(name, "").unwrap()
    });
    let reference = ReferenceResource::new(
        source,
        ResourceRoleUri::new("http://www.xbrl.org/2003/role/reference").unwrap(),
        parts,
    )
    .unwrap();
    assert_eq!(
        <ReferenceRelationship as ResourceRelationshipKind>::resource_components(&reference),
        ReferenceResource::MAX_PARTS + 1
    );
    assert!(
        <ReferenceRelationship as ResourceRelationshipKind>::retained_resource_bytes(&reference)
            >= ReferenceResource::MAX_PARTS
                * (size_of::<ReferencePart>() + 3 * ALLOCATION_OVERHEAD_BYTES)
    );
}

#[test]
fn short_concept_relationships_hit_byte_budget_before_count_budget() {
    let package = package(b"x");
    let arc = package.span(package.entry_point(), 0..1).unwrap();
    let source = ConceptId::new("n", "A").unwrap();
    let target = ConceptId::new("n", "B").unwrap();
    let candidates = (0..PresentationNetwork::MAX_RELATIONSHIPS).map(|index| {
        candidate(
            RelationshipSource::new(arc, u32::try_from(index).unwrap(), []).unwrap(),
            PresentationRelationship::new(source.clone(), target.clone(), None),
        )
    });
    let network = presentation_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap(),
        candidates,
    );

    assert!(matches!(
        network,
        Err(InvalidRelationshipNetwork::TooManyRelationshipBytes {
            maximum: PresentationNetwork::MAX_RELATIONSHIP_BYTES
        })
    ));
}

#[test]
fn mixed_relationship_components_remain_inside_one_byte_budget() {
    let package = package(b"x");
    let arc = package.span(package.entry_point(), 0..1).unwrap();
    let source = ConceptId::new("n", "A").unwrap();
    let target = ConceptId::new("n", "B").unwrap();
    let attribute =
        ArcEquivalenceAttribute::new(ArcAttributeName::new("n", "a").unwrap(), "").unwrap();
    let attributes = ArcEquivalenceAttributes::try_from_attributes([attribute]).unwrap();
    let candidates = (0..PresentationNetwork::MAX_RELATIONSHIPS).map(|index| {
        RelationshipCandidate::new(
            RelationshipSource::new(arc, u32::try_from(index).unwrap(), [arc]).unwrap(),
            ArcUse::Optional,
            RelationshipPriority::default(),
            RelationshipOrder::default(),
            attributes.clone(),
            PresentationRelationship::new(source.clone(), target.clone(), None),
        )
    });
    let network = presentation_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap(),
        candidates,
    );

    assert!(matches!(
        network,
        Err(InvalidRelationshipNetwork::TooManyRelationshipBytes {
            maximum: PresentationNetwork::MAX_RELATIONSHIP_BYTES
        })
    ));
}
