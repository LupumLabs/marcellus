use super::*;

#[test]
fn additional_non_exempt_attributes_participate_in_equivalence() {
    let package = package(b"arcs");
    let (parent, child) = concepts();
    let edge = PresentationRelationship::new(parent, child, None);
    let name = ArcAttributeName::new("https://example.com/arc", "placement").unwrap();
    let attributes = |value| {
        ArcEquivalenceAttributes::try_from_attributes([ArcEquivalenceAttribute::new(
            name.clone(),
            value,
        )
        .unwrap()])
        .unwrap()
    };
    let first = RelationshipCandidate::new(
        source(&package, 0..1),
        ArcUse::Optional,
        RelationshipPriority::default(),
        RelationshipOrder::default(),
        attributes("before"),
        edge.clone(),
    );
    let second = RelationshipCandidate::new(
        source(&package, 1..2),
        ArcUse::Optional,
        RelationshipPriority::default(),
        RelationshipOrder::default(),
        attributes("after"),
        edge,
    );
    let network = presentation_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap(),
        [second, first],
    )
    .unwrap();

    assert_eq!(network.effective_relationships().count(), 2);
    let exempt =
        ArcEquivalenceAttribute::new(ArcAttributeName::new("", "use").unwrap(), "optional")
            .unwrap();
    assert_eq!(
        ArcEquivalenceAttributes::try_from_attributes([exempt]),
        Err(InvalidArcEquivalenceAttributes::ExemptAttribute)
    );
    let lifted_order =
        ArcEquivalenceAttribute::new(ArcAttributeName::new("", "order").unwrap(), "1").unwrap();
    assert_eq!(
        ArcEquivalenceAttributes::try_from_attributes([lifted_order]),
        Err(InvalidArcEquivalenceAttributes::LiftedAttribute)
    );

    let (definition_source, definition_target) = concepts();
    let definition = DefinitionRelationship::new(definition_source, definition_target);
    let custom_attributes = |value| {
        ArcEquivalenceAttributes::try_from_attributes([ArcEquivalenceAttribute::new(
            ArcAttributeName::new("", "weight").unwrap(),
            value,
        )
        .unwrap()])
        .unwrap()
    };
    let custom = definition_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new("https://example.com/arcrole/custom-definition").unwrap(),
        [
            RelationshipCandidate::new(
                source(&package, 2..3),
                ArcUse::Optional,
                RelationshipPriority::default(),
                RelationshipOrder::default(),
                custom_attributes("1"),
                definition.clone(),
            ),
            RelationshipCandidate::new(
                source(&package, 3..4),
                ArcUse::Optional,
                RelationshipPriority::default(),
                RelationshipOrder::default(),
                custom_attributes("2"),
                definition,
            ),
        ],
    )
    .unwrap();
    assert_eq!(custom.effective_relationships().count(), 2);
}

#[test]
fn differing_order_relationships_do_not_override_or_prohibit_each_other() {
    let package = package(b"arcs");
    let (parent, child) = concepts();
    let edge = PresentationRelationship::new(parent, child, None);
    let optional = RelationshipCandidate::new(
        source(&package, 0..1),
        ArcUse::Optional,
        RelationshipPriority::default(),
        RelationshipOrder::new(Decimal::ONE),
        ArcEquivalenceAttributes::default(),
        edge.clone(),
    );
    let prohibiting = RelationshipCandidate::new(
        source(&package, 1..2),
        ArcUse::Prohibited,
        RelationshipPriority::new("1").unwrap(),
        RelationshipOrder::new(Decimal::new(2, 0)),
        ArcEquivalenceAttributes::default(),
        edge,
    );
    let network = presentation_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap(),
        [prohibiting, optional],
    )
    .unwrap();

    assert_eq!(network.effective_relationships().count(), 1);
    assert_eq!(
        network
            .source_relationships()
            .map(RelationshipOccurrence::disposition)
            .collect::<Vec<_>>(),
        vec![
            RelationshipDisposition::Effective,
            RelationshipDisposition::Prohibiting
        ]
    );
}
