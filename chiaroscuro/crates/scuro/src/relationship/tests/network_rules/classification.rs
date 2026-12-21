use super::*;

#[test]
fn source_and_effective_relationships_remain_distinct() {
    let package = package(b"<arcs>presentation relationships</arcs>");
    let (parent, child) = concepts();
    let relationship = || PresentationRelationship::new(parent.clone(), child.clone(), None);
    let lower_priority = candidate_with(
        source(&package, 6..18),
        ArcUse::Optional,
        "0",
        relationship(),
    );
    let higher_priority = candidate_with(
        source(&package, 19..32),
        ArcUse::Optional,
        "1",
        relationship(),
    );
    let network = presentation_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap(),
        [higher_priority, lower_priority],
    )
    .unwrap();

    assert_eq!(network.source_relationships().count(), 2);
    assert_eq!(network.effective_relationships().count(), 1);
    let dispositions = network
        .source_relationships()
        .map(RelationshipOccurrence::disposition)
        .collect::<Vec<_>>();
    assert_eq!(
        dispositions,
        vec![
            RelationshipDisposition::Overridden,
            RelationshipDisposition::Effective
        ]
    );
    assert_eq!(network.id().family(), RelationshipFamily::Presentation);
    assert_eq!(
        network
            .source_relationships()
            .next()
            .unwrap()
            .source()
            .arc()
            .start(),
        6
    );
}

#[test]
fn priorities_outside_i32_classify_numerically() {
    let package = package(b"arcs");
    let (parent, child) = concepts();
    let edge = || PresentationRelationship::new(parent.clone(), child.clone(), None);
    let network = presentation_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap(),
        [
            candidate_with(
                source(&package, 0..1),
                ArcUse::Optional,
                "99999999999999999999",
                edge(),
            ),
            candidate_with(
                source(&package, 1..2),
                ArcUse::Prohibited,
                "100000000000000000000",
                edge(),
            ),
        ],
    )
    .unwrap();

    assert_eq!(network.effective_relationships().count(), 0);
    assert_eq!(
        network
            .source_relationships()
            .map(RelationshipOccurrence::disposition)
            .collect::<Vec<_>>(),
        vec![
            RelationshipDisposition::Prohibited,
            RelationshipDisposition::Prohibiting
        ]
    );
}

#[test]
fn effective_dispositions_are_derived_from_base_set_rules() {
    let package = package(b"arcs");
    let (parent, child) = concepts();
    let edge = || PresentationRelationship::new(parent.clone(), child.clone(), None);
    let role = || LinkRoleUri::new(ROLE).unwrap();
    let arcrole = || ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap();

    let lone = presentation_network(
        package.id(),
        role(),
        arcrole(),
        [candidate_with(
            source(&package, 0..1),
            ArcUse::Optional,
            "0",
            edge(),
        )],
    )
    .unwrap();
    assert_eq!(
        lone.source_relationships().next().unwrap().disposition(),
        RelationshipDisposition::Effective
    );

    let tied = presentation_network(
        package.id(),
        role(),
        arcrole(),
        [
            candidate_with(source(&package, 0..1), ArcUse::Optional, "4", edge()),
            candidate_with(source(&package, 1..2), ArcUse::Optional, "4", edge()),
        ],
    )
    .unwrap();
    assert_eq!(tied.effective_relationships().count(), 1);
    assert_eq!(
        tied.source_relationships()
            .map(RelationshipOccurrence::disposition)
            .collect::<Vec<_>>(),
        vec![
            RelationshipDisposition::Effective,
            RelationshipDisposition::Overridden
        ]
    );

    let prohibited = presentation_network(
        package.id(),
        role(),
        arcrole(),
        [
            candidate_with(source(&package, 0..1), ArcUse::Optional, "1", edge()),
            candidate_with(source(&package, 1..2), ArcUse::Prohibited, "2", edge()),
        ],
    )
    .unwrap();
    assert_eq!(prohibited.effective_relationships().count(), 0);
    assert_eq!(
        prohibited
            .source_relationships()
            .map(RelationshipOccurrence::disposition)
            .collect::<Vec<_>>(),
        vec![
            RelationshipDisposition::Prohibited,
            RelationshipDisposition::Prohibiting
        ]
    );

    let optional_override = presentation_network(
        package.id(),
        role(),
        arcrole(),
        [
            candidate_with(source(&package, 0..1), ArcUse::Prohibited, "1", edge()),
            candidate_with(source(&package, 1..2), ArcUse::Optional, "2", edge()),
        ],
    )
    .unwrap();
    assert_eq!(optional_override.effective_relationships().count(), 1);
    assert_eq!(
        optional_override
            .source_relationships()
            .map(RelationshipOccurrence::disposition)
            .collect::<Vec<_>>(),
        vec![
            RelationshipDisposition::Prohibiting,
            RelationshipDisposition::Effective
        ]
    );
}
