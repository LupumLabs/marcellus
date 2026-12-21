use super::*;

#[test]
fn base_set_identity_includes_link_and_arc_element_names() {
    let package = package(b"arc");
    let make = |link_name, arc_name| {
        PresentationNetwork::new(
            package.id(),
            LinkElementName::new("https://example.com/link", link_name).unwrap(),
            ArcElementName::new("https://example.com/link", arc_name).unwrap(),
            LinkRoleUri::new(ROLE).unwrap(),
            ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap(),
            [],
        )
        .unwrap()
    };
    let first = make("firstLink", "firstArc");
    let second = make("secondLink", "secondArc");

    assert_ne!(first.id(), second.id());
    assert_eq!(first.id().link_element().local_name(), "firstLink");
    assert_eq!(first.id().arc_element().local_name(), "firstArc");
}

#[test]
fn arc_expansion_coordinates_are_unique_and_support_resource_evidence() {
    let package = package(b"arc resource");
    let arc = package.span(package.entry_point(), 0..3).unwrap();
    let resource = package.span(package.entry_point(), 4..12).unwrap();
    let first = RelationshipSource::new(arc, 0, [resource]).unwrap();
    let second = RelationshipSource::new(arc, 1, [resource]).unwrap();
    assert_ne!(first.expansion_index(), second.expansion_index());
    assert_eq!(
        first.supporting_spans().copied().collect::<Vec<_>>(),
        vec![resource]
    );

    let (parent, child) = concepts();
    let edge = || PresentationRelationship::new(parent.clone(), child.clone(), None);
    let duplicate = presentation_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap(),
        [candidate(first.clone(), edge()), candidate(first, edge())],
    );
    assert!(matches!(
        duplicate,
        Err(InvalidRelationshipNetwork::DuplicateOccurrence)
    ));

    let distinct = presentation_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap(),
        [
            candidate(second, edge()),
            candidate(RelationshipSource::new(arc, 0, [resource]).unwrap(), edge()),
        ],
    );
    assert!(distinct.is_ok());
}

#[test]
fn networks_reject_evidence_from_another_package() {
    let primary = package(b"arc-one");
    let other = package(b"arc-two");
    let (parent, child) = concepts();
    let network = presentation_network(
        primary.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap(),
        [candidate(
            source(&other, 0..3),
            PresentationRelationship::new(parent, child, None),
        )],
    );
    assert!(matches!(
        network,
        Err(InvalidRelationshipNetwork::MixedPackages)
    ));
}
