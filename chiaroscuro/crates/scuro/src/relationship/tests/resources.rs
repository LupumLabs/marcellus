use super::*;

#[test]
fn standard_footnote_arcroles_require_matching_targets() {
    let package = package(b"arc footnote");
    let footnote = FootnoteResource::new(
        package.span(package.entry_point(), 4..12).unwrap(),
        ResourceRoleUri::new(FOOTNOTE_ROLE).unwrap(),
        language(),
        "explanation",
    )
    .unwrap();
    assert_eq!(footnote.language().as_str(), "en");

    let fact = FactOccurrenceId::new("fact").unwrap();
    let explanatory_fact = FactOccurrenceId::new("explanation").unwrap();
    let fact_target =
        || FootnoteRelationship::new(fact.clone(), FootnoteTarget::Fact(explanatory_fact.clone()));
    let resource_target =
        || FootnoteRelationship::new(fact.clone(), FootnoteTarget::Resource(footnote.id()));
    let make_network =
        |arcrole: &str, resources: Vec<FootnoteResource>, relationship: FootnoteRelationship| {
            FootnoteNetwork::new(
                package.id(),
                footnote_link(),
                footnote_arc(),
                LinkRoleUri::new(ROLE).unwrap(),
                ArcroleUri::new(arcrole).unwrap(),
                resources,
                [candidate(source(&package, 0..3), relationship)],
            )
        };

    assert!(matches!(
        make_network(ArcroleUri::FACT_FOOTNOTE, Vec::new(), fact_target()),
        Err(InvalidRelationshipNetwork::FootnoteTargetMismatch)
    ));
    assert!(
        make_network(
            ArcroleUri::FACT_FOOTNOTE,
            vec![footnote.clone()],
            resource_target(),
        )
        .is_ok()
    );
    assert!(make_network(ArcroleUri::FACT_EXPLANATORY_FACT, Vec::new(), fact_target(),).is_ok());
    assert!(matches!(
        make_network(
            ArcroleUri::FACT_EXPLANATORY_FACT,
            vec![footnote.clone()],
            resource_target(),
        ),
        Err(InvalidRelationshipNetwork::FootnoteTargetMismatch)
    ));
}

#[test]
fn resources_are_bounded_structured_and_redacted_in_debug() {
    let package = package(b"arc label reference");
    let secret = "sensitive explanatory text";
    let role = ResourceRoleUri::new(LABEL_ROLE).unwrap();
    let label_source = package.span(package.entry_point(), 4..9).unwrap();
    let label = LabelResource::new(label_source, role.clone(), language(), secret).unwrap();
    assert_eq!(label.language().as_str(), "en");
    assert_eq!(label.text(), secret);
    assert!(!format!("{label:?}").contains(secret));

    let name = ReferencePartName::new("https://example.com/ref", "Paragraph").unwrap();
    let first = ReferencePart::new(name.clone(), secret).unwrap();
    let second = ReferencePart::new(name, "second").unwrap();
    let reference_source = package.span(package.entry_point(), 10..19).unwrap();
    let reference = ReferenceResource::new(reference_source, role, [first, second]).unwrap();
    assert_eq!(reference.parts().count(), 2);
    assert!(!format!("{reference:?}").contains(secret));
}

#[test]
fn resource_relationships_require_package_bound_resource_evidence() {
    let package = package(b"arc label-resource");
    let (concept, _) = concepts();
    let role = ResourceRoleUri::new(LABEL_ROLE).unwrap();
    let resource = package.span(package.entry_point(), 4..18).unwrap();
    let label = LabelResource::new(resource, role, language(), "Assets").unwrap();
    let label_id = label.id();
    let relationship = || LabelRelationship::new(concept.clone(), label_id);
    let arcrole = ArcroleUri::new("http://www.xbrl.org/2003/arcrole/concept-label").unwrap();

    let missing = label_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        arcrole.clone(),
        [],
        [candidate(source(&package, 0..3), relationship())],
    );
    assert!(matches!(
        missing,
        Err(InvalidRelationshipNetwork::UnknownResource {
            family: RelationshipFamily::Label
        })
    ));

    let arc = package.span(package.entry_point(), 0..3).unwrap();
    let supported = label_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        arcrole,
        [label],
        [candidate(
            RelationshipSource::new(arc, 0, []).unwrap(),
            relationship(),
        )],
    );
    assert!(supported.is_ok());
}

#[test]
fn resource_fanout_serializes_payload_once() {
    let package = package(b"arc shared-label");
    let (concept, _) = concepts();
    let arc = package.span(package.entry_point(), 0..3).unwrap();
    let resource_source = package.span(package.entry_point(), 4..16).unwrap();
    let text = "shared label payload";
    let label = LabelResource::new(
        resource_source,
        ResourceRoleUri::new(LABEL_ROLE).unwrap(),
        language(),
        text,
    )
    .unwrap();
    let label_id = label.id();
    let relationships = (0..1_000).map(|expansion_index| {
        candidate(
            RelationshipSource::new(arc, expansion_index, []).unwrap(),
            LabelRelationship::new(concept.clone(), label_id),
        )
    });
    let network = label_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new("http://www.xbrl.org/2003/arcrole/concept-label").unwrap(),
        [label],
        relationships,
    )
    .unwrap();

    let serialized = serde_json::to_string(&network).unwrap();
    assert_eq!(serialized.matches(text).count(), 1);
    assert_eq!(network.resources().count(), 1);
    assert_eq!(network.resource_component_count(), 1);
    assert!(network.retained_resource_bytes() < 1_024);
}

#[test]
fn resource_network_enforces_aggregate_payload_bound() {
    let bytes = vec![b'x'; 256];
    let package = package(&bytes);
    let role = ResourceRoleUri::new(LABEL_ROLE).unwrap();
    let text = "x".repeat(LabelResource::MAX_TEXT_BYTES);
    let resources = (0..256_u64).map(|offset| {
        let source = package
            .span(package.entry_point(), offset..offset + 1)
            .unwrap();
        LabelResource::new(source, role.clone(), language(), &text).unwrap()
    });
    let network = label_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new("http://www.xbrl.org/2003/arcrole/concept-label").unwrap(),
        resources,
        [],
    );

    assert!(matches!(
        network,
        Err(InvalidRelationshipNetwork::TooManyResourceBytes {
            family: RelationshipFamily::Label,
            maximum: LabelNetwork::MAX_RESOURCE_BYTES,
        })
    ));
}
