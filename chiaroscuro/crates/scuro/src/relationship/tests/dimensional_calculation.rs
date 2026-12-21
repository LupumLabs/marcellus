use super::*;

#[test]
fn dimensional_base_sets_cannot_mix_arcroles() {
    let package = package(b"dimension arc");
    let empty_dimensional = dimensional_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap(),
        [],
    );
    assert!(matches!(
        empty_dimensional,
        Err(InvalidRelationshipNetwork::ArcroleMismatch {
            family: RelationshipFamily::Dimensional
        })
    ));
    let empty_presentation = presentation_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::DIMENSION_DEFAULT).unwrap(),
        [],
    );
    assert!(matches!(
        empty_presentation,
        Err(InvalidRelationshipNetwork::ArcroleMismatch {
            family: RelationshipFamily::Presentation
        })
    ));

    let dimension = DimensionId::new("https://example.com/taxonomy", "RegionAxis").unwrap();
    let member = ConceptId::new("https://example.com/taxonomy", "EuropeMember").unwrap();
    let relationship = DimensionalRelationship::dimension_default(dimension, member);
    let mismatch = dimensional_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::DOMAIN_MEMBER).unwrap(),
        [candidate(source(&package, 0..9), relationship)],
    );
    assert!(matches!(
        mismatch,
        Err(InvalidRelationshipNetwork::ArcroleMismatch {
            family: RelationshipFamily::Dimensional
        })
    ));

    let (source_concept, target_concept) = concepts();
    let generic_definition = definition_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::DIMENSION_DEFAULT).unwrap(),
        [candidate(
            source(&package, 0..9),
            DefinitionRelationship::new(source_concept, target_concept),
        )],
    );
    assert!(matches!(
        generic_definition,
        Err(InvalidRelationshipNetwork::ArcroleMismatch {
            family: RelationshipFamily::Definition
        })
    ));
}

#[test]
fn dimension_domain_preserves_usable_and_rejects_a_duplicate_lifted_attribute() {
    let package = package(b"dimension arc");
    let dimension = DimensionId::new("https://example.com/taxonomy", "RegionAxis").unwrap();
    let domain = ConceptId::new("https://example.com/taxonomy", "RegionDomain").unwrap();
    let relationship =
        DimensionalRelationship::dimension_domain(dimension.clone(), domain.clone(), false, None);
    assert!(matches!(
        relationship,
        DimensionalRelationship::DimensionDomain { usable: false, .. }
    ));

    let network = dimensional_network(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::DIMENSION_DOMAIN).unwrap(),
        [candidate(source(&package, 0..9), relationship)],
    )
    .unwrap();
    assert!(
        serde_json::to_string(&network)
            .unwrap()
            .contains("\"usable\":false")
    );

    let lifted_usable =
        ArcEquivalenceAttributes::try_from_attributes([ArcEquivalenceAttribute::new(
            ArcAttributeName::new("http://xbrl.org/2005/xbrldt", "usable").unwrap(),
            "false",
        )
        .unwrap()])
        .unwrap();
    let duplicate = DimensionalNetwork::new(
        package.id(),
        definition_link(),
        definition_arc(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::DIMENSION_DOMAIN).unwrap(),
        [RelationshipCandidate::new(
            source(&package, 0..9),
            ArcUse::Optional,
            RelationshipPriority::default(),
            RelationshipOrder::default(),
            lifted_usable,
            DimensionalRelationship::dimension_domain(dimension, domain, false, None),
        )],
    );
    assert!(matches!(
        duplicate,
        Err(InvalidRelationshipNetwork::LiftedEquivalenceAttribute {
            family: RelationshipFamily::Dimensional
        })
    ));
}

#[test]
fn zero_calculation_weights_are_unrepresentable_and_revalidated() {
    assert_eq!(
        CalculationWeight::new(Decimal::ZERO),
        Err(InvalidCalculationWeight)
    );
    let weight = CalculationWeight::new(Decimal::NEGATIVE_ONE).unwrap();
    let json = serde_json::to_string(&weight).unwrap();
    assert_eq!(
        serde_json::from_str::<CalculationWeight>(&json).unwrap(),
        weight
    );
    assert!(serde_json::from_str::<CalculationWeight>("\"0\"").is_err());

    let package = package(b"arc");
    let (total, contributor) = concepts();
    let lifted_weight =
        ArcEquivalenceAttributes::try_from_attributes([ArcEquivalenceAttribute::new(
            ArcAttributeName::new("", "weight").unwrap(),
            "-1",
        )
        .unwrap()])
        .unwrap();
    let network = CalculationNetwork::new(
        package.id(),
        LinkElementName::new(LINK_NAMESPACE, "calculationLink").unwrap(),
        ArcElementName::new(LINK_NAMESPACE, "calculationArc").unwrap(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ArcroleUri::SUMMATION_ITEM).unwrap(),
        [RelationshipCandidate::new(
            source(&package, 0..3),
            ArcUse::Optional,
            RelationshipPriority::default(),
            RelationshipOrder::default(),
            lifted_weight,
            CalculationRelationship::new(total, contributor, weight),
        )],
    );
    assert!(matches!(
        network,
        Err(InvalidRelationshipNetwork::LiftedEquivalenceAttribute {
            family: RelationshipFamily::Calculation
        })
    ));
}

#[test]
fn calculations_1_1_requires_unit_weights() {
    let package = package(b"arc");
    let network = |arcrole: &str, weight: Decimal| {
        let (total, contributor) = concepts();
        CalculationNetwork::new(
            package.id(),
            LinkElementName::new(LINK_NAMESPACE, "calculationLink").unwrap(),
            ArcElementName::new(LINK_NAMESPACE, "calculationArc").unwrap(),
            LinkRoleUri::new(ROLE).unwrap(),
            ArcroleUri::new(arcrole).unwrap(),
            [candidate(
                source(&package, 0..3),
                CalculationRelationship::new(
                    total,
                    contributor,
                    CalculationWeight::new(weight).unwrap(),
                ),
            )],
        )
    };
    let non_unit = Decimal::new(2, 0);

    assert!(network(ArcroleUri::SUMMATION_ITEM, non_unit).is_ok());
    assert!(network(ArcroleUri::SUMMATION_ITEM_1_1, Decimal::ONE).is_ok());
    assert!(network(ArcroleUri::SUMMATION_ITEM_1_1, Decimal::NEGATIVE_ONE).is_ok());
    assert!(matches!(
        network(ArcroleUri::SUMMATION_ITEM_1_1, non_unit),
        Err(InvalidRelationshipNetwork::InvalidCalculationWeightForArcrole { weight })
            if weight == non_unit
    ));
}
