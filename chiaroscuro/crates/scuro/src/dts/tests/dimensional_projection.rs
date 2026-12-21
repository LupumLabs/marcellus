use super::*;

#[test]
fn resolver_derives_schema_types_dimensions_and_basis() {
    let package = package(&entry("taxonomy.xsd"), schema(), &linkbase(""));
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();

    assert_eq!(taxonomy.package(), package.id());
    assert_eq!(taxonomy.basis(), Basis::US_GAAP);
    let assets = taxonomy
        .concept(&ConceptId::new(TAXONOMY_NS, "Assets").unwrap())
        .unwrap();
    assert_eq!(
        assets.datatype().value_type(),
        FactValueType::Numeric(NumericDatatype::Monetary)
    );
    assert_eq!(assets.period_type(), ConceptPeriodType::Instant);
    assert!(assets.is_nillable());

    let bounded = taxonomy
        .concept(&ConceptId::new(TAXONOMY_NS, "BoundedAmount").unwrap())
        .unwrap();
    assert_eq!(
        bounded.datatype().value_type(),
        FactValueType::Unsupported(UnsupportedFactValueType::Numeric(NumericDatatype::Monetary))
    );

    let geography = taxonomy
        .dimension(&DimensionId::new(TAXONOMY_NS, "GeographyAxis").unwrap())
        .unwrap();
    assert_eq!(
        geography.explicit_members().unwrap().collect::<Vec<_>>(),
        vec![&ConceptId::new(TAXONOMY_NS, "DomesticMember").unwrap()]
    );
    assert_eq!(
        geography.default_member(),
        Some(&ConceptId::new(TAXONOMY_NS, "DomesticMember").unwrap())
    );

    let customer = taxonomy
        .dimension(&DimensionId::new(TAXONOMY_NS, "CustomerAxis").unwrap())
        .unwrap();
    assert_eq!(
        customer.typed_datatype().unwrap().value_type(),
        TypedValueType::String
    );
    assert!(customer.is_nillable());
    assert!(customer.domain_source().is_some());
}

#[test]
fn effective_prohibitions_cannot_enter_explicit_member_domains() {
    let prohibition = r#"<link:definitionArc xlink:type="arc"
        xlink:from="axis" xlink:to="member" priority="1" use="prohibited"
        xlink:arcrole="http://xbrl.org/int/dim/arcrole/dimension-domain"/>"#;
    let package = package(&entry("taxonomy.xsd"), schema(), &linkbase(prohibition));
    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::UsGaap),
        Err(DtsResolverError::InvalidDimension(
            InvalidDimensionDeclaration::DefaultOutsideDomain
        ))
    ));
}

#[test]
fn typed_dimensions_reject_explicit_dimension_relationships() {
    for arcrole in [ArcroleUri::DIMENSION_DOMAIN, ArcroleUri::DIMENSION_DEFAULT] {
        let relationship = format!(
            r#"<link:loc xlink:type="locator" xlink:label="typed-axis"
                  xlink:href="taxonomy.xsd#customer"/>
                <link:definitionArc xlink:type="arc" xlink:from="typed-axis"
                  xlink:to="member" xlink:arcrole="{arcrole}"/>"#
        );
        let package = package(&entry("taxonomy.xsd"), schema(), &linkbase(&relationship));

        assert_eq!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::TypedDimensionHasExplicitRelationship)
        );
    }
}

#[test]
fn typed_dimensions_reject_abstract_domain_elements() {
    let schema = schema().replace(
        r#"id="customerDomain" name="CustomerDomain" type="xs:string"
            nillable="true""#,
        r#"id="customerDomain" name="CustomerDomain" type="xs:string"
            nillable="true" abstract="true""#,
    );
    let package = package(&entry("taxonomy.xsd"), &schema, &linkbase(""));

    assert_eq!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::InvalidTypedDomain)
    );
}

#[test]
fn restricted_typed_integer_domains_do_not_widen_to_integers() {
    let schema = schema()
        .replace(
            r#"id="customerDomain" name="CustomerDomain" type="xs:string""#,
            r#"id="customerDomain" name="CustomerDomain"
            type="xbrli:nonNegativeIntegerItemType""#,
        )
        .replace(
            "</xs:schema>",
            r#"<xs:element id="test" name="Test" type="xbrli:pureItemType"
              substitutionGroup="xbrli:item" xbrli:periodType="instant" nillable="true"/>
            </xs:schema>"#,
        );
    let package = package(&entry("taxonomy.xsd"), &schema, &linkbase(""));
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::Ifrs).unwrap();
    let customer = DimensionId::new(TAXONOMY_NS, "CustomerAxis").unwrap();
    let dimensions = ReportedDimensions::try_from_aspects([DimensionAspect::typed(
        customer,
        ConceptId::new(TAXONOMY_NS, "CustomerDomain").unwrap(),
        TypedDimensionValue::new("-1").unwrap(),
    )])
    .unwrap();
    let candidate = FactCandidate::new(
        FactOccurrenceId::new("negative_typed_member").unwrap(),
        ConceptId::new(TAXONOMY_NS, "Test").unwrap(),
        ReportedEntityId::new("https://example.com/entities", "entity-1").unwrap(),
        FactPeriod::instant("2026-01-01T00:00:00".parse().unwrap()),
        dimensions,
        ReportedFactValue::numeric(UnitExpr::pure(), None),
        FactKnowledgeTimes::new("2026-01-02T00:00:00Z".parse().unwrap()),
    );
    let error = package
        .raw_record(package.entry_point(), 0..1, candidate)
        .unwrap()
        .validate_fact(&taxonomy)
        .unwrap_err();

    assert!(matches!(
        error.error(),
        InvalidSemanticFact::UnsupportedTypedDimensionDatatype { .. }
    ));
}

#[test]
fn dimensional_extension_attributes_participate_in_equivalence() {
    let extra = r#"<link:definitionArc xmlns:ext="https://example.com/arc"
        ext:placement="after" xlink:type="arc" xlink:from="axis" xlink:to="member"
        xlink:arcrole="http://xbrl.org/int/dim/arcrole/dimension-domain"/>"#;
    let dimensions = linkbase(extra).replacen(
        r#"xlink:arcrole="http://xbrl.org/int/dim/arcrole/dimension-domain"/>"#,
        r#"xmlns:ext="https://example.com/arc" ext:placement="before"
              xlink:arcrole="http://xbrl.org/int/dim/arcrole/dimension-domain"/>"#,
        1,
    );
    let package = package(&entry("taxonomy.xsd"), schema(), &dimensions);
    let mut state = ResolverState::index(DiscoveredDocuments::discover(&package).unwrap()).unwrap();
    state.validate_type_derivations().unwrap();
    state.resolve_element_kinds().unwrap();
    let edges = state.resolve_dimensional_networks().unwrap();
    let geography = DimensionId::new(TAXONOMY_NS, "GeographyAxis").unwrap();
    let roots = edges.dimension_domains[&geography].len();

    assert_eq!(roots, 2);
}
