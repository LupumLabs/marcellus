use super::*;

#[test]
fn validation_enforces_explicit_dimension_domains_and_default_omission() {
    let package = package(b"dimension validation");
    let revenue = concept("Revenue");
    let domestic = concept("DomesticMember");
    let foreign = concept("ForeignMember");
    let geography = DimensionId::new(TAXONOMY_NAMESPACE, "GeographyAxis").unwrap();
    let numeric = datatype(
        "decimalItemType",
        FactValueType::Numeric(NumericDatatype::Decimal),
    );
    let declarations = || {
        [
            concept_declaration(
                &package,
                revenue.clone(),
                numeric.clone(),
                ConceptPeriodType::Instant,
                false,
                true,
            ),
            concept_declaration(
                &package,
                domestic.clone(),
                numeric.clone(),
                ConceptPeriodType::Instant,
                false,
                true,
            ),
            concept_declaration(
                &package,
                foreign.clone(),
                numeric.clone(),
                ConceptPeriodType::Instant,
                false,
                true,
            ),
        ]
    };
    let explicit = |default_member| {
        DimensionDeclaration::try_explicit(
            package.span(package.entry_point(), 0..1).unwrap(),
            geography.clone(),
            [domestic.clone()],
            default_member,
        )
        .unwrap()
    };
    let taxonomy = taxonomy_with(&package, Basis::IFRS, declarations(), [explicit(None)]);
    let valid = candidate_with_dimension(
        "valid",
        revenue.clone(),
        DimensionAspect::explicit(geography.clone(), domestic.clone()),
    );
    assert!(
        package
            .raw_record(package.entry_point(), 0..1, valid)
            .unwrap()
            .validate_fact(&taxonomy)
            .is_ok()
    );
    let outside_domain = candidate_with_dimension(
        "outside",
        revenue.clone(),
        DimensionAspect::explicit(geography.clone(), foreign.clone()),
    );
    assert!(matches!(
        validation_error(&package, &taxonomy, outside_domain),
        InvalidSemanticFact::InvalidExplicitMember { .. }
    ));

    let default_taxonomy = taxonomy_with(
        &package,
        Basis::IFRS,
        declarations(),
        [explicit(Some(domestic.clone()))],
    );
    let reported_default = candidate_with_dimension(
        "default",
        revenue.clone(),
        DimensionAspect::explicit(geography.clone(), domestic),
    );
    assert!(matches!(
        validation_error(&package, &default_taxonomy, reported_default),
        InvalidSemanticFact::ReportedDefaultMember { .. }
    ));
}

#[test]
fn validation_enforces_typed_dimension_datatypes_and_nillability() {
    let package = package(b"typed dimension validation");
    let revenue = concept("Revenue");
    let numeric = datatype(
        "decimalItemType",
        FactValueType::Numeric(NumericDatatype::Decimal),
    );
    let customer = DimensionId::new(TAXONOMY_NAMESPACE, "CustomerAxis").unwrap();
    let typed = DimensionDeclaration::typed(
        package.span(package.entry_point(), 0..1).unwrap(),
        package.span(package.entry_point(), 1..2).unwrap(),
        customer.clone(),
        concept("CustomerDomain"),
        TypedDimensionDatatype::new(
            DatatypeId::new("http://www.w3.org/2001/XMLSchema", "integer").unwrap(),
            TypedValueType::Integer,
        ),
        false,
    );
    let typed_taxonomy = taxonomy_with(
        &package,
        Basis::IFRS,
        [concept_declaration(
            &package,
            revenue.clone(),
            numeric.clone(),
            ConceptPeriodType::Instant,
            false,
            true,
        )],
        [typed],
    );
    let wrong_domain = candidate_with_dimension(
        "wrong_domain",
        revenue.clone(),
        DimensionAspect::typed(
            customer.clone(),
            concept("OtherDomain"),
            TypedDimensionValue::new("1").unwrap(),
        ),
    );
    assert!(matches!(
        validation_error(&package, &typed_taxonomy, wrong_domain),
        InvalidSemanticFact::TypedDimensionDomainMismatch { .. }
    ));
    let invalid_typed = candidate_with_dimension(
        "typed",
        revenue.clone(),
        DimensionAspect::typed(
            customer.clone(),
            concept("CustomerDomain"),
            TypedDimensionValue::new("1.5").unwrap(),
        ),
    );
    assert!(matches!(
        validation_error(&package, &typed_taxonomy, invalid_typed),
        InvalidSemanticFact::InvalidTypedDimensionValue { .. }
    ));
    let nil_typed = candidate_with_dimension(
        "nil_typed",
        revenue,
        DimensionAspect::typed(
            customer,
            concept("CustomerDomain"),
            TypedDimensionValue::nil(),
        ),
    );
    assert!(matches!(
        validation_error(&package, &typed_taxonomy, nil_typed),
        InvalidSemanticFact::TypedDimensionNilNotAllowed { .. }
    ));
}
