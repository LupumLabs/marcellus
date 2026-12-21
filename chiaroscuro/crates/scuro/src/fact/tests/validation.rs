use super::*;

#[test]
fn validation_rejects_unproved_concept_period_and_nil_claims() {
    let fact_package = package(b"fact validation");
    let other_package = package(b"other taxonomy");
    let revenue = concept("Revenue");
    let numeric = datatype(
        "decimalItemType",
        FactValueType::Numeric(NumericDatatype::Decimal),
    );
    let nil_candidate = || {
        candidate(
            "fact_1",
            revenue.clone(),
            ReportedFactValue::numeric(UnitExpr::pure(), None),
        )
    };

    let other_taxonomy = taxonomy(&other_package, revenue.clone(), numeric.clone(), true);
    assert!(matches!(
        validation_error(&fact_package, &other_taxonomy, nil_candidate()),
        InvalidSemanticFact::TaxonomyPackageMismatch { .. }
    ));

    let unknown_taxonomy = taxonomy(&fact_package, concept("Other"), numeric.clone(), true);
    assert_eq!(
        validation_error(&fact_package, &unknown_taxonomy, nil_candidate()),
        InvalidSemanticFact::UnknownConcept {
            concept: revenue.clone(),
        }
    );

    let abstract_taxonomy = taxonomy_with(
        &fact_package,
        Basis::IFRS,
        [concept_declaration(
            &fact_package,
            revenue.clone(),
            numeric.clone(),
            ConceptPeriodType::Instant,
            true,
            true,
        )],
        [],
    );
    assert!(matches!(
        validation_error(&fact_package, &abstract_taxonomy, nil_candidate()),
        InvalidSemanticFact::AbstractConcept { .. }
    ));

    let duration_taxonomy = taxonomy_with(
        &fact_package,
        Basis::IFRS,
        [concept_declaration(
            &fact_package,
            revenue.clone(),
            numeric.clone(),
            ConceptPeriodType::Duration,
            false,
            true,
        )],
        [],
    );
    assert!(matches!(
        validation_error(&fact_package, &duration_taxonomy, nil_candidate()),
        InvalidSemanticFact::PeriodTypeMismatch { .. }
    ));

    let non_nillable = taxonomy(&fact_package, revenue.clone(), numeric, false);
    assert!(matches!(
        validation_error(&fact_package, &non_nillable, nil_candidate()),
        InvalidSemanticFact::NilNotAllowed { .. }
    ));
}

#[test]
fn validation_enforces_numeric_datatype_unit_and_value_rules() {
    let package = package(b"datatype validation");
    let amount = concept("Amount");
    let number = |value: &str| {
        ReportedNumber::new(
            value.parse().unwrap(),
            crate::ReportedAccuracy::Exact(ExactAccuracySource::Decimals),
        )
    };

    let monetary = taxonomy(
        &package,
        amount.clone(),
        datatype(
            "monetaryItemType",
            FactValueType::Numeric(NumericDatatype::Monetary),
        ),
        true,
    );
    let wrong_unit = candidate(
        "amount",
        amount.clone(),
        ReportedFactValue::numeric(UnitExpr::pure(), Some(number("1"))),
    );
    assert!(matches!(
        validation_error(&package, &monetary, wrong_unit),
        InvalidSemanticFact::InvalidNumericUnit { .. }
    ));

    let integer = taxonomy(
        &package,
        amount.clone(),
        datatype(
            "integerItemType",
            FactValueType::Numeric(NumericDatatype::Integer),
        ),
        true,
    );
    let fractional = candidate(
        "amount",
        amount.clone(),
        ReportedFactValue::numeric(UnitExpr::pure(), Some(number("1.5"))),
    );
    assert!(matches!(
        validation_error(&package, &integer, fractional),
        InvalidSemanticFact::InvalidNumericValue { .. }
    ));

    for (name, kind, wrong_unit, valid_unit) in [
        (
            "UnsupportedMoney",
            NumericDatatype::Monetary,
            UnitExpr::pure(),
            UnitExpr::money(Currency::USD),
        ),
        (
            "UnsupportedShares",
            NumericDatatype::Shares,
            UnitExpr::pure(),
            UnitExpr::shares(),
        ),
        (
            "UnsupportedPure",
            NumericDatatype::Pure,
            UnitExpr::shares(),
            UnitExpr::pure(),
        ),
    ] {
        let concept = concept(name);
        let taxonomy = taxonomy(
            &package,
            concept.clone(),
            datatype(
                "unsupportedNumericItemType",
                FactValueType::Unsupported(UnsupportedFactValueType::Numeric(kind)),
            ),
            true,
        );
        let wrong = candidate(
            name,
            concept.clone(),
            ReportedFactValue::numeric(wrong_unit, None),
        );
        assert!(matches!(
            validation_error(&package, &taxonomy, wrong),
            InvalidSemanticFact::InvalidNumericUnit { .. }
        ));
        let valid = candidate(name, concept, ReportedFactValue::numeric(valid_unit, None));
        assert!(
            package
                .raw_record(package.entry_point(), 0..1, valid)
                .unwrap()
                .validate_fact(&taxonomy)
                .is_ok()
        );
    }
}

#[test]
fn validation_enforces_non_numeric_datatype_and_language_rules() {
    let package = package(b"non-numeric datatype validation");
    let disclosure = concept("Disclosure");
    let required_language = taxonomy(
        &package,
        disclosure.clone(),
        datatype(
            "stringItemType",
            FactValueType::Text(LanguageUsage::Required),
        ),
        true,
    );
    let missing_language = candidate(
        "disclosure",
        disclosure.clone(),
        ReportedFactValue::non_numeric(None, None),
    );
    assert!(matches!(
        validation_error(&package, &required_language, missing_language),
        InvalidSemanticFact::MissingLanguage { .. }
    ));
    let forbidden_language = taxonomy(
        &package,
        disclosure.clone(),
        datatype(
            "stringItemType",
            FactValueType::Text(LanguageUsage::Forbidden),
        ),
        true,
    );
    let unexpected_language = candidate(
        "localized_disclosure",
        disclosure,
        ReportedFactValue::non_numeric(Some(LanguageTag::new("en").unwrap()), None),
    );
    assert!(matches!(
        validation_error(&package, &forbidden_language, unexpected_language),
        InvalidSemanticFact::UnexpectedLanguage { .. }
    ));

    let flag = concept("Flag");
    let boolean = taxonomy(
        &package,
        flag.clone(),
        datatype(
            "booleanItemType",
            FactValueType::NonText(NonTextDatatype::Boolean),
        ),
        true,
    );
    let invalid_boolean = candidate(
        "flag",
        flag,
        ReportedFactValue::non_numeric(None, Some(NonNumericFactValue::new("yes").unwrap())),
    );
    assert!(matches!(
        validation_error(&package, &boolean, invalid_boolean),
        InvalidSemanticFact::InvalidNonTextValue { .. }
    ));

    let unsupported = concept("Unsupported");
    let unsupported_taxonomy = taxonomy(
        &package,
        unsupported.clone(),
        datatype(
            "customItemType",
            FactValueType::Unsupported(UnsupportedFactValueType::NonText),
        ),
        true,
    );
    assert!(matches!(
        validation_error(
            &package,
            &unsupported_taxonomy,
            candidate(
                "unsupported_value",
                unsupported.clone(),
                ReportedFactValue::non_numeric(
                    None,
                    Some(NonNumericFactValue::new("value").unwrap()),
                ),
            ),
        ),
        InvalidSemanticFact::UnsupportedConceptDatatype { .. }
    ));
    let nil = candidate(
        "unsupported_nil",
        unsupported,
        ReportedFactValue::non_numeric(None, None),
    );
    assert!(
        package
            .raw_record(package.entry_point(), 0..1, nil)
            .unwrap()
            .validate_fact(&unsupported_taxonomy)
            .is_ok()
    );
}
