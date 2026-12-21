use super::*;

#[test]
fn temporal_policies_derive_membership_across_filing_packages() {
    let original_package = package(b"original fact");
    let amended_package = package(b"amended fact");
    let original = reported_fact(
        &original_package,
        "original",
        entity(),
        "2025-01-02T00:00:00Z",
    );
    let amended = reported_fact(
        &amended_package,
        "amended",
        entity(),
        "2025-02-02T00:00:00Z",
    );
    let collection =
        SemanticFactCollection::try_from_records([amended.clone(), original.clone()]).unwrap();
    let request = request_for(&amended, &amended_package);

    let originally_reported = StatementView::resolve(
        &request,
        &collection,
        StatementTemporalPolicy::OriginallyReported {
            knowledge_time: KnowledgeTimeBasis::LocalIngestion,
        },
    )
    .unwrap();
    assert_eq!(
        originally_reported.facts().collect::<Vec<_>>(),
        vec![original.value().id()]
    );

    let before_amendment = StatementView::resolve(
        &request,
        &collection,
        StatementTemporalPolicy::LatestKnown {
            knowledge_time: KnowledgeTimeBasis::LocalIngestion,
            as_of: time("2025-01-31T23:59:59Z"),
        },
    )
    .unwrap();
    assert_eq!(
        before_amendment.facts().collect::<Vec<_>>(),
        vec![original.value().id()]
    );

    let current = StatementView::resolve(
        &request,
        &collection,
        StatementTemporalPolicy::LatestCurrentlyKnown {
            knowledge_time: KnowledgeTimeBasis::LocalIngestion,
        },
    )
    .unwrap();
    assert_eq!(
        current.facts().collect::<Vec<_>>(),
        vec![amended.value().id()]
    );

    let all = StatementView::resolve(
        &request,
        &collection,
        StatementTemporalPolicy::AllOccurrences,
    )
    .unwrap();
    assert_eq!(all.facts().count(), 2);
    assert_eq!(
        all.temporal_policy(),
        StatementTemporalPolicy::AllOccurrences
    );
}

#[test]
fn latest_known_before_first_occurrence_is_an_empty_view() {
    let package = package(b"future fact");
    let fact = reported_fact(&package, "future", entity(), "2025-01-02T00:00:00Z");
    let collection = SemanticFactCollection::try_from_records([fact.clone()]).unwrap();
    let request = request_for(&fact, &package);

    let view = StatementView::resolve(
        &request,
        &collection,
        StatementTemporalPolicy::LatestKnown {
            knowledge_time: KnowledgeTimeBasis::LocalIngestion,
            as_of: time("2025-01-01T00:00:00Z"),
        },
    )
    .unwrap();
    assert_eq!(view.facts().count(), 0);
}

#[test]
fn tied_latest_occurrences_remain_visible_as_conflicts() {
    let first_package = package(b"first tied fact");
    let second_package = package(b"second tied fact");
    let first = reported_fact(&first_package, "first", entity(), "2025-01-02T00:00:00Z");
    let second = reported_fact(&second_package, "second", entity(), "2025-01-02T00:00:00Z");
    let collection =
        SemanticFactCollection::try_from_records([first.clone(), second.clone()]).unwrap();
    let request = request_for(&second, &second_package);

    let view = StatementView::resolve(
        &request,
        &collection,
        StatementTemporalPolicy::LatestCurrentlyKnown {
            knowledge_time: KnowledgeTimeBasis::LocalIngestion,
        },
    )
    .unwrap();
    assert_eq!(view.facts().count(), 2);
}

#[test]
fn unit_and_language_are_part_of_restatement_matching() {
    let package = package(b"different semantic aspects");
    let numeric_concept = concept("Measure");
    let decimal = datatype(
        "decimalItemType",
        FactValueType::Numeric(NumericDatatype::Decimal),
    );
    let pure = validated_fact(
        &package,
        "pure",
        entity(),
        "2025-01-02T00:00:00Z",
        numeric_concept.clone(),
        decimal.clone(),
        ReportedFactValue::numeric(UnitExpr::pure(), None),
    );
    let shares = validated_fact(
        &package,
        "shares",
        entity(),
        "2025-01-03T00:00:00Z",
        numeric_concept,
        decimal,
        ReportedFactValue::numeric(UnitExpr::shares(), None),
    );

    let text_concept = concept("Disclosure");
    let text_datatype = datatype(
        "stringItemType",
        FactValueType::Text(LanguageUsage::Optional),
    );
    let english = validated_fact(
        &package,
        "english",
        entity(),
        "2025-01-02T00:00:00Z",
        text_concept.clone(),
        text_datatype.clone(),
        ReportedFactValue::non_numeric(Some(crate::LanguageTag::new("en").unwrap()), None),
    );
    let french = validated_fact(
        &package,
        "french",
        entity(),
        "2025-01-03T00:00:00Z",
        text_concept,
        text_datatype,
        ReportedFactValue::non_numeric(Some(crate::LanguageTag::new("fr").unwrap()), None),
    );
    let collection =
        SemanticFactCollection::try_from_records([pure.clone(), shares, english.clone(), french])
            .unwrap();

    let pure_view = StatementView::resolve(
        &request_for(&pure, &package),
        &collection,
        StatementTemporalPolicy::AllOccurrences,
    )
    .unwrap();
    assert_eq!(
        pure_view.facts().collect::<Vec<_>>(),
        vec![pure.value().id()]
    );
    let english_view = StatementView::resolve(
        &request_for(&english, &package),
        &collection,
        StatementTemporalPolicy::AllOccurrences,
    )
    .unwrap();
    assert_eq!(
        english_view.facts().collect::<Vec<_>>(),
        vec![english.value().id()]
    );
}
