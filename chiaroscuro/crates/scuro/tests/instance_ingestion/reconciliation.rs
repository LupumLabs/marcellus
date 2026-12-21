use super::*;

#[test]
fn parser_facts_reconcile_with_declared_accuracy() {
    let (_, report) = balance_reconciliation(true);

    assert_eq!(report.len(), 1);
    assert_eq!(
        report.iter().next().unwrap().outcome(),
        &ReconciliationOutcome::Satisfied
    );
}

#[test]
fn maximum_decimal_scale_reconciles_with_exact_intervals() {
    let entry = balance_instance(true).replace("decimals=\"0\"", "decimals=\"28\"");
    let (_, report) = reconcile_balance_instance(&entry);

    assert_eq!(
        report.iter().next().unwrap().outcome(),
        &ReconciliationOutcome::Satisfied
    );
}

#[test]
fn required_profile_assertions_report_missing_inputs() {
    let (_, report) = balance_reconciliation(false);

    assert_eq!(report.len(), 1);
    assert!(matches!(
        report.iter().next().unwrap().outcome(),
        ReconciliationOutcome::Indeterminate(
            IndeterminateReconciliation::MissingContributor { concept }
        ) if concept.local_name() == "Equity"
    ));
}

#[test]
fn disjoint_accuracy_intervals_violate_the_assertion() {
    let entry = balance_instance(true).replace(">100</t:Assets>", ">110</t:Assets>");
    let (_, report) = reconcile_balance_instance(&entry);

    assert_eq!(
        report.iter().next().unwrap().outcome(),
        &ReconciliationOutcome::Violated
    );
}

#[test]
fn unknown_reported_accuracy_is_indeterminate() {
    let entry = balance_instance(true).replace(
        "unitRef=\"pure\" decimals=\"0\">100</t:Assets>",
        "unitRef=\"pure\" precision=\"0\">100</t:Assets>",
    );
    let (_, report) = reconcile_balance_instance(&entry);

    assert!(matches!(
        report.iter().next().unwrap().outcome(),
        ReconciliationOutcome::Indeterminate(IndeterminateReconciliation::UnknownAccuracy { fact })
            if fact.occurrence().as_str() == "assets_1"
    ));
}

#[test]
fn inexact_weighted_products_are_evaluated_without_rounding() {
    let operand = "1.234567890123456";
    let rounded_product = "1.5241578753238817268709213839";
    let entry = balance_instance(true)
        .replace(
            "decimals=\"0\">100</t:Assets>",
            &format!("decimals=\"INF\">{rounded_product}</t:Assets>"),
        )
        .replace(
            "decimals=\"0\">40</t:Liabilities>",
            &format!("decimals=\"INF\">{operand}</t:Liabilities>"),
        )
        .replace(
            "decimals=\"0\">60</t:Equity>",
            "decimals=\"INF\">0</t:Equity>",
        );
    let weight = CalculationWeight::new(Decimal::from_str_exact(operand).unwrap()).unwrap();
    let (_, report) = reconcile_balance_instance_with_weight(&entry, weight);

    assert_eq!(
        report.iter().next().unwrap().outcome(),
        &ReconciliationOutcome::Violated
    );
}

#[test]
fn overflowing_partial_sums_cancel_before_interval_comparison() {
    let maximum = Decimal::MAX.to_string();
    let entry = balance_instance(true)
        .replace(
            "decimals=\"0\">100</t:Assets>",
            &format!("decimals=\"INF\">{maximum}</t:Assets>"),
        )
        .replace(
            "decimals=\"0\">40</t:Liabilities>",
            &format!("decimals=\"INF\">{maximum}</t:Liabilities>"),
        )
        .replace(
            "decimals=\"0\">60</t:Equity>",
            &format!(
                "decimals=\"INF\">{maximum}</t:Equity><t:Revenue id=\"revenue_1\" contextRef=\"current\" unitRef=\"pure\" decimals=\"INF\">{maximum}</t:Revenue>"
            ),
        );
    let package = package(&entry, "report.xml");
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let facts = InstanceParser::parse_and_validate(&package, &taxonomy, knowledge_times()).unwrap();
    let concept = |local_name| {
        scuro::ConceptId::new("https://example.com/taxonomy/2026", local_name).unwrap()
    };
    let relationship = |contributor, weight, expansion_index| {
        RelationshipCandidate::new(
            RelationshipSource::new(
                package.span(package.entry_point(), 0..1).unwrap(),
                expansion_index,
                [],
            )
            .unwrap(),
            ArcUse::Optional,
            RelationshipPriority::default(),
            RelationshipOrder::default(),
            ArcEquivalenceAttributes::default(),
            CalculationRelationship::new(
                concept("Assets"),
                concept(contributor),
                CalculationWeight::new(weight).unwrap(),
            ),
        )
    };
    let network = CalculationNetwork::new(
        package.id(),
        LinkElementName::new("http://www.xbrl.org/2003/linkbase", "calculationLink").unwrap(),
        ArcElementName::new("http://www.xbrl.org/2003/linkbase", "calculationArc").unwrap(),
        LinkRoleUri::new("https://example.com/role/balance-sheet").unwrap(),
        ArcroleUri::new(ArcroleUri::SUMMATION_ITEM).unwrap(),
        [
            relationship("Liabilities", Decimal::ONE, 0),
            relationship("Equity", Decimal::ONE, 1),
            relationship("Revenue", Decimal::NEGATIVE_ONE, 2),
        ],
    )
    .unwrap();
    let profile = ReconciliationProfile::from_calculation_networks([&network]).unwrap();
    let assets = facts
        .iter()
        .find(|fact| fact.aspects().concept().local_name() == "Assets")
        .unwrap();
    let request = StatementSelectionRequest::from_preselected(
        package.id(),
        LinkRoleUri::new("https://example.com/role/balance-sheet").unwrap(),
        assets.aspects().entity().clone(),
        facts.iter().map(|fact| fact.id().clone()),
        [network.id().clone()],
    )
    .unwrap();
    let statement =
        StatementView::resolve(&request, &facts, StatementTemporalPolicy::AllOccurrences).unwrap();

    assert_eq!(
        profile
            .evaluate(&statement, &facts)
            .unwrap()
            .iter()
            .next()
            .unwrap()
            .outcome(),
        &ReconciliationOutcome::Satisfied
    );
}

#[test]
fn unselected_assertions_report_network_not_selected() {
    let (_, report) = reconcile_balance_instance_with_selection(
        &balance_instance(true),
        CalculationWeight::new(Decimal::ONE).unwrap(),
        false,
    );

    assert_eq!(
        report.iter().next().unwrap().outcome(),
        &ReconciliationOutcome::Indeterminate(IndeterminateReconciliation::NetworkNotSelected)
    );
}

#[test]
fn self_referential_parser_assertions_are_unrepresentable() {
    let package = package(&balance_instance(true), "report.xml");
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let _facts =
        InstanceParser::parse_and_validate(&package, &taxonomy, knowledge_times()).unwrap();
    let assets = scuro::ConceptId::new("https://example.com/taxonomy/2026", "Assets").unwrap();
    let source =
        RelationshipSource::new(package.span(package.entry_point(), 0..1).unwrap(), 0, []).unwrap();
    let network = CalculationNetwork::new(
        package.id(),
        LinkElementName::new("http://www.xbrl.org/2003/linkbase", "calculationLink").unwrap(),
        ArcElementName::new("http://www.xbrl.org/2003/linkbase", "calculationArc").unwrap(),
        LinkRoleUri::new("https://example.com/role/balance-sheet").unwrap(),
        ArcroleUri::new(ArcroleUri::SUMMATION_ITEM).unwrap(),
        [RelationshipCandidate::new(
            source,
            ArcUse::Optional,
            RelationshipPriority::default(),
            RelationshipOrder::default(),
            ArcEquivalenceAttributes::default(),
            CalculationRelationship::new(
                assets.clone(),
                assets.clone(),
                CalculationWeight::new(Decimal::ONE).unwrap(),
            ),
        )],
    )
    .unwrap();

    assert!(matches!(
        ReconciliationProfile::from_calculation_networks([&network]),
        Err(scuro::InvalidReconciliationProfile::SelfContributor { total }) if total == assets
    ));
}

#[test]
fn custom_calculation_arcroles_do_not_mint_summation_laws() {
    let package = package(&balance_instance(true), "report.xml");
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let _facts =
        InstanceParser::parse_and_validate(&package, &taxonomy, knowledge_times()).unwrap();
    let custom = ArcroleUri::new("https://example.com/arcrole/unrelated-law").unwrap();
    let network = balance_calculation_with_arcrole(
        &package,
        CalculationWeight::new(Decimal::ONE).unwrap(),
        custom.as_str(),
    );

    assert!(matches!(
        ReconciliationProfile::from_calculation_networks([&network]),
        Err(scuro::InvalidReconciliationProfile::UnsupportedArcrole { arcrole })
            if arcrole == custom
    ));
}

#[test]
fn reconciliation_rejects_a_collection_that_changes_view_closure() {
    let duplicate = r#"<t:Assets id="assets_2" contextRef="current" unitRef="pure" decimals="0">101</t:Assets>"#;
    let entry = balance_instance(true).replace("</t:Assets>", &format!("</t:Assets>{duplicate}"));
    let package = package(&entry, "report.xml");
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let expanded =
        InstanceParser::parse_and_validate(&package, &taxonomy, knowledge_times()).unwrap();
    let original = SemanticFactCollection::try_from_records(
        expanded
            .records()
            .filter(|record| record.value().id().occurrence().as_str() != "assets_2")
            .cloned(),
    )
    .unwrap();
    let network = balance_calculation(&package, CalculationWeight::new(Decimal::ONE).unwrap());
    let profile = ReconciliationProfile::from_calculation_networks([&network]).unwrap();
    let assets = original
        .iter()
        .find(|fact| fact.aspects().concept().local_name() == "Assets")
        .unwrap();
    let request = StatementSelectionRequest::from_preselected(
        package.id(),
        LinkRoleUri::new("https://example.com/role/balance-sheet").unwrap(),
        assets.aspects().entity().clone(),
        original.iter().map(|fact| fact.id().clone()),
        [network.id().clone()],
    )
    .unwrap();
    let statement =
        StatementView::resolve(&request, &original, StatementTemporalPolicy::AllOccurrences)
            .unwrap();

    assert!(matches!(
        profile.evaluate(&statement, &expanded),
        Err(scuro::InvalidReconciliationEvaluation::CollectionMismatch)
    ));
}
