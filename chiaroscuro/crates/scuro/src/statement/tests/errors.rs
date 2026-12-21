use super::*;

#[test]
fn resolution_rejects_unknown_mixed_entity_and_missing_clock_claims() {
    let package = package(b"validation failures");
    let fact = reported_fact(&package, "fact_1", entity(), "2025-01-02T00:00:00Z");
    let collection = SemanticFactCollection::try_from_records([fact.clone()]).unwrap();
    let unknown = FilingFactId::new(package.id(), FactOccurrenceId::new("unknown").unwrap());
    let unknown_request = StatementSelectionRequest::from_preselected(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        entity(),
        [unknown.clone()],
        [],
    )
    .unwrap();
    assert_eq!(
        StatementView::resolve(
            &unknown_request,
            &collection,
            StatementTemporalPolicy::AllOccurrences,
        ),
        Err(InvalidStatementView::UnknownFact { fact: unknown })
    );

    let other_entity = ReportedEntityId::new("https://example.com/entities", "other").unwrap();
    let mixed_request = StatementSelectionRequest::from_preselected(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        other_entity,
        [fact.value().id().clone()],
        [],
    )
    .unwrap();
    assert_eq!(
        StatementView::resolve(
            &mixed_request,
            &collection,
            StatementTemporalPolicy::AllOccurrences,
        ),
        Err(InvalidStatementView::EntityMismatch {
            fact: fact.value().id().clone(),
        })
    );

    let request = request_for(&fact, &package);
    assert_eq!(
        StatementView::resolve(
            &request,
            &collection,
            StatementTemporalPolicy::OriginallyReported {
                knowledge_time: KnowledgeTimeBasis::FilingAcceptance,
            },
        ),
        Err(InvalidStatementView::MissingKnowledgeTime {
            fact: fact.value().id().clone(),
            knowledge_time: KnowledgeTimeBasis::FilingAcceptance,
        })
    );
}
