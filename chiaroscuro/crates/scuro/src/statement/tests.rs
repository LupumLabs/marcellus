use super::*;
use crate::fact::{
    FactCandidate, FactKnowledgeTimes, ReportedFactValue, SemanticFactCollection, ValidatedFact,
};
use crate::{
    ArcElementName, ArcUse, ArcroleUri, Basis, ConceptDeclaration, ConceptId, ConceptPeriodType,
    DatatypeId, FactDatatype, FactOccurrenceId, FactPeriod, FactValueType, KnowledgeTime,
    KnowledgeTimeBasis, LanguageUsage, LinkElementName, NumericDatatype, PresentationNetwork,
    PresentationRelationship, RelationshipCandidate, RelationshipOrder, RelationshipSource,
    ReportedDimensions, SourceDocument, SourcePackage, SourcePackagePath, TaxonomySet, UnitExpr,
};
use proptest::prelude::*;

mod errors;
mod request;
mod selection;

const ROLE: &str = "https://example.com/role/balance-sheet";
const ARCROLE: &str = "http://www.xbrl.org/2003/arcrole/parent-child";
const TAXONOMY_NAMESPACE: &str = "https://example.com/taxonomy/2026";
const XBRL_INSTANCE_NAMESPACE: &str = "http://www.xbrl.org/2003/instance";

fn package(bytes: &[u8]) -> SourcePackage {
    SourcePackage::new(
        SourceDocument::package(
            SourcePackagePath::new("report.xhtml").unwrap(),
            bytes.into(),
        )
        .unwrap(),
        [],
    )
    .unwrap()
}

fn network(package: &SourcePackage) -> PresentationNetwork {
    let source =
        RelationshipSource::new(package.span(package.entry_point(), 0..3).unwrap(), 0, []).unwrap();
    let parent = ConceptId::new("https://example.com/taxonomy", "Assets").unwrap();
    let child = ConceptId::new("https://example.com/taxonomy", "Cash").unwrap();
    let candidate = RelationshipCandidate::new(
        source,
        ArcUse::Optional,
        crate::RelationshipPriority::default(),
        RelationshipOrder::default(),
        crate::ArcEquivalenceAttributes::default(),
        PresentationRelationship::new(parent, child, None),
    );
    PresentationNetwork::new(
        package.id(),
        LinkElementName::new("http://www.xbrl.org/2003/linkbase", "presentationLink").unwrap(),
        ArcElementName::new("http://www.xbrl.org/2003/linkbase", "presentationArc").unwrap(),
        LinkRoleUri::new(ROLE).unwrap(),
        ArcroleUri::new(ARCROLE).unwrap(),
        [candidate],
    )
    .unwrap()
}

fn entity() -> ReportedEntityId {
    ReportedEntityId::new("https://www.sec.gov/CIK", "0000320193").unwrap()
}

fn time(value: &str) -> KnowledgeTime {
    value.parse().unwrap()
}

fn concept(local_name: &str) -> ConceptId {
    ConceptId::new(TAXONOMY_NAMESPACE, local_name).unwrap()
}

fn datatype(local_name: &str, value_type: FactValueType) -> FactDatatype {
    FactDatatype::new(
        DatatypeId::new(XBRL_INSTANCE_NAMESPACE, local_name).unwrap(),
        value_type,
    )
}

fn validated_fact(
    package: &SourcePackage,
    occurrence: &str,
    entity: ReportedEntityId,
    local_ingestion: &str,
    concept: ConceptId,
    datatype: FactDatatype,
    value: ReportedFactValue,
) -> ValidatedFact {
    let source = package.span(package.entry_point(), 0..1).unwrap();
    let taxonomy = TaxonomySet::try_new(
        package,
        Basis::US_GAAP,
        [ConceptDeclaration::new(
            source,
            concept.clone(),
            datatype,
            ConceptPeriodType::Instant,
            false,
            true,
        )],
        [],
    )
    .unwrap();
    let candidate = FactCandidate::new(
        FactOccurrenceId::new(occurrence).unwrap(),
        concept,
        entity,
        FactPeriod::instant("2025-01-01T00:00:00".parse().unwrap()),
        ReportedDimensions::default(),
        value,
        FactKnowledgeTimes::new(time(local_ingestion)),
    );
    package
        .raw_record(package.entry_point(), 0..1, candidate)
        .unwrap()
        .validate_fact(&taxonomy)
        .unwrap()
}

fn reported_fact(
    package: &SourcePackage,
    occurrence: &str,
    entity: ReportedEntityId,
    local_ingestion: &str,
) -> ValidatedFact {
    validated_fact(
        package,
        occurrence,
        entity,
        local_ingestion,
        concept("Assets"),
        datatype(
            "pureItemType",
            FactValueType::Numeric(NumericDatatype::Pure),
        ),
        ReportedFactValue::numeric(UnitExpr::pure(), None),
    )
}

fn request_for(fact: &ValidatedFact, package: &SourcePackage) -> StatementSelectionRequest {
    StatementSelectionRequest::from_preselected(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        entity(),
        [fact.value().id().clone()],
        [],
    )
    .unwrap()
}

proptest! {
    #[test]
    fn latest_known_membership_is_invariant_to_future_occurrences(
        past_seconds in 1i64..1_000_000,
        future_seconds in 1i64..1_000_000,
    ) {
        let original_package = package(b"point in time original");
        let future_package = package(b"point in time future");
        let cutoff = KnowledgeTime::from_unix_nanoseconds(0).unwrap();
        let past = KnowledgeTime::from_unix_nanoseconds(
            -i128::from(past_seconds) * 1_000_000_000,
        )
        .unwrap();
        let future = KnowledgeTime::from_unix_nanoseconds(
            i128::from(future_seconds) * 1_000_000_000,
        )
        .unwrap();
        let original = reported_fact(
            &original_package,
            "original",
            entity(),
            &past.to_string(),
        );
        let later = reported_fact(
            &future_package,
            "future",
            entity(),
            &future.to_string(),
        );
        let request = request_for(&original, &original_package);
        let policy = StatementTemporalPolicy::LatestKnown {
            knowledge_time: KnowledgeTimeBasis::LocalIngestion,
            as_of: cutoff,
        };
        let baseline = StatementView::resolve(
            &request,
            &SemanticFactCollection::try_from_records([original.clone()]).unwrap(),
            policy,
        )
        .unwrap();
        let with_future = StatementView::resolve(
            &request,
            &SemanticFactCollection::try_from_records([later, original]).unwrap(),
            policy,
        )
        .unwrap();

        prop_assert_eq!(
            baseline.facts().cloned().collect::<Vec<_>>(),
            with_future.facts().cloned().collect::<Vec<_>>(),
        );
    }
}
