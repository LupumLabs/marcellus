use super::*;
use crate::{
    FactOccurrenceId, LanguageTag, SourceDocument, SourcePackage, SourcePackageId,
    SourcePackagePath,
};
use proptest::prelude::*;
use rust_decimal::Decimal;

mod budgets;
mod dimensional_calculation;
mod network_rules;
mod resources;

const ROLE: &str = "https://example.com/role/balance-sheet";
const LABEL_ROLE: &str = "http://www.xbrl.org/2003/role/label";
const FOOTNOTE_ROLE: &str = "http://www.xbrl.org/2003/role/footnote";
const LINK_NAMESPACE: &str = "http://www.xbrl.org/2003/linkbase";

fn presentation_link() -> LinkElementName {
    LinkElementName::new(LINK_NAMESPACE, "presentationLink").unwrap()
}

fn presentation_arc() -> ArcElementName {
    ArcElementName::new(LINK_NAMESPACE, "presentationArc").unwrap()
}

fn definition_link() -> LinkElementName {
    LinkElementName::new(LINK_NAMESPACE, "definitionLink").unwrap()
}

fn definition_arc() -> ArcElementName {
    ArcElementName::new(LINK_NAMESPACE, "definitionArc").unwrap()
}

fn label_link() -> LinkElementName {
    LinkElementName::new(LINK_NAMESPACE, "labelLink").unwrap()
}

fn label_arc() -> ArcElementName {
    ArcElementName::new(LINK_NAMESPACE, "labelArc").unwrap()
}

fn footnote_link() -> LinkElementName {
    LinkElementName::new(LINK_NAMESPACE, "footnoteLink").unwrap()
}

fn footnote_arc() -> ArcElementName {
    ArcElementName::new(LINK_NAMESPACE, "footnoteArc").unwrap()
}

fn language() -> LanguageTag {
    LanguageTag::new("en").unwrap()
}

fn presentation_network(
    package: SourcePackageId,
    link_role: LinkRoleUri,
    arcrole: ArcroleUri,
    relationships: impl IntoIterator<Item = RelationshipCandidate<PresentationRelationship>>,
) -> Result<PresentationNetwork, InvalidRelationshipNetwork> {
    PresentationNetwork::new(
        package,
        presentation_link(),
        presentation_arc(),
        link_role,
        arcrole,
        relationships,
    )
}

fn dimensional_network(
    package: SourcePackageId,
    link_role: LinkRoleUri,
    arcrole: ArcroleUri,
    relationships: impl IntoIterator<Item = RelationshipCandidate<DimensionalRelationship>>,
) -> Result<DimensionalNetwork, InvalidRelationshipNetwork> {
    DimensionalNetwork::new(
        package,
        definition_link(),
        definition_arc(),
        link_role,
        arcrole,
        relationships,
    )
}

fn definition_network(
    package: SourcePackageId,
    link_role: LinkRoleUri,
    arcrole: ArcroleUri,
    relationships: impl IntoIterator<Item = RelationshipCandidate<DefinitionRelationship>>,
) -> Result<DefinitionNetwork, InvalidRelationshipNetwork> {
    DefinitionNetwork::new(
        package,
        definition_link(),
        definition_arc(),
        link_role,
        arcrole,
        relationships,
    )
}

fn label_network(
    package: SourcePackageId,
    link_role: LinkRoleUri,
    arcrole: ArcroleUri,
    resources: impl IntoIterator<Item = LabelResource>,
    relationships: impl IntoIterator<Item = RelationshipCandidate<LabelRelationship>>,
) -> Result<LabelNetwork, InvalidRelationshipNetwork> {
    LabelNetwork::new(
        package,
        label_link(),
        label_arc(),
        link_role,
        arcrole,
        resources,
        relationships,
    )
}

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

fn concepts() -> (ConceptId, ConceptId) {
    (
        ConceptId::new("https://example.com/taxonomy", "Assets").unwrap(),
        ConceptId::new("https://example.com/taxonomy", "CurrentAssets").unwrap(),
    )
}

fn source(package: &SourcePackage, range: std::ops::Range<u64>) -> RelationshipSource {
    RelationshipSource::new(package.span(package.entry_point(), range).unwrap(), 0, []).unwrap()
}

fn candidate<R>(source: RelationshipSource, relationship: R) -> RelationshipCandidate<R> {
    RelationshipCandidate::new(
        source,
        ArcUse::Optional,
        RelationshipPriority::default(),
        RelationshipOrder::default(),
        ArcEquivalenceAttributes::default(),
        relationship,
    )
}

fn candidate_with<R>(
    source: RelationshipSource,
    arc_use: ArcUse,
    priority: &str,
    relationship: R,
) -> RelationshipCandidate<R> {
    RelationshipCandidate::new(
        source,
        arc_use,
        RelationshipPriority::new(priority).unwrap(),
        RelationshipOrder::default(),
        ArcEquivalenceAttributes::default(),
        relationship,
    )
}

#[test]
fn relationship_uris_are_bounded_absolute_and_revalidated() {
    let role = LinkRoleUri::new(&format!("  {ROLE}\n")).unwrap();
    assert_eq!(role.as_str(), ROLE);
    assert_eq!(
        serde_json::from_str::<LinkRoleUri>(&serde_json::to_string(&role).unwrap()).unwrap(),
        role
    );
    assert_eq!(
        LinkRoleUri::new("roles/balance-sheet"),
        Err(InvalidRelationshipUri::Relative)
    );
    assert_eq!(
        ArcroleUri::new("https://example.com/arc role"),
        Err(InvalidRelationshipUri::Whitespace)
    );
}

#[test]
fn priorities_are_bounded_canonical_xsd_integers() {
    let large = RelationshipPriority::new(" \t+0002147483648\r\n").unwrap();
    assert_eq!(large.as_str(), "2147483648");
    assert_eq!(
        RelationshipPriority::new("-000").unwrap(),
        RelationshipPriority::default()
    );
    assert!(RelationshipPriority::new("-2147483649").unwrap() < RelationshipPriority::default());
    assert!(RelationshipPriority::default() < large);

    let json = serde_json::to_string(&large).unwrap();
    assert_eq!(json, r#""2147483648""#);
    assert_eq!(
        serde_json::from_str::<RelationshipPriority>(&json).unwrap(),
        large
    );
    assert_eq!(
        RelationshipPriority::new("+"),
        Err(InvalidRelationshipPriority::MissingDigits)
    );
    assert_eq!(
        RelationshipPriority::new("1 2"),
        Err(InvalidRelationshipPriority::InvalidCharacter { index: 1 })
    );
    assert_eq!(
        RelationshipPriority::new(&"9".repeat(RelationshipPriority::MAX_DIGITS + 1)),
        Err(InvalidRelationshipPriority::TooManyDigits {
            digits: RelationshipPriority::MAX_DIGITS + 1,
            maximum: RelationshipPriority::MAX_DIGITS,
        })
    );
    assert_eq!(
        RelationshipPriority::new(&" ".repeat(RelationshipPriority::MAX_LEXICAL_BYTES + 1)),
        Err(InvalidRelationshipPriority::TooLong {
            length: RelationshipPriority::MAX_LEXICAL_BYTES + 1,
            maximum: RelationshipPriority::MAX_LEXICAL_BYTES,
        })
    );
}

proptest! {
    #[test]
    fn arbitrary_uri_and_text_construction_is_total(uri in ".{0,8192}", text in ".{0,70000}") {
        let _ = LinkRoleUri::new(&uri);
        let _ = ArcroleUri::new(&uri);
        let _ = RelationshipPriority::new(&text);
        let _ = RelationshipText::new(&text);
    }

    #[test]
    fn base_set_classification_follows_highest_priority_prohibition(
        cases in prop::collection::vec((any::<i16>(), any::<bool>()), 1..32),
    ) {
        let bytes = vec![b'x'; cases.len()];
        let package = package(&bytes);
        let (parent, child) = concepts();
        let edge = PresentationRelationship::new(parent, child, None);
        let candidates = cases.iter().enumerate().map(|(index, (priority, prohibited))| {
            let start = u64::try_from(index).unwrap();
            let priority = priority.to_string();
            candidate_with(
                source(&package, start..start + 1),
                if *prohibited { ArcUse::Prohibited } else { ArcUse::Optional },
                &priority,
                edge.clone(),
            )
        });
        let network = presentation_network(
            package.id(),
            LinkRoleUri::new(ROLE).unwrap(),
            ArcroleUri::new(ArcroleUri::PARENT_CHILD).unwrap(),
            candidates,
        )
        .unwrap();
        let highest = cases.iter().map(|(priority, _)| *priority).max().unwrap();
        let highest_is_prohibiting = cases
            .iter()
            .any(|(priority, prohibited)| *priority == highest && *prohibited);

        prop_assert_eq!(
            network.effective_relationships().count(),
            usize::from(!highest_is_prohibiting)
        );
        let use_matches_disposition = network.source_relationships().all(|occurrence| {
            (occurrence.arc_use() == ArcUse::Prohibited)
                == (occurrence.disposition() == RelationshipDisposition::Prohibiting)
        });
        prop_assert!(use_matches_disposition);
    }
}
