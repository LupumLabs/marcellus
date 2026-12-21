use super::validation::{is_xsd_decimal, is_xsd_integer};
use super::*;
use crate::{
    Basis, ConceptDeclaration, ConceptId, ConceptPeriodType, Currency, DatatypeId, DimensionAspect,
    DimensionDeclaration, DimensionId, ExactAccuracySource, FactDatatype, FactOccurrenceId,
    FactPeriod, FactValueType, KnowledgeTime, LanguageTag, LanguageUsage, NonTextDatatype,
    NumericDatatype, ReportedDimensions, ReportedEntityId, ReportedNumber, SourceDocument,
    SourcePackage, SourcePackagePath, TypedDimensionDatatype, TypedDimensionValue, TypedValueType,
    UnitExpr, UnsupportedFactValueType,
};
use proptest::prelude::*;
use rust_decimal::Decimal;

mod collection;
mod dimensions;
mod validation;
mod values;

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

fn taxonomy(
    package: &SourcePackage,
    concept: ConceptId,
    datatype: FactDatatype,
    nillable: bool,
) -> TaxonomySet {
    taxonomy_with(
        package,
        Basis::IFRS,
        [concept_declaration(
            package,
            concept,
            datatype,
            ConceptPeriodType::Instant,
            false,
            nillable,
        )],
        [],
    )
}

fn concept_declaration(
    package: &SourcePackage,
    concept: ConceptId,
    datatype: FactDatatype,
    period_type: ConceptPeriodType,
    abstract_item: bool,
    nillable: bool,
) -> ConceptDeclaration {
    let source = package.span(package.entry_point(), 0..1).unwrap();
    ConceptDeclaration::new(
        source,
        concept,
        datatype,
        period_type,
        abstract_item,
        nillable,
    )
}

fn taxonomy_with(
    package: &SourcePackage,
    basis: Basis,
    concepts: impl IntoIterator<Item = ConceptDeclaration>,
    dimensions: impl IntoIterator<Item = DimensionDeclaration>,
) -> TaxonomySet {
    TaxonomySet::try_new(package, basis, concepts, dimensions).unwrap()
}

fn candidate(occurrence: &str, concept: ConceptId, value: ReportedFactValue) -> FactCandidate {
    FactCandidate::new(
        FactOccurrenceId::new(occurrence).unwrap(),
        concept,
        ReportedEntityId::new("https://example.com/entities", "entity-1").unwrap(),
        FactPeriod::instant("2025-01-01T00:00:00".parse().unwrap()),
        ReportedDimensions::default(),
        value,
        FactKnowledgeTimes::new(time("2025-01-02T00:00:00Z")),
    )
}

fn candidate_with_dimension(
    occurrence: &str,
    concept: ConceptId,
    aspect: DimensionAspect,
) -> FactCandidate {
    FactCandidate::new(
        FactOccurrenceId::new(occurrence).unwrap(),
        concept,
        ReportedEntityId::new("https://example.com/entities", "entity-1").unwrap(),
        FactPeriod::instant("2025-01-01T00:00:00".parse().unwrap()),
        ReportedDimensions::try_from_aspects([aspect]).unwrap(),
        ReportedFactValue::numeric(UnitExpr::pure(), None),
        FactKnowledgeTimes::new(time("2025-01-02T00:00:00Z")),
    )
}

fn fact(package: &SourcePackage, occurrence: &str) -> ValidatedFact {
    let concept = concept("Revenue");
    let value = ReportedFactValue::numeric(
        UnitExpr::pure(),
        Some(ReportedNumber::new(
            Decimal::ONE,
            crate::ReportedAccuracy::Exact(ExactAccuracySource::Decimals),
        )),
    );
    let taxonomy = taxonomy(
        package,
        concept.clone(),
        datatype(
            "pureItemType",
            FactValueType::Numeric(NumericDatatype::Pure),
        ),
        true,
    );
    package
        .raw_record(
            package.entry_point(),
            0..1,
            candidate(occurrence, concept, value),
        )
        .unwrap()
        .validate_fact(&taxonomy)
        .unwrap()
}

fn validation_error(
    package: &SourcePackage,
    taxonomy: &TaxonomySet,
    candidate: FactCandidate,
) -> InvalidSemanticFact {
    package
        .raw_record(package.entry_point(), 0..1, candidate)
        .unwrap()
        .validate_fact(taxonomy)
        .unwrap_err()
        .into_parts()
        .1
}

#[test]
fn fact_identity_is_derived_from_verified_source() {
    let package = package(b"fact");
    let fact = fact(&package, "fact_1");
    let raw = fact.raw();
    let fact = fact.value();

    assert_eq!(fact.id().package(), package.id());
    assert_eq!(fact.source().document().package(), package.id());
    assert_eq!(fact.id().occurrence().as_str(), "fact_1");
    assert_eq!(fact.aspects().basis(), Basis::IFRS);
    assert_eq!(raw.concept(), fact.aspects().concept());
}

proptest! {
    #[test]
    fn typed_integer_validation_is_total_and_matches_xsd_lexical_shape(value in ".{0,256}") {
        let bytes = value.as_bytes();
        let digits = if matches!(bytes.first(), Some(b'+' | b'-')) {
            &bytes[1..]
        } else {
            bytes
        };
        let expected = !digits.is_empty() && digits.iter().all(u8::is_ascii_digit);
        prop_assert_eq!(is_xsd_integer(&value), expected);
    }
}
