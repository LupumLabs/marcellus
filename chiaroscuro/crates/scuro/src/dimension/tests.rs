use super::*;
use proptest::prelude::*;

const US_GAAP_NAMESPACE: &str = "http://fasb.org/us-gaap/2026";
const IFRS_NAMESPACE: &str = "https://xbrl.ifrs.org/taxonomy/2025-03-27/ifrs-full";

fn explicit_aspect(namespace: &str, axis: &str, member: &str) -> DimensionAspect {
    DimensionAspect::explicit(
        DimensionId::new(namespace, axis).unwrap(),
        ConceptId::new(namespace, member).unwrap(),
    )
}

#[test]
fn gaap_ifrs_and_extension_axes_remain_distinct() {
    let gaap = explicit_aspect(US_GAAP_NAMESPACE, "LegalEntityAxis", "ParentCompanyMember");
    let ifrs = explicit_aspect(IFRS_NAMESPACE, "LegalEntityAxis", "ParentCompanyMember");
    let extension = explicit_aspect(
        "https://example.com/taxonomy/2026",
        "LegalEntityAxis",
        "ParentCompanyMember",
    );

    let dimensions = ReportedDimensions::try_from_aspects([extension, ifrs, gaap]).unwrap();
    assert_eq!(dimensions.len(), 3);
}

#[test]
fn dimension_order_is_canonical_and_duplicate_axes_are_rejected() {
    let first = explicit_aspect(US_GAAP_NAMESPACE, "ClassOfStockAxis", "CommonStockMember");
    let second = explicit_aspect(US_GAAP_NAMESPACE, "LegalEntityAxis", "ParentCompanyMember");
    let forward = ReportedDimensions::try_from_aspects([first.clone(), second.clone()]).unwrap();
    let reverse = ReportedDimensions::try_from_aspects([second.clone(), first.clone()]).unwrap();
    assert_eq!(forward, reverse);
    assert_eq!(
        serde_json::to_string(&forward).unwrap(),
        serde_json::to_string(&reverse).unwrap()
    );

    let duplicated_dimension = first.dimension().clone();
    assert_eq!(
        ReportedDimensions::try_from_aspects([first.clone(), first]),
        Err(InvalidReportedDimensions::DuplicateDimension {
            dimension: duplicated_dimension,
        })
    );
}

#[test]
fn omitted_default_stays_distinct_from_a_reported_member() {
    let omitted = ReportedDimensions::default();
    let reported = ReportedDimensions::try_from_aspects([explicit_aspect(
        IFRS_NAMESPACE,
        "ConsolidationItemsAxis",
        "ConsolidatedMember",
    )])
    .unwrap();

    assert!(omitted.is_empty());
    assert_ne!(omitted, reported);
}

#[test]
fn typed_nil_empty_and_non_empty_values_are_distinct() {
    let nil = TypedDimensionValue::nil();
    let empty = TypedDimensionValue::new("").unwrap();
    let value = TypedDimensionValue::new("North America").unwrap();

    assert!(nil.is_nil());
    assert_eq!(empty.value(), Some(""));
    assert_eq!(value.value(), Some("North America"));
    assert_ne!(nil, empty);

    for typed in [nil, empty, value] {
        let json = serde_json::to_string(&typed).unwrap();
        assert_eq!(
            serde_json::from_str::<TypedDimensionValue>(&json).unwrap(),
            typed
        );
    }
}

#[test]
fn typed_values_are_bounded_and_xml_compatible() {
    assert_eq!(
        TypedDimensionValue::new(&"x".repeat(TypedDimensionValue::MAX_BYTES + 1)),
        Err(InvalidTypedDimensionValue::TooLong {
            length: TypedDimensionValue::MAX_BYTES + 1,
            maximum: TypedDimensionValue::MAX_BYTES,
        })
    );
    assert_eq!(
        TypedDimensionValue::new("bad\0value"),
        Err(InvalidTypedDimensionValue::InvalidCharacter { index: 3 })
    );
    assert!(TypedDimensionValue::new("line one\nline two").is_ok());
}

#[test]
fn dimension_sets_are_bounded_on_construction_and_deserialization() {
    let aspects = (0..=ReportedDimensions::MAX_DIMENSIONS)
        .map(|index| {
            explicit_aspect(
                US_GAAP_NAMESPACE,
                &format!("Axis{index}"),
                "CommonStockMember",
            )
        })
        .collect::<Vec<_>>();
    assert_eq!(
        ReportedDimensions::try_from_aspects(aspects.clone()),
        Err(InvalidReportedDimensions::TooManyDimensions {
            maximum: ReportedDimensions::MAX_DIMENSIONS,
        })
    );
    let json = serde_json::to_string(&aspects).unwrap();
    assert!(serde_json::from_str::<ReportedDimensions>(&json).is_err());
}

#[test]
fn json_deserialization_revalidates_axis_uniqueness() {
    let aspect = explicit_aspect(US_GAAP_NAMESPACE, "ClassOfStockAxis", "CommonStockMember");
    let json = serde_json::to_string(&[aspect.clone(), aspect]).unwrap();
    assert!(serde_json::from_str::<ReportedDimensions>(&json).is_err());
}

proptest! {
    #[test]
    fn dimension_set_round_trip_and_equality_ignore_source_order(
        local_names in proptest::collection::btree_set("[A-Z][A-Za-z0-9]{0,15}", 0..16),
    ) {
        let forward = local_names
            .iter()
            .map(|name| explicit_aspect(US_GAAP_NAMESPACE, name, "CommonStockMember"))
            .collect::<Vec<_>>();
        let reverse = forward.iter().cloned().rev().collect::<Vec<_>>();
        let forward = ReportedDimensions::try_from_aspects(forward).unwrap();
        let reverse = ReportedDimensions::try_from_aspects(reverse).unwrap();
        prop_assert_eq!(&forward, &reverse);

        let json = serde_json::to_string(&forward).unwrap();
        prop_assert_eq!(serde_json::from_str::<ReportedDimensions>(&json).unwrap(), forward);
    }
}
