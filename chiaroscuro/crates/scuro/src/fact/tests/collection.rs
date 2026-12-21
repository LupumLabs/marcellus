use std::mem;

use super::*;

#[test]
fn collections_are_canonical_and_occurrence_unique_per_package() {
    let first_package = package(b"first");
    let second_package = package(b"second");
    let first = fact(&first_package, "fact_1");
    let second = fact(&second_package, "fact_1");
    let collection =
        SemanticFactCollection::try_from_records([second.clone(), first.clone()]).unwrap();

    assert_eq!(collection.len(), 2);
    assert_eq!(collection.get(first.value().id()), Some(first.value()));
    assert_eq!(collection.get(second.value().id()), Some(second.value()));
    assert!(collection.retained_bytes() >= 2 * mem::size_of::<ValidatedFact>());
    assert_eq!(
        SemanticFactCollection::try_from_records([first.clone(), first]),
        Err(InvalidSemanticFactCollection::DuplicateOccurrence)
    );
}

#[test]
fn fact_and_collection_debug_omit_non_numeric_payloads() {
    let package = package(b"secret fact");
    let concept = concept("Disclosure");
    let payload = NonNumericFactValue::new("sensitive narrative").unwrap();
    let value = ReportedFactValue::non_numeric(
        Some(LanguageTag::new("en").unwrap()),
        Some(payload.clone()),
    );
    assert!(!format!("{payload:?}").contains("sensitive narrative"));
    assert!(!format!("{value:?}").contains("sensitive narrative"));
    let candidate = candidate("fact_1", concept.clone(), value);
    let taxonomy = taxonomy(
        &package,
        concept,
        datatype(
            "stringItemType",
            FactValueType::Text(LanguageUsage::Optional),
        ),
        true,
    );
    let fact = package
        .raw_record(package.entry_point(), 0..1, candidate)
        .unwrap()
        .validate_fact(&taxonomy)
        .unwrap();
    let collection = SemanticFactCollection::try_from_records([fact.clone()]).unwrap();

    assert!(!format!("{:?}", fact.raw()).contains("sensitive narrative"));
    assert!(!format!("{:?}", fact.value()).contains("sensitive narrative"));
    assert!(!format!("{collection:?}").contains("sensitive narrative"));
}
