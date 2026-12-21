use super::*;

#[test]
fn spans_are_package_bound_non_empty_and_exact() {
    let package = package();
    let entry = package.entry_point();
    let span = package.span(entry, 3..11).unwrap();
    assert_eq!(package.bytes(span), Some(b"reported".as_slice()));
    assert_eq!(span.len(), 8);
    assert_eq!(span.document(), entry);
    assert_eq!(
        package.span(entry, 4..4),
        Err(InvalidSourceSpan::EmptyOrReversed { start: 4, end: 4 })
    );
    assert_eq!(
        package.span(entry, 0..1_000),
        Err(InvalidSourceSpan::OutOfBounds {
            end: 1_000,
            document_length: 15,
        })
    );

    let other = SourcePackage::new(
        document(package_path("report.xhtml"), b"<p>reported</p>"),
        [],
    )
    .unwrap();
    assert_eq!(
        other.span(entry, 0..1),
        Err(InvalidSourceSpan::UnknownDocument)
    );
    assert_eq!(other.bytes(span), None);
}

#[test]
fn raw_validation_preserves_evidence_on_both_paths() {
    #[derive(Debug, Clone, PartialEq, Eq, Serialize)]
    struct ParsedNumber(Box<str>);

    let package = package();
    let entry = package.entry_point();
    let valid = package
        .raw_record(entry, 3..11, ParsedNumber("42".into()))
        .unwrap()
        .validate(|raw, _| raw.0.parse::<u32>());
    let valid = valid.unwrap();
    assert_eq!(valid.raw().0.as_ref(), "42");
    assert_eq!(*valid.value(), 42);
    assert_eq!(package.bytes(valid.source()), Some(b"reported".as_slice()));

    let invalid = package
        .raw_record(entry, 3..11, ParsedNumber("forty-two".into()))
        .unwrap()
        .validate(|raw, _| raw.0.parse::<u32>());
    let invalid = invalid.unwrap_err();
    assert_eq!(invalid.raw().0.as_ref(), "forty-two");
    assert_eq!(
        package.bytes(invalid.source()),
        Some(b"reported".as_slice())
    );
}
