use proptest::prelude::*;
use scuro::{
    FactKnowledgeTimes, InstanceParseError, InstanceParser, KnowledgeTime, SourceDocument,
    SourcePackage, SourcePackagePath, UnsupportedInstanceFeature,
};

const MAX_DIAGNOSTIC_BYTES: usize = 512;

#[derive(Clone, Copy, Debug)]
enum Expected {
    Accepted { facts: usize },
    Rejected(Rejection),
}

#[derive(Clone, Copy, Debug)]
enum Rejection {
    MalformedXml,
    UnboundPrefix,
    InvalidStructure,
    UnknownContext,
    Unsupported(UnsupportedInstanceFeature),
}

#[derive(Clone, Copy, Debug)]
struct CorpusCase {
    name: &'static str,
    bytes: &'static [u8],
    expected: Expected,
}

const CORPUS: &[CorpusCase] = &[
    CorpusCase {
        name: "plain-empty",
        bytes: include_bytes!("corpus/instance/accept/plain-empty.xml"),
        expected: Expected::Accepted { facts: 0 },
    },
    CorpusCase {
        name: "plain-numeric-fact",
        bytes: include_bytes!("corpus/instance/accept/plain-numeric-fact.xml"),
        expected: Expected::Accepted { facts: 1 },
    },
    CorpusCase {
        name: "inline-numeric-fact",
        bytes: include_bytes!("corpus/instance/accept/inline-numeric-fact.xhtml"),
        expected: Expected::Accepted { facts: 1 },
    },
    CorpusCase {
        name: "malformed-end-tag",
        bytes: include_bytes!("corpus/instance/reject/malformed-end-tag.xml"),
        expected: Expected::Rejected(Rejection::MalformedXml),
    },
    CorpusCase {
        name: "unbound-prefix",
        bytes: include_bytes!("corpus/instance/reject/unbound-prefix.xml"),
        expected: Expected::Rejected(Rejection::UnboundPrefix),
    },
    CorpusCase {
        name: "wrong-root",
        bytes: include_bytes!("corpus/instance/reject/wrong-root.xml"),
        expected: Expected::Rejected(Rejection::InvalidStructure),
    },
    CorpusCase {
        name: "unknown-context",
        bytes: include_bytes!("corpus/instance/reject/unknown-context.xml"),
        expected: Expected::Rejected(Rejection::UnknownContext),
    },
    CorpusCase {
        name: "doctype",
        bytes: include_bytes!("corpus/instance/reject/doctype.xml"),
        expected: Expected::Rejected(Rejection::Unsupported(UnsupportedInstanceFeature::Doctype)),
    },
    CorpusCase {
        name: "xml-base",
        bytes: include_bytes!("corpus/instance/reject/xml-base.xml"),
        expected: Expected::Rejected(Rejection::Unsupported(UnsupportedInstanceFeature::XmlBase)),
    },
    CorpusCase {
        name: "inline-continuation",
        bytes: include_bytes!("corpus/instance/reject/inline-continuation.xhtml"),
        expected: Expected::Rejected(Rejection::Unsupported(
            UnsupportedInstanceFeature::InlineContinuation,
        )),
    },
    CorpusCase {
        name: "nested-plain-fact",
        bytes: include_bytes!("corpus/instance/reject/nested-plain-fact.xml"),
        expected: Expected::Rejected(Rejection::Unsupported(
            UnsupportedInstanceFeature::NestedFactMarkup,
        )),
    },
];

fn knowledge_times() -> FactKnowledgeTimes {
    FactKnowledgeTimes::new("2026-02-14T12:00:00Z".parse::<KnowledgeTime>().unwrap())
}

fn package(bytes: impl Into<Box<[u8]>>) -> SourcePackage {
    let entry =
        SourceDocument::package(SourcePackagePath::new("report.xml").unwrap(), bytes.into())
            .unwrap();
    SourcePackage::new(entry, []).unwrap()
}

fn matches_rejection(error: &InstanceParseError, expected: Rejection) -> bool {
    match (error, expected) {
        (InstanceParseError::MalformedXml { .. }, Rejection::MalformedXml)
        | (InstanceParseError::UnboundPrefix { .. }, Rejection::UnboundPrefix)
        | (InstanceParseError::InvalidStructure { .. }, Rejection::InvalidStructure)
        | (InstanceParseError::UnknownContext { .. }, Rejection::UnknownContext) => true,
        (
            InstanceParseError::Unsupported { feature, .. },
            Rejection::Unsupported(expected_feature),
        ) => *feature == expected_feature,
        _ => false,
    }
}

fn assert_bounded_diagnostic(error: &InstanceParseError) {
    let diagnostic = error.to_string();
    assert!(
        diagnostic.len() <= MAX_DIAGNOSTIC_BYTES,
        "diagnostic exceeded {MAX_DIAGNOSTIC_BYTES} bytes: {diagnostic}"
    );
}

#[test]
fn instance_parser_corpus_preserves_typed_outcomes() {
    for case in CORPUS {
        let source = package(case.bytes);
        let result = InstanceParser::parse(&source, knowledge_times());
        match (result, case.expected) {
            (Ok(facts), Expected::Accepted { facts: expected }) => {
                assert_eq!(facts.len(), expected, "corpus case {}", case.name);
            }
            (Err(error), Expected::Rejected(expected)) => {
                assert_bounded_diagnostic(&error);
                assert!(
                    matches_rejection(&error, expected),
                    "corpus case {} returned {error:?}",
                    case.name
                );
            }
            (Ok(facts), Expected::Rejected(expected)) => panic!(
                "corpus case {} accepted {} facts; expected {expected:?}",
                case.name,
                facts.len()
            ),
            (Err(error), Expected::Accepted { facts }) => panic!(
                "corpus case {} returned {error:?}; expected {facts} facts",
                case.name
            ),
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn arbitrary_bounded_source_bytes_are_total_and_diagnostic_safe(
        bytes in proptest::collection::vec(any::<u8>(), 0..=4_096)
    ) {
        let source = package(bytes);
        if let Err(error) = InstanceParser::parse(&source, knowledge_times()) {
            prop_assert!(
                error.to_string().len() <= MAX_DIAGNOSTIC_BYTES,
                "unbounded diagnostic: {error}"
            );
        }
    }
}
