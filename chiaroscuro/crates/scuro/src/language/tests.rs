use super::*;
use proptest::prelude::*;

#[test]
fn oim_canonicalization_collapses_whitespace_and_case() {
    let canonical = LanguageTag::new("en-latn-us").unwrap();
    let source = LanguageTag::new(" \tEN-Latn-US\r\n").unwrap();

    assert_eq!(source, canonical);
    assert_eq!(source.as_str(), "en-latn-us");
    assert_eq!(source.to_string(), "en-latn-us");
}

#[test]
fn private_use_and_grandfathered_tags_remain_representable() {
    assert_eq!(
        LanguageTag::new("x-Company-Note").unwrap().as_str(),
        "x-company-note"
    );
    assert_eq!(LanguageTag::new("i-KLINGON").unwrap().as_str(), "i-klingon");
    assert_eq!(LanguageTag::new("tok").unwrap().as_str(), "tok");
}

#[test]
fn compound_rfc5646_forms_remain_representable() {
    for valid in [
        "zh-cmn-Hans-CN",
        "de-CH-1901",
        "sl-rozaj-biske-1994",
        "en-a-myext-b-another",
        "en-Latn-US-x-company",
    ] {
        assert!(LanguageTag::new(valid).is_ok(), "rejected {valid:?}");
    }
}

#[test]
fn malformed_or_empty_tags_are_rejected() {
    assert_eq!(LanguageTag::new(" \t\r\n"), Err(InvalidLanguageTag::Empty));
    for invalid in ["en_US", "en US", "en--US", "a"] {
        assert_eq!(
            LanguageTag::new(invalid),
            Err(InvalidLanguageTag::NotWellFormed),
            "accepted {invalid:?}"
        );
    }
    assert_eq!(
        LanguageTag::new("sl-rozaj-rozaj"),
        Err(InvalidLanguageTag::DuplicateVariant)
    );
    assert_eq!(
        LanguageTag::new("en-a-foo-a-bar"),
        Err(InvalidLanguageTag::DuplicateExtension)
    );
    for invalid in ["x", "x--foo", "x-foo-", "x-123456789", "en-a-x-foo"] {
        assert_eq!(
            LanguageTag::new(invalid),
            Err(InvalidLanguageTag::NotWellFormed),
            "accepted {invalid:?}"
        );
    }
}

#[test]
fn lexical_and_canonical_bounds_are_enforced_separately() {
    assert_eq!(
        LanguageTag::new(&" ".repeat(LanguageTag::MAX_LEXICAL_BYTES + 1)),
        Err(InvalidLanguageTag::LexicalTooLong {
            length: LanguageTag::MAX_LEXICAL_BYTES + 1,
            maximum: LanguageTag::MAX_LEXICAL_BYTES,
        })
    );

    let oversized = format!("x-{}", "abcdefgh-".repeat(29));
    assert!(oversized.len() > LanguageTag::MAX_BYTES);
    assert_eq!(
        LanguageTag::new(&oversized),
        Err(InvalidLanguageTag::CanonicalTooLong {
            length: oversized.len(),
            maximum: LanguageTag::MAX_BYTES,
        })
    );
}

#[test]
fn json_is_a_bare_canonical_string_and_revalidates() {
    let language = LanguageTag::new("FR-be").unwrap();
    assert_eq!(serde_json::to_string(&language).unwrap(), r#""fr-be""#);
    assert_eq!(
        serde_json::from_str::<LanguageTag>(r#""FR-be""#).unwrap(),
        language
    );
    assert!(serde_json::from_str::<LanguageTag>(r#""not_a_tag""#).is_err());
}

proptest! {
    #[test]
    fn canonical_tags_round_trip_and_case_does_not_affect_identity(
        language in prop::sample::select(&["en", "fr", "de", "es", "ja", "ar"]),
        region in prop::sample::select(&["US", "GB", "FR", "DE", "JP", "CA"]),
    ) {
        let conventional = format!("{language}-{region}");
        let canonical = LanguageTag::new(&conventional).unwrap();
        let uppercase = LanguageTag::new(&conventional.to_ascii_uppercase()).unwrap();
        prop_assert_eq!(&canonical, &uppercase);
        prop_assert_eq!(canonical.as_str(), conventional.to_ascii_lowercase());

        let json = serde_json::to_string(&canonical).unwrap();
        prop_assert_eq!(serde_json::from_str::<LanguageTag>(&json).unwrap(), canonical);
    }

    #[test]
    fn bounded_private_use_subtags_round_trip(subtag in "[A-Za-z0-9]{1,8}") {
        let source = format!("x-{subtag}");
        let language = LanguageTag::new(&source).unwrap();
        prop_assert_eq!(language.as_str(), source.to_ascii_lowercase());

        let json = serde_json::to_string(&language).unwrap();
        prop_assert_eq!(serde_json::from_str::<LanguageTag>(&json).unwrap(), language);
    }

    #[test]
    fn arbitrary_text_never_bypasses_canonicalization(source in any::<String>()) {
        if let Ok(language) = LanguageTag::new(&source) {
            prop_assert_eq!(language.as_str(), language.as_str().to_ascii_lowercase());
            let json = serde_json::to_string(&language).unwrap();
            prop_assert_eq!(serde_json::from_str::<LanguageTag>(&json).unwrap(), language);
        }
    }
}
