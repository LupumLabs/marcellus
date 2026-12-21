use super::*;

#[test]
fn package_paths_are_relative_and_traversal_safe() {
    assert_eq!(
        SourcePackagePath::new("reports/2026/report.xhtml")
            .unwrap()
            .as_str(),
        "reports/2026/report.xhtml"
    );
    assert_eq!(
        SourcePackagePath::new("/report.xhtml"),
        Err(InvalidSourcePackagePath::Absolute)
    );
    assert_eq!(
        SourcePackagePath::new("reports//report.xhtml"),
        Err(InvalidSourcePackagePath::EmptyComponent { index: 8 })
    );
    assert_eq!(
        SourcePackagePath::new("reports/../report.xhtml"),
        Err(InvalidSourcePackagePath::TraversalComponent { index: 8 })
    );
    assert_eq!(
        SourcePackagePath::new("reports\\report.xhtml"),
        Err(InvalidSourcePackagePath::InvalidCharacter { index: 7 })
    );
    assert_eq!(
        SourcePackagePath::new("C:/report.xhtml"),
        Err(InvalidSourcePackagePath::InvalidCharacter { index: 1 })
    );
}

#[test]
fn external_uris_are_absolute_bounded_and_fragment_free() {
    let retrieval =
        ExternalRetrievalUri::new("HTTPS://User@XBRL.EXAMPLE/a%20b.xsd?release=2026").unwrap();
    assert_eq!(
        retrieval.as_str(),
        "https://User@XBRL.EXAMPLE/a%20b.xsd?release=2026"
    );
    assert_eq!(
        ExternalResourceUri::new_credential_free("HTTPS://XBRL.EXAMPLE/a%20b.xsd?version=2026",)
            .unwrap()
            .as_str(),
        "https://xbrl.example/a%20b.xsd?version=2026"
    );
    assert_eq!(
        ExternalResourceUri::new_credential_free("https://user@xbrl.example/a.xsd"),
        Err(InvalidExternalResourceUri::Userinfo)
    );
    assert_eq!(
        ExternalResourceUri::new_credential_free("taxonomy/base.xsd"),
        Err(InvalidExternalResourceUri::Relative)
    );
    assert_eq!(
        ExternalResourceUri::new_credential_free("https://xbrl.example/base.xsd#concept",),
        Err(InvalidExternalResourceUri::Fragment)
    );
    assert_eq!(
        ExternalResourceUri::new_credential_free("https://xbrl.example/a%2.xsd"),
        Err(InvalidExternalResourceUri::InvalidSyntax)
    );
    assert_eq!(
        ExternalResourceUri::new_credential_free("https://xbrl.example/é.xsd"),
        Err(InvalidExternalResourceUri::InvalidSyntax)
    );
    for malformed in [
        "https://[invalid]/x",
        "https://[::gg]/x",
        "https://example.com:abc/",
        "https://example.com/path[bad]",
    ] {
        assert_eq!(
            ExternalResourceUri::new_credential_free(malformed),
            Err(InvalidExternalResourceUri::InvalidSyntax),
            "accepted {malformed:?}"
        );
    }
}

#[test]
fn locator_deserialization_revalidates_boundaries() {
    assert_eq!(
        serde_json::from_str::<SourceDocumentLocator>(
            r#"{"kind":"package","value":"reports/report.xhtml"}"#
        )
        .unwrap(),
        package_path("reports/report.xhtml")
    );
    assert!(
        serde_json::from_str::<SourceDocumentLocator>(
            r#"{"kind":"package","value":"../report.xhtml"}"#
        )
        .is_err()
    );
}

proptest! {
    #[test]
    fn valid_package_paths_round_trip(
        components in prop::collection::vec("[A-Za-z0-9_-]{1,16}", 1..8)
    ) {
        let value = components.join("/");
        let path = SourcePackagePath::new(&value).unwrap();
        let json = serde_json::to_string(&path).unwrap();
        prop_assert_eq!(serde_json::from_str::<SourcePackagePath>(&json).unwrap(), path);
    }

    #[test]
    fn arbitrary_uri_text_is_total(value in ".{0,8192}") {
        let _ = ExternalResourceUri::new_credential_free(&value);
        let _ = ExternalRetrievalUri::new(&value);
    }
}
