use super::*;

#[test]
fn package_manifest_is_discovery_order_independent() {
    let entry = || document(package_path("report.xhtml"), b"report");
    let left = SourcePackage::new(
        entry(),
        [
            document(package_path("extension.xsd"), b"extension"),
            document(external_uri("https://xbrl.example/base.xsd"), b"base"),
        ],
    )
    .unwrap();
    let right = SourcePackage::new(
        entry(),
        [
            document(external_uri("https://xbrl.example/base.xsd"), b"base"),
            document(package_path("extension.xsd"), b"extension"),
        ],
    )
    .unwrap();

    assert_eq!(left.id(), right.id());
    assert_eq!(manifest(&left), manifest(&right));
    assert_eq!(manifest(&left), EXPECTED_MANIFEST_V1);
    assert_eq!(
        left.id().to_string(),
        "manifest-v1-sha256:6b7ce764191d65c90a054e7e3dd99ae00c5d2c1ec29d62c0d52e72c791253c16"
    );
}

#[test]
fn debug_output_is_bounded_and_redacted() {
    let token = "secret-retrieval-token";
    let retrieval =
        ExternalRetrievalUri::new(&format!("https://user@xbrl.example/base.xsd?token={token}"))
            .unwrap();
    let locator_display = format!("{retrieval}");
    let resource =
        ExternalResourceUri::new_credential_free("https://xbrl.example/base.xsd").unwrap();
    let external = SourceDocument::external(resource, retrieval, token.as_bytes().into()).unwrap();
    let locator = external.locator().clone();
    assert!(external.retrieval_uri().unwrap().as_str().contains(token));
    let document_debug = format!("{external:?}");
    assert!(!document_debug.contains(token));
    assert!(!document_debug.contains("xbrl.example"));
    assert!(document_debug.len() < 512);
    assert!(!format!("{locator:?}").contains(token));
    assert!(!locator_display.contains(token));
    assert!(!locator_display.contains("xbrl.example"));
    assert!(locator_display.len() < 128);

    let package = SourcePackage::new(
        document(package_path("report.xhtml"), token.as_bytes()),
        [external],
    )
    .unwrap();
    let package_debug = format!("{package:?}");
    assert!(!package_debug.contains(token));
    assert!(!package_debug.contains("xbrl.example"));
    assert!(package_debug.len() < 512);

    let raw = package
        .raw_record(package.entry_point(), 0..1, token.to_owned())
        .unwrap();
    assert!(!format!("{raw:?}").contains(token));
}

#[test]
fn package_identity_covers_bytes_names_and_external_dts() {
    let make = |entry_bytes: &[u8], external: &str| {
        SourcePackage::new(
            document(package_path("report.xhtml"), entry_bytes),
            [document(external_uri(external), b"base taxonomy")],
        )
        .unwrap()
    };
    let original = make(b"report", "https://xbrl.example/base.xsd");
    let changed_bytes = make(b"restated", "https://xbrl.example/base.xsd");
    let changed_dts = make(b"report", "https://xbrl.example/2026/base.xsd");
    let renamed = SourcePackage::new(
        document(package_path("primary.xhtml"), b"report"),
        [document(
            external_uri("https://xbrl.example/base.xsd"),
            b"base taxonomy",
        )],
    )
    .unwrap();

    assert_ne!(original.id(), changed_bytes.id());
    assert_ne!(original.id(), changed_dts.id());
    assert_ne!(original.id(), renamed.id());

    let acquired = |token: &str| {
        SourcePackage::new(
            document(package_path("report.xhtml"), b"report"),
            [SourceDocument::external(
                ExternalResourceUri::new_credential_free("https://xbrl.example/base.xsd").unwrap(),
                ExternalRetrievalUri::new(&format!(
                    "https://user@xbrl.example/base.xsd?token={token}"
                ))
                .unwrap(),
                b"base taxonomy".as_slice().into(),
            )
            .unwrap()],
        )
        .unwrap()
    };
    let first_acquisition = acquired("first-secret");
    let second_acquisition = acquired("second-secret");
    assert_eq!(first_acquisition.id(), second_acquisition.id());
    assert_ne!(
        first_acquisition.documents[1]
            .retrieval_uri()
            .unwrap()
            .as_str(),
        second_acquisition.documents[1]
            .retrieval_uri()
            .unwrap()
            .as_str()
    );

    let versioned = |version: u8| {
        SourceDocument::external(
            ExternalResourceUri::new_credential_free(&format!(
                "https://xbrl.example/base.xsd?version={version}"
            ))
            .unwrap(),
            ExternalRetrievalUri::new(&format!(
                "https://xbrl.example/base.xsd?version={version}&token=secret"
            ))
            .unwrap(),
            format!("taxonomy-{version}")
                .into_bytes()
                .into_boxed_slice(),
        )
        .unwrap()
    };
    let query_distinct = SourcePackage::new(
        document(package_path("report.xhtml"), b"report"),
        [versioned(1), versioned(2)],
    )
    .unwrap();
    assert_eq!(query_distinct.len(), 3);

    let versioned_package = |version| {
        SourcePackage::new(
            document(package_path("report.xhtml"), b"report"),
            [versioned(version)],
        )
        .unwrap()
    };
    assert_ne!(versioned_package(1).id(), versioned_package(2).id());

    let mismatch = SourceDocument::external(
        ExternalResourceUri::new_credential_free("https://xbrl.example/other.xsd").unwrap(),
        ExternalRetrievalUri::new("https://xbrl.example/base.xsd?token=secret").unwrap(),
        b"taxonomy".as_slice().into(),
    );
    assert!(matches!(
        mismatch,
        Err(InvalidSourceDocument::ExternalResourceMismatch)
    ));
}

#[test]
fn duplicate_locators_and_external_entrypoints_are_rejected() {
    let duplicate = SourcePackage::new(
        document(package_path("report.xhtml"), b"report"),
        [document(package_path("report.xhtml"), b"other")],
    );
    assert!(matches!(
        duplicate,
        Err(InvalidSourcePackage::DuplicateLocator)
    ));

    let external = SourcePackage::new(
        document(external_uri("https://example.test/report.xhtml"), b"report"),
        [],
    );
    assert!(matches!(
        external,
        Err(InvalidSourcePackage::ExternalEntryPoint)
    ));
}
