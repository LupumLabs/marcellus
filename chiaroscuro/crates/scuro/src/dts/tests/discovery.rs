use super::*;

#[test]
fn resolver_fails_closed_on_dtds_and_uncaptured_references() {
    let dtd_entry = "<!DOCTYPE x [<!ENTITY e 'value'>]><x/>";
    let package = SourcePackage::new(document("entry.xml", dtd_entry), []).unwrap();
    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::ForbiddenDoctype { .. })
    ));

    let package = SourcePackage::new(document("entry.xml", &entry("../escape.xsd")), []).unwrap();
    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::InvalidReference { .. }
            | DtsResolverError::MissingReferencedDocument { .. })
    ));

    let package = SourcePackage::new(document("entry.xml", "<one/><two/>"), []).unwrap();
    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::MalformedXml { .. })
    ));
}

#[test]
fn package_references_reject_network_path_authorities() {
    let entry = format!(
        r#"<xbrli:xbrl xmlns:xbrli="{XBRL_INSTANCE_NS}" xmlns:link="{XBRL_LINK_NS}"
            xmlns:xlink="{XLINK_NS}"><link:schemaRef xlink:type="simple"
            xlink:href="//trusted.example/taxonomy.xsd"/></xbrli:xbrl>"#
    );
    let package = SourcePackage::new(
        document("entry.xml", &entry),
        [document(
            "trusted.example/taxonomy.xsd",
            &format!(
                r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}"
                    targetNamespace="{TAXONOMY_NS}"/>"#
            ),
        )],
    )
    .unwrap();

    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::InvalidReference { .. })
    ));
}

#[test]
fn package_references_reject_empty_path_segments() {
    let entry = format!(
        r#"<xbrli:xbrl xmlns:xbrli="{XBRL_INSTANCE_NS}" xmlns:link="{XBRL_LINK_NS}"
            xmlns:xlink="{XLINK_NS}"><link:schemaRef xlink:type="simple"
            xlink:href="schemas//taxonomy.xsd"/></xbrli:xbrl>"#
    );
    let package = SourcePackage::new(
        document("entry.xml", &entry),
        [document(
            "schemas/taxonomy.xsd",
            &format!(
                r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}"
                    targetNamespace="{TAXONOMY_NS}"/>"#
            ),
        )],
    )
    .unwrap();

    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::InvalidReference { .. })
    ));
}

#[test]
fn linkbase_locators_do_not_discover_unimported_schemas() {
    let axis_schema = r#"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        xmlns:xbrldt="http://xbrl.org/2005/xbrldt"
        targetNamespace="https://example.com/taxonomy/2026">
      <xs:import namespace="http://www.xbrl.org/2003/instance"
        schemaLocation="xbrl-instance.xsd"/>
      <xs:import namespace="http://xbrl.org/2005/xbrldt"
        schemaLocation="xbrl-dimensions.xsd"/>
      <xs:element id="geography" name="GeographyAxis" type="xbrli:stringItemType"
        substitutionGroup="xbrldt:dimensionItem" xbrli:periodType="duration"
        abstract="true"/>
    </xs:schema>"#;
    let orphan_schema = r#"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        targetNamespace="https://example.com/orphan">
      <xs:element id="domestic" name="DomesticMember" type="xbrli:stringItemType"
        substitutionGroup="xbrli:item" xbrli:periodType="duration"/>
    </xs:schema>"#;
    let dimensions = linkbase("").replace("taxonomy.xsd#domestic", "orphan.xsd#domestic");
    let package = SourcePackage::new(
        document("entry.xml", &entry("taxonomy.xsd")),
        [
            document("taxonomy.xsd", axis_schema),
            document("orphan.xsd", orphan_schema),
            document("dimensions.xml", &dimensions),
            document("xbrl-instance.xsd", xbrl_instance_schema()),
            document("xbrl-dimensions.xsd", xbrl_dimensions_schema()),
        ],
    )
    .unwrap();

    let result = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap);
    assert!(
        matches!(
            result,
            Err(DtsResolverError::InvalidDimensionalRelationship { .. })
        ),
        "{result:?}"
    );
}

#[test]
fn linkbase_discovery_does_not_admit_schema_components() {
    let entry = format!(
        r#"<xbrli:xbrl xmlns:xbrli="{XBRL_INSTANCE_NS}"
            xmlns:link="{XBRL_LINK_NS}" xmlns:xlink="{XLINK_NS}">
            <link:schemaRef xlink:type="simple" xlink:href="base.xsd"/>
            <link:linkbaseRef xlink:type="simple" xlink:href="hidden.xsd"/>
          </xbrli:xbrl>"#
    );
    let base = format!(
        r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}" xmlns:xbrli="{XBRL_INSTANCE_NS}"
            targetNamespace="{TAXONOMY_NS}">
            <xs:import namespace="{XBRL_INSTANCE_NS}"
              schemaLocation="xbrl-instance.xsd"/>
            <xs:element id="visible" name="Visible" type="xbrli:stringItemType"
              substitutionGroup="xbrli:item" xbrli:periodType="duration"/>
          </xs:schema>"#
    );
    let hidden = format!(
        r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}" xmlns:xbrli="{XBRL_INSTANCE_NS}"
            xmlns:link="{XBRL_LINK_NS}" targetNamespace="{TAXONOMY_NS}">
            <xs:import namespace="{XBRL_INSTANCE_NS}"
              schemaLocation="xbrl-instance.xsd"/>
            <xs:element id="hidden" name="Hidden" type="xbrli:stringItemType"
              substitutionGroup="xbrli:item" xbrli:periodType="duration"/>
            <xs:annotation><xs:appinfo><link:linkbase/></xs:appinfo></xs:annotation>
          </xs:schema>"#
    );
    let package = SourcePackage::new(
        document("entry.xml", &entry),
        [
            document("base.xsd", &base),
            document("hidden.xsd", &hidden),
            document("xbrl-instance.xsd", xbrl_instance_schema()),
        ],
    )
    .unwrap();
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::Ifrs).unwrap();

    assert!(
        taxonomy
            .concept(&ConceptId::new(TAXONOMY_NS, "Visible").unwrap())
            .is_some()
    );
    assert!(
        taxonomy
            .concept(&ConceptId::new(TAXONOMY_NS, "Hidden").unwrap())
            .is_none()
    );
}

#[test]
fn schema_includes_cannot_change_target_namespace() {
    let primary = r#"<xs:schema xmlns:xs="http://www.w3.org/2001/XMLSchema"
        targetNamespace="https://example.com/primary">
      <xs:include schemaLocation="included.xsd"/>
    </xs:schema>"#;
    let included = r#"<xs:schema xmlns:xs="http://www.w3.org/2001/XMLSchema"
        targetNamespace="https://example.com/other"/>"#;
    let package = SourcePackage::new(
        document("entry.xml", &entry("primary.xsd")),
        [
            document("primary.xsd", primary),
            document("included.xsd", included),
            document(
                "dimensions.xml",
                r#"<link:linkbase xmlns:link="http://www.xbrl.org/2003/linkbase"/>"#,
            ),
        ],
    )
    .unwrap();

    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::InvalidSchemaDeclaration { .. })
    ));
}
