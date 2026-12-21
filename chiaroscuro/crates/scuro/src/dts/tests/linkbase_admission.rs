use super::*;

#[test]
fn duplicate_expanded_attribute_names_are_malformed_xml() {
    let duplicate_xlink_type = linkbase("").replace(
        r#"<link:definitionLink xlink:type="extended""#,
        r#"<link:definitionLink
            xmlns:alternate="http://www.w3.org/1999/xlink"
            xlink:type="extended" alternate:type="extended""#,
    );
    let duplicate_period_type = schema().replace(
        r#"substitutionGroup="xbrli:item" xbrli:periodType="instant""#,
        r#"xmlns:alternate="http://www.xbrl.org/2003/instance"
            substitutionGroup="xbrli:item" xbrli:periodType="instant"
            alternate:periodType="instant""#,
    );
    let duplicate_usable = linkbase("").replace(
        r#"xlink:arcrole="http://xbrl.org/int/dim/arcrole/dimension-domain""#,
        r#"xmlns:alternate="http://xbrl.org/2005/xbrldt"
            xlink:arcrole="http://xbrl.org/int/dim/arcrole/dimension-domain"
            xbrldt:usable="true" alternate:usable="true""#,
    );

    for package in [
        package(&entry("taxonomy.xsd"), schema(), &duplicate_xlink_type),
        package(
            &entry("taxonomy.xsd"),
            &duplicate_period_type,
            &linkbase(""),
        ),
        package(&entry("taxonomy.xsd"), schema(), &duplicate_usable),
    ] {
        assert!(matches!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::MalformedXml { .. })
        ));
    }
}

#[test]
fn dimensional_links_require_a_linkbase_parent() {
    let illustrative_link = r##"
      <xs:annotation>
        <xs:documentation>
          <link:definitionLink xmlns:link="http://www.xbrl.org/2003/linkbase"
              xmlns:xlink="http://www.w3.org/1999/xlink"
              xlink:type="extended">
            <link:loc xlink:type="locator" xlink:label="axis"
              xlink:href="#geography"/>
            <link:loc xlink:type="locator" xlink:label="member"
              xlink:href="#domestic"/>
            <link:definitionArc xlink:type="arc" xlink:from="axis" xlink:to="member"
              xlink:arcrole="http://xbrl.org/int/dim/arcrole/dimension-domain"/>
          </link:definitionLink>
        </xs:documentation>
      </xs:annotation>
    </xs:schema>"##;
    let schema = schema().replace("</xs:schema>", illustrative_link);
    let package = SourcePackage::new(
        document("taxonomy.xsd", &schema),
        [
            document("xbrl-instance.xsd", xbrl_instance_schema()),
            document("xbrl-dimensions.xsd", xbrl_dimensions_schema()),
        ],
    )
    .unwrap();

    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::InvalidDimensionalRelationship { .. })
    ));
}

#[test]
fn dimensional_link_children_must_be_direct() {
    let base = linkbase("");
    let nested_locator = base.replace(
        r#"<link:loc xlink:type="locator" xlink:label="axis"
              xlink:href="taxonomy.xsd#geography"/>"#,
        r#"<foreign><link:loc xlink:type="locator" xlink:label="axis"
              xlink:href="taxonomy.xsd#geography"/></foreign>"#,
    );
    let nested_arc = base.replace(
        r#"<link:definitionArc xlink:type="arc" xlink:from="axis" xlink:to="member"
              xlink:arcrole="http://xbrl.org/int/dim/arcrole/dimension-domain"/>"#,
        r#"<foreign><link:definitionArc xlink:type="arc" xlink:from="axis" xlink:to="member"
              xlink:arcrole="http://xbrl.org/int/dim/arcrole/dimension-domain"/></foreign>"#,
    );

    for linkbase in [nested_locator, nested_arc] {
        let package = package(&entry("taxonomy.xsd"), schema(), &linkbase);
        assert!(matches!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::InvalidDimensionalRelationship { .. })
        ));
    }
}

#[test]
fn schema_embedded_linkbases_remain_supported() {
    let embedded_linkbase = r##"
      <xs:annotation>
        <xs:appinfo>
          <link:linkbase xmlns:link="http://www.xbrl.org/2003/linkbase"
              xmlns:xlink="http://www.w3.org/1999/xlink">
            <link:definitionLink xlink:type="extended">
              <link:loc xlink:type="locator" xlink:label="axis"
                xlink:href="#geography"/>
              <link:loc xlink:type="locator" xlink:label="member"
                xlink:href="#domestic"/>
              <link:definitionArc xlink:type="arc" xlink:from="axis" xlink:to="member"
                xlink:arcrole="http://xbrl.org/int/dim/arcrole/dimension-domain"/>
            </link:definitionLink>
          </link:linkbase>
        </xs:appinfo>
      </xs:annotation>
    </xs:schema>"##;
    let schema = schema().replace("</xs:schema>", embedded_linkbase);
    let package = SourcePackage::new(
        document("taxonomy.xsd", &schema),
        [
            document("xbrl-instance.xsd", xbrl_instance_schema()),
            document("xbrl-dimensions.xsd", xbrl_dimensions_schema()),
        ],
    )
    .unwrap();
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::Ifrs).unwrap();

    let geography = taxonomy
        .dimension(&DimensionId::new(TAXONOMY_NS, "GeographyAxis").unwrap())
        .unwrap();
    assert_eq!(
        geography.explicit_members().unwrap().collect::<Vec<_>>(),
        vec![&ConceptId::new(TAXONOMY_NS, "DomesticMember").unwrap()]
    );
}

#[test]
fn dimensional_xlink_labels_accept_xml_nmtokens() {
    let dimensions = linkbase("")
        .replace(r#"xlink:label="axis""#, r#"xlink:label="axis:geography""#)
        .replace(r#"xlink:from="axis""#, r#"xlink:from="axis:geography""#)
        .replace(
            r#"xlink:label="member""#,
            r#"xlink:label="member:domestic""#,
        )
        .replace(r#"xlink:to="member""#, r#"xlink:to="member:domestic""#);
    let package = package(&entry("taxonomy.xsd"), schema(), &dimensions);

    assert!(DtsResolver::resolve(&package, DtsResolverProfile::Ifrs).is_ok());
}

#[test]
fn schema_qname_attributes_apply_xml_whitespace_collapse() {
    let spaced = schema()
        .replace(
            r#"base="xbrli:monetaryItemType""#,
            "base=\" \n xbrli:monetaryItemType \t\"",
        )
        .replace(r#"type="t:MoneyAlias""#, "type=\" t:MoneyAlias \r\"")
        .replace(
            r#"substitutionGroup="xbrli:item""#,
            "substitutionGroup=\"\t xbrli:item \n\"",
        );
    let package = package(&entry("taxonomy.xsd"), &spaced, &linkbase(""));
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let assets = taxonomy
        .concept(&ConceptId::new(TAXONOMY_NS, "Assets").unwrap())
        .unwrap();

    assert_eq!(
        assets.datatype().value_type(),
        FactValueType::Numeric(NumericDatatype::Monetary)
    );
}
