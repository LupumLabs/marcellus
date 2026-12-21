use scuro::{
    ConceptId, DtsResolver, DtsResolverError, DtsResolverProfile, FactValueType, LanguageUsage,
    NumericDatatype, SourceDocument, SourcePackage, SourcePackagePath, UnsupportedFactValueType,
};

const TAXONOMY_NS: &str = "https://example.com/taxonomy/2026";

fn document(path: &str, bytes: &str) -> SourceDocument {
    SourceDocument::package(
        SourcePackagePath::new(path).unwrap(),
        bytes.as_bytes().into(),
    )
    .unwrap()
}

fn entry_xml() -> &'static str {
    r#"<xbrli:xbrl
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        xmlns:link="http://www.xbrl.org/2003/linkbase"
        xmlns:xlink="http://www.w3.org/1999/xlink">
      <link:schemaRef xlink:type="simple" xlink:href="taxonomy.xsd"/>
    </xbrli:xbrl>"#
}

fn schema_xml() -> &'static str {
    r#"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        xmlns:t="https://example.com/taxonomy/2026"
        targetNamespace="https://example.com/taxonomy/2026">
      <xs:import namespace="http://www.xbrl.org/2003/instance"
        schemaLocation="xbrl-instance.xsd"/>
      <xs:element id="revenue" name="Revenue" type="xbrli:pureItemType"
        substitutionGroup="xbrli:item" xbrli:periodType="instant"/>
    </xs:schema>"#
}

fn xbrl_instance_xml() -> &'static str {
    r#"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        targetNamespace="http://www.xbrl.org/2003/instance">
        <xs:attributeGroup name="numericItemAttrs">
          <xs:attribute name="contextRef" type="xs:IDREF" use="required"/>
          <xs:attribute name="unitRef" type="xs:IDREF" use="required"/>
        </xs:attributeGroup>
        <xs:simpleType name="pure"><xs:restriction base="xs:decimal"/></xs:simpleType>
        <xs:complexType name="pureItemType" final="extension"><xs:simpleContent>
          <xs:extension base="xbrli:pure">
            <xs:attributeGroup ref="xbrli:numericItemAttrs"/>
          </xs:extension>
        </xs:simpleContent></xs:complexType>
        <xs:complexType name="stringItemType"><xs:simpleContent>
          <xs:extension base="xs:string"/>
        </xs:simpleContent></xs:complexType>
        <xs:element name="context"><xs:complexType><xs:sequence>
          <xs:element name="entity" type="xs:string"/>
        </xs:sequence></xs:complexType></xs:element>
        <xs:element name="item" type="xs:anyType" abstract="true"/>
      </xs:schema>"#
}

fn package_with(entry: &str, schema: &str) -> SourcePackage {
    package_with_instance(entry, schema, xbrl_instance_xml())
}

fn package_with_instance(entry: &str, schema: &str, instance_schema: &str) -> SourcePackage {
    SourcePackage::new(
        document("entry.xml", entry),
        [
            document("taxonomy.xsd", schema),
            document("xbrl-instance.xsd", instance_schema),
        ],
    )
    .unwrap()
}

fn package() -> SourcePackage {
    package_with(entry_xml(), schema_xml())
}

#[test]
fn public_resolver_exposes_dts_derived_fact_classification() {
    let package = package();
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let concept = ConceptId::new(TAXONOMY_NS, "Revenue").unwrap();
    let declaration = taxonomy.concept(&concept).unwrap();

    assert_eq!(
        declaration.datatype().value_type(),
        FactValueType::Numeric(NumericDatatype::Pure)
    );
}

#[test]
fn resolver_classification_requires_pure_units_without_caller_overrides() {
    let package = package();
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let concept = ConceptId::new(TAXONOMY_NS, "Revenue").unwrap();
    let declaration = taxonomy.concept(&concept).unwrap();

    assert_eq!(
        declaration.datatype().value_type(),
        FactValueType::Numeric(NumericDatatype::Pure)
    );
}

#[test]
fn inline_xbrl_references_discover_the_taxonomy() {
    let inline_entry = r#"<html xmlns="http://www.w3.org/1999/xhtml"
        xmlns:ix="http://www.xbrl.org/2013/inlineXBRL"
        xmlns:link="http://www.xbrl.org/2003/linkbase"
        xmlns:xlink="http://www.w3.org/1999/xlink">
      <body><ix:header><ix:references>
        <link:schemaRef xlink:type="simple" xlink:href="taxonomy.xsd"/>
      </ix:references></ix:header></body>
    </html>"#;
    let package = package_with(inline_entry, schema_xml());
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();

    assert!(
        taxonomy
            .concept(&ConceptId::new(TAXONOMY_NS, "Revenue").unwrap())
            .is_some()
    );
}

#[test]
fn truncated_entry_points_and_schemas_are_malformed_xml() {
    let truncated_entry = entry_xml().replace("</xbrli:xbrl>", "");
    let truncated_schema = schema_xml().replace("</xs:schema>", "");

    for package in [
        package_with(&truncated_entry, schema_xml()),
        package_with(entry_xml(), &truncated_schema),
    ] {
        assert!(matches!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::MalformedXml { .. })
        ));
    }
}

#[test]
fn resolver_projects_required_xml_language_from_attribute_groups() {
    let schema = r#"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        xmlns:t="https://example.com/taxonomy/2026"
        targetNamespace="https://example.com/taxonomy/2026">
      <xs:import namespace="http://www.xbrl.org/2003/instance"
        schemaLocation="xbrl-instance.xsd"/>
      <xs:attributeGroup name="localizedTextAttrs">
        <xs:attribute ref="xml:lang" use="required"/>
      </xs:attributeGroup>
      <xs:complexType name="LocalizedText"><xs:simpleContent>
        <xs:restriction base="xbrli:stringItemType">
          <xs:attributeGroup ref="t:localizedTextAttrs"/>
        </xs:restriction>
      </xs:simpleContent></xs:complexType>
      <xs:element name="Disclosure" type="t:LocalizedText"
        substitutionGroup="xbrli:item" xbrli:periodType="instant"/>
    </xs:schema>"#;
    let package = package_with(entry_xml(), schema);
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::Ifrs).unwrap();
    let concept = ConceptId::new(TAXONOMY_NS, "Disclosure").unwrap();
    let declaration = taxonomy.concept(&concept).unwrap();

    assert_eq!(
        declaration.datatype().value_type(),
        FactValueType::Text(LanguageUsage::Required)
    );
}

#[test]
fn derived_types_cannot_weaken_required_xml_language() {
    let schema = r#"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        xmlns:t="https://example.com/taxonomy/2026"
        targetNamespace="https://example.com/taxonomy/2026">
      <xs:import namespace="http://www.xbrl.org/2003/instance"
        schemaLocation="xbrl-instance.xsd"/>
      <xs:attributeGroup name="requiredLanguage">
        <xs:attribute ref="xml:lang" use="required"/>
      </xs:attributeGroup>
      <xs:complexType name="LocalizedText"><xs:simpleContent>
        <xs:restriction base="xbrli:stringItemType">
          <xs:attributeGroup ref="t:requiredLanguage"/>
        </xs:restriction>
      </xs:simpleContent></xs:complexType>
      <xs:complexType name="WeakenedText"><xs:simpleContent>
        <xs:restriction base="t:LocalizedText">
          <xs:attribute ref="xml:lang" use="optional"/>
        </xs:restriction>
      </xs:simpleContent></xs:complexType>
      <xs:element name="Disclosure" type="t:WeakenedText"
        substitutionGroup="xbrli:item" xbrli:periodType="instant"/>
    </xs:schema>"#;
    let package = package_with(entry_xml(), schema);

    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::InvalidSchemaDeclaration { .. })
    ));
}

#[test]
fn narrowed_standard_item_types_project_as_unsupported() {
    let schema = r#"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        targetNamespace="https://example.com/taxonomy/2026">
      <xs:import namespace="http://www.xbrl.org/2003/instance"
        schemaLocation="xbrl-instance.xsd"/>
      <xs:element name="Code" type="xbrli:stringItemType"
        substitutionGroup="xbrli:item" xbrli:periodType="instant"/>
    </xs:schema>"#;
    let narrowed_instance = r#"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        targetNamespace="http://www.xbrl.org/2003/instance">
      <xs:complexType name="stringItemType"><xs:simpleContent>
        <xs:restriction base="xs:string">
          <xs:maxLength value="3"/>
        </xs:restriction>
      </xs:simpleContent></xs:complexType>
      <xs:element name="item" type="xs:anyType" abstract="true"/>
    </xs:schema>"#;
    let package = package_with_instance(entry_xml(), schema, narrowed_instance);
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::Ifrs).unwrap();
    let concept = ConceptId::new(TAXONOMY_NS, "Code").unwrap();
    let declaration = taxonomy.concept(&concept).unwrap();

    assert_eq!(
        declaration.datatype().value_type(),
        FactValueType::Unsupported(UnsupportedFactValueType::Text(LanguageUsage::Optional))
    );
}

#[test]
fn fixed_xml_language_constraints_project_as_unsupported() {
    let schema = r#"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        xmlns:t="https://example.com/taxonomy/2026"
        targetNamespace="https://example.com/taxonomy/2026">
      <xs:import namespace="http://www.xbrl.org/2003/instance"
        schemaLocation="xbrl-instance.xsd"/>
      <xs:complexType name="EnglishText"><xs:simpleContent>
        <xs:restriction base="xbrli:stringItemType">
          <xs:attribute ref="xml:lang" fixed="en"/>
        </xs:restriction>
      </xs:simpleContent></xs:complexType>
      <xs:element name="Disclosure" type="t:EnglishText"
        substitutionGroup="xbrli:item" xbrli:periodType="instant"/>
    </xs:schema>"#;
    let package = package_with(entry_xml(), schema);
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::Ifrs).unwrap();
    let concept = ConceptId::new(TAXONOMY_NS, "Disclosure").unwrap();
    let declaration = taxonomy.concept(&concept).unwrap();

    assert_eq!(
        declaration.datatype().value_type(),
        FactValueType::Unsupported(UnsupportedFactValueType::Text(LanguageUsage::Optional))
    );
}
