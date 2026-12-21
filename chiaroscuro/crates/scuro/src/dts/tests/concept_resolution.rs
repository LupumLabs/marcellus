use super::*;

#[test]
fn standard_xbrl_components_require_compatible_retained_declarations() {
    let taxonomy = format!(
        r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}" xmlns:xbrli="{XBRL_INSTANCE_NS}"
            targetNamespace="{TAXONOMY_NS}">
            <xs:import namespace="{XBRL_INSTANCE_NS}"
              schemaLocation="xbrl-instance.xsd"/>
            <xs:element id="amount" name="Amount" type="xbrli:pureItemType"
              substitutionGroup="xbrli:item" xbrli:periodType="duration"/>
          </xs:schema>"#
    );
    let entry = format!(
        r#"<xbrli:xbrl xmlns:xbrli="{XBRL_INSTANCE_NS}"
            xmlns:link="{XBRL_LINK_NS}" xmlns:xlink="{XLINK_NS}">
            <link:schemaRef xlink:type="simple" xlink:href="taxonomy.xsd"/>
          </xbrli:xbrl>"#
    );
    let empty = format!(
        r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}"
            targetNamespace="{XBRL_INSTANCE_NS}"/>"#
    );
    let contradictory = format!(
        r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}"
            targetNamespace="{XBRL_INSTANCE_NS}">
            <xs:simpleType name="pureItemType">
              <xs:restriction base="xs:string"/>
            </xs:simpleType>
            <xs:element name="item" type="xs:anyType" abstract="true"/>
          </xs:schema>"#
    );

    for standard_schema in [empty, contradictory] {
        let package = SourcePackage::new(
            document("entry.xml", &entry),
            [
                document("taxonomy.xsd", &taxonomy),
                document("xbrl-instance.xsd", &standard_schema),
            ],
        )
        .unwrap();
        assert!(matches!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::UnresolvedDatatype
                | DtsResolverError::UnresolvedSubstitutionGroup
                | DtsResolverError::InvalidSchemaDeclaration { .. })
        ));
    }
}

#[test]
fn narrowed_standard_datatypes_are_not_promoted_by_family() {
    let taxonomy = format!(
        r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}" xmlns:xbrli="{XBRL_INSTANCE_NS}"
            targetNamespace="{TAXONOMY_NS}">
            <xs:import namespace="{XBRL_INSTANCE_NS}"
              schemaLocation="xbrl-instance.xsd"/>
            <xs:element id="amount" name="Amount" type="xbrli:integerItemType"
              substitutionGroup="xbrli:item" xbrli:periodType="duration"/>
          </xs:schema>"#
    );
    let standard = format!(
        r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}"
            targetNamespace="{XBRL_INSTANCE_NS}">
            <xs:complexType name="integerItemType"><xs:simpleContent>
              <xs:extension base="xs:long"/>
            </xs:simpleContent></xs:complexType>
            <xs:element name="item" type="xs:anyType" abstract="true"/>
          </xs:schema>"#
    );
    let package = SourcePackage::new(
        document("taxonomy.xsd", &taxonomy),
        [document("xbrl-instance.xsd", &standard)],
    )
    .unwrap();

    assert_eq!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::UnresolvedDatatype)
    );
}

#[test]
fn datatype_cycles_are_rejected_before_fact_minting() {
    let cyclic = r#"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        xmlns:t="https://example.com/taxonomy/2026"
        targetNamespace="https://example.com/taxonomy/2026">
        <xs:import namespace="http://www.xbrl.org/2003/instance"
          schemaLocation="xbrl-instance.xsd"/>
        <xs:simpleType name="A"><xs:restriction base="t:B"/></xs:simpleType>
        <xs:simpleType name="B"><xs:restriction base="t:A"/></xs:simpleType>
        <xs:element id="cycle" name="Cycle" type="t:A"
          substitutionGroup="xbrli:item" xbrli:periodType="duration"/>
      </xs:schema>"#;
    let package = package(
        &entry("taxonomy.xsd"),
        cyclic,
        r#"<link:linkbase xmlns:link="http://www.xbrl.org/2003/linkbase"/>"#,
    );
    assert_eq!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::DatatypeCycle)
    );
}

#[test]
fn incompatible_schema_type_derivations_are_rejected() {
    for declaration in [
        r#"<xs:simpleType name="Invalid">
             <xs:restriction base="xbrli:monetaryItemType"/>
           </xs:simpleType>"#,
        r#"<xs:complexType name="Invalid">
             <xs:complexContent>
               <xs:extension base="xs:string"/>
             </xs:complexContent>
           </xs:complexType>"#,
    ] {
        let schema = format!(
            r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}"
                xmlns:xbrli="{XBRL_INSTANCE_NS}"
                targetNamespace="{TAXONOMY_NS}">
                <xs:import namespace="{XBRL_INSTANCE_NS}"
                  schemaLocation="xbrl-instance.xsd"/>
                {declaration}
              </xs:schema>"#
        );
        let package = package(
            &entry("taxonomy.xsd"),
            &schema,
            r#"<link:linkbase xmlns:link="http://www.xbrl.org/2003/linkbase"/>"#,
        );

        assert!(matches!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::InvalidSchemaDeclaration { .. })
        ));
    }
}

#[test]
fn simple_content_attributes_do_not_constrain_the_atomic_value() {
    let schema = format!(
        r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}" xmlns:xbrli="{XBRL_INSTANCE_NS}"
            xmlns:t="{TAXONOMY_NS}" targetNamespace="{TAXONOMY_NS}">
            <xs:import namespace="{XBRL_INSTANCE_NS}"
              schemaLocation="xbrl-instance.xsd"/>
            <xs:complexType name="AttributedDecimal">
              <xs:simpleContent>
                <xs:extension base="xs:decimal">
                  <xs:attribute name="trace" type="xs:string"/>
                </xs:extension>
              </xs:simpleContent>
            </xs:complexType>
            <xs:element name="Amount" type="t:AttributedDecimal"
              substitutionGroup="xbrli:item" xbrli:periodType="duration"/>
          </xs:schema>"#
    );
    let package = package(
        &entry("taxonomy.xsd"),
        &schema,
        r#"<link:linkbase xmlns:link="http://www.xbrl.org/2003/linkbase"/>"#,
    );
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::Ifrs).unwrap();
    let amount = taxonomy
        .concept(&ConceptId::new(TAXONOMY_NS, "Amount").unwrap())
        .unwrap();

    assert_eq!(
        amount.datatype().value_type(),
        FactValueType::Numeric(NumericDatatype::Decimal)
    );
}

#[test]
fn final_schema_types_cannot_be_derived() {
    for (schema_attributes, type_attributes) in [
        ("", r##" final="#all""##),
        (r##" finalDefault="#all""##, ""),
    ] {
        let schema = format!(
            r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}" xmlns:t="{TAXONOMY_NS}"
                targetNamespace="{TAXONOMY_NS}"{schema_attributes}>
                <xs:simpleType name="FinalDecimal"{type_attributes}>
                  <xs:restriction base="xs:decimal"/>
                </xs:simpleType>
                <xs:simpleType name="DerivedDecimal">
                  <xs:restriction base="t:FinalDecimal"/>
                </xs:simpleType>
              </xs:schema>"#
        );
        let package = package(
            &entry("taxonomy.xsd"),
            &schema,
            r#"<link:linkbase xmlns:link="http://www.xbrl.org/2003/linkbase"/>"#,
        );

        assert!(matches!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::InvalidSchemaDeclaration { .. })
        ));
    }
}

#[test]
fn concrete_concepts_cannot_use_abstract_declared_types() {
    let schema = format!(
        r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}" xmlns:xbrli="{XBRL_INSTANCE_NS}"
            xmlns:t="{TAXONOMY_NS}" targetNamespace="{TAXONOMY_NS}">
            <xs:import namespace="{XBRL_INSTANCE_NS}"
              schemaLocation="xbrl-instance.xsd"/>
            <xs:complexType name="AbstractMoney" abstract="true">
              <xs:simpleContent>
                <xs:restriction base="xbrli:monetaryItemType"/>
              </xs:simpleContent>
            </xs:complexType>
            <xs:element name="Amount" type="t:AbstractMoney"
              substitutionGroup="xbrli:item" xbrli:periodType="duration"/>
          </xs:schema>"#
    );
    let package = package(
        &entry("taxonomy.xsd"),
        &schema,
        r#"<link:linkbase xmlns:link="http://www.xbrl.org/2003/linkbase"/>"#,
    );

    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::InvalidSchemaDeclaration { .. })
    ));
}

#[test]
fn substitution_groups_enforce_head_datatype_and_block_constraints() {
    for (schema_attributes, head_attributes, child_type) in [
        ("", "", "xs:string"),
        ("", r#" block="substitution""#, "xs:decimal"),
        (r#" blockDefault="substitution""#, "", "xs:decimal"),
    ] {
        let schema = format!(
            r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}" xmlns:xbrli="{XBRL_INSTANCE_NS}"
                xmlns:t="{TAXONOMY_NS}" targetNamespace="{TAXONOMY_NS}"{schema_attributes}>
                <xs:import namespace="{XBRL_INSTANCE_NS}"
                  schemaLocation="xbrl-instance.xsd"/>
                <xs:element name="AbstractHead" type="xs:decimal" abstract="true"
                  substitutionGroup="xbrli:item" xbrli:periodType="duration"{head_attributes}/>
                <xs:element name="Child" type="{child_type}"
                  substitutionGroup="t:AbstractHead" xbrli:periodType="duration"/>
              </xs:schema>"#
        );
        let package = package(
            &entry("taxonomy.xsd"),
            &schema,
            r#"<link:linkbase xmlns:link="http://www.xbrl.org/2003/linkbase"/>"#,
        );

        assert!(matches!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::InvalidSchemaDeclaration { .. })
        ));
    }
}

#[test]
fn reserved_dimensions_heads_require_exact_unblocked_substitution() {
    let incompatible_dimensions =
        xbrl_dimensions_schema().replace(r#"type="xbrli:stringItemType""#, r#"type="xs:string""#);
    let blocked_instance = xbrl_instance_schema().replace(
        r#"name="item" type="xs:anyType" abstract="true""#,
        r#"name="item" type="xs:anyType" abstract="true" block="substitution""#,
    );
    for (instance_schema, dimensions_schema) in [
        (xbrl_instance_schema(), incompatible_dimensions.as_str()),
        (blocked_instance.as_str(), xbrl_dimensions_schema()),
    ] {
        let package = SourcePackage::new(
            document("entry.xml", &entry("taxonomy.xsd")),
            [
                document("taxonomy.xsd", schema()),
                document("dimensions.xml", &linkbase("")),
                document("xbrl-instance.xsd", instance_schema),
                document("xbrl-dimensions.xsd", dimensions_schema),
            ],
        )
        .unwrap();

        assert!(matches!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::InvalidSchemaDeclaration { .. }
                | DtsResolverError::UnresolvedSubstitutionGroup)
        ));
    }
}

#[test]
fn schema_component_qnames_require_a_local_import() {
    for declaration in [
        r#"<xs:element name="Amount" type="xbrli:decimalItemType"/>"#,
        r#"<xs:simpleType name="AmountType">
             <xs:restriction base="xbrli:decimalItemType"/>
           </xs:simpleType>"#,
        r#"<xs:element name="Amount" type="xs:decimal"
             substitutionGroup="xbrli:item"/>"#,
    ] {
        let schema = format!(
            r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}"
                xmlns:xbrli="{XBRL_INSTANCE_NS}"
                targetNamespace="{TAXONOMY_NS}">
                {declaration}
              </xs:schema>"#
        );
        let package = SourcePackage::new(document("taxonomy.xsd", &schema), []).unwrap();

        assert!(matches!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::InvalidSchemaDeclaration { .. })
        ));
    }
}

#[test]
fn nonexistent_standard_concept_datatypes_are_unresolved() {
    for datatype in ["xs:NotARealDatatype", "xbrli:NotARealItemType"] {
        let schema = format!(
            r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}"
                xmlns:xbrli="{XBRL_INSTANCE_NS}"
                targetNamespace="{TAXONOMY_NS}">
                <xs:import namespace="{XBRL_INSTANCE_NS}"
                  schemaLocation="xbrl-instance.xsd"/>
                <xs:element id="amount" name="Amount" type="{datatype}"
                  substitutionGroup="xbrli:item" xbrli:periodType="duration"/>
              </xs:schema>"#
        );
        let package = package(
            &entry("taxonomy.xsd"),
            &schema,
            r#"<link:linkbase xmlns:link="http://www.xbrl.org/2003/linkbase"/>"#,
        );

        assert_eq!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::UnresolvedDatatype)
        );
    }
}

#[test]
fn nonexistent_standard_typed_domain_datatypes_are_unresolved() {
    for datatype in ["xs:NotARealDatatype", "xbrli:NotARealItemType"] {
        let schema = format!(
            r##"<xs:schema xmlns:xs="{XML_SCHEMA_NS}"
                xmlns:xbrli="{XBRL_INSTANCE_NS}"
                xmlns:xbrldt="{XBRL_DIMENSIONS_NS}"
                targetNamespace="{TAXONOMY_NS}">
                <xs:import namespace="{XBRL_INSTANCE_NS}"
                  schemaLocation="xbrl-instance.xsd"/>
                <xs:import namespace="{XBRL_DIMENSIONS_NS}"
                  schemaLocation="xbrl-dimensions.xsd"/>
                <xs:element id="domain" name="Domain" type="{datatype}"/>
                <xs:element id="axis" name="Axis" type="xbrli:stringItemType"
                  substitutionGroup="xbrldt:dimensionItem"
                  xbrli:periodType="duration" abstract="true"
                  xbrldt:typedDomainRef="#domain"/>
              </xs:schema>"##
        );
        let package = package(
            &entry("taxonomy.xsd"),
            &schema,
            r#"<link:linkbase xmlns:link="http://www.xbrl.org/2003/linkbase"/>"#,
        );

        assert_eq!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::UnresolvedDatatype)
        );
    }
}

#[test]
fn constrained_or_anonymous_global_elements_fail_closed() {
    for declarations in [
        r#"<xs:element id="amount" name="Amount" type="xs:decimal" fixed="1"
             substitutionGroup="xbrli:item" xbrli:periodType="duration"/>"#,
        r##"<xs:element id="domain" name="Domain" type="xs:string" default="value"/>
            <xs:element id="axis" name="Axis" type="xbrli:stringItemType"
              substitutionGroup="xbrldt:dimensionItem" xbrli:periodType="duration"
              abstract="true" xbrldt:typedDomainRef="#domain"/>"##,
        r#"<xs:element id="amount" name="Amount" type="xs:decimal"
             substitutionGroup="xbrli:item" xbrli:periodType="duration">
             <xs:simpleType><xs:restriction base="xs:decimal"/></xs:simpleType>
           </xs:element>"#,
        r##"<xs:element id="domain" name="Domain">
              <xs:simpleType><xs:restriction base="xs:string"/></xs:simpleType>
            </xs:element>
            <xs:element id="axis" name="Axis" type="xbrli:stringItemType"
              substitutionGroup="xbrldt:dimensionItem" xbrli:periodType="duration"
              abstract="true" xbrldt:typedDomainRef="#domain"/>"##,
    ] {
        let schema = format!(
            r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}"
                xmlns:xbrli="{XBRL_INSTANCE_NS}"
                xmlns:xbrldt="{XBRL_DIMENSIONS_NS}"
                targetNamespace="{TAXONOMY_NS}">
                <xs:import namespace="{XBRL_INSTANCE_NS}"
                  schemaLocation="xbrl-instance.xsd"/>
                <xs:import namespace="{XBRL_DIMENSIONS_NS}"
                  schemaLocation="xbrl-dimensions.xsd"/>
                {declarations}
              </xs:schema>"#
        );
        let package = package(
            &entry("taxonomy.xsd"),
            &schema,
            r#"<link:linkbase xmlns:link="http://www.xbrl.org/2003/linkbase"/>"#,
        );

        assert!(matches!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::InvalidSchemaDeclaration { .. })
        ));
    }
}

#[test]
fn malformed_datatype_derivations_cannot_replace_the_trusted_base() {
    for malformed in [
        r#"<xs:simpleType name="Alias">
             <xs:restriction base="xs:string">
               <xs:extension base="xbrli:monetaryItemType"/>
             </xs:restriction>
           </xs:simpleType>"#,
        r#"<xs:simpleType name="Alias">
             <xs:restriction base="xs:string"/>
             <xs:restriction base="xbrli:monetaryItemType"/>
           </xs:simpleType>"#,
        r#"<xs:complexType name="Alias">
             <xs:extension base="xbrli:monetaryItemType"/>
           </xs:complexType>"#,
    ] {
        let schema = format!(
            r#"<xs:schema
                xmlns:xs="http://www.w3.org/2001/XMLSchema"
                xmlns:xbrli="http://www.xbrl.org/2003/instance"
                xmlns:t="{TAXONOMY_NS}"
                targetNamespace="{TAXONOMY_NS}">
                {malformed}
                <xs:element id="amount" name="Amount" type="t:Alias"
                  substitutionGroup="xbrli:item" xbrli:periodType="duration"/>
              </xs:schema>"#
        );
        let package = package(
            &entry("taxonomy.xsd"),
            &schema,
            r#"<link:linkbase xmlns:link="http://www.xbrl.org/2003/linkbase"/>"#,
        );
        assert!(matches!(
            DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
            Err(DtsResolverError::InvalidSchemaDeclaration { .. })
        ));
    }
}
