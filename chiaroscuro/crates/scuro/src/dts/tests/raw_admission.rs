use std::{fmt::Write as _, mem};

use super::*;

#[test]
fn namespace_declarations_are_inside_attribute_resource_bounds() {
    let mut count_flood = String::from("<entry");
    for index in 0..=DtsResolver::MAX_ATTRIBUTES_PER_ELEMENT {
        write!(count_flood, " xmlns:p{index}=\"urn:p{index}\"").unwrap();
    }
    count_flood.push_str("/>");
    let package = SourcePackage::new(document("entry.xml", &count_flood), []).unwrap();
    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::TooManyAttributes { .. })
    ));

    let mut byte_flood = String::from("<entry");
    let namespace = format!("urn:{}", "a".repeat(4_000));
    for index in 0..17 {
        write!(byte_flood, " xmlns:p{index}=\"{namespace}\"").unwrap();
    }
    byte_flood.push_str("/>");
    let package = SourcePackage::new(document("entry.xml", &byte_flood), []).unwrap();
    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::AttributeTooLong {
            maximum: DtsResolver::MAX_ELEMENT_ATTRIBUTE_BYTES,
            ..
        })
    ));
}

#[test]
fn attribute_preflight_shares_the_xml_event_budget() {
    let package = SourcePackage::new(
        document("entry.xml", "<entry><!-- one --><!-- two --></entry>"),
        [],
    )
    .unwrap();
    let entry = package.document(package.entry_point()).unwrap();
    let mut event_budget = XmlEventBudget::new(4);

    assert_eq!(
        preflight_attributes(package.entry_point(), entry.bytes(), &mut event_budget),
        Err(DtsResolverError::TooManyDtsXmlEvents { maximum: 4 })
    );
}

#[test]
fn xml_event_budget_is_aggregate_across_discovered_documents_and_passes() {
    let entry = format!(
        r#"<xbrli:xbrl xmlns:xbrli="{XBRL_INSTANCE_NS}" xmlns:link="{XBRL_LINK_NS}"
            xmlns:xlink="{XLINK_NS}"><link:schemaRef xlink:type="simple"
            xlink:href="taxonomy.xsd"/></xbrli:xbrl>"#
    );
    let schema =
        format!(r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}" targetNamespace="{TAXONOMY_NS}"/>"#);
    let package = SourcePackage::new(
        document("entry.xml", &entry),
        [document("taxonomy.xsd", &schema)],
    )
    .unwrap();
    let mut state = DiscoveryState::new(&package);
    state.xml_event_budget = XmlEventBudget::new(8);

    assert_eq!(
        state.discover(),
        Err(DtsResolverError::TooManyDtsXmlEvents { maximum: 8 })
    );
}

#[test]
fn raw_retention_budget_is_incremental_across_completed_links() {
    let linkbase = r#"<link:linkbase
        xmlns:link="http://www.xbrl.org/2003/linkbase"
        xmlns:xlink="http://www.w3.org/1999/xlink">
        <link:definitionLink xlink:type="extended"/>
        <link:definitionLink xlink:type="extended"/>
      </link:linkbase>"#;
    let package = SourcePackage::new(document("entry.xml", linkbase), []).unwrap();
    let entry = package.document(package.entry_point()).unwrap();
    let one_link_bytes = mem::size_of::<RawExtendedLink>() + DEFAULT_LINK_ROLE.len();
    let parser_state_bytes = mem::size_of::<ParsedDocument>()
        + DtsResolver::MAX_XML_DEPTH * mem::size_of::<ElementContext>();
    let root_name_bytes = XBRL_LINK_NS.len() + "linkbase".len();
    let limit = parser_state_bytes + root_name_bytes + 2 * one_link_bytes - 1;

    assert!(matches!(
        parse_document(
            &package,
            package.entry_point(),
            entry.bytes(),
            limit,
            &mut XmlEventBudget::new(DtsResolver::MAX_DTS_XML_EVENTS),
        ),
        Err(DtsResolverError::TooManyRawBytes { .. })
    ));
}

#[test]
fn post_parse_indexes_share_the_resolver_retention_budget() {
    let package = SourcePackage::new(document("entry.xml", "<entry/>"), []).unwrap();
    let source = package.span(package.entry_point(), 0..1).unwrap();
    let name = NameKey::new(TAXONOMY_NS, "ProjectedConcept");
    let parsed = ParsedDocument {
        elements: vec![(
            RawElement {
                source,
                name,
                datatype: None,
                substitution_group: None,
                period_type: None,
                abstract_item: false,
                nillable: false,
                typed_domain: None,
                anonymous_type: false,
                block: ElementBlock::default(),
                final_derivations: FinalDerivations::default(),
            },
            None,
        )],
        ..ParsedDocument::default()
    };
    assert!(matches!(
        ResolverState::index(DiscoveredDocuments {
            package: &package,
            documents: BTreeMap::from([(package.entry_point(), parsed)]),
            purposes: BTreeMap::from([(package.entry_point(), DiscoveryPurpose::SCHEMA,)]),
            raw_retained_bytes: DtsResolver::MAX_RAW_RETAINED_BYTES - 1,
        }),
        Err(DtsResolverError::TooManyRawBytes { .. })
    ));
}

#[test]
fn document_reference_budget_is_aggregate_across_documents() {
    let package = SourcePackage::new(document("entry.xml", "<entry/>"), []).unwrap();
    let target = TargetRef {
        document: package.entry_point(),
        fragment: None,
    };
    let location = DtsLocation {
        document: package.entry_point(),
        offset: 0,
    };
    let references = (0..DtsResolver::MAX_DOCUMENT_REFERENCES)
        .map(|index| DocumentReference {
            target: target.clone(),
            kind: ReferenceKind::Schema,
            expected_namespace: Some(format!("urn:reference:{index}").into()),
            location,
        })
        .collect();
    let first = ParsedDocument {
        references,
        ..ParsedDocument::default()
    };
    let second = ParsedDocument {
        references: vec![DocumentReference {
            target,
            kind: ReferenceKind::Schema,
            expected_namespace: Some("urn:reference:overflow".into()),
            location,
        }],
        ..ParsedDocument::default()
    };
    let mut state = DiscoveryState::new(&package);

    state.charge_parsed_document(&first).unwrap();
    assert_eq!(
        state.charge_parsed_document(&second),
        Err(DtsResolverError::TooManyDocumentReferences {
            maximum: DtsResolver::MAX_DOCUMENT_REFERENCES,
        })
    );
}

#[test]
fn raw_xml_names_and_encoded_attribute_values_are_bounded_before_decoding() {
    let oversized_name = format!("<{} />", "n".repeat(DtsResolver::MAX_XML_NAME_BYTES + 1));
    let package = SourcePackage::new(document("entry.xml", &oversized_name), []).unwrap();
    let entry = package.document(package.entry_point()).unwrap();
    assert!(matches!(
        preflight_attributes(
            package.entry_point(),
            entry.bytes(),
            &mut XmlEventBudget::new(DtsResolver::MAX_DTS_XML_EVENTS),
        ),
        Err(DtsResolverError::XmlNameTooLong { .. })
    ));

    let encoded = "&amp;".repeat(DtsResolver::MAX_ATTRIBUTE_BYTES / 5 + 1);
    let oversized_encoded_value = format!("<entry value=\"{encoded}\"/>");
    let package = SourcePackage::new(document("entry.xml", &oversized_encoded_value), []).unwrap();
    let entry = package.document(package.entry_point()).unwrap();
    assert!(matches!(
        preflight_attributes(
            package.entry_point(),
            entry.bytes(),
            &mut XmlEventBudget::new(DtsResolver::MAX_DTS_XML_EVENTS),
        ),
        Err(DtsResolverError::AttributeTooLong {
            maximum: DtsResolver::MAX_ATTRIBUTE_BYTES,
            ..
        })
    ));
}

#[test]
fn discovery_references_require_their_schema_or_instance_context() {
    let nested_import = format!(
        r#"<xs:schema xmlns:xs="{XML_SCHEMA_NS}"
            targetNamespace="https://example.com/entry">
            <foreign><xs:import namespace="{TAXONOMY_NS}"
              schemaLocation="taxonomy.xsd"/></foreign>
          </xs:schema>"#
    );
    let package = SourcePackage::new(
        document("entry.xml", &nested_import),
        [document("taxonomy.xsd", schema())],
    )
    .unwrap();
    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::InvalidSchemaDeclaration { .. })
    ));

    let nested_schema_ref = format!(
        r#"<xbrli:xbrl xmlns:xbrli="{XBRL_INSTANCE_NS}"
            xmlns:link="{XBRL_LINK_NS}" xmlns:xlink="{XLINK_NS}">
            <foreign><link:schemaRef xlink:type="simple"
              xlink:href="taxonomy.xsd"/></foreign>
          </xbrli:xbrl>"#
    );
    let package = SourcePackage::new(
        document("entry.xml", &nested_schema_ref),
        [document("taxonomy.xsd", schema())],
    )
    .unwrap();
    assert!(matches!(
        DtsResolver::resolve(&package, DtsResolverProfile::Ifrs),
        Err(DtsResolverError::InvalidReference { .. })
    ));
}
