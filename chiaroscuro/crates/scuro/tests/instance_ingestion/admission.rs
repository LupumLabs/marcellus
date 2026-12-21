use super::*;

fn inline_nil_numeric(attributes: &str) -> String {
    format!(
        r#"<html xmlns="http://www.w3.org/1999/xhtml"
          xmlns:ix="http://www.xbrl.org/2013/inlineXBRL"
          xmlns:xbrli="http://www.xbrl.org/2003/instance"
          xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
          xmlns:t="https://example.com/taxonomy/2026">
          <body><ix:header><ix:resources>
            <xbrli:context id="current"><xbrli:entity>
              <xbrli:identifier scheme="https://example.com/entities">issuer-1</xbrli:identifier>
            </xbrli:entity><xbrli:period><xbrli:instant>2025-12-31</xbrli:instant></xbrli:period></xbrli:context>
            <xbrli:unit id="pure"><xbrli:measure>xbrli:pure</xbrli:measure></xbrli:unit>
          </ix:resources></ix:header>
          <ix:nonFraction id="nil_1" name="t:Revenue" contextRef="current"
            unitRef="pure" xsi:nil="true" {attributes}/>
        </body></html>"#
    )
}

#[test]
fn unsupported_transformations_fail_closed() {
    let inline = r#"<html xmlns="http://www.w3.org/1999/xhtml"
        xmlns:ix="http://www.xbrl.org/2013/inlineXBRL"
        xmlns:x="https://example.com/taxonomy/2026"
        xmlns:ixt="http://www.xbrl.org/inlineXBRL/transformation/2020-02-12">
      <body><ix:nonFraction name="x:Revenue" contextRef="c" unitRef="u"
        decimals="0" format="ixt:num-dot-decimal">1,000</ix:nonFraction></body>
    </html>"#;
    let package = package(inline, "report.xhtml");

    assert!(matches!(
        InstanceParser::parse(&package, knowledge_times()),
        Err(InstanceParseError::Unsupported {
            feature: UnsupportedInstanceFeature::InlineTransformation,
            ..
        })
    ));
}

#[test]
fn source_only_scale_and_missing_context_are_rejected() {
    let scaled = package(&plain_instance("scale=\"3\""), "report.xml");
    assert!(matches!(
        InstanceParser::parse(&scaled, knowledge_times()),
        Err(InstanceParseError::Unsupported {
            feature: UnsupportedInstanceFeature::UnmodeledAttribute,
            ..
        })
    ));

    let missing = plain_instance("").replace("contextRef=\"current\"", "contextRef=\"absent\"");
    let missing = package(&missing, "report.xml");
    assert!(matches!(
        InstanceParser::parse(&missing, knowledge_times()),
        Err(InstanceParseError::UnknownContext { .. })
    ));
}

#[test]
fn dynamic_types_and_misplaced_inline_resources_fail_closed() {
    let dynamic = plain_instance("").replace(
        "decimals=\"0\"",
        "decimals=\"0\" xmlns:xsi=\"http://www.w3.org/2001/XMLSchema-instance\" xsi:type=\"t:Other\"",
    );
    let dynamic = package(&dynamic, "report.xml");
    assert!(matches!(
        InstanceParser::parse(&dynamic, knowledge_times()),
        Err(InstanceParseError::Unsupported {
            feature: UnsupportedInstanceFeature::DynamicInstanceType,
            ..
        })
    ));

    let misplaced = r#"<html xmlns="http://www.w3.org/1999/xhtml"
        xmlns:ix="http://www.xbrl.org/2013/inlineXBRL"
        xmlns:xbrli="http://www.xbrl.org/2003/instance">
      <body><xbrli:context id="outside"/></body>
    </html>"#;
    let misplaced = package(misplaced, "report.xhtml");
    assert!(matches!(
        InstanceParser::parse(&misplaced, knowledge_times()),
        Err(InstanceParseError::InvalidStructure { .. })
    ));

    let misnested = r#"<html xmlns="http://www.w3.org/1999/xhtml"
        xmlns:ix="http://www.xbrl.org/2013/inlineXBRL">
      <body><ix:resources/></body>
    </html>"#;
    let misnested = package(misnested, "report.xhtml");
    assert!(matches!(
        InstanceParser::parse(&misnested, knowledge_times()),
        Err(InstanceParseError::InvalidStructure { .. })
    ));
}

#[test]
fn xml_preflight_bounds_namespace_and_attribute_amplification() {
    let attributes = (0..=InstanceParser::MAX_ATTRIBUTES_PER_ELEMENT)
        .map(|index| format!(" a{index}=\"v\""))
        .collect::<String>();
    let entry =
        format!("<xbrli:xbrl xmlns:xbrli=\"http://www.xbrl.org/2003/instance\"{attributes}/>");
    let package = package(&entry, "report.xml");

    assert!(matches!(
        InstanceParser::parse(&package, knowledge_times()),
        Err(InstanceParseError::ResourceLimit {
            resource: InstanceResource::AttributesPerElement,
            ..
        })
    ));
}

#[test]
fn nil_typed_domains_must_have_no_value_content() {
    let entry = r#"<xbrli:xbrl
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        xmlns:xbrldi="http://xbrl.org/2006/xbrldi"
        xmlns:xsi="http://www.w3.org/2001/XMLSchema-instance"
        xmlns:t="https://example.com/taxonomy/2026">
      <xbrli:context id="typed">
        <xbrli:entity>
          <xbrli:identifier scheme="https://example.com/entities">issuer-1</xbrli:identifier>
        </xbrli:entity>
        <xbrli:period><xbrli:instant>2025-12-31</xbrli:instant></xbrli:period>
        <xbrli:scenario><xbrldi:typedMember dimension="t:CustomerAxis">
          <t:CustomerDomain xsi:nil="true">ignored</t:CustomerDomain>
        </xbrldi:typedMember></xbrli:scenario>
      </xbrli:context>
    </xbrli:xbrl>"#;
    let package = package(entry, "report.xml");

    assert!(matches!(
        InstanceParser::parse(&package, knowledge_times()),
        Err(InstanceParseError::InvalidContext { .. })
    ));
}

#[test]
fn divide_units_require_exact_non_empty_sides() {
    let simple = r#"<xbrli:unit id="pure"><xbrli:measure>xbrli:pu&#x72;<!--split-->e</xbrli:measure></xbrli:unit>"#;
    let empty_denominator = r#"<xbrli:unit id="pure"><xbrli:divide>
      <xbrli:unitNumerator><xbrli:measure>xbrli:pure</xbrli:measure></xbrli:unitNumerator>
      <xbrli:unitDenominator/>
    </xbrli:divide></xbrli:unit>"#;
    let extra_child = r#"<xbrli:unit id="pure"><xbrli:divide>
      <xbrli:unitNumerator><xbrli:measure>xbrli:pure</xbrli:measure></xbrli:unitNumerator>
      <xbrli:unitDenominator><xbrli:measure>xbrli:pure</xbrli:measure></xbrli:unitDenominator>
      <xbrli:measure>xbrli:pure</xbrli:measure>
    </xbrli:divide></xbrli:unit>"#;

    for replacement in [empty_denominator, extra_child] {
        let entry = plain_instance("").replace(simple, replacement);
        let package = package(&entry, "report.xml");
        assert!(matches!(
            InstanceParser::parse(&package, knowledge_times()),
            Err(InstanceParseError::InvalidUnit { .. })
        ));
    }
}

#[test]
fn plain_numeric_facts_cannot_flatten_nested_markup() {
    let entry = plain_instance("").replace(
        ">123</t:Revenue>",
        ">1<t:unexpected>2</t:unexpected></t:Revenue>",
    );
    let package = package(&entry, "report.xml");

    assert!(matches!(
        InstanceParser::parse(&package, knowledge_times()),
        Err(InstanceParseError::Unsupported {
            feature: UnsupportedInstanceFeature::NestedFactMarkup,
            ..
        })
    ));
}

#[test]
fn context_dimension_containers_have_exact_parents_and_cardinality() {
    let base = plain_instance("");
    let invalid = [
        base.replace("</xbrli:entity>", "<xbrli:scenario/></xbrli:entity>"),
        base.replace("</xbrli:context>", "<xbrli:segment/></xbrli:context>"),
        base.replace(
            "</xbrli:context>",
            "<xbrli:scenario/><xbrli:scenario/></xbrli:context>",
        ),
        base.replace(
            "</xbrli:entity>",
            "<xbrli:segment/><xbrli:segment/></xbrli:entity>",
        ),
    ];

    for entry in invalid {
        let package = package(&entry, "report.xml");
        assert!(matches!(
            InstanceParser::parse(&package, knowledge_times()),
            Err(InstanceParseError::InvalidContext { .. })
        ));
    }
}

#[test]
fn inline_facts_cannot_appear_in_metadata_resources() {
    let entry = r#"<html xmlns="http://www.w3.org/1999/xhtml"
        xmlns:ix="http://www.xbrl.org/2013/inlineXBRL"
        xmlns:t="https://example.com/taxonomy/2026">
      <body><ix:header><ix:resources>
        <ix:nonNumeric id="misplaced" name="t:Narrative" contextRef="missing">text</ix:nonNumeric>
      </ix:resources></ix:header></body>
    </html>"#;
    let package = package(entry, "report.xhtml");

    assert!(matches!(
        InstanceParser::parse(&package, knowledge_times()),
        Err(InstanceParseError::Unsupported {
            feature: UnsupportedInstanceFeature::MisplacedInlineFact,
            ..
        })
    ));
}

#[test]
fn unknown_reference_diagnostics_are_bounded_and_located() {
    let unknown_context = format!("c{}", "x".repeat(255));
    let entry = plain_instance("").replace(
        "contextRef=\"current\"",
        &format!("contextRef=\"{unknown_context}\""),
    );
    let source_package = package(&entry, "report.xml");
    let error = InstanceParser::parse(&source_package, knowledge_times()).unwrap_err();
    assert!(matches!(error, InstanceParseError::UnknownContext { .. }));
    assert!(!error.to_string().contains(&unknown_context));
    assert!(error.to_string().len() < 256);

    let unknown_unit = format!("u{}", "x".repeat(255));
    let entry =
        plain_instance("").replace("unitRef=\"pure\"", &format!("unitRef=\"{unknown_unit}\""));
    let source_package = package(&entry, "report.xml");
    let error = InstanceParser::parse(&source_package, knowledge_times()).unwrap_err();
    assert!(matches!(error, InstanceParseError::UnknownUnit { .. }));
    assert!(!error.to_string().contains(&unknown_unit));
    assert!(error.to_string().len() < 256);

    let oversized = format!("c{}", "x".repeat(256));
    let entry = plain_instance("").replace(
        "contextRef=\"current\"",
        &format!("contextRef=\"{oversized}\""),
    );
    let source_package = package(&entry, "report.xml");
    assert!(matches!(
        InstanceParser::parse(&source_package, knowledge_times()),
        Err(InstanceParseError::InvalidIdentifier { .. })
    ));
}

#[test]
fn nil_numeric_facts_validate_all_supplied_metadata() {
    for attributes in [
        "decimals=\"bogus\"",
        "decimals=\"0\" precision=\"1\"",
        "scale=\"bogus\"",
        "sign=\"+\"",
    ] {
        let entry = inline_nil_numeric(attributes);
        let package = package(&entry, "report.xhtml");
        assert!(matches!(
            InstanceParser::parse(&package, knowledge_times()),
            Err(InstanceParseError::InvalidFact { .. })
        ));
    }

    let entry = inline_nil_numeric("");
    let package = package(&entry, "report.xhtml");
    assert_eq!(
        InstanceParser::parse(&package, knowledge_times())
            .unwrap()
            .len(),
        1
    );
}

#[test]
fn inline_scale_rejects_inexact_decimal_rounding() {
    let entry = inline_nil_numeric("scale=\"-29\"").replace(
        "unitRef=\"pure\" xsi:nil=\"true\" scale=\"-29\"/>",
        "unitRef=\"pure\" scale=\"-29\">15</ix:nonFraction>",
    );
    let package = package(&entry, "report.xhtml");

    assert!(matches!(
        InstanceParser::parse(&package, knowledge_times()),
        Err(InstanceParseError::InvalidFact { .. })
    ));
}
