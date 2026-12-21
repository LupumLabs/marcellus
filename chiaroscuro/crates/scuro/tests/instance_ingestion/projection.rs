use super::*;

#[test]
fn public_plain_instance_path_mints_validated_semantic_facts() {
    let entry = plain_instance("")
        .replace(">123</t:Revenue>", ">1&#x32;3</t:Revenue>")
        .replace("Revenue grew.", "Revenue &amp; costs");
    let package = package(&entry, "report.xml");
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let facts = InstanceParser::parse_and_validate(&package, &taxonomy, knowledge_times()).unwrap();

    assert_eq!(facts.len(), 2);
    let revenue = facts
        .iter()
        .find(|fact| fact.aspects().concept().local_name() == "Revenue")
        .unwrap();
    let ReportedFactValue::Numeric { value, unit } = revenue.value() else {
        panic!("revenue must remain numeric");
    };
    assert!(unit.is_pure());
    assert_eq!(value.unwrap().value().to_string(), "123");
    assert_eq!(revenue.source().document(), package.entry_point());
    let narrative = facts
        .iter()
        .find(|fact| fact.aspects().concept().local_name() == "Narrative")
        .unwrap();
    let ReportedFactValue::NonNumeric { value, .. } = narrative.value() else {
        panic!("narrative must remain non-numeric");
    };
    assert_eq!(value.as_ref().unwrap().as_str(), "Revenue & costs");

    let request = StatementSelectionRequest::from_preselected(
        package.id(),
        LinkRoleUri::new("https://example.com/role/statement").unwrap(),
        revenue.aspects().entity().clone(),
        facts.iter().map(|fact| fact.id().clone()),
        [],
    )
    .unwrap();
    let statement =
        StatementView::resolve(&request, &facts, StatementTemporalPolicy::AllOccurrences).unwrap();
    assert_eq!(statement.facts().len(), 2);
}

#[test]
fn inline_instance_path_resolves_qnames_and_applies_scale_and_sign() {
    let inline = r#"<html xmlns="http://www.w3.org/1999/xhtml"
        xmlns:ix="http://www.xbrl.org/2013/inlineXBRL"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        xmlns:link="http://www.xbrl.org/2003/linkbase"
        xmlns:xlink="http://www.w3.org/1999/xlink"
        xmlns:t="https://example.com/taxonomy/2026">
      <head><title>Filing</title><meta name="not a QName value"/></head><body xml:lang="en">
        <ix:header>
          <ix:references><link:schemaRef xlink:type="simple" xlink:href="taxonomy.xsd"/></ix:references>
          <ix:resources>
            <xbrli:context id="current"><xbrli:entity>
              <xbrli:identifier scheme="https://example.com/entities">issuer-1</xbrli:identifier>
            </xbrli:entity><xbrli:period><xbrli:instant>2025-12-31</xbrli:instant></xbrli:period></xbrli:context>
            <xbrli:unit id="pure"><xbrli:measure>xbrli:pure</xbrli:measure></xbrli:unit>
          </ix:resources>
        </ix:header>
        <p><ix:nonFraction id="revenue_1" name="t:Revenue" contextRef="current"
          unitRef="pure" decimals="0" scale="29" sign="-">0.0000000000000000000000000001</ix:nonFraction></p>
        <p><ix:nonFraction id="revenue_2" name="t:Revenue" contextRef="current"
          unitRef="pure" decimals="0" scale="-29">10</ix:nonFraction></p>
        <p><ix:nonNumeric id="narrative_1" name="t:Narrative" contextRef="current">Revenue <b>declined</b>.<ix:exclude>not a fact</ix:exclude></ix:nonNumeric></p>
        <p><ix:nonNumeric id="narrative_2" name="t:Narrative" contextRef="current"
          xml:lang="">No inherited language.</ix:nonNumeric></p>
      </body>
    </html>"#;
    let package = package(inline, "report.xhtml");
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let facts = InstanceParser::parse_and_validate(&package, &taxonomy, knowledge_times()).unwrap();

    let revenue = facts
        .iter()
        .find(|fact| fact.aspects().concept().local_name() == "Revenue")
        .unwrap();
    let ReportedFactValue::Numeric { value, .. } = revenue.value() else {
        panic!("revenue must remain numeric");
    };
    assert_eq!(
        value.unwrap().value(),
        Decimal::from_str_exact("-10").unwrap()
    );

    let scaled_down = facts
        .iter()
        .find(|fact| fact.id().occurrence().as_str() == "revenue_2")
        .unwrap();
    let ReportedFactValue::Numeric { value, .. } = scaled_down.value() else {
        panic!("scaled-down revenue must remain numeric");
    };
    assert_eq!(
        value.unwrap().value(),
        Decimal::from_str_exact("0.0000000000000000000000000001").unwrap()
    );

    let narrative = facts
        .iter()
        .find(|fact| fact.aspects().concept().local_name() == "Narrative")
        .unwrap();
    let ReportedFactValue::NonNumeric { value, .. } = narrative.value() else {
        panic!("narrative must remain non-numeric");
    };
    assert_eq!(value.as_ref().unwrap().as_str(), "Revenue declined.");
    assert_eq!(narrative.value().language().unwrap().as_str(), "en");

    let language_cancelled = facts
        .iter()
        .find(|fact| fact.id().occurrence().as_str() == "narrative_2")
        .unwrap();
    assert_eq!(language_cancelled.value().language(), None);
}

#[test]
fn missing_fact_ids_receive_deterministic_distinct_occurrence_ids() {
    let entry = plain_instance("")
        .replace(" id=\"revenue_1\"", "")
        .replace(" id=\"narrative_1\"", "");
    let package = package(&entry, "report.xml");
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let facts = InstanceParser::parse_and_validate(&package, &taxonomy, knowledge_times()).unwrap();
    let ids = facts
        .iter()
        .map(|fact| fact.id().occurrence().as_str())
        .collect::<Vec<_>>();

    assert_eq!(ids.len(), 2);
    assert_ne!(ids[0], ids[1]);
    assert!(ids.iter().all(|id| id.starts_with("scuro_f_")));
}

#[test]
fn generated_ids_disambiguate_against_all_explicit_source_ids() {
    let entry = plain_instance("").replace(" id=\"revenue_1\"", "");
    let revenue_offset = entry.find("<t:Revenue").unwrap();
    let provisional = package(&entry, "report.xml");
    let generated = format!(
        "scuro_f_{}_{}",
        provisional.entry_point().manifest_index(),
        revenue_offset
    );
    let entry = entry.replace("narrative_1", &generated);
    let package = package(&entry, "report.xml");
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let facts = InstanceParser::parse_and_validate(&package, &taxonomy, knowledge_times()).unwrap();
    let ids = facts
        .iter()
        .map(|fact| fact.id().occurrence().as_str())
        .collect::<Vec<_>>();

    assert!(ids.contains(&generated.as_str()));
    assert!(ids.contains(&format!("{generated}_1").as_str()));
}

#[test]
fn zero_precision_preserves_the_documented_unknown_accuracy_state() {
    let entry = plain_instance("").replace("decimals=\"0\"", "precision=\"0\"");
    let package = package(&entry, "report.xml");
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let facts = InstanceParser::parse_and_validate(&package, &taxonomy, knowledge_times()).unwrap();
    let revenue = facts
        .iter()
        .find(|fact| fact.aspects().concept().local_name() == "Revenue")
        .unwrap();
    let ReportedFactValue::Numeric {
        value: Some(value), ..
    } = revenue.value()
    else {
        panic!("revenue must remain numeric");
    };

    assert_eq!(value.inferred_decimals(), InferredDecimalAccuracy::Unknown);
}

#[test]
fn dts_validation_collapses_non_string_xml_whitespace() {
    let entry = r#"<xbrli:xbrl
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        xmlns:xbrldi="http://xbrl.org/2006/xbrldi"
        xmlns:link="http://www.xbrl.org/2003/linkbase"
        xmlns:xlink="http://www.w3.org/1999/xlink"
        xmlns:t="https://example.com/taxonomy/2026">
      <link:schemaRef xlink:type="simple" xlink:href="taxonomy.xsd"/>
      <xbrli:context id="typed">
        <xbrli:entity>
          <xbrli:identifier scheme="https://example.com/entities">issuer-1</xbrli:identifier>
        </xbrli:entity>
        <xbrli:period><xbrli:instant>2025-12-31</xbrli:instant></xbrli:period>
        <xbrli:scenario><xbrldi:typedMember dimension="t:CustomerAxis">
          <t:CustomerDomain> 
            +001 	 </t:CustomerDomain>
        </xbrldi:typedMember></xbrli:scenario>
      </xbrli:context>
      <xbrli:unit id="pure"><xbrli:measure>xbrli:pure</xbrli:measure></xbrli:unit>
      <t:Revenue id="revenue_1" contextRef="typed" unitRef="pure" decimals="0">1</t:Revenue>
      <t:Flag id="flag_1" contextRef="typed"> 
        true 	 </t:Flag>
    </xbrli:xbrl>"#;
    let package = package(entry, "report.xml");
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let facts = InstanceParser::parse_and_validate(&package, &taxonomy, knowledge_times()).unwrap();

    let revenue = facts
        .iter()
        .find(|fact| fact.aspects().concept().local_name() == "Revenue")
        .unwrap();
    let dimension = revenue.aspects().dimensions().iter().next().unwrap();
    let DimensionValue::Typed { value, .. } = dimension.value() else {
        panic!("customer axis must remain typed");
    };
    assert_eq!(value.value(), Some("+001"));

    let flag = facts
        .iter()
        .find(|fact| fact.aspects().concept().local_name() == "Flag")
        .unwrap();
    let ReportedFactValue::NonNumeric { value, .. } = flag.value() else {
        panic!("flag must remain non-numeric");
    };
    assert_eq!(value.as_ref().unwrap().as_str(), "true");
}

#[test]
fn entity_identifier_infoset_whitespace_is_preserved() {
    let identifiers = ["A B", " A  B "];
    let mut observed = Vec::new();
    for identifier in identifiers {
        let entry = plain_instance("").replace("issuer-1", identifier);
        let package = package(&entry, "report.xml");
        let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
        let facts =
            InstanceParser::parse_and_validate(&package, &taxonomy, knowledge_times()).unwrap();
        observed.push(
            facts
                .iter()
                .next()
                .unwrap()
                .aspects()
                .entity()
                .identifier()
                .to_owned(),
        );
    }

    assert_eq!(observed, identifiers);
    assert_ne!(observed[0], observed[1]);
}
