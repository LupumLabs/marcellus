use scuro::{
    ArcElementName, ArcEquivalenceAttributes, ArcUse, ArcroleUri, CalculationNetwork,
    CalculationRelationship, CalculationWeight, Decimal, DimensionValue, DtsResolver,
    DtsResolverProfile, FactKnowledgeTimes, IndeterminateReconciliation, InferredDecimalAccuracy,
    InstanceParseError, InstanceParser, InstanceResource, KnowledgeTime, LinkElementName,
    LinkRoleUri, ReconciliationOutcome, ReconciliationProfile, RelationshipCandidate,
    RelationshipOrder, RelationshipPriority, RelationshipSource, ReportedFactValue,
    SemanticFactCollection, SourceDocument, SourcePackage, SourcePackagePath,
    StatementSelectionRequest, StatementTemporalPolicy, StatementView, UnsupportedInstanceFeature,
};

mod admission;
mod projection;
mod reconciliation;

fn document(path: &str, bytes: &str) -> SourceDocument {
    SourceDocument::package(
        SourcePackagePath::new(path).unwrap(),
        bytes.as_bytes().into(),
    )
    .unwrap()
}

fn instance_schema() -> &'static str {
    r#"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        targetNamespace="http://www.xbrl.org/2003/instance">
      <xs:attributeGroup name="numericItemAttrs">
        <xs:attribute name="contextRef" type="xs:IDREF" use="required"/>
        <xs:attribute name="unitRef" type="xs:IDREF" use="required"/>
      </xs:attributeGroup>
      <xs:attributeGroup name="nonNumericItemAttrs">
        <xs:attribute name="contextRef" type="xs:IDREF" use="required"/>
      </xs:attributeGroup>
      <xs:simpleType name="pure"><xs:restriction base="xs:decimal"/></xs:simpleType>
      <xs:complexType name="pureItemType" final="extension"><xs:simpleContent>
        <xs:extension base="xbrli:pure">
          <xs:attributeGroup ref="xbrli:numericItemAttrs"/>
        </xs:extension>
      </xs:simpleContent></xs:complexType>
      <xs:complexType name="stringItemType"><xs:simpleContent>
        <xs:extension base="xs:string">
          <xs:attributeGroup ref="xbrli:nonNumericItemAttrs"/>
        </xs:extension>
      </xs:simpleContent></xs:complexType>
      <xs:complexType name="booleanItemType"><xs:simpleContent>
        <xs:extension base="xs:boolean">
          <xs:attributeGroup ref="xbrli:nonNumericItemAttrs"/>
        </xs:extension>
      </xs:simpleContent></xs:complexType>
      <xs:element name="item" type="xs:anyType" abstract="true"/>
    </xs:schema>"#
}

fn taxonomy_schema() -> &'static str {
    r##"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        xmlns:xbrldt="http://xbrl.org/2005/xbrldt"
        xmlns:t="https://example.com/taxonomy/2026"
        targetNamespace="https://example.com/taxonomy/2026">
      <xs:import namespace="http://www.xbrl.org/2003/instance"
        schemaLocation="xbrl-instance.xsd"/>
      <xs:import namespace="http://xbrl.org/2005/xbrldt"
        schemaLocation="xbrl-dimensions.xsd"/>
      <xs:element id="revenue" name="Revenue" type="xbrli:pureItemType"
        substitutionGroup="xbrli:item" xbrli:periodType="instant"/>
      <xs:element id="narrative" name="Narrative" type="xbrli:stringItemType"
        substitutionGroup="xbrli:item" xbrli:periodType="instant"/>
      <xs:element id="flag" name="Flag" type="xbrli:booleanItemType"
        substitutionGroup="xbrli:item" xbrli:periodType="instant"/>
      <xs:element id="assets" name="Assets" type="xbrli:pureItemType"
        substitutionGroup="xbrli:item" xbrli:periodType="instant"/>
      <xs:element id="liabilities" name="Liabilities" type="xbrli:pureItemType"
        substitutionGroup="xbrli:item" xbrli:periodType="instant"/>
      <xs:element id="equity" name="Equity" type="xbrli:pureItemType"
        substitutionGroup="xbrli:item" xbrli:periodType="instant"/>
      <xs:element id="customerDomain" name="CustomerDomain" type="xs:integer"/>
      <xs:element id="customer" name="CustomerAxis" type="xbrli:stringItemType"
        substitutionGroup="xbrldt:dimensionItem" xbrli:periodType="duration"
        abstract="true" xbrldt:typedDomainRef="#customerDomain"/>
    </xs:schema>"##
}

fn dimension_schema() -> &'static str {
    r#"<xs:schema
        xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        targetNamespace="http://xbrl.org/2005/xbrldt">
      <xs:import namespace="http://www.xbrl.org/2003/instance"
        schemaLocation="xbrl-instance.xsd"/>
      <xs:element name="dimensionItem" type="xbrli:stringItemType"
        substitutionGroup="xbrli:item" abstract="true"/>
    </xs:schema>"#
}

fn package(entry: &str, path: &str) -> SourcePackage {
    SourcePackage::new(
        document(path, entry),
        [
            document("taxonomy.xsd", taxonomy_schema()),
            document("xbrl-instance.xsd", instance_schema()),
            document("xbrl-dimensions.xsd", dimension_schema()),
        ],
    )
    .unwrap()
}

fn knowledge_times() -> FactKnowledgeTimes {
    FactKnowledgeTimes::new("2026-02-14T12:00:00Z".parse::<KnowledgeTime>().unwrap())
}

fn plain_instance(revenue_attributes: &str) -> String {
    format!(
        r#"<xbrli:xbrl
          xmlns:xbrli="http://www.xbrl.org/2003/instance"
          xmlns:link="http://www.xbrl.org/2003/linkbase"
          xmlns:xlink="http://www.w3.org/1999/xlink"
          xmlns:t="https://example.com/taxonomy/2026">
          <link:schemaRef xlink:type="simple" xlink:href="taxonomy.xsd"/>
          <xbrli:context id="current">
            <xbrli:entity>
              <xbrli:identifier scheme="https://example.com/entities">issuer-1</xbrli:identifier>
            </xbrli:entity>
            <xbrli:period><xbrli:instant>2025-12-31</xbrli:instant></xbrli:period>
          </xbrli:context>
          <xbrli:unit id="pure"><xbrli:measure>xbrli:pu&#x72;<!--split-->e</xbrli:measure></xbrli:unit>
          <t:Revenue id="revenue_1" contextRef="current" unitRef="pure" decimals="0" {revenue_attributes}>123</t:Revenue>
          <t:Narrative id="narrative_1" contextRef="current" xml:lang="en">Revenue grew.</t:Narrative>
        </xbrli:xbrl>"#
    )
}

fn balance_instance(include_equity: bool) -> String {
    let equity = if include_equity {
        r#"<t:Equity id="equity_1" contextRef="current" unitRef="pure" decimals="0">60</t:Equity>"#
    } else {
        ""
    };
    format!(
        r#"<xbrli:xbrl
          xmlns:xbrli="http://www.xbrl.org/2003/instance"
          xmlns:link="http://www.xbrl.org/2003/linkbase"
          xmlns:xlink="http://www.w3.org/1999/xlink"
          xmlns:t="https://example.com/taxonomy/2026">
          <link:schemaRef xlink:type="simple" xlink:href="taxonomy.xsd"/>
          <xbrli:context id="current"><xbrli:entity>
            <xbrli:identifier scheme="https://example.com/entities">issuer-1</xbrli:identifier>
          </xbrli:entity><xbrli:period><xbrli:instant>2025-12-31</xbrli:instant></xbrli:period></xbrli:context>
          <xbrli:unit id="pure"><xbrli:measure>xbrli:pure</xbrli:measure></xbrli:unit>
          <t:Assets id="assets_1" contextRef="current" unitRef="pure" decimals="0">100</t:Assets>
          <t:Liabilities id="liabilities_1" contextRef="current" unitRef="pure" decimals="0">40</t:Liabilities>
          {equity}
        </xbrli:xbrl>"#
    )
}

fn balance_calculation(
    package: &SourcePackage,
    liability_weight: CalculationWeight,
) -> CalculationNetwork {
    balance_calculation_with_arcrole(package, liability_weight, ArcroleUri::SUMMATION_ITEM)
}

fn balance_calculation_with_arcrole(
    package: &SourcePackage,
    liability_weight: CalculationWeight,
    arcrole: &str,
) -> CalculationNetwork {
    let concept = |local_name| {
        scuro::ConceptId::new("https://example.com/taxonomy/2026", local_name).unwrap()
    };
    let source = |expansion_index| {
        RelationshipSource::new(
            package.span(package.entry_point(), 0..1).unwrap(),
            expansion_index,
            [],
        )
        .unwrap()
    };
    let relationship = |contributor, weight, expansion_index| {
        RelationshipCandidate::new(
            source(expansion_index),
            ArcUse::Optional,
            RelationshipPriority::default(),
            RelationshipOrder::default(),
            ArcEquivalenceAttributes::default(),
            CalculationRelationship::new(concept("Assets"), concept(contributor), weight),
        )
    };
    CalculationNetwork::new(
        package.id(),
        LinkElementName::new("http://www.xbrl.org/2003/linkbase", "calculationLink").unwrap(),
        ArcElementName::new("http://www.xbrl.org/2003/linkbase", "calculationArc").unwrap(),
        LinkRoleUri::new("https://example.com/role/balance-sheet").unwrap(),
        ArcroleUri::new(arcrole).unwrap(),
        [
            relationship("Liabilities", liability_weight, 0),
            relationship("Equity", CalculationWeight::new(Decimal::ONE).unwrap(), 1),
        ],
    )
    .unwrap()
}

fn balance_reconciliation(
    include_equity: bool,
) -> (ReconciliationProfile, scuro::ReconciliationReport) {
    reconcile_balance_instance(&balance_instance(include_equity))
}

fn reconcile_balance_instance(entry: &str) -> (ReconciliationProfile, scuro::ReconciliationReport) {
    reconcile_balance_instance_with_weight(entry, CalculationWeight::new(Decimal::ONE).unwrap())
}

fn reconcile_balance_instance_with_weight(
    entry: &str,
    liability_weight: CalculationWeight,
) -> (ReconciliationProfile, scuro::ReconciliationReport) {
    reconcile_balance_instance_with_selection(entry, liability_weight, true)
}

fn reconcile_balance_instance_with_selection(
    entry: &str,
    liability_weight: CalculationWeight,
    select_network: bool,
) -> (ReconciliationProfile, scuro::ReconciliationReport) {
    let package = package(entry, "report.xml");
    let taxonomy = DtsResolver::resolve(&package, DtsResolverProfile::UsGaap).unwrap();
    let facts = InstanceParser::parse_and_validate(&package, &taxonomy, knowledge_times()).unwrap();
    let network = balance_calculation(&package, liability_weight);
    let profile = ReconciliationProfile::from_calculation_networks([&network]).unwrap();
    let assets = facts
        .iter()
        .find(|fact| fact.aspects().concept().local_name() == "Assets")
        .unwrap();
    let selected_networks = select_network.then(|| network.id().clone());
    let request = StatementSelectionRequest::from_preselected(
        package.id(),
        LinkRoleUri::new("https://example.com/role/balance-sheet").unwrap(),
        assets.aspects().entity().clone(),
        facts.iter().map(|fact| fact.id().clone()),
        selected_networks,
    )
    .unwrap();
    let statement =
        StatementView::resolve(&request, &facts, StatementTemporalPolicy::AllOccurrences).unwrap();
    let report = profile.evaluate(&statement, &facts).unwrap();
    (profile, report)
}
