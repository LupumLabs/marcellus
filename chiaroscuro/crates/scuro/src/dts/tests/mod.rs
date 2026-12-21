use std::collections::BTreeSet;

use super::discovery::{DiscoveredDocuments, DiscoveryPurpose, DiscoveryState};
use super::raw::{
    DocumentReference, ElementBlock, FinalDerivations, LocatorTarget, NameKey, ParsedDocument,
    RawArc, RawAttributeGroup, RawElement, RawExtendedLink, RawType, ReferenceKind,
    SchemaContentKind, SchemaDerivation, SchemaTypeKind, TargetRef, XmlEventBudget,
};
use super::*;
use crate::relationship::{
    ArcEquivalenceAttributes, ArcUse, ArcroleUri, DimensionalNetwork, LinkRoleUri,
    RelationshipOrder, RelationshipPriority,
};
use crate::{
    ConceptPeriodType, DimensionAspect, DimensionId, FactCandidate, FactKnowledgeTimes,
    FactOccurrenceId, FactPeriod, FactValueType, InvalidSemanticFact, NumericDatatype,
    ReportedDimensions, ReportedEntityId, ReportedFactValue, SourceDocument, SourcePackagePath,
    TypedDimensionValue, TypedValueType, UnitExpr, UnsupportedFactValueType,
};
use proptest::prelude::*;

mod concept_resolution;
mod dimensional_projection;
mod dimensional_resolution;
mod discovery;
mod linkbase_admission;
mod parser_corpus;
mod raw_admission;
mod type_resolution;

const TAXONOMY_NS: &str = "https://example.com/taxonomy/2026";

fn document(path: &str, bytes: &str) -> SourceDocument {
    SourceDocument::package(
        SourcePackagePath::new(path).unwrap(),
        bytes.as_bytes().into(),
    )
    .unwrap()
}

fn package(entry: &str, schema: &str, linkbase: &str) -> SourcePackage {
    SourcePackage::new(
        document("entry.xml", entry),
        [
            document("taxonomy.xsd", schema),
            document("dimensions.xml", linkbase),
            document("xbrl-instance.xsd", xbrl_instance_schema()),
            document("xbrl-dimensions.xsd", xbrl_dimensions_schema()),
        ],
    )
    .unwrap()
}

fn xbrl_instance_schema() -> &'static str {
    r#"<xs:schema xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        targetNamespace="http://www.xbrl.org/2003/instance">
        <xs:attributeGroup name="numericItemAttrs">
          <xs:attribute name="contextRef" type="xs:IDREF" use="required"/>
          <xs:attribute name="unitRef" type="xs:IDREF" use="required"/>
        </xs:attributeGroup>
        <xs:attributeGroup name="nonNumericItemAttrs">
          <xs:attribute name="contextRef" type="xs:IDREF" use="required"/>
        </xs:attributeGroup>
        <xs:simpleType name="monetary"><xs:restriction base="xs:decimal"/></xs:simpleType>
        <xs:simpleType name="pure"><xs:restriction base="xs:decimal"/></xs:simpleType>
        <xs:complexType name="monetaryItemType" final="extension"><xs:simpleContent>
          <xs:extension base="xbrli:monetary">
            <xs:attributeGroup ref="xbrli:numericItemAttrs"/>
          </xs:extension>
        </xs:simpleContent></xs:complexType>
        <xs:complexType name="pureItemType" final="extension"><xs:simpleContent>
          <xs:extension base="xbrli:pure">
            <xs:attributeGroup ref="xbrli:numericItemAttrs"/>
          </xs:extension>
        </xs:simpleContent></xs:complexType>
        <xs:complexType name="decimalItemType" final="extension"><xs:simpleContent>
          <xs:extension base="xs:decimal">
            <xs:attributeGroup ref="xbrli:numericItemAttrs"/>
          </xs:extension>
        </xs:simpleContent></xs:complexType>
        <xs:complexType name="integerItemType" final="extension"><xs:simpleContent>
          <xs:extension base="xs:integer">
            <xs:attributeGroup ref="xbrli:numericItemAttrs"/>
          </xs:extension>
        </xs:simpleContent></xs:complexType>
        <xs:complexType name="nonNegativeIntegerItemType" final="extension"><xs:simpleContent>
          <xs:extension base="xs:nonNegativeInteger">
            <xs:attributeGroup ref="xbrli:numericItemAttrs"/>
          </xs:extension>
        </xs:simpleContent></xs:complexType>
        <xs:complexType name="stringItemType" final="extension"><xs:simpleContent>
          <xs:extension base="xs:string">
            <xs:attributeGroup ref="xbrli:nonNumericItemAttrs"/>
          </xs:extension>
        </xs:simpleContent></xs:complexType>
        <xs:element name="context"><xs:complexType><xs:sequence>
          <xs:element name="entity" type="xs:string"/>
        </xs:sequence></xs:complexType></xs:element>
        <xs:element name="item" type="xs:anyType" abstract="true"/>
      </xs:schema>"#
}

fn xbrl_dimensions_schema() -> &'static str {
    r#"<xs:schema xmlns:xs="http://www.w3.org/2001/XMLSchema"
        xmlns:xbrli="http://www.xbrl.org/2003/instance"
        targetNamespace="http://xbrl.org/2005/xbrldt">
        <xs:import namespace="http://www.xbrl.org/2003/instance"
          schemaLocation="xbrl-instance.xsd"/>
        <xs:element name="dimensionItem" type="xbrli:stringItemType"
          substitutionGroup="xbrli:item" abstract="true"/>
      </xs:schema>"#
}

fn entry(schema_href: &str) -> String {
    format!(
        r#"<xbrli:xbrl
            xmlns:xbrli="http://www.xbrl.org/2003/instance"
            xmlns:link="http://www.xbrl.org/2003/linkbase"
            xmlns:xlink="http://www.w3.org/1999/xlink">
          <link:schemaRef xlink:type="simple" xlink:href="{schema_href}"/>
          <link:linkbaseRef xlink:type="simple" xlink:href="dimensions.xml"/>
        </xbrli:xbrl>"#
    )
}

fn schema() -> &'static str {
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
          <xs:complexType name="MoneyAlias">
            <xs:simpleContent>
              <xs:restriction base="xbrli:monetaryItemType"/>
            </xs:simpleContent>
          </xs:complexType>
          <xs:complexType name="BoundedMoney">
            <xs:simpleContent>
              <xs:restriction base="xbrli:monetaryItemType">
                <xs:totalDigits value="20"/>
              </xs:restriction>
            </xs:simpleContent>
          </xs:complexType>
          <xs:element id="assets" name="Assets" type="t:MoneyAlias"
            substitutionGroup="xbrli:item" xbrli:periodType="instant" nillable="true"/>
          <xs:element id="bounded" name="BoundedAmount" type="t:BoundedMoney"
            substitutionGroup="xbrli:item" xbrli:periodType="duration"/>
          <xs:element id="domestic" name="DomesticMember" type="xbrli:stringItemType"
            substitutionGroup="xbrli:item" xbrli:periodType="duration"/>
          <xs:element id="geography" name="GeographyAxis" type="xbrli:stringItemType"
            substitutionGroup="xbrldt:dimensionItem" xbrli:periodType="duration"
            abstract="true"/>
          <xs:element id="customerDomain" name="CustomerDomain" type="xs:string"
            nillable="true"/>
          <xs:element id="customer" name="CustomerAxis" type="xbrli:stringItemType"
            substitutionGroup="xbrldt:dimensionItem" xbrli:periodType="duration"
            abstract="true" xbrldt:typedDomainRef="#customerDomain"/>
        </xs:schema>"##
}

fn linkbase(extra_arcs: &str) -> String {
    format!(
        r#"<link:linkbase
            xmlns:link="http://www.xbrl.org/2003/linkbase"
            xmlns:xlink="http://www.w3.org/1999/xlink"
            xmlns:xbrldt="http://xbrl.org/2005/xbrldt">
          <link:definitionLink xlink:type="extended"
            xlink:role="https://example.com/role/dimensions">
            <link:loc xlink:type="locator" xlink:label="axis"
              xlink:href="taxonomy.xsd#geography"/>
            <link:loc xlink:type="locator" xlink:label="member"
              xlink:href="taxonomy.xsd#domestic"/>
            <link:definitionArc xlink:type="arc" xlink:from="axis" xlink:to="member"
              xlink:arcrole="http://xbrl.org/int/dim/arcrole/dimension-domain"/>
            <link:definitionArc xlink:type="arc" xlink:from="axis" xlink:to="member"
              xlink:arcrole="http://xbrl.org/int/dim/arcrole/dimension-default"/>
            {extra_arcs}
          </link:definitionLink>
        </link:linkbase>"#
    )
}
