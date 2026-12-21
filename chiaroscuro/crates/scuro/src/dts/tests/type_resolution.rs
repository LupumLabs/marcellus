use super::*;

#[test]
fn datatype_classification_is_iterative_and_memoized() {
    const CHAIN_LENGTH: usize = 50_000;

    let package = SourcePackage::new(document("entry.xml", "<entry/>"), []).unwrap();
    let mut state = ResolverState::new(&package);
    let source = package.span(package.entry_point(), 0..1).unwrap();
    for index in 0..CHAIN_LENGTH {
        let name = NameKey::new(TAXONOMY_NS, &format!("Type{index}"));
        let base = if index + 1 == CHAIN_LENGTH {
            NameKey::new(XML_SCHEMA_NS, "decimal")
        } else {
            NameKey::new(TAXONOMY_NS, &format!("Type{}", index + 1))
        };
        state.types.insert(
            name,
            RawType {
                source,
                kind: SchemaTypeKind::Simple,
                content_kind: None,
                base: Some(base),
                derivation: Some(SchemaDerivation::Restriction),
                final_derivations: FinalDerivations::default(),
                abstract_type: false,
                language_usage: None,
                attribute_groups: Vec::new(),
                constrained: index == CHAIN_LENGTH / 2,
            },
        );
    }

    let first = NameKey::new(TAXONOMY_NS, "Type0");
    let mut fact_types = BTreeMap::new();
    assert_eq!(
        state.fact_value_type(&first, &mut fact_types).unwrap(),
        FactValueType::Unsupported(UnsupportedFactValueType::Numeric(NumericDatatype::Decimal))
    );
    assert_eq!(fact_types.len(), CHAIN_LENGTH + 1);

    let mut typed_types = BTreeMap::new();
    assert_eq!(
        state.typed_value_type(&first, &mut typed_types).unwrap(),
        TypedValueType::Unsupported
    );
    assert_eq!(typed_types.len(), CHAIN_LENGTH + 1);
}

#[test]
fn repeated_standard_datatype_classification_uses_the_result_cache() {
    const CHAIN_LENGTH: usize = 50_000;
    const LOOKUPS: usize = 50_000;

    let package = SourcePackage::new(document("entry.xml", "<entry/>"), []).unwrap();
    let source = package.span(package.entry_point(), 0..1).unwrap();
    let mut state = ResolverState::new(&package);
    for index in 0..CHAIN_LENGTH {
        let name = NameKey::new(TAXONOMY_NS, &format!("TextType{index}"));
        let base = if index + 1 == CHAIN_LENGTH {
            NameKey::new(XML_SCHEMA_NS, "string")
        } else {
            NameKey::new(TAXONOMY_NS, &format!("TextType{}", index + 1))
        };
        state.types.insert(
            name,
            RawType {
                source,
                kind: SchemaTypeKind::Simple,
                content_kind: None,
                base: Some(base),
                derivation: Some(SchemaDerivation::Restriction),
                final_derivations: FinalDerivations::default(),
                abstract_type: false,
                language_usage: None,
                attribute_groups: Vec::new(),
                constrained: false,
            },
        );
    }
    let standard = NameKey::new(XBRL_INSTANCE_NS, "stringItemType");
    state.types.insert(
        standard.clone(),
        RawType {
            source,
            kind: SchemaTypeKind::Complex,
            content_kind: Some(SchemaContentKind::Simple),
            base: Some(NameKey::new(TAXONOMY_NS, "TextType0")),
            derivation: Some(SchemaDerivation::Extension),
            final_derivations: FinalDerivations::default(),
            abstract_type: false,
            language_usage: None,
            attribute_groups: Vec::new(),
            constrained: false,
        },
    );

    let mut fact_types = BTreeMap::new();
    let mut typed_types = BTreeMap::new();
    for _ in 0..LOOKUPS {
        assert_eq!(
            state.fact_value_type(&standard, &mut fact_types).unwrap(),
            FactValueType::Text(LanguageUsage::Optional)
        );
        assert_eq!(
            state.typed_value_type(&standard, &mut typed_types).unwrap(),
            TypedValueType::String
        );
    }

    assert_eq!(fact_types.len(), 1);
    assert_eq!(typed_types.len(), 1);
}

#[test]
fn attribute_group_resolution_is_iterative_and_propagates_language_use() {
    const CHAIN_LENGTH: usize = 50_000;

    let package = SourcePackage::new(document("entry.xml", "<entry/>"), []).unwrap();
    let source = package.span(package.entry_point(), 0..1).unwrap();
    let mut state = ResolverState::new(&package);
    for index in 0..CHAIN_LENGTH {
        let name = NameKey::new(TAXONOMY_NS, &format!("Attrs{index}"));
        let references = (index + 1 < CHAIN_LENGTH)
            .then(|| NameKey::new(TAXONOMY_NS, &format!("Attrs{}", index + 1)))
            .into_iter()
            .collect();
        state.attribute_groups.insert(
            name,
            RawAttributeGroup {
                source,
                references,
                language_usage: (index + 1 == CHAIN_LENGTH).then_some(LanguageUsage::Required),
                constrained: false,
            },
        );
    }
    let datatype = NameKey::new(TAXONOMY_NS, "LocalizedText");
    state.types.insert(
        datatype.clone(),
        RawType {
            source,
            kind: SchemaTypeKind::Complex,
            content_kind: Some(SchemaContentKind::Simple),
            base: Some(NameKey::new(XML_SCHEMA_NS, "string")),
            derivation: Some(SchemaDerivation::Extension),
            final_derivations: FinalDerivations::default(),
            abstract_type: false,
            language_usage: None,
            attribute_groups: vec![NameKey::new(TAXONOMY_NS, "Attrs0")],
            constrained: false,
        },
    );

    state.resolve_type_attribute_groups().unwrap();

    assert_eq!(
        state.types[&datatype].language_usage,
        Some(LanguageUsage::Required)
    );
}

#[test]
fn attribute_group_cycles_are_rejected() {
    let package = SourcePackage::new(document("entry.xml", "<entry/>"), []).unwrap();
    let source = package.span(package.entry_point(), 0..1).unwrap();
    let mut state = ResolverState::new(&package);
    for (name, reference) in [("A", "B"), ("B", "A")] {
        state.attribute_groups.insert(
            NameKey::new(TAXONOMY_NS, name),
            RawAttributeGroup {
                source,
                references: vec![NameKey::new(TAXONOMY_NS, reference)],
                language_usage: None,
                constrained: false,
            },
        );
    }

    assert!(matches!(
        state.resolve_type_attribute_groups(),
        Err(DtsResolverError::InvalidSchemaDeclaration { .. })
    ));
}

#[test]
fn substitution_group_classification_is_iterative_and_memoized() {
    const CHAIN_LENGTH: usize = 50_000;

    let package = SourcePackage::new(document("entry.xml", "<entry/>"), []).unwrap();
    let source = package.span(package.entry_point(), 0..1).unwrap();
    let mut state = ResolverState::new(&package);
    let item = NameKey::new(XBRL_INSTANCE_NS, "item");
    state.elements.insert(
        item.clone(),
        RawElement {
            source,
            name: item,
            datatype: Some(NameKey::new(XML_SCHEMA_NS, "anyType")),
            substitution_group: None,
            period_type: None,
            abstract_item: true,
            nillable: false,
            typed_domain: None,
            anonymous_type: false,
            block: ElementBlock::default(),
            final_derivations: FinalDerivations::default(),
        },
    );
    for index in 0..CHAIN_LENGTH {
        let name = NameKey::new(TAXONOMY_NS, &format!("Concept{index}"));
        let substitution_group = if index + 1 == CHAIN_LENGTH {
            NameKey::new(XBRL_INSTANCE_NS, "item")
        } else {
            NameKey::new(TAXONOMY_NS, &format!("Concept{}", index + 1))
        };
        state.elements.insert(
            name.clone(),
            RawElement {
                source,
                name,
                datatype: Some(NameKey::new(XML_SCHEMA_NS, "anyType")),
                substitution_group: Some(substitution_group),
                period_type: None,
                abstract_item: false,
                nillable: false,
                typed_domain: None,
                anonymous_type: false,
                block: ElementBlock::default(),
                final_derivations: FinalDerivations::default(),
            },
        );
    }

    state.resolve_element_kinds().unwrap();

    assert_eq!(state.element_kinds.len(), CHAIN_LENGTH);
    assert_eq!(
        state.element_kind(&NameKey::new(TAXONOMY_NS, "Concept0")),
        ElementKind::Item
    );
}
