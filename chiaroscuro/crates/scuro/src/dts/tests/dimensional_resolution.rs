use super::*;

#[test]
fn dimensional_domain_traversal_uses_a_bounded_heap_worklist() {
    const CHAIN_LENGTH: usize = 50_000;

    let role: Box<str> = "https://example.com/role/deep-domain".into();
    let mut edges = DimensionEdges::default();
    for index in 0..CHAIN_LENGTH {
        let current = ConceptId::new(TAXONOMY_NS, &format!("Member{index}")).unwrap();
        let next = ConceptId::new(TAXONOMY_NS, &format!("Member{}", index + 1)).unwrap();
        edges
            .domain_members
            .entry((role.clone(), current))
            .or_default()
            .push(DomainEdge {
                target: next,
                usable: false,
                target_role: role.clone(),
            });
    }
    let root = DomainEdge {
        target: ConceptId::new(TAXONOMY_NS, "Member0").unwrap(),
        usable: false,
        target_role: role,
    };

    ResolverState::collect_domain_members(
        &root,
        &edges,
        &BTreeMap::new(),
        &mut BTreeSet::new(),
        &mut BTreeSet::new(),
        &mut BTreeSet::new(),
        &mut DimensionalTraversalBudget::new(DtsResolver::MAX_DIMENSIONAL_TRAVERSAL_STEPS),
    )
    .unwrap();
}

#[test]
fn dimensional_domain_traversal_memoizes_completed_diamond_nodes() {
    const LAYERS: usize = 64;

    let role: Box<str> = "https://example.com/role/diamond-domain".into();
    let concept = |layer: usize, branch: usize| {
        ConceptId::new(TAXONOMY_NS, &format!("Member{layer}_{branch}")).unwrap()
    };
    let mut edges = DimensionEdges::default();
    for layer in 0..LAYERS {
        for branch in 0..2 {
            let children = edges
                .domain_members
                .entry((role.clone(), concept(layer, branch)))
                .or_default();
            for next_branch in 0..2 {
                children.push(DomainEdge {
                    target: concept(layer + 1, next_branch),
                    usable: false,
                    target_role: role.clone(),
                });
            }
        }
    }
    let root = DomainEdge {
        target: concept(0, 0),
        usable: false,
        target_role: role,
    };
    let mut completed = BTreeSet::new();

    ResolverState::collect_domain_members(
        &root,
        &edges,
        &BTreeMap::new(),
        &mut BTreeSet::new(),
        &mut completed,
        &mut BTreeSet::new(),
        &mut DimensionalTraversalBudget::new(DtsResolver::MAX_DIMENSIONAL_TRAVERSAL_STEPS),
    )
    .unwrap();

    assert_eq!(completed.len(), 1 + LAYERS * 2);
}

#[test]
fn shared_unusable_domain_graphs_consume_one_dts_work_budget() {
    let role: Box<str> = "https://example.com/role/shared-domain".into();
    let root_concept = ConceptId::new(TAXONOMY_NS, "Root").unwrap();
    let child = ConceptId::new(TAXONOMY_NS, "Child").unwrap();
    let root = DomainEdge {
        target: root_concept.clone(),
        usable: false,
        target_role: role.clone(),
    };
    let mut edges = DimensionEdges::default();
    edges.domain_members.insert(
        (role.clone(), root_concept),
        vec![DomainEdge {
            target: child,
            usable: false,
            target_role: role,
        }],
    );
    for dimension in ["FirstAxis", "SecondAxis"] {
        edges.dimension_domains.insert(
            DimensionId::new(TAXONOMY_NS, dimension).unwrap(),
            vec![root.clone()],
        );
    }
    let mut budget = DimensionalTraversalBudget::new(3);
    let result = edges.dimension_domains.values().try_for_each(|roots| {
        ResolverState::collect_domain_members(
            &roots[0],
            &edges,
            &BTreeMap::new(),
            &mut BTreeSet::new(),
            &mut BTreeSet::new(),
            &mut BTreeSet::new(),
            &mut budget,
        )
    });

    assert_eq!(
        result,
        Err(DtsResolverError::TooManyDimensionalTraversalSteps { maximum: 3 })
    );
}

#[test]
fn locator_fanout_is_rejected_before_candidate_expansion() {
    const LOCATORS_PER_LABEL: usize = 1_000;

    let package = SourcePackage::new(document("entry.xml", "<entry/>"), []).unwrap();
    let source = package.span(package.entry_point(), 0..1).unwrap();
    let target = LocatorTarget {
        target: TargetRef {
            document: package.entry_point(),
            fragment: Some("concept".into()),
        },
        source,
    };
    let role = LinkRoleUri::new(DEFAULT_LINK_ROLE).unwrap();
    let arcrole = ArcroleUri::new(ArcroleUri::DIMENSION_DOMAIN).unwrap();
    let mut link = RawExtendedLink::new(role.clone());
    link.locators
        .insert("from".into(), vec![target.clone(); LOCATORS_PER_LABEL]);
    link.locators
        .insert("to".into(), vec![target; LOCATORS_PER_LABEL]);
    link.arcs.push(RawArc {
        source,
        link_role: role,
        arcrole,
        from: "from".into(),
        to: "to".into(),
        arc_use: ArcUse::Optional,
        priority: RelationshipPriority::default(),
        order: RelationshipOrder::default(),
        target_role: None,
        usable: true,
        equivalence_attributes: ArcEquivalenceAttributes::default(),
    });
    let mut state = ResolverState::new(&package);
    state.links.push(link);

    assert!(matches!(
        state.group_dimensional_candidates(),
        Err(DtsResolverError::TooManyDimensionalRelationships {
            maximum: DimensionalNetwork::MAX_RELATIONSHIPS,
        })
    ));
}
