use super::*;

#[test]
fn collision_policy_construction_and_deserialization_preserve_invariants() {
    let alpha = statement("alpha", "entity-a", "dataset-a", "$1MM");
    let beta = statement("beta", "entity-b", "dataset-b", "$2MM");
    let alpha_source = source(&alpha);
    let beta_source = source(&beta);
    assert_eq!(
        PanelCollisionPolicy::precedence(target(), [alpha_source.clone()]),
        Err(InvalidPanelCollisionPolicy::TooFewSources)
    );
    assert_eq!(
        PanelCollisionPolicy::sum(target(), [alpha_source.clone(), alpha_source.clone()]),
        Err(InvalidPanelCollisionPolicy::DuplicateSource {
            exact_source: alpha_source.clone(),
        })
    );
    let policy =
        PanelCollisionPolicy::sum(target(), [beta_source.clone(), alpha_source.clone()]).unwrap();
    assert_eq!(policy.sources().next(), Some(&alpha_source));
    let encoded = serde_json::to_string(&policy).unwrap();
    assert_eq!(
        serde_json::from_str::<PanelCollisionPolicy>(&encoded).unwrap(),
        policy
    );
    let encoded_registry = serde_json::to_string(std::slice::from_ref(&policy)).unwrap();
    let mut deserializer = serde_json::Deserializer::from_str(&encoded_registry);
    let visitor = BoundedCollisionPoliciesVisitor {
        maximum_retained_bytes: mem::size_of::<PanelCollisionPolicies>() + policy.retained_bytes()
            - 1,
    };
    assert!(
        serde::de::Deserializer::deserialize_seq(&mut deserializer, visitor).is_err(),
        "the aggregate byte bound must reject before retaining the entry"
    );
    assert!(
        serde_json::from_str::<PanelCollisionPolicy>(
            &serde_json::json!({
                "coordinate": target(),
                "kind": "precedence",
                "sources": vec![beta_source; PanelCollisionPolicy::MAX_SOURCES + 1],
            })
            .to_string()
        )
        .is_err()
    );
}

#[test]
fn collisions_fail_closed_without_exact_policy() {
    let statements = vec![
        statement("alpha", "entity-a", "dataset-a", "$1MM"),
        statement("beta", "entity-b", "dataset-b", "$2MM"),
    ];
    let profile = profile(&statements, PanelCollisionPolicies::default());
    let histories = statements
        .iter()
        .cloned()
        .map(|statement| VendorFundamentalsHistory::try_new([statement]).unwrap())
        .collect::<Vec<_>>();
    let cutoff = time("2026-02-01T00:00:00Z");
    let cutoff_views = views(&histories, cutoff);
    assert!(matches!(
        NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), cutoff_views.iter()),
        Err(NormalizedPanelError::UnresolvedCollision { sources: 2, .. })
    ));
}

#[test]
fn precedence_is_input_order_invariant_and_changes_profile_identity() {
    let statements = vec![
        statement("alpha", "entity-a", "dataset-a", "$1MM"),
        statement("beta", "entity-b", "dataset-b", "$2MM"),
    ];
    let alpha = source(&statements[0]);
    let beta = source(&statements[1]);
    let prefer_beta = PanelCollisionPolicies::try_new([PanelCollisionPolicy::precedence(
        target(),
        [beta.clone(), alpha.clone()],
    )
    .unwrap()])
    .unwrap();
    let prefer_alpha = PanelCollisionPolicies::try_new([PanelCollisionPolicy::precedence(
        target(),
        [alpha, beta.clone()],
    )
    .unwrap()])
    .unwrap();
    let beta_profile = profile(&statements, prefer_beta);
    let alpha_profile = profile(&statements, prefer_alpha);
    let histories = statements
        .iter()
        .cloned()
        .map(|statement| VendorFundamentalsHistory::try_new([statement]).unwrap())
        .collect::<Vec<_>>();
    let cutoff = time("2026-02-01T00:00:00Z");
    let mut views = views(&histories, cutoff);
    let selected = beta_profile.at(cutoff).unwrap();
    let forward = NormalizedPanel::try_new(cutoff, selected, views.iter()).unwrap();
    views.reverse();
    let reverse = NormalizedPanel::try_new(cutoff, selected, views.iter()).unwrap();
    assert_eq!(forward, reverse);
    let observation = forward.observations().next().unwrap();
    assert_eq!(observation.value().amount(), Decimal::from(2_000_000));
    assert_eq!(observation.resolution(), AppliedPanelCollision::Precedence);
    assert_eq!(
        observation
            .selected_provenance()
            .unwrap()
            .source()
            .vendor()
            .as_str(),
        "beta"
    );
    assert_ne!(selected.id(), alpha_profile.at(cutoff).unwrap().id());
}

#[test]
fn sum_requires_and_retains_the_complete_exact_source_set() {
    let statements = vec![
        statement("alpha", "entity-a", "dataset-a", "$1MM"),
        statement("beta", "entity-b", "dataset-b", "$2MM"),
    ];
    let policies = PanelCollisionPolicies::try_new([PanelCollisionPolicy::sum(
        target(),
        [source(&statements[1]), source(&statements[0])],
    )
    .unwrap()])
    .unwrap();
    let profile = profile(&statements, policies);
    let histories = statements
        .iter()
        .cloned()
        .map(|statement| VendorFundamentalsHistory::try_new([statement]).unwrap())
        .collect::<Vec<_>>();
    let cutoff = time("2026-02-01T00:00:00Z");
    let views = views(&histories, cutoff);
    let panel =
        NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), views.iter()).unwrap();
    let observation = panel.observations().next().unwrap();
    assert_eq!(observation.value().amount(), Decimal::from(3_000_000));
    assert_eq!(observation.resolution(), AppliedPanelCollision::Sum);
    assert!(observation.selected_provenance().is_none());
    assert_eq!(observation.provenance().len(), 2);
}

#[test]
fn sum_policy_rejects_a_singleton_partial_source_set() {
    let statements = vec![
        statement("alpha", "entity-a", "dataset-a", "$1MM"),
        statement("beta", "entity-b", "dataset-b", "$2MM"),
    ];
    let policies = PanelCollisionPolicies::try_new([PanelCollisionPolicy::sum(
        target(),
        [source(&statements[0]), source(&statements[1])],
    )
    .unwrap()])
    .unwrap();
    let profile = profile(&statements, policies);
    let history = VendorFundamentalsHistory::try_new([statements[0].clone()]).unwrap();
    let cutoff = time("2026-02-01T00:00:00Z");
    let views = views(std::slice::from_ref(&history), cutoff);
    let error =
        NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), views.iter()).unwrap_err();
    let NormalizedPanelError::CollisionSourceMissing { exact_source, .. } = error else {
        panic!("partial sum must report its missing exact source")
    };
    assert_eq!(exact_source.vendor().as_str(), "beta");
}

#[test]
fn sum_policy_reports_equal_cardinality_substitution_and_unauthorized_singleton() {
    let statements = vec![
        statement("alpha", "entity-a", "dataset-a", "$1MM"),
        statement("beta", "entity-b", "dataset-b", "$2MM"),
        statement("gamma", "entity-c", "dataset-c", "$3MM"),
    ];
    let policies = PanelCollisionPolicies::try_new([PanelCollisionPolicy::sum(
        target(),
        [source(&statements[0]), source(&statements[1])],
    )
    .unwrap()])
    .unwrap();
    let profile = profile(&statements, policies);
    let histories = statements
        .iter()
        .cloned()
        .map(|statement| VendorFundamentalsHistory::try_new([statement]).unwrap())
        .collect::<Vec<_>>();
    let cutoff = time("2026-02-01T00:00:00Z");
    for selected in [[0, 2].as_slice(), [2].as_slice()] {
        let selected_histories = selected
            .iter()
            .map(|index| histories[*index].clone())
            .collect::<Vec<_>>();
        let views = views(&selected_histories, cutoff);
        let error = NormalizedPanel::try_new(cutoff, profile.at(cutoff).unwrap(), views.iter())
            .unwrap_err();
        let NormalizedPanelError::CollisionSourceNotAuthorized { exact_source, .. } = error else {
            panic!("source substitution must report the unauthorized coordinate")
        };
        assert_eq!(exact_source.vendor().as_str(), "gamma");
    }
}

#[test]
fn exact_sum_cancels_before_decimal_range_is_checked() {
    let maximum = "$79228162514264337593543950335";
    let positive_first = vec![
        statement("alpha", "entity-a", "dataset-a", maximum),
        statement("beta", "entity-b", "dataset-b", "$1"),
        statement("gamma", "entity-c", "dataset-c", "$-1"),
    ];
    let negative_first = vec![
        statement("alpha", "entity-a", "dataset-a", maximum),
        statement("beta", "entity-b", "dataset-b", "$-1"),
        statement("gamma", "entity-c", "dataset-c", "$1"),
    ];
    let panels = [&positive_first, &negative_first].map(|statements| {
        let policies = PanelCollisionPolicies::try_new([PanelCollisionPolicy::sum(
            target(),
            statements.iter().map(source),
        )
        .unwrap()])
        .unwrap();
        normalized_panel(statements, policies)
    });
    for panel in panels {
        assert_eq!(
            panel.observations().next().unwrap().value().amount(),
            Decimal::MAX
        );
    }
}
