use super::*;

#[test]
fn statement_requests_are_deterministic_non_owning_selections() {
    let package = package(b"arc report facts");
    let network = network(&package);
    let first = FilingFactId::new(package.id(), FactOccurrenceId::new("fact_1").unwrap());
    let second = FilingFactId::new(package.id(), FactOccurrenceId::new("fact_2").unwrap());
    let request = StatementSelectionRequest::from_preselected(
        package.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        entity(),
        [second.clone(), first.clone()],
        [network.id().clone()],
    )
    .unwrap();

    assert_eq!(request.facts().collect::<Vec<_>>(), vec![&first, &second]);
    assert_eq!(request.networks().count(), 1);
    assert_eq!(request.package(), package.id());
}

#[test]
fn same_fact_can_participate_in_multiple_requests() {
    let package = package(b"arc report facts");
    let network = network(&package);
    let fact = FilingFactId::new(package.id(), FactOccurrenceId::new("fact_1").unwrap());
    let make_request = |role: &str| {
        StatementSelectionRequest::from_preselected(
            package.id(),
            LinkRoleUri::new(role).unwrap(),
            entity(),
            [fact.clone()],
            [network.id().clone()],
        )
        .unwrap()
    };
    let balance_sheet = make_request(ROLE);
    let disclosure = make_request("https://example.com/role/disclosure");

    assert_eq!(balance_sheet.facts().next(), disclosure.facts().next());
    assert_ne!(balance_sheet.role(), disclosure.role());
}

#[test]
fn preselected_membership_can_span_filing_packages() {
    let original = package(b"original filing arc");
    let restatement = package(b"restated filing arc");
    let occurrence = FactOccurrenceId::new("comparative_fact").unwrap();
    let originally_reported = FilingFactId::new(original.id(), occurrence.clone());
    let restated = FilingFactId::new(restatement.id(), occurrence);
    let network = network(&restatement);

    let request = StatementSelectionRequest::from_preselected(
        restatement.id(),
        LinkRoleUri::new(ROLE).unwrap(),
        entity(),
        [restated, originally_reported],
        [network.id().clone()],
    )
    .unwrap();

    let packages = request
        .facts()
        .map(FilingFactId::package)
        .collect::<Vec<_>>();
    assert_eq!(packages.len(), 2);
    assert!(packages.contains(&original.id()));
    assert!(packages.contains(&restatement.id()));
}

#[test]
fn duplicate_facts_and_cross_package_networks_are_rejected() {
    let primary = package(b"arc report facts");
    let other = package(b"other report arc");
    let other_network = network(&other);
    let fact = FilingFactId::new(primary.id(), FactOccurrenceId::new("fact_1").unwrap());

    assert_eq!(
        StatementSelectionRequest::from_preselected(
            primary.id(),
            LinkRoleUri::new(ROLE).unwrap(),
            entity(),
            [fact.clone(), fact],
            [],
        ),
        Err(InvalidStatementSelectionRequest::DuplicateFact)
    );
    assert_eq!(
        StatementSelectionRequest::from_preselected(
            primary.id(),
            LinkRoleUri::new(ROLE).unwrap(),
            entity(),
            [],
            [other_network.id().clone()],
        ),
        Err(InvalidStatementSelectionRequest::MixedPackages)
    );
}
