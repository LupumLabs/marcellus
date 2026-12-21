use super::*;

#[test]
fn versions_and_profile_deserialization_revalidate() {
    assert_eq!(
        NormalizationProfileVersion::new(" "),
        Err(InvalidNormalizationProfileVersion::Empty)
    );
    assert!(
        NormalizationProfileVersion::new(&"v".repeat(NormalizationProfileVersion::MAX_BYTES + 1))
            .is_err()
    );
    let (profile, _) = fixture(
        "chiaro-usd-v1",
        Currency::USD,
        [binding_revision("2026-01-01T00:00:00Z", "firm-a")],
        false,
        false,
    );
    let encoded = serde_json::to_string(&profile).unwrap();
    assert_eq!(
        serde_json::from_str::<InitialUsdNormalizationProfile>(&encoded).unwrap(),
        profile
    );
    assert_eq!(profile.canonical_currency(), Currency::USD);
    assert!(!format!("{profile:?}").contains("registry:usd"));
    let InitialUsdNormalizationProfile {
        version,
        entity_bindings,
        metric_dispositions,
        economic_times,
        currency_resolutions,
        collision_policies,
        ..
    } = profile;
    assert_eq!(
        InitialUsdNormalizationProfile::try_new_with_limit(
            version,
            entity_bindings,
            metric_dispositions,
            economic_times,
            currency_resolutions,
            collision_policies,
            1,
        ),
        Err(InvalidUsdNormalizationProfile::TooManyBytes { maximum: 1 })
    );
}

#[test]
fn selected_identity_is_causal_and_versioned() {
    let first = binding_revision("2026-01-01T00:00:00Z", "firm-a");
    let future = binding_revision("2026-03-01T00:00:00Z", "firm-b");
    let (initial, _) = fixture(
        "chiaro-usd-v1",
        Currency::USD,
        [first.clone()],
        false,
        false,
    );
    let (extended, _) = fixture(
        "chiaro-usd-v1",
        Currency::USD,
        [future, first.clone()],
        false,
        true,
    );
    let cutoff = time("2026-02-01T00:00:00Z");
    assert_eq!(
        initial.at(cutoff).unwrap().id().to_string(),
        "sha256:6671477bc4e6ffbd42dcb91ab5217f3390870b6f83ee98e29f7ad3cdbc9cd049"
    );
    assert_eq!(
        initial.at(cutoff).unwrap().id(),
        extended.at(cutoff).unwrap().id()
    );
    assert_eq!(
        format!("{:?}", initial.at(cutoff).unwrap()),
        format!("{:?}", extended.at(cutoff).unwrap())
    );
    assert_ne!(
        initial.at(time("2026-04-01T00:00:00Z")).unwrap().id(),
        extended.at(time("2026-04-01T00:00:00Z")).unwrap().id()
    );
    let (next_version, _) = fixture("chiaro-usd-v2", Currency::USD, [first], false, false);
    assert_ne!(
        initial.at(cutoff).unwrap().id(),
        next_version.at(cutoff).unwrap().id()
    );
}
