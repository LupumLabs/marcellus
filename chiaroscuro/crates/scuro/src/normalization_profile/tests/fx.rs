use super::*;
use crate::{
    FxRate, FxRateCoordinate, FxRateError, FxRateEvidence, FxRateRevision, FxRateStream, FxRates,
    FxSeriesId,
};

fn fx_spec(
    version: &str,
    canonical_currency: Currency,
    fx_series: &str,
    source_currency: Currency,
    fx_streams: impl IntoIterator<Item = FxRateStream>,
    excluded: bool,
) -> (FxNormalizationProfileSpec, VendorStatement) {
    let (usd_profile, statement) = fixture(
        version,
        source_currency,
        [binding_revision("2026-01-01T00:00:00Z", "firm-a")],
        excluded,
        false,
    );
    let InitialUsdNormalizationProfile {
        version,
        entity_bindings,
        metric_dispositions,
        economic_times,
        currency_resolutions,
        collision_policies,
        ..
    } = usd_profile;
    let spec = FxNormalizationProfileSpec {
        version,
        canonical_currency,
        fx_series: FxSeriesId::new(fx_series).unwrap(),
        entity_bindings,
        metric_dispositions,
        economic_times,
        currency_resolutions,
        fx_rates: FxRates::try_new(fx_streams).unwrap(),
        collision_policies,
    };
    (spec, statement)
}

fn eur_usd_period_coordinate(series: &str) -> FxRateCoordinate {
    FxRateCoordinate::exact_period(
        FxSeriesId::new(series).unwrap(),
        Currency::EUR,
        Currency::USD,
        date(2025, Month::JANUARY, 1),
        date(2025, Month::DECEMBER, 31),
        PeriodRatePolicyId::new("daily-mean-v1").unwrap(),
    )
    .unwrap()
}

fn fx_set_revision(known_at: &str, rate: &str) -> FxRateRevision {
    FxRateRevision::set(
        time(known_at),
        FxRateEvidence::new(&format!("ecb-fx:{known_at}")).unwrap(),
        FxRate::new(Decimal::from_str(rate).unwrap()).unwrap(),
    )
}

#[test]
fn fx_profile_bounds_deserialization_and_debug_redaction() {
    let coord = eur_usd_period_coordinate("ecb-daily");
    let (spec, _) = fx_spec(
        "chiaro-fx-v1",
        Currency::USD,
        "ecb-daily",
        Currency::EUR,
        [
            FxRateStream::try_new(coord, [fx_set_revision("2026-01-01T00:00:00Z", "1.10")])
                .unwrap(),
        ],
        false,
    );
    let profile = FxNormalizationProfile::try_new(spec.clone()).unwrap();
    let encoded = serde_json::to_string(&profile).unwrap();
    assert_eq!(
        serde_json::from_str::<FxNormalizationProfile>(&encoded).unwrap(),
        profile
    );
    assert_eq!(profile.canonical_currency(), Currency::USD);
    assert_eq!(profile.fx_series().as_str(), "ecb-daily");
    assert!(!format!("{profile:?}").contains("ecb-fx:"));
    assert_eq!(
        FxNormalizationProfile::try_new_with_limit(spec, 1),
        Err(InvalidFxNormalizationProfile::TooManyBytes { maximum: 1 })
    );

    // Profile deserialization rejects FX rates that would silently round under Decimal::from_str.
    for lossy in [
        "0.00000000000000000000000000006",
        "1.00000000000000000000000000006",
    ] {
        let mut value: serde_json::Value = serde_json::from_str(&encoded).unwrap();
        value["fx_rates"][0]["revisions"][0]["payload"]["rate"] = serde_json::json!(lossy);
        let err = serde_json::from_value::<FxNormalizationProfile>(value)
            .unwrap_err()
            .to_string();
        assert!(!err.contains(lossy), "error must remain bounded: {err}");
    }
}

#[test]
fn fx_profile_identity_canonicalizes_equal_rates_and_separates_domains() {
    let coord = eur_usd_period_coordinate("ecb-daily");
    let cutoff = time("2026-02-01T00:00:00Z");

    let (spec_a, _) = fx_spec(
        "chiaro-fx-v1",
        Currency::USD,
        "ecb-daily",
        Currency::EUR,
        [FxRateStream::try_new(
            coord.clone(),
            [fx_set_revision("2026-01-01T00:00:00Z", "1.10")],
        )
        .unwrap()],
        false,
    );
    let (spec_b, _) = fx_spec(
        "chiaro-fx-v1",
        Currency::USD,
        "ecb-daily",
        Currency::EUR,
        [FxRateStream::try_new(
            coord.clone(),
            [fx_set_revision("2026-01-01T00:00:00Z", "1.1")],
        )
        .unwrap()],
        false,
    );
    let profile_a = FxNormalizationProfile::try_new(spec_a).unwrap();
    let profile_b = FxNormalizationProfile::try_new(spec_b).unwrap();
    assert_eq!(profile_a, profile_b);
    assert_eq!(
        profile_a.at(cutoff).unwrap().id(),
        profile_b.at(cutoff).unwrap().id()
    );

    // Changing fx_series or canonical_currency changes the selected profile identity.
    let (spec_other_series, _) = fx_spec(
        "chiaro-fx-v1",
        Currency::USD,
        "fed-h10",
        Currency::EUR,
        [FxRateStream::try_new(
            coord.clone(),
            [fx_set_revision("2026-01-01T00:00:00Z", "1.1")],
        )
        .unwrap()],
        false,
    );
    let other_series = FxNormalizationProfile::try_new(spec_other_series).unwrap();
    assert_ne!(
        profile_a.at(cutoff).unwrap().id(),
        other_series.at(cutoff).unwrap().id()
    );

    let (spec_eur_canonical, _) = fx_spec(
        "chiaro-fx-v1",
        Currency::EUR,
        "ecb-daily",
        Currency::EUR,
        [FxRateStream::try_new(
            coord.clone(),
            [fx_set_revision("2026-01-01T00:00:00Z", "1.1")],
        )
        .unwrap()],
        false,
    );
    let eur_canonical = FxNormalizationProfile::try_new(spec_eur_canonical).unwrap();
    assert_ne!(
        profile_a.at(cutoff).unwrap().id(),
        eur_canonical.at(cutoff).unwrap().id()
    );

    // Post-cutoff FX withdrawal does not change pre-cutoff identity, but changes post-withdrawal identity.
    let (spec_withdrawn_later, _) = fx_spec(
        "chiaro-fx-v1",
        Currency::USD,
        "ecb-daily",
        Currency::EUR,
        [FxRateStream::try_new(
            coord,
            [
                fx_set_revision("2026-01-01T00:00:00Z", "1.10"),
                FxRateRevision::withdraw(
                    time("2026-03-01T00:00:00Z"),
                    FxRateEvidence::new("ecb-fx:retract").unwrap(),
                ),
            ],
        )
        .unwrap()],
        false,
    );
    let withdrawn_later = FxNormalizationProfile::try_new(spec_withdrawn_later).unwrap();
    assert_eq!(
        profile_a.at(cutoff).unwrap().id(),
        withdrawn_later.at(cutoff).unwrap().id()
    );
    let post_withdrawal = time("2026-04-01T00:00:00Z");
    assert_ne!(
        profile_a.at(post_withdrawal).unwrap().id(),
        withdrawn_later.at(post_withdrawal).unwrap().id()
    );
}

#[test]
fn fx_profile_resolves_converted_and_excluded_observations() {
    let coord = eur_usd_period_coordinate("ecb-daily");
    let cutoff = time("2026-02-01T00:00:00Z");

    // Converted EUR -> USD observation redacts amounts in Debug and preserves exact target value.
    let (spec, statement) = fx_spec(
        "chiaro-fx-v1",
        Currency::USD,
        "ecb-daily",
        Currency::EUR,
        [FxRateStream::try_new(
            coord.clone(),
            [fx_set_revision("2026-01-01T00:00:00Z", "1.20")],
        )
        .unwrap()],
        false,
    );
    let profile = FxNormalizationProfile::try_new(spec).unwrap();
    let selected = profile.at(cutoff).unwrap();
    let FxProfileObservationDisposition::Mapped(mapped) = selected
        .disposition_for(only_observation(&statement))
        .unwrap()
    else {
        panic!("fixture metric must map");
    };
    let resolved = mapped.resolve_canonical().unwrap();
    assert_eq!(resolved.profile_id(), selected.id());
    assert_eq!(resolved.as_of(), cutoff);
    assert_eq!(
        resolved.amount().money(),
        crate::Money::new(Decimal::from_str("1500000.00").unwrap(), Currency::USD)
    );
    assert!(resolved.amount().applied_fx().is_some());
    assert!(!format!("{resolved:?}").contains("1.25"));
    assert!(!format!("{resolved:?}").contains("1500000"));

    // Source observed after cutoff fails closed.
    let future_statement = statement_at("2026-03-01T00:00:00Z");
    assert_eq!(
        selected
            .disposition_for(only_observation(&future_statement))
            .unwrap_err(),
        NormalizationProfileDispositionError::SourceAfterCutoff {
            observed_at: time("2026-03-01T00:00:00Z"),
            as_of: cutoff,
        }
    );

    // Excluded disposition carries profile_id and exclusion reason.
    let (excluded_spec, excluded_stmt) = fx_spec(
        "chiaro-fx-v1",
        Currency::USD,
        "ecb-daily",
        Currency::EUR,
        [
            FxRateStream::try_new(coord, [fx_set_revision("2026-01-01T00:00:00Z", "1.20")])
                .unwrap(),
        ],
        true,
    );
    let excluded_profile = FxNormalizationProfile::try_new(excluded_spec).unwrap();
    let excluded_selected = excluded_profile.at(cutoff).unwrap();
    let FxProfileObservationDisposition::Excluded(excluded) = excluded_selected
        .disposition_for(only_observation(&excluded_stmt))
        .unwrap()
    else {
        panic!("fixture metric must be excluded");
    };
    assert_eq!(excluded.profile_id(), excluded_selected.id());
    assert_eq!(
        excluded.excluded().reason(),
        &MetricExclusionReason::NotInCanonicalVocabulary
    );
}

#[test]
fn fx_profile_fails_closed_on_withdrawn_or_post_cutoff_rate() {
    let coord = eur_usd_period_coordinate("ecb-daily");
    let cutoff = time("2026-02-01T00:00:00Z");

    // Withdrawn FX rate at cutoff fails closed.
    let withdrawn_at = time("2026-01-15T00:00:00Z");
    let (withdrawn_spec, withdrawn_stmt) = fx_spec(
        "chiaro-fx-v1",
        Currency::USD,
        "ecb-daily",
        Currency::EUR,
        [FxRateStream::try_new(
            coord.clone(),
            [
                fx_set_revision("2026-01-01T00:00:00Z", "1.20"),
                FxRateRevision::withdraw(
                    withdrawn_at,
                    FxRateEvidence::new("ecb-fx:withdrawn").unwrap(),
                ),
            ],
        )
        .unwrap()],
        false,
    );
    let withdrawn_profile = FxNormalizationProfile::try_new(withdrawn_spec).unwrap();
    let FxProfileObservationDisposition::Mapped(mapped) = withdrawn_profile
        .at(cutoff)
        .unwrap()
        .disposition_for(only_observation(&withdrawn_stmt))
        .unwrap()
    else {
        panic!("fixture metric must map");
    };
    assert_eq!(
        mapped.resolve_canonical().unwrap_err(),
        FxNormalizedObservationError::FxRate(FxRateError::Withdrawn {
            known_at: withdrawn_at,
        })
    );

    // FX rate published only after cutoff fails closed as UnavailableAtCutoff.
    let (late_spec, late_stmt) = fx_spec(
        "chiaro-fx-v1",
        Currency::USD,
        "ecb-daily",
        Currency::EUR,
        [
            FxRateStream::try_new(coord, [fx_set_revision("2026-03-01T00:00:00Z", "1.20")])
                .unwrap(),
        ],
        false,
    );
    let late_profile = FxNormalizationProfile::try_new(late_spec).unwrap();
    let FxProfileObservationDisposition::Mapped(mapped) = late_profile
        .at(cutoff)
        .unwrap()
        .disposition_for(only_observation(&late_stmt))
        .unwrap()
    else {
        panic!("fixture metric must map");
    };
    assert_eq!(
        mapped.resolve_canonical().unwrap_err(),
        FxNormalizedObservationError::FxRate(FxRateError::UnavailableAtCutoff { as_of: cutoff })
    );
}
