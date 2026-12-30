use burn::prelude::*;

use super::*;
use crate::detail::macro_context::CODE_FRAMES_PER_TOKEN;
use crate::detail::macro_context::checkpoint::tests::{
    bands, codes, normalization, publish_teacher, recipe, signal_slice, source,
};
use crate::detail::{
    BandSignalSet, HAAR_MACRO_ATTENTION_META_FILE, HaarMacroAttentionCheckpointMeta,
    HaarMacroAttentionConfig, HaarMacroAttentionSource, HaarMacroInnovation, HaarMacroNoise,
    HaarMacroPhysicalFeedbackTokens, OwnedBandTensor,
};

fn publish_attention(
    directory: &Path,
    seed: u64,
    run_id: &str,
) -> HaarMacroAttentionCheckpointMeta {
    publish_attention_for_source(directory, seed, run_id, source())
}

fn publish_attention_for_source(
    directory: &Path,
    seed: u64,
    run_id: &str,
    source: HaarMacroAttentionSource,
) -> HaarMacroAttentionCheckpointMeta {
    let device = crate::cpu_device();
    device.seed(seed);
    let attention = HaarMacroAttentionConfig::default()
        .try_init(
            normalization().fingerprint(),
            source.identity().unwrap(),
            &device,
        )
        .unwrap();
    HaarMacroAttentionCheckpointMeta::save_attention(
        directory,
        &attention,
        source,
        run_id,
        seed,
        recipe('c'),
    )
    .unwrap()
}

fn concatenate_bands(prefix: &BandSignalSet, token: &BandSignalSet) -> BandSignalSet {
    BandSignalSet::new(
        prefix.original_len() + token.original_len(),
        prefix.normalization(),
        OwnedBandTensor::new(Tensor::cat(
            vec![prefix.low().tensor().clone(), token.low().tensor().clone()],
            2,
        )),
        OwnedBandTensor::new(Tensor::cat(
            vec![
                prefix.low_mid().tensor().clone(),
                token.low_mid().tensor().clone(),
            ],
            2,
        )),
        OwnedBandTensor::new(Tensor::cat(
            vec![
                prefix.high_mid().tensor().clone(),
                token.high_mid().tensor().clone(),
            ],
            2,
        )),
        OwnedBandTensor::new(Tensor::cat(
            vec![
                prefix.high().tensor().clone(),
                token.high().tensor().clone(),
            ],
            2,
        )),
    )
    .unwrap()
}

fn max_abs(a: Tensor<3>, b: Tensor<3>) -> f32 {
    (a - b).abs().max().into_scalar::<f32>()
}

#[test]
fn prior_round_trip_is_bound_to_exact_persisted_attention() {
    let first_attention_dir = tempfile::tempdir().unwrap();
    let second_attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let first_meta = publish_attention(first_attention_dir.path(), 131, "first-attention");
    let second_meta = publish_attention(second_attention_dir.path(), 137, "second-attention");
    let first_source = HaarMacroPriorSource::new(first_meta).unwrap();
    let second_source = HaarMacroPriorSource::new(second_meta).unwrap();

    let context = first_source
        .load_context(first_attention_dir.path(), &device)
        .unwrap();
    let error = match first_source.load_context(second_attention_dir.path(), &device) {
        Ok(_) => panic!("different attention checkpoint was accepted"),
        Err(error) => error,
    };
    assert!(error.to_string().contains("metadata no longer matches"));

    device.seed(139);
    let prior = context.init_prior(HaarMacroPriorConfig::default()).unwrap();
    let input = codes(128);
    let expected = prior
        .prediction(context.observe_prefix(input.clone()).unwrap())
        .unwrap()
        .mean()
        .unwrap()
        .into_codes();
    let saved = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::GaussianNllV1,
        first_source.clone(),
        "prior",
        11,
        recipe('d'),
    )
    .unwrap();
    assert_eq!(
        saved.source.identity().unwrap(),
        first_source.identity().unwrap()
    );

    let (loaded_meta, loaded) = load_haar_macro_prior(
        prior_dir.path(),
        &recipe('d'),
        &first_source,
        HaarMacroPriorConfig::gaussian_64_v1(),
        &device,
    )
    .unwrap();
    assert_eq!(loaded_meta.weights, saved.weights);
    let actual = loaded
        .prediction(context.observe_prefix(input).unwrap())
        .unwrap()
        .mean()
        .unwrap()
        .into_codes();
    for (actual, expected) in [
        (actual.low.into_tensor(), expected.low.into_tensor()),
        (actual.low_mid.into_tensor(), expected.low_mid.into_tensor()),
        (
            actual.high_mid.into_tensor(),
            expected.high_mid.into_tensor(),
        ),
        (actual.high.into_tensor(), expected.high.into_tensor()),
    ] {
        assert!(max_abs(actual, expected) <= 1e-6);
    }

    let error = load_haar_macro_prior(
        prior_dir.path(),
        &recipe('d'),
        &second_source,
        HaarMacroPriorConfig::gaussian_64_v1(),
        &device,
    )
    .unwrap_err();
    assert!(error.to_string().contains("different attention source"));
}

#[test]
fn deterministic_location_round_trip_cannot_gain_sampling_state() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        149,
        "location-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::deterministic_location_64_v1();
    let prior = context.init_prior(config).unwrap();
    let saved = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::CodeMseV1,
        source.clone(),
        "location-prior",
        1,
        recipe('d'),
    )
    .unwrap();

    let (loaded_meta, loaded) =
        load_haar_macro_prior(prior_dir.path(), &recipe('d'), &source, config, &device).unwrap();

    assert_eq!(saved.config, config);
    assert_eq!(loaded_meta.config, config);
    assert_eq!(loaded.config(), config);
    let input = codes(128);
    let prediction = loaded
        .prediction(context.observe_prefix(input).unwrap())
        .unwrap();
    assert!(
        prediction
            .sample(&HaarMacroNoise::zeros(1).unwrap())
            .is_err()
    );

    let mut tampered = saved;
    tampered.config = HaarMacroPriorConfig::gaussian_64_v1();
    let error = tampered
        .save(prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE))
        .unwrap_err();
    assert!(error.to_string().contains("incompatible"));
}

#[test]
fn nonlinear_deterministic_location_round_trips_its_distinct_head() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        153,
        "nonlinear-location-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::deterministic_location_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();
    let input = codes(128);
    let expected = prior
        .prediction(context.observe_prefix(input.clone()).unwrap())
        .unwrap()
        .mean()
        .unwrap()
        .into_codes();
    HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::CodeMseV1,
        source.clone(),
        "nonlinear-location-prior",
        1,
        recipe('d'),
    )
    .unwrap();
    let envelope: serde_json::Value = serde_json::from_slice(
        &std::fs::read(prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE)).unwrap(),
    )
    .unwrap();
    assert_eq!(envelope["schema"], 12);
    assert_eq!(envelope["meta"]["objective"], "code_mse_v1");
    assert_eq!(
        envelope["meta"]["config"]["topology"],
        "deterministic_location_mlp256_v1"
    );

    let (_, loaded) =
        load_haar_macro_prior(prior_dir.path(), &recipe('d'), &source, config, &device).unwrap();
    let actual = loaded
        .prediction(context.observe_prefix(input).unwrap())
        .unwrap()
        .mean()
        .unwrap()
        .into_codes();

    for (actual, expected) in [
        (actual.low.into_tensor(), expected.low.into_tensor()),
        (actual.low_mid.into_tensor(), expected.low_mid.into_tensor()),
        (
            actual.high_mid.into_tensor(),
            expected.high_mid.into_tensor(),
        ),
        (actual.high.into_tensor(), expected.high.into_tensor()),
    ] {
        assert!(max_abs(actual, expected) <= 1e-6);
    }
}

#[test]
fn schema_nine_migrates_cap64_but_rejects_variogram_objective_vocabulary() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        163,
        "schema-nine-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1();
    let prior = context.init_prior(config).unwrap();
    let meta = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1,
        source,
        "schema-ten-prior",
        1,
        recipe('a'),
    )
    .unwrap();
    let envelope: serde_json::Value = serde_json::from_slice(
        &std::fs::read(prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE)).unwrap(),
    )
    .unwrap();
    assert_eq!(envelope["schema"], 12);
    assert_eq!(
        envelope["meta"]["objective"],
        "physical_haar_energy_variogram_score_v1"
    );

    let previous = HaarMacroPriorCheckpointMetaV9 {
        provenance: meta.provenance,
        weights: meta.weights,
        config: HaarMacroPriorConfigV9 {
            topology: HaarMacroPriorTopologyV9::StochasticPhysicalHaarEnergyMlp256Cap64V1,
        },
        objective: HaarMacroPriorObjectiveProfileV9::PhysicalHaarEnergyScoreV1,
        source: meta.source,
    };
    let sidecar = prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE);
    std::fs::write(
        &sidecar,
        SidecarEnvelope::encode(HAAR_MACRO_PRIOR_V9_SIDECAR_SCHEMA, &previous).unwrap(),
    )
    .unwrap();
    let migrated = HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).unwrap();
    assert_eq!(migrated.config, config);
    assert_eq!(
        migrated.objective,
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1
    );

    let mut invalid = serde_json::to_value(previous).unwrap();
    invalid["objective"] = "physical_haar_energy_variogram_score_v1".into();
    std::fs::write(
        sidecar,
        serde_json::to_vec(&serde_json::json!({
            "schema": HAAR_MACRO_PRIOR_V9_SIDECAR_SCHEMA,
            "meta": invalid,
        }))
        .unwrap(),
    )
    .unwrap();
    assert!(HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).is_err());
}

#[test]
fn schema_ten_migrates_variogram_but_rejects_first_difference_vocabulary() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        164,
        "schema-ten-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1();
    let prior = context.init_prior(config).unwrap();
    let meta = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1,
        source,
        "schema-eleven-prior",
        1,
        recipe('b'),
    )
    .unwrap();
    let envelope: serde_json::Value = serde_json::from_slice(
        &std::fs::read(prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE)).unwrap(),
    )
    .unwrap();
    assert_eq!(envelope["schema"], 12);
    assert_eq!(
        envelope["meta"]["objective"],
        "physical_haar_energy_first_difference_score_v1"
    );

    let previous = HaarMacroPriorCheckpointMetaV10 {
        provenance: meta.provenance,
        weights: meta.weights,
        config: HaarMacroPriorConfigV10 {
            topology: HaarMacroPriorTopologyV10::StochasticPhysicalHaarEnergyMlp256Cap64V1,
        },
        objective: HaarMacroPriorObjectiveProfileV10::PhysicalHaarEnergyVariogramScoreV1,
        source: meta.source,
    };
    let sidecar = prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE);
    std::fs::write(
        &sidecar,
        SidecarEnvelope::encode(HAAR_MACRO_PRIOR_V10_SIDECAR_SCHEMA, &previous).unwrap(),
    )
    .unwrap();
    let migrated = HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).unwrap();
    assert_eq!(migrated.config, config);
    assert_eq!(
        migrated.objective,
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1
    );

    let mut invalid = serde_json::to_value(previous).unwrap();
    invalid["objective"] = "physical_haar_energy_first_difference_score_v1".into();
    std::fs::write(
        sidecar,
        serde_json::to_vec(&serde_json::json!({
            "schema": HAAR_MACRO_PRIOR_V10_SIDECAR_SCHEMA,
            "meta": invalid,
        }))
        .unwrap(),
    )
    .unwrap();
    assert!(HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).is_err());
}

#[test]
fn schema_eleven_migrates_first_difference_but_rejects_local_innovation_vocabulary() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        165,
        "schema-eleven-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1();
    let prior = context.init_prior(config).unwrap();
    let meta = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1,
        source,
        "schema-eleven-prior",
        1,
        recipe('c'),
    )
    .unwrap();
    let previous = HaarMacroPriorCheckpointMetaV11 {
        provenance: meta.provenance,
        weights: meta.weights,
        config: HaarMacroPriorConfigV11 {
            topology: HaarMacroPriorTopologyV11::StochasticPhysicalHaarEnergyMlp256Cap64V1,
        },
        objective: HaarMacroPriorObjectiveProfileV11::PhysicalHaarEnergyFirstDifferenceScoreV1,
        source: meta.source,
    };
    let sidecar = prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE);
    std::fs::write(
        &sidecar,
        SidecarEnvelope::encode(HAAR_MACRO_PRIOR_V11_SIDECAR_SCHEMA, &previous).unwrap(),
    )
    .unwrap();
    let migrated = HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).unwrap();
    assert_eq!(migrated.config, config);
    assert_eq!(
        migrated.objective,
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1
    );

    let mut invalid = serde_json::to_value(previous).unwrap();
    invalid["config"]["topology"] =
        "stochastic_physical_haar_local_innovation_mlp256_cap64_v1".into();
    std::fs::write(
        sidecar,
        serde_json::to_vec(&serde_json::json!({
            "schema": HAAR_MACRO_PRIOR_V11_SIDECAR_SCHEMA,
            "meta": invalid,
        }))
        .unwrap(),
    )
    .unwrap();
    assert!(HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).is_err());
}

#[test]
fn direct_physical_topology_round_trips_distinct_output_identity() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        157,
        "physical-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();
    let input = codes(128);
    let expected = prior
        .physical_prediction(context.observe_prefix(input.clone()).unwrap())
        .unwrap()
        .mean()
        .unwrap()
        .into_bands();
    HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1,
        source.clone(),
        "physical-prior",
        1,
        recipe('f'),
    )
    .unwrap();
    let envelope: serde_json::Value = serde_json::from_slice(
        &std::fs::read(prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE)).unwrap(),
    )
    .unwrap();
    assert_eq!(envelope["schema"], 12);
    assert_eq!(envelope["meta"]["objective"], "direct_physical_haar_mse_v1");
    assert_eq!(
        envelope["meta"]["config"]["topology"],
        "deterministic_physical_haar_mlp256_v1"
    );

    let (_, loaded) =
        load_haar_macro_prior(prior_dir.path(), &recipe('f'), &source, config, &device).unwrap();
    let actual = loaded
        .physical_prediction(context.observe_prefix(input).unwrap())
        .unwrap()
        .mean()
        .unwrap()
        .into_bands();
    for (actual, expected) in [
        (actual.low().tensor(), expected.low().tensor()),
        (actual.low_mid().tensor(), expected.low_mid().tensor()),
        (actual.high_mid().tensor(), expected.high_mid().tensor()),
        (actual.high().tensor(), expected.high().tensor()),
    ] {
        assert!(max_abs(actual.clone(), expected.clone()) <= 1e-6);
    }
}

#[test]
fn factorized_physical_topology_round_trips_its_gain_projection_and_bounds() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        159,
        "factorized-physical-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();
    let input = codes(128);
    let expected = prior
        .factorized_physical_prediction(context.observe_prefix(input.clone()).unwrap())
        .unwrap()
        .mean()
        .into_token();
    HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1,
        source.clone(),
        "factorized-physical-prior",
        1,
        recipe('f'),
    )
    .unwrap();
    let envelope: serde_json::Value = serde_json::from_slice(
        &std::fs::read(prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE)).unwrap(),
    )
    .unwrap();
    assert_eq!(envelope["schema"], 12);
    assert_eq!(
        envelope["meta"]["objective"],
        "factorized_physical_haar_mse_v1"
    );
    assert_eq!(
        envelope["meta"]["config"]["topology"],
        "deterministic_factorized_physical_haar_mlp256_v1"
    );

    let (_, loaded) =
        load_haar_macro_prior(prior_dir.path(), &recipe('f'), &source, config, &device).unwrap();
    let actual = loaded
        .factorized_physical_prediction(context.observe_prefix(input).unwrap())
        .unwrap()
        .mean()
        .into_token();
    for (actual, expected) in [
        (actual.low().tensor(), expected.low().tensor()),
        (actual.low_mid().tensor(), expected.low_mid().tensor()),
        (actual.high_mid().tensor(), expected.high_mid().tensor()),
        (actual.high().tensor(), expected.high().tensor()),
    ] {
        assert!(max_abs(actual.clone(), expected.clone()) <= 1e-6);
    }
}

#[test]
fn cap64_stochastic_physical_topology_round_trips_its_innovation_projection() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        161,
        "stochastic-physical-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1();
    let prior = context.init_prior(config).unwrap();
    let input = codes(128);
    let batch = input.batch();
    let innovation = HaarMacroInnovation::new(
        batch,
        (0..batch * HaarMacroInnovation::values_per_batch())
            .map(|index| (index as f32 * 0.17).sin())
            .collect(),
    )
    .unwrap();
    let expected = prior
        .stochastic_physical_sample(
            context.observe_prefix(input.clone()).unwrap(),
            innovation.clone(),
        )
        .unwrap()
        .into_bands();
    HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1,
        source.clone(),
        "stochastic-physical-prior",
        1,
        recipe('a'),
    )
    .unwrap();
    let envelope: serde_json::Value = serde_json::from_slice(
        &std::fs::read(prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE)).unwrap(),
    )
    .unwrap();
    assert_eq!(envelope["schema"], 12);
    assert_eq!(
        envelope["meta"]["objective"],
        "physical_haar_energy_score_v1"
    );
    assert_eq!(
        envelope["meta"]["config"]["topology"],
        "stochastic_physical_haar_energy_mlp256_cap64_v1"
    );

    let (_, loaded) =
        load_haar_macro_prior(prior_dir.path(), &recipe('a'), &source, config, &device).unwrap();
    let actual = loaded
        .stochastic_physical_sample(context.observe_prefix(input).unwrap(), innovation)
        .unwrap()
        .into_bands();
    for (actual, expected) in [
        (actual.low().tensor(), expected.low().tensor()),
        (actual.low_mid().tensor(), expected.low_mid().tensor()),
        (actual.high_mid().tensor(), expected.high_mid().tensor()),
        (actual.high().tensor(), expected.high().tensor()),
    ] {
        assert!(max_abs(actual.clone(), expected.clone()) <= 1e-6);
    }
}

#[test]
fn local_innovation_topology_round_trips_its_causal_filter() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        166,
        "local-innovation-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::stochastic_physical_haar_local_innovation_mlp_256_cap64_v1();
    let prior = context.init_prior(config).unwrap();
    let input = codes(128);
    let innovation = HaarMacroInnovation::new(
        input.batch(),
        (0..input.batch() * HaarMacroInnovation::values_per_batch())
            .map(|index| (index as f32 * 0.17).sin())
            .collect(),
    )
    .unwrap();
    let expected = prior
        .stochastic_physical_sample(
            context.observe_prefix(input.clone()).unwrap(),
            innovation.clone(),
        )
        .unwrap()
        .into_bands();
    HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1,
        source.clone(),
        "local-innovation-prior",
        1,
        recipe('d'),
    )
    .unwrap();
    let envelope: serde_json::Value = serde_json::from_slice(
        &std::fs::read(prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE)).unwrap(),
    )
    .unwrap();
    assert_eq!(envelope["schema"], 12);
    assert_eq!(
        envelope["meta"]["config"]["topology"],
        "stochastic_physical_haar_local_innovation_mlp256_cap64_v1"
    );

    let (_, loaded) =
        load_haar_macro_prior(prior_dir.path(), &recipe('d'), &source, config, &device).unwrap();
    let actual = loaded
        .stochastic_physical_sample(context.observe_prefix(input).unwrap(), innovation)
        .unwrap()
        .into_bands();
    for (actual, expected) in [
        (actual.low().tensor(), expected.low().tensor()),
        (actual.low_mid().tensor(), expected.low_mid().tensor()),
        (actual.high_mid().tensor(), expected.high_mid().tensor()),
        (actual.high().tensor(), expected.high().tensor()),
    ] {
        assert!(max_abs(actual.clone(), expected.clone()) <= 1e-6);
    }
}

#[test]
fn schema_eight_migrates_cap8_but_rejects_cap64_vocabulary() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        162,
        "schema-eight-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();
    let meta = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1,
        source,
        "schema-eight-prior",
        1,
        recipe('a'),
    )
    .unwrap();
    let previous = HaarMacroPriorCheckpointMetaV8 {
        provenance: meta.provenance,
        weights: meta.weights,
        config: HaarMacroPriorConfigV8 {
            topology: HaarMacroPriorTopologyV8::StochasticPhysicalHaarEnergyMlp256V1,
        },
        objective: HaarMacroPriorObjectiveProfileV8::PhysicalHaarEnergyScoreV1,
        source: meta.source,
    };
    let sidecar = prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE);
    std::fs::write(
        &sidecar,
        SidecarEnvelope::encode(HAAR_MACRO_PRIOR_V8_SIDECAR_SCHEMA, &previous).unwrap(),
    )
    .unwrap();
    let migrated = HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).unwrap();
    assert_eq!(migrated.config, config);
    assert_eq!(
        migrated.objective,
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1
    );

    let mut invalid = serde_json::to_value(previous).unwrap();
    invalid["config"]["topology"] = "stochastic_physical_haar_energy_mlp256_cap64_v1".into();
    std::fs::write(
        sidecar,
        serde_json::to_vec(&serde_json::json!({
            "schema": HAAR_MACRO_PRIOR_V8_SIDECAR_SCHEMA,
            "meta": invalid,
        }))
        .unwrap(),
    )
    .unwrap();
    assert!(HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).is_err());
}

#[test]
fn physical_feedback_requires_a_macro_prefix_and_preserves_encoder_history() {
    let teacher_dir = tempfile::tempdir().unwrap();
    let attention_dir = tempfile::tempdir().unwrap();
    let other_teacher_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let teacher_source = publish_teacher(teacher_dir.path(), 163, "physical-teacher");
    let attention_meta = publish_attention_for_source(
        attention_dir.path(),
        167,
        "physical-feedback-attention",
        teacher_source.clone(),
    );
    let source = HaarMacroPriorSource::new(attention_meta).unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let teacher = teacher_source
        .load_teacher(teacher_dir.path(), &device)
        .unwrap();
    let other_source = publish_teacher(other_teacher_dir.path(), 173, "other-teacher");
    let other_teacher = other_source
        .load_teacher(other_teacher_dir.path(), &device)
        .unwrap();
    let one_token = HaarMacroPhysicalFeedbackTokens::new(1).unwrap();

    assert!(
        context
            .physical_feedback_start(&other_teacher, 2, one_token)
            .is_err()
    );
    assert!(
        context
            .physical_feedback_start(
                &teacher,
                crate::detail::MAX_HAAR_MACRO_PRIOR_LANES + 1,
                one_token,
            )
            .is_err()
    );
    let invalid_prefix = bands(2, 255, teacher.normalization());
    assert!(
        context
            .physical_feedback_start(&teacher, 2, one_token)
            .unwrap()
            .prime(&teacher, invalid_prefix)
            .is_err()
    );
    let oversized_prefix = bands(
        1,
        HaarMacroAttentionConfig::default().context_tokens() * 256,
        teacher.normalization(),
    );
    assert!(
        context
            .physical_feedback_start(&teacher, 1, one_token)
            .unwrap()
            .prime(&teacher, oversized_prefix)
            .is_err()
    );

    let physical = bands(2, 3 * 256, teacher.normalization());
    let prefix = signal_slice(&physical, 0, 2 * 256);
    let mut feedback = context
        .physical_feedback_start(&teacher, 2, one_token)
        .unwrap()
        .prime(&teacher, prefix.clone())
        .unwrap();
    let prior = context
        .init_prior(HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1())
        .unwrap();
    assert!(
        feedback
            .advance_diagnosed(
                &context,
                &teacher,
                &prior,
                bands(2, 2 * 256, teacher.normalization()),
            )
            .is_err()
    );
    assert_eq!(feedback.codes().frames(), 2 * CODE_FRAMES_PER_TOKEN);
    let target = signal_slice(&physical, 2 * 256, 256);
    let (emitted, diagnostics) = feedback
        .advance_diagnosed(&context, &teacher, &prior, target)
        .unwrap();
    assert_eq!(diagnostics.calibration(), None);
    let predicted_bands = emitted.bands().clone();
    let continued_codes = feedback.codes().clone();
    let expected_codes = teacher
        .encode(concatenate_bands(&prefix, &predicted_bands))
        .unwrap();

    assert_eq!(continued_codes.frames(), 3 * CODE_FRAMES_PER_TOKEN);
    for (actual, expected) in [
        (
            continued_codes.low().tensor(),
            expected_codes.low().tensor(),
        ),
        (
            continued_codes.low_mid().tensor(),
            expected_codes.low_mid().tensor(),
        ),
        (
            continued_codes.high_mid().tensor(),
            expected_codes.high_mid().tensor(),
        ),
        (
            continued_codes.high().tensor(),
            expected_codes.high().tensor(),
        ),
        (
            emitted.bands().low().tensor(),
            predicted_bands.low().tensor(),
        ),
        (
            emitted.bands().low_mid().tensor(),
            predicted_bands.low_mid().tensor(),
        ),
        (
            emitted.bands().high_mid().tensor(),
            predicted_bands.high_mid().tensor(),
        ),
        (
            emitted.bands().high().tensor(),
            predicted_bands.high().tensor(),
        ),
    ] {
        assert!(max_abs(actual.clone(), expected.clone()) <= 1e-6);
    }
    assert!(feedback.advance(&context, &teacher, &prior).is_err());

    let other_physical = bands(2, 4 * 256, teacher.normalization());
    let other_prefix = signal_slice(&other_physical, 256, 2 * 256);
    let mut other_feedback = context
        .physical_feedback_start(&teacher, 2, one_token)
        .unwrap()
        .prime(&teacher, other_prefix.clone())
        .unwrap();
    let other_emitted = other_feedback.advance(&context, &teacher, &prior).unwrap();
    let other_expected = teacher
        .encode(concatenate_bands(&other_prefix, other_emitted.bands()))
        .unwrap();
    for (actual, expected) in [
        (
            other_feedback.codes().low().tensor(),
            other_expected.low().tensor(),
        ),
        (
            other_feedback.codes().low_mid().tensor(),
            other_expected.low_mid().tensor(),
        ),
        (
            other_feedback.codes().high_mid().tensor(),
            other_expected.high_mid().tensor(),
        ),
        (
            other_feedback.codes().high().tensor(),
            other_expected.high().tensor(),
        ),
        (
            continued_codes.low().tensor(),
            expected_codes.low().tensor(),
        ),
        (
            continued_codes.low_mid().tensor(),
            expected_codes.low_mid().tensor(),
        ),
        (
            continued_codes.high_mid().tensor(),
            expected_codes.high_mid().tensor(),
        ),
        (
            continued_codes.high().tensor(),
            expected_codes.high().tensor(),
        ),
    ] {
        assert!(max_abs(actual.clone(), expected.clone()) <= 1e-6);
    }

    let replayed = feedback.reset().reset().prime(&teacher, prefix).unwrap();
    let replayed_prefix = replayed.codes();
    for (actual, expected) in [
        (
            replayed_prefix.low().tensor(),
            expected_codes.low().tensor(),
        ),
        (
            replayed_prefix.low_mid().tensor(),
            expected_codes.low_mid().tensor(),
        ),
        (
            replayed_prefix.high_mid().tensor(),
            expected_codes.high_mid().tensor(),
        ),
        (
            replayed_prefix.high().tensor(),
            expected_codes.high().tensor(),
        ),
    ] {
        let expected = expected.clone().narrow(2, 0, 2 * CODE_FRAMES_PER_TOKEN);
        assert!(max_abs(actual.clone(), expected) <= 1e-6);
    }

    let factorized = context
        .init_prior(HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1())
        .unwrap();
    let factorized_prefix = signal_slice(&physical, 0, 2 * 256);
    let mut factorized_feedback = context
        .physical_feedback_start(&teacher, 2, one_token)
        .unwrap()
        .prime(&teacher, factorized_prefix.clone())
        .unwrap();
    assert!(
        factorized_feedback
            .advance(&context, &teacher, &factorized)
            .is_err()
    );
    let target = signal_slice(&physical, 2 * 256, 256);
    let (emitted, diagnostics) = factorized_feedback
        .advance_factorized_diagnosed(&context, &teacher, &factorized, target)
        .unwrap();
    assert_eq!(diagnostics.calibration(), None);
    let emitted_feedback = emitted
        .normalized(context.normalization_artifact())
        .unwrap();
    let expected = teacher
        .encode(concatenate_bands(&factorized_prefix, &emitted_feedback))
        .unwrap();
    for (actual, expected) in [
        (
            factorized_feedback.codes().low().tensor(),
            expected.low().tensor(),
        ),
        (
            factorized_feedback.codes().low_mid().tensor(),
            expected.low_mid().tensor(),
        ),
        (
            factorized_feedback.codes().high_mid().tensor(),
            expected.high_mid().tensor(),
        ),
        (
            factorized_feedback.codes().high().tensor(),
            expected.high().tensor(),
        ),
    ] {
        assert!(max_abs(actual.clone(), expected.clone()) <= 1e-6);
    }
}

#[test]
fn schema_three_migrates_the_nonlinear_location_objective() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        154,
        "schema-three-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::deterministic_location_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();
    let meta = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::CodeMseV1,
        source,
        "schema-three-prior",
        1,
        recipe('d'),
    )
    .unwrap();
    let previous = HaarMacroPriorCheckpointMetaV3 {
        provenance: meta.provenance,
        weights: meta.weights,
        config: HaarMacroPriorConfigV3 {
            topology: HaarMacroPriorTopologyV3::DeterministicLocationMlp256V1,
        },
        source: meta.source,
    };
    std::fs::write(
        prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE),
        SidecarEnvelope::encode(HAAR_MACRO_PRIOR_V3_SIDECAR_SCHEMA, &previous).unwrap(),
    )
    .unwrap();

    let migrated = HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).unwrap();
    assert_eq!(migrated.config, config);
    assert_eq!(
        migrated.objective,
        HaarMacroPriorObjectiveProfile::CodeMseV1
    );
}

#[test]
fn schema_four_migrates_its_closed_objective_vocabulary() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        155,
        "schema-four-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::deterministic_location_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();
    let meta = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1,
        source,
        "schema-four-prior",
        1,
        recipe('e'),
    )
    .unwrap();
    let previous = HaarMacroPriorCheckpointMetaV4 {
        provenance: meta.provenance,
        weights: meta.weights,
        config: HaarMacroPriorConfigV3 {
            topology: HaarMacroPriorTopologyV3::DeterministicLocationMlp256V1,
        },
        objective: HaarMacroPriorObjectiveProfileV4::DecodedPhysicalMseV1,
        source: meta.source,
    };
    std::fs::write(
        prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE),
        SidecarEnvelope::encode(HAAR_MACRO_PRIOR_V4_SIDECAR_SCHEMA, &previous).unwrap(),
    )
    .unwrap();

    let migrated = HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).unwrap();
    assert_eq!(migrated.config, config);
    assert_eq!(
        migrated.objective,
        HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
    );
}

#[test]
fn schema_five_migrates_deployed_objective_but_rejects_physical_topology() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        156,
        "schema-five-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::deterministic_location_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();
    let meta = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1,
        source,
        "schema-five-prior",
        1,
        recipe('f'),
    )
    .unwrap();
    let previous = HaarMacroPriorCheckpointMetaV5 {
        provenance: meta.provenance,
        weights: meta.weights,
        config: HaarMacroPriorConfigV3 {
            topology: HaarMacroPriorTopologyV3::DeterministicLocationMlp256V1,
        },
        objective: HaarMacroPriorObjectiveProfileV5::DeployedOneStepPhysicalMseV1,
        source: meta.source,
    };
    let sidecar = prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE);
    std::fs::write(
        &sidecar,
        SidecarEnvelope::encode(HAAR_MACRO_PRIOR_PREVIOUS_SIDECAR_SCHEMA, &previous).unwrap(),
    )
    .unwrap();
    let migrated = HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).unwrap();
    assert_eq!(migrated.config, config);
    assert_eq!(
        migrated.objective,
        HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
    );

    let mut invalid = serde_json::to_value(previous).unwrap();
    invalid["config"]["topology"] = "deterministic_physical_haar_mlp256_v1".into();
    invalid["objective"] = "direct_physical_haar_mse_v1".into();
    std::fs::write(
        sidecar,
        serde_json::to_vec(&serde_json::json!({
            "schema": HAAR_MACRO_PRIOR_PREVIOUS_SIDECAR_SCHEMA,
            "meta": invalid,
        }))
        .unwrap(),
    )
    .unwrap();
    assert!(HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).is_err());
}

#[test]
fn schema_six_migrates_direct_physical_but_rejects_factorized_vocabulary() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        158,
        "schema-six-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();
    let meta = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1,
        source,
        "schema-six-prior",
        1,
        recipe('f'),
    )
    .unwrap();
    let previous = HaarMacroPriorCheckpointMetaV6 {
        provenance: meta.provenance,
        weights: meta.weights,
        config: HaarMacroPriorConfigV6 {
            topology: HaarMacroPriorTopologyV6::DeterministicPhysicalHaarMlp256V1,
        },
        objective: HaarMacroPriorObjectiveProfileV6::DirectPhysicalHaarMseV1,
        source: meta.source,
    };
    let sidecar = prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE);
    std::fs::write(
        &sidecar,
        SidecarEnvelope::encode(HAAR_MACRO_PRIOR_V6_SIDECAR_SCHEMA, &previous).unwrap(),
    )
    .unwrap();
    let migrated = HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).unwrap();
    assert_eq!(migrated.config, config);
    assert_eq!(
        migrated.objective,
        HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
    );

    let mut invalid = serde_json::to_value(previous).unwrap();
    invalid["config"]["topology"] = "deterministic_factorized_physical_haar_mlp256_v1".into();
    invalid["objective"] = "factorized_physical_haar_mse_v1".into();
    std::fs::write(
        sidecar,
        serde_json::to_vec(&serde_json::json!({
            "schema": HAAR_MACRO_PRIOR_V6_SIDECAR_SCHEMA,
            "meta": invalid,
        }))
        .unwrap(),
    )
    .unwrap();
    assert!(HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).is_err());
}

#[test]
fn schema_seven_migrates_factorized_but_rejects_stochastic_vocabulary() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        162,
        "schema-seven-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();
    let meta = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1,
        source,
        "schema-seven-prior",
        1,
        recipe('a'),
    )
    .unwrap();
    let previous = HaarMacroPriorCheckpointMetaV7 {
        provenance: meta.provenance,
        weights: meta.weights,
        config: HaarMacroPriorConfigV7 {
            topology: HaarMacroPriorTopologyV7::DeterministicFactorizedPhysicalHaarMlp256V1,
        },
        objective: HaarMacroPriorObjectiveProfileV7::FactorizedPhysicalHaarMseV1,
        source: meta.source,
    };
    let sidecar = prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE);
    std::fs::write(
        &sidecar,
        SidecarEnvelope::encode(HAAR_MACRO_PRIOR_V7_SIDECAR_SCHEMA, &previous).unwrap(),
    )
    .unwrap();
    let migrated = HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).unwrap();
    assert_eq!(migrated.config, config);
    assert_eq!(
        migrated.objective,
        HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1
    );

    let mut invalid = serde_json::to_value(previous).unwrap();
    invalid["config"]["topology"] = "stochastic_physical_haar_energy_mlp256_v1".into();
    invalid["objective"] = "physical_haar_energy_score_v1".into();
    std::fs::write(
        sidecar,
        serde_json::to_vec(&serde_json::json!({
            "schema": HAAR_MACRO_PRIOR_V7_SIDECAR_SCHEMA,
            "meta": invalid,
        }))
        .unwrap(),
    )
    .unwrap();
    assert!(HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).is_err());
}

#[test]
fn schema_one_migrates_only_the_original_gaussian_vocabulary() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        151,
        "legacy-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let gaussian = context
        .init_prior(HaarMacroPriorConfig::gaussian_64_v1())
        .unwrap();
    let meta = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &gaussian,
        HaarMacroPriorObjectiveProfile::GaussianNllV1,
        source,
        "legacy-prior",
        1,
        recipe('d'),
    )
    .unwrap();
    let legacy = HaarMacroPriorCheckpointMetaV1 {
        provenance: meta.provenance.clone(),
        weights: meta.weights,
        config: HaarMacroPriorConfigV1 {
            topology: HaarMacroPriorTopologyV1::Gaussian64V1,
        },
        source: meta.source.clone(),
    };
    let sidecar = prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE);
    std::fs::write(
        &sidecar,
        SidecarEnvelope::encode(HAAR_MACRO_PRIOR_LEGACY_SIDECAR_SCHEMA, &legacy).unwrap(),
    )
    .unwrap();
    assert_eq!(
        HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path())
            .unwrap()
            .config,
        HaarMacroPriorConfig::gaussian_64_v1()
    );

    let mut invalid = serde_json::to_value(&legacy).unwrap();
    invalid["config"]["topology"] = "deterministic_location64_v1".into();
    std::fs::write(
        sidecar,
        serde_json::to_vec(&serde_json::json!({
            "schema": HAAR_MACRO_PRIOR_LEGACY_SIDECAR_SCHEMA,
            "meta": invalid,
        }))
        .unwrap(),
    )
    .unwrap();
    assert!(HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).is_err());
}

#[test]
fn schema_two_migrates_only_its_affine_location_vocabulary() {
    let attention_dir = tempfile::tempdir().unwrap();
    let prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = HaarMacroPriorSource::new(publish_attention(
        attention_dir.path(),
        155,
        "schema-two-attention",
    ))
    .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();
    let config = HaarMacroPriorConfig::deterministic_location_64_v1();
    let prior = context.init_prior(config).unwrap();
    let meta = HaarMacroPriorCheckpointMeta::save_prior(
        prior_dir.path(),
        &prior,
        HaarMacroPriorObjectiveProfile::CodeMseV1,
        source,
        "schema-two-prior",
        1,
        recipe('d'),
    )
    .unwrap();
    let previous = HaarMacroPriorCheckpointMetaV2 {
        provenance: meta.provenance.clone(),
        weights: meta.weights,
        config: HaarMacroPriorConfigV2 {
            topology: HaarMacroPriorTopologyV2::DeterministicLocation64V1,
        },
        source: meta.source.clone(),
    };
    let sidecar = prior_dir.path().join(HAAR_MACRO_PRIOR_META_FILE);
    std::fs::write(
        &sidecar,
        SidecarEnvelope::encode(HAAR_MACRO_PRIOR_V2_SIDECAR_SCHEMA, &previous).unwrap(),
    )
    .unwrap();
    assert_eq!(
        HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path())
            .unwrap()
            .config,
        config
    );

    let mut invalid = serde_json::to_value(&previous).unwrap();
    invalid["config"]["topology"] = "deterministic_location_mlp256_v1".into();
    std::fs::write(
        sidecar,
        serde_json::to_vec(&serde_json::json!({
            "schema": HAAR_MACRO_PRIOR_V2_SIDECAR_SCHEMA,
            "meta": invalid,
        }))
        .unwrap(),
    )
    .unwrap();
    assert!(HaarMacroPriorCheckpointMeta::load_from_dir(prior_dir.path()).is_err());
}

#[test]
fn mismatched_attention_metadata_is_rejected_before_weights_are_accessed() {
    let first_attention_dir = tempfile::tempdir().unwrap();
    let second_attention_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let first_source = HaarMacroPriorSource::new(publish_attention(
        first_attention_dir.path(),
        163,
        "first-attention",
    ))
    .unwrap();
    let mut second_meta = publish_attention(second_attention_dir.path(), 167, "second-attention");
    second_meta.provenance =
        CheckpointMeta::new("second-attention", 167, recipe('c'), "missing.helw").unwrap();
    second_meta
        .save(
            second_attention_dir
                .path()
                .join(HAAR_MACRO_ATTENTION_META_FILE),
        )
        .unwrap();

    let verify_error = first_source
        .verify_checkpoint(second_attention_dir.path())
        .unwrap_err();
    assert!(
        verify_error
            .to_string()
            .contains("metadata no longer matches")
    );
    let load_error = match first_source.load_context(second_attention_dir.path(), &device) {
        Ok(_) => panic!("different attention checkpoint was accepted"),
        Err(error) => error,
    };
    assert!(
        load_error
            .to_string()
            .contains("metadata no longer matches")
    );
}

#[test]
fn load_rejects_substituted_prior_weights_before_deserialization() {
    let attention_dir = tempfile::tempdir().unwrap();
    let first_prior_dir = tempfile::tempdir().unwrap();
    let second_prior_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source =
        HaarMacroPriorSource::new(publish_attention(attention_dir.path(), 149, "attention"))
            .unwrap();
    let context = source.load_context(attention_dir.path(), &device).unwrap();

    device.seed(151);
    let first = context.init_prior(HaarMacroPriorConfig::default()).unwrap();
    let first_meta = HaarMacroPriorCheckpointMeta::save_prior(
        first_prior_dir.path(),
        &first,
        HaarMacroPriorObjectiveProfile::GaussianNllV1,
        source.clone(),
        "first-prior",
        1,
        recipe('d'),
    )
    .unwrap();
    device.seed(157);
    let second = context.init_prior(HaarMacroPriorConfig::default()).unwrap();
    let second_meta = HaarMacroPriorCheckpointMeta::save_prior(
        second_prior_dir.path(),
        &second,
        HaarMacroPriorObjectiveProfile::GaussianNllV1,
        source.clone(),
        "second-prior",
        1,
        recipe('e'),
    )
    .unwrap();
    let substituted = std::fs::read(
        second_meta
            .provenance
            .resolve_weights(second_prior_dir.path())
            .unwrap(),
    )
    .unwrap();
    std::fs::write(
        first_meta
            .provenance
            .resolve_weights(first_prior_dir.path())
            .unwrap(),
        substituted,
    )
    .unwrap();

    let error = load_haar_macro_prior(
        first_prior_dir.path(),
        &recipe('d'),
        &source,
        HaarMacroPriorConfig::gaussian_64_v1(),
        &device,
    )
    .unwrap_err();
    assert!(error.to_string().contains("authenticated weights"));
}

#[test]
fn schema_rejection_diagnostics_enumerate_the_closed_wire_history() {
    let cases: &[(&[u8], &str)] = &[
        (
            br#"{"schema":13}"#,
            "macro prior sidecar schema v13 is unsupported; expected v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, or v12",
        ),
        (
            br#"{}"#,
            "macro prior sidecar carries no schema version (expected v1, v2, v3, v4, v5, v6, v7, v8, v9, v10, v11, or v12)",
        ),
    ];

    for (bytes, expected) in cases {
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(directory.path().join(HAAR_MACRO_PRIOR_META_FILE), bytes).unwrap();
        let error = HaarMacroPriorCheckpointMeta::load_from_dir(directory.path()).unwrap_err();
        match error {
            Error::Checkpoint(message) => assert_eq!(message, *expected),
            other => panic!("unexpected error: {other}"),
        }
    }
}
