use super::*;

fn assert_invalid(config: DecoderConfig) {
    assert!(config.validate().is_err());
}

#[test]
fn validate_guards_noise_band_gain() {
    let base = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 8);

    let negative_gain = base.clone().with_noise_band_gain(-0.1);
    let oversized_gain = base.clone().with_noise_band_gain(1.5);
    let non_finite_gain = base.clone().with_noise_band_gain(f64::NAN);
    let bypass_without_residual = base.clone().with_noise_band_gain(0.0);
    let attenuated_noise_only = base.clone().with_noise_band_gain(0.5);
    let bypass_with_residual = base
        .with_noise_band_gain(0.0)
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(2, 4, 0.5));

    assert_invalid(negative_gain);
    assert_invalid(oversized_gain);
    assert_invalid(non_finite_gain);
    assert_invalid(bypass_without_residual);
    assert!(attenuated_noise_only.validate().is_ok());
    assert!(bypass_with_residual.validate().is_ok());
}

#[test]
fn validation_guards_shape_and_level_carrier() {
    let base = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 8);
    let level = DecoderCarrierLevel::new(0.25).unwrap();

    assert!(
        base.clone()
            .with_carrier(DecoderCarrierConfig::shape_and_level(2, level))
            .validate()
            .is_ok()
    );
    assert_invalid(
        base.clone()
            .with_carrier(DecoderCarrierConfig::shape_and_level(0, level)),
    );
    assert_invalid(
        base.clone()
            .with_carrier(DecoderCarrierConfig::shape_and_level(3, level)),
    );
    assert_invalid(
        base.clone()
            .with_carrier(DecoderCarrierConfig::shape_and_level(8, level)),
    );
    assert_invalid(
        base.with_amplitude_activation(DecoderAmplitudeActivation::Sigmoid)
            .with_carrier(DecoderCarrierConfig::shape_and_level(2, level)),
    );
}

#[test]
fn shape_and_level_maximum_is_validated_during_deserialization() {
    for max_level in [
        serde_json::json!(0.0),
        serde_json::json!(-0.1),
        serde_json::json!(1.1),
        serde_json::Value::Null,
    ] {
        let value = serde_json::json!({
            "type": "shape_and_level",
            "channels": 2,
            "max_level": max_level,
        });
        assert!(serde_json::from_value::<DecoderCarrierConfig>(value).is_err());
    }

    let carrier = DecoderCarrierConfig::shape_and_level(2, DecoderCarrierLevel::new(0.25).unwrap());
    assert_eq!(
        serde_json::from_value::<DecoderCarrierConfig>(serde_json::to_value(carrier).unwrap())
            .unwrap(),
        carrier
    );
}

#[test]
fn validation_rejects_degenerate_configs() {
    let stage = || vec![DecoderStageConfig::new(4, 2)];

    let zero_latent = DecoderConfig::new(0, stage(), 4);
    let zero_bands = DecoderConfig::new(2, stage(), 0);
    let empty_stages = DecoderConfig::new(2, vec![], 4);
    let empty_dilations = DecoderConfig::new(2, stage(), 4).with_dilations(vec![]);
    let zero_stage_channels = DecoderConfig::new(2, vec![DecoderStageConfig::new(0, 2)], 4);
    let zero_stage_ratio = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 0)], 4);
    let zero_direct_waveform_channels = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(0, 2, 0.25));
    let zero_direct_waveform_phase_count = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 0, 0.25));
    let non_finite_direct_waveform_cap = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, f64::NAN));
    let oversized_direct_waveform_cap = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 1.5));
    let zero_harmonic_partials = DecoderConfig::new(2, stage(), 4).with_fine_detail(
        DecoderFineDetailConfig::harmonic_source(1, 0, 2, 220.0, 1.0, 0.25),
    );
    let excessive_harmonic_partials = DecoderConfig::new(2, stage(), 4).with_fine_detail(
        DecoderFineDetailConfig::harmonic_source(1, 129, 2, 220.0, 1.0, 0.25),
    );
    let zero_harmonic_phase_count = DecoderConfig::new(2, stage(), 4).with_fine_detail(
        DecoderFineDetailConfig::harmonic_source(1, 2, 0, 220.0, 1.0, 0.25),
    );
    let non_finite_harmonic_fundamental = DecoderConfig::new(2, stage(), 4).with_fine_detail(
        DecoderFineDetailConfig::harmonic_source(1, 2, 2, f64::NAN, 1.0, 0.25),
    );
    let non_positive_harmonic_stretch = DecoderConfig::new(2, stage(), 4).with_fine_detail(
        DecoderFineDetailConfig::harmonic_source(1, 2, 2, 220.0, 0.0, 0.25),
    );
    let oversized_harmonic_cap = DecoderConfig::new(2, stage(), 4).with_fine_detail(
        DecoderFineDetailConfig::harmonic_source(1, 2, 2, 220.0, 1.0, 1.5),
    );
    let zero_energy_envelope_channels = DecoderConfig::new(2, stage(), 4)
        .with_energy_envelope(DecoderEnergyEnvelopeConfig::per_channel(0, 4.0));
    let no_op_energy_gain_range = DecoderConfig::new(2, stage(), 4)
        .with_energy_envelope(DecoderEnergyEnvelopeConfig::per_channel(1, 1.0));
    let non_finite_energy_gain_range = DecoderConfig::new(2, stage(), 4)
        .with_energy_envelope(DecoderEnergyEnvelopeConfig::per_channel(1, f64::NAN));

    assert_invalid(zero_latent);
    assert_invalid(zero_bands);
    assert_invalid(empty_stages);
    assert_invalid(empty_dilations);
    assert_invalid(zero_stage_channels);
    assert_invalid(zero_stage_ratio);
    assert_invalid(zero_direct_waveform_channels);
    assert_invalid(zero_direct_waveform_phase_count);
    assert_invalid(non_finite_direct_waveform_cap);
    assert_invalid(oversized_direct_waveform_cap);
    assert_invalid(zero_harmonic_partials);
    assert_invalid(excessive_harmonic_partials);
    assert_invalid(zero_harmonic_phase_count);
    assert_invalid(non_finite_harmonic_fundamental);
    assert_invalid(non_positive_harmonic_stretch);
    assert_invalid(oversized_harmonic_cap);
    assert_invalid(zero_energy_envelope_channels);
    assert_invalid(no_op_energy_gain_range);
    assert_invalid(non_finite_energy_gain_range);
    assert!(DecoderConfig::new(2, stage(), 4).validate().is_ok());
}

#[test]
fn validation_bounds_residual_depth_and_parameter_payload() {
    let stage = || vec![DecoderStageConfig::new(4, 2)];
    let too_deep = DecoderConfig::new(2, stage(), 4).with_dilations(vec![1; 17]);
    assert_invalid(too_deep);

    let too_wide = DecoderConfig::new(2, vec![DecoderStageConfig::new(4_096, 2)], 4)
        .with_base_channels(4_096)
        .with_dilations(vec![1])
        .with_kernel_size(3);
    let error = too_wide.validate().unwrap_err();
    assert!(error.to_string().contains("learned f32 parameters"));
}

#[test]
fn validation_guards_fine_detail_head() {
    let stage = || vec![DecoderStageConfig::new(4, 2)];
    let direct = || DecoderFineDetailConfig::direct_waveform(1, 2, 0.25);

    // A refiner needs a branch to refine.
    let refiner_without_branch = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail_head(DecoderFineDetailHead::mlp(vec![8]));
    // An empty refiner is a linear map, indistinguishable from the shared head.
    let empty_refiner = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(direct())
        .with_fine_detail_head(DecoderFineDetailHead::mlp(vec![]));
    let zero_width_refiner = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(direct())
        .with_fine_detail_head(DecoderFineDetailHead::mlp(vec![8, 0]));
    let too_deep_refiner = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(direct())
        .with_fine_detail_head(DecoderFineDetailHead::mlp(vec![4; 9]));

    assert_invalid(refiner_without_branch);
    assert_invalid(empty_refiner);
    assert_invalid(zero_width_refiner);
    assert_invalid(too_deep_refiner);

    // A refiner over a real fine-detail branch is accepted.
    let valid_direct = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(direct())
        .with_fine_detail_head(DecoderFineDetailHead::mlp(vec![8, 8]));
    let valid_harmonic = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(DecoderFineDetailConfig::harmonic_source(
            1, 2, 2, 220.0, 1.0, 0.25,
        ))
        .with_fine_detail_head(DecoderFineDetailHead::mlp(vec![8]));
    let valid_body_projection = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(direct())
        .with_fine_detail_head(DecoderFineDetailHead::body_mlp(vec![8, 8]));
    let valid_latent_skip = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(direct())
        .with_fine_detail_head(DecoderFineDetailHead::latent_skip_mlp(vec![8, 8]));
    let valid_identity_latent_skip = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(direct())
        .with_fine_detail_head(DecoderFineDetailHead::identity_latent_skip_mlp(vec![8, 8]));
    let valid_bounded_latent_skip = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(direct())
        .with_fine_detail_head(DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![8, 8],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ));
    let valid_bias_free_bounded_latent_skip = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(direct())
        .with_fine_detail_head(DecoderFineDetailHead::bias_free_bounded_latent_skip_mlp(
            vec![8, 8],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ));
    let valid_phase_expanded_bounded_latent_skip = DecoderConfig::new(2, stage(), 4)
        .with_fine_detail(direct())
        .with_fine_detail_head(
            DecoderFineDetailHead::phase_expanded_bounded_latent_skip_mlp(
                vec![8, 8],
                DecoderLatentSkipGain::new(0.25).unwrap(),
            ),
        );
    let normalized_identity_latent_skip = valid_identity_latent_skip
        .clone()
        .with_weight_normalization(CausalWeightNormalization::PerOutputChannel);
    assert!(valid_direct.validate().is_ok());
    assert!(valid_harmonic.validate().is_ok());
    assert!(valid_body_projection.validate().is_ok());
    assert!(valid_latent_skip.validate().is_ok());
    assert!(valid_identity_latent_skip.validate().is_ok());
    assert!(valid_bounded_latent_skip.validate().is_ok());
    assert!(valid_bias_free_bounded_latent_skip.validate().is_ok());
    assert!(valid_phase_expanded_bounded_latent_skip.validate().is_ok());
    assert_invalid(normalized_identity_latent_skip);
}

#[test]
fn bounded_latent_skip_gain_is_validated_during_deserialization() {
    for head_type in [
        "bounded_latent_skip_mlp",
        "bias_free_bounded_latent_skip_mlp",
        "phase_expanded_bounded_latent_skip_mlp",
    ] {
        for max_gain in [
            serde_json::json!(0.0),
            serde_json::json!(-0.1),
            serde_json::json!(1.1),
            serde_json::Value::Null,
        ] {
            let value = serde_json::json!({
                "type": head_type,
                "hidden": [8, 8],
                "max_gain": max_gain,
            });
            assert!(
                serde_json::from_value::<DecoderFineDetailHead>(value).is_err(),
                "invalid bounded gain must not enter the typed config"
            );
        }
    }

    for head in [
        DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![8, 8],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
        DecoderFineDetailHead::bias_free_bounded_latent_skip_mlp(
            vec![8, 8],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
        DecoderFineDetailHead::phase_expanded_bounded_latent_skip_mlp(
            vec![8, 8],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
    ] {
        assert_eq!(
            serde_json::from_value::<DecoderFineDetailHead>(serde_json::to_value(&head).unwrap())
                .unwrap(),
            head
        );
    }
}
