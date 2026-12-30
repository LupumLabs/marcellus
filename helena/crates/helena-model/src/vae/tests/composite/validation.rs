use super::*;

fn assert_invalid(config: &VaeConfig) {
    assert!(config.validate().is_err());
}

#[test]
fn config_validate_accepts_matched() {
    assert!(matched_config().validate().is_ok());
}

#[test]
fn config_validate_bounds_combined_learned_parameter_payload() {
    let mut cfg = matched_config();
    cfg.encoder.base_channels = 1_024;
    cfg.encoder.dilations = vec![1; 4];
    for stage in &mut cfg.encoder.stages {
        stage.out_channels = 1_024;
    }
    cfg.decoder.base_channels = 1_024;
    cfg.decoder.dilations = vec![1; 4];
    for stage in &mut cfg.decoder.stages {
        stage.out_channels = 1_024;
    }

    assert!(cfg.encoder.validate().is_ok());
    assert!(cfg.decoder.validate().is_ok());
    let error = cfg.validate().unwrap_err();
    assert!(error.to_string().contains("VAE declares"));
    assert!(error.to_string().contains("learned f32 parameters"));
}

#[test]
fn config_validate_accepts_stereo_when_decoder_covers_channel_bands() {
    let mut cfg = matched_config();
    cfg.encoder.in_channels = 2;
    cfg.decoder.bands = 8;
    cfg.synth.channels = 2;
    assert!(cfg.validate().is_ok());

    let vae = cfg.try_init(&crate::cpu_device()).unwrap();
    let stride = vae.encoder().total_stride();
    let (recon, posterior) = vae.forward(signal(1, 2, 2 * stride)).unwrap();
    assert_eq!(recon.dims(), [1, 2, 2 * stride]);
    assert_eq!(posterior.mean.dims(), [1, 2, 2]);
}

#[test]
fn config_validate_matches_factorized_carrier_channels_to_synth() {
    let mut cfg = matched_config();
    cfg.encoder.in_channels = 2;
    cfg.decoder.bands = 8;
    cfg.synth.channels = 2;
    cfg.decoder.carrier =
        DecoderCarrierConfig::shape_and_level(2, DecoderCarrierLevel::new(0.25).unwrap());
    assert!(cfg.validate().is_ok());

    cfg.decoder.carrier =
        DecoderCarrierConfig::shape_and_level(1, DecoderCarrierLevel::new(0.25).unwrap());
    let error = cfg
        .validate()
        .expect_err("factorized carrier must cover every synth channel");
    assert!(
        error
            .to_string()
            .contains("shape_and_level carrier channels 1 must equal synth channels 2")
    );
}

#[test]
fn config_validate_accepts_direct_waveform_fine_detail_when_shape_matches() {
    let mut cfg = matched_config();
    cfg.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(1, 2, 0.25);
    assert!(cfg.validate().is_ok());

    let vae = cfg.try_init(&crate::cpu_device()).unwrap();
    let stride = vae.encoder().total_stride();
    let (recon, posterior) = vae.forward(signal(1, 1, 2 * stride)).unwrap();
    assert_eq!(recon.dims(), [1, 1, 2 * stride]);
    assert_eq!(posterior.mean.dims(), [1, 2, 2]);
}

#[test]
fn config_validate_accepts_harmonic_source_fine_detail_when_renderable() {
    let mut cfg = matched_config();
    cfg.decoder.fine_detail = DecoderFineDetailConfig::harmonic_source(1, 3, 2, 220.0, 1.0, 0.2);
    assert!(cfg.validate().is_ok());

    let vae = cfg.try_init(&crate::cpu_device()).unwrap();
    let stride = vae.encoder().total_stride();
    let (recon, posterior) = vae.forward(signal(1, 1, 2 * stride)).unwrap();
    assert_eq!(recon.dims(), [1, 1, 2 * stride]);
    assert_eq!(posterior.mean.dims(), [1, 2, 2]);
}

#[test]
fn config_validate_accepts_energy_envelope_when_channels_match() {
    let mut cfg = matched_config();
    cfg.decoder.energy_envelope = DecoderEnergyEnvelopeConfig::per_channel(1, 4.0);
    assert!(cfg.validate().is_ok());

    let vae = cfg.try_init(&crate::cpu_device()).unwrap();
    let stride = vae.encoder().total_stride();
    let (recon, posterior) = vae.forward(signal(1, 1, 2 * stride)).unwrap();
    assert_eq!(recon.dims(), [1, 1, 2 * stride]);
    assert_eq!(posterior.mean.dims(), [1, 2, 2]);
}

#[test]
fn config_validate_accepts_frame_energy_conditioning_when_decoder_width_matches() {
    let mut cfg = matched_config();
    cfg.conditioning = VaeConditioningConfig::frame_energy(1);
    cfg.decoder.latent_dim = 3;
    assert!(cfg.validate().is_ok());

    let vae = cfg.try_init(&crate::cpu_device()).unwrap();
    let stride = vae.encoder().total_stride();
    let x = signal(1, 1, 2 * stride);
    let posterior = vae.encode(x.clone()).unwrap();
    let features = VaeFrameConditioning::frame_energy(1, &vec![0.5; 2 * stride], stride)
        .unwrap()
        .to_tensor(&crate::cpu_device());
    let recon = vae
        .decode_conditioned(posterior.mean.clone(), Some(features))
        .unwrap();

    assert_eq!(posterior.mean.dims(), [1, 2, 2]);
    assert_eq!(recon.dims(), [1, 1, 2 * stride]);
    assert!(vae.decode(posterior.mean).is_err());
}

#[test]
fn residual_split_routes_only_its_suffix_to_the_fine_detail_skip() {
    let mut cfg = matched_config();
    cfg.encoder.latent_layout = EncoderLatentLayout::ResidualSplit { residual_dim: 1 };
    cfg.decoder.latent_dim = 1;
    cfg.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(1, 2, 0.25);
    cfg.decoder.fine_detail_head = DecoderFineDetailHead::bounded_latent_skip_mlp(
        vec![8],
        DecoderLatentSkipGain::new(0.25).unwrap(),
    );
    assert!(cfg.validate().is_ok());

    let vae = cfg.try_init(&crate::cpu_device()).unwrap();
    let posterior = vae.encode(signal(1, 1, 16)).unwrap();
    let input = vae.decoder_input(posterior.mean.clone(), None).unwrap();
    assert_eq!(input.latent().dims(), [1, 1, 2]);
    assert_eq!(input.residual_latent().unwrap().dims(), [1, 1, 2]);
    assert_eq!(vae.decoder().residual_latent_dim(), Some(1));
    assert!(vae.decode(posterior.mean.clone()).is_ok());
    assert!(
        vae.decoder().forward(posterior.mean).is_err(),
        "the split decoder must reject an unsplit posterior"
    );
}

#[test]
fn residual_split_cannot_change_the_carrier_path() {
    let mut cfg = matched_config();
    cfg.encoder.latent_layout = EncoderLatentLayout::ResidualSplit { residual_dim: 1 };
    cfg.decoder.latent_dim = 1;
    cfg.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(1, 2, 0.25);
    cfg.decoder.fine_detail_head = DecoderFineDetailHead::bounded_latent_skip_mlp(
        vec![8],
        DecoderLatentSkipGain::new(0.25).unwrap(),
    );
    let device = crate::cpu_device();
    let (_, mut decoder, synth) = cfg.try_init(&device).unwrap().into_parts();
    decoder.set_bounded_latent_skip_raw_gain(1.0);
    let body = signal(1, 1, 3);
    let with_zero = decoder
        .forward_input(DecoderInput::residual_split(
            body.clone(),
            Tensor::zeros([1, 1, 3], &device),
        ))
        .unwrap();
    let with_signal = decoder
        .forward_input(DecoderInput::residual_split(body, signal(1, 1, 3)))
        .unwrap();

    assert_eq!(
        max_abs_diff(
            with_zero.render_carrier(&synth).unwrap(),
            with_signal.render_carrier(&synth).unwrap(),
        ),
        0.0,
        "residual-only coordinates must not reach carrier synthesis"
    );
    assert!(
        max_abs_diff(
            with_zero.render_fine_detail(&synth).unwrap().unwrap(),
            with_signal.render_fine_detail(&synth).unwrap().unwrap(),
        ) > 0.0,
        "the residual-only coordinates must remain live on the residual path"
    );
}

#[test]
fn residual_split_with_frame_energy_streams_like_full_decode() {
    let mut cfg = matched_config();
    cfg.encoder.latent_layout = EncoderLatentLayout::ResidualSplit { residual_dim: 1 };
    cfg.conditioning = VaeConditioningConfig::frame_energy(1);
    cfg.decoder.latent_dim = 2;
    cfg.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(1, 2, 0.25);
    cfg.decoder.fine_detail_head = DecoderFineDetailHead::bounded_latent_skip_mlp(
        vec![8],
        DecoderLatentSkipGain::new(0.25).unwrap(),
    );
    let device = crate::cpu_device();
    let vae = cfg.try_init(&device).unwrap();
    let latent = signal(1, 2, 5);
    let features = signal(1, 1, 5);
    let full = vae
        .decoder()
        .forward_input(
            cfg.decoder_input(latent.clone(), Some(features.clone()))
                .unwrap(),
        )
        .unwrap()
        .into_amplitudes();

    let mut cache = vae.decoder().empty_cache(1, &device);
    let first = vae
        .decoder()
        .forward_streaming_input(
            &mut cache,
            cfg.decoder_input(
                latent.clone().narrow(2, 0, 2),
                Some(features.clone().narrow(2, 0, 2)),
            )
            .unwrap(),
        )
        .unwrap()
        .into_amplitudes();
    let second = vae
        .decoder()
        .forward_streaming_input(
            &mut cache,
            cfg.decoder_input(latent.narrow(2, 2, 3), Some(features.narrow(2, 2, 3)))
                .unwrap(),
        )
        .unwrap()
        .into_amplitudes();

    assert!(max_abs_diff(Tensor::cat(vec![first, second], 2), full) <= 1e-5);
}

#[test]
fn residual_split_rejects_unconsumed_or_width_drifted_partitions() {
    let mut cfg = matched_config();
    cfg.encoder.latent_layout = EncoderLatentLayout::ResidualSplit { residual_dim: 1 };
    cfg.decoder.latent_dim = 1;
    let err = cfg
        .validate()
        .expect_err("a residual partition needs an explicit residual consumer");
    assert!(err.to_string().contains("latent-skip head"));

    cfg.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(1, 2, 0.25);
    cfg.decoder.fine_detail_head = DecoderFineDetailHead::bounded_latent_skip_mlp(
        vec![8],
        DecoderLatentSkipGain::new(0.25).unwrap(),
    );
    cfg.decoder.latent_dim = 2;
    let err = cfg
        .validate()
        .expect_err("decoder body width must exclude the residual partition");
    assert!(err.to_string().contains("resolved decoder input width 1"));
}

#[test]
fn config_validate_rejects_oversized_body_before_initialization() {
    let mut cfg = matched_config();
    cfg.decoder.stages.push(DecoderStageConfig::new(8_193, 1));
    cfg.conditioning = VaeConditioningConfig::frame_energy_body_film(1);

    let err = cfg
        .validate()
        .expect_err("the decoder body must fit the learned-parameter budget");
    assert!(err.to_string().contains("learned f32 parameters"));
}

#[test]
fn frame_energy_film_preserves_posterior_width_and_ignores_features_at_initialization() {
    let mut cfg = matched_config();
    cfg.conditioning = VaeConditioningConfig::frame_energy_film(1);
    assert!(cfg.validate().is_ok());

    let device = crate::cpu_device();
    let conditioned = cfg.try_init(&device).unwrap();
    let latent = signal(1, 2, 3);
    let with_ones = conditioned
        .decoder()
        .forward_input(DecoderInput::frame_conditioned(
            latent.clone(),
            Tensor::ones([1, 1, 3], &device),
        ))
        .unwrap()
        .into_amplitudes();
    let with_zeros = conditioned
        .decoder()
        .forward_input(DecoderInput::frame_conditioned(
            latent,
            Tensor::zeros([1, 1, 3], &device),
        ))
        .unwrap()
        .into_amplitudes();

    assert!(max_abs_diff(with_ones, with_zeros) <= 1e-6);

    let attributed = conditioned
        .decoder()
        .forward_attributed_input(DecoderInput::frame_conditioned(
            signal(1, 2, 3),
            Tensor::ones([1, 1, 3], &device),
        ))
        .unwrap();
    let input_film = attributed
        .render_input_film_attribution(conditioned.synth())
        .unwrap()
        .expect("FiLM decoder retains an all-or-nothing attribution");
    assert_eq!(
        max_abs_diff(
            input_film.total_effect().clone(),
            input_film.total_effect().zeros_like(),
        ),
        0.0
    );
    assert_eq!(
        max_abs_diff(
            input_film.feature_effect().clone(),
            input_film.feature_effect().zeros_like(),
        ),
        0.0
    );
    assert_eq!(
        max_abs_diff(
            input_film.waveform_without_input_film().clone(),
            input_film.waveform_with_zero_conditioning().clone(),
        ),
        0.0
    );
    assert_eq!(input_film.modulation().scale_delta().dims(), [1, 2, 3]);
}

#[test]
fn frame_energy_body_film_preserves_width_and_identity_at_initialization() {
    let mut cfg = matched_config();
    cfg.conditioning = VaeConditioningConfig::frame_energy_body_film(1);
    assert!(cfg.validate().is_ok());

    let device = crate::cpu_device();
    let conditioned = cfg.try_init(&device).unwrap();
    let latent = signal(1, 2, 3);
    let with_ones = conditioned
        .decoder()
        .forward_attributed_input(DecoderInput::frame_conditioned(
            latent.clone(),
            Tensor::ones([1, 1, 3], &device),
        ))
        .unwrap();
    let with_zeros = conditioned
        .decoder()
        .forward_input(DecoderInput::frame_conditioned(
            latent,
            Tensor::zeros([1, 1, 3], &device),
        ))
        .unwrap()
        .into_amplitudes();

    assert!(max_abs_diff(with_ones.output().amplitudes().clone(), with_zeros) <= 1e-6);
    assert!(
        with_ones
            .render_input_film_attribution(conditioned.synth())
            .unwrap()
            .is_none()
    );
    let body_film = with_ones
        .render_body_film_attribution(conditioned.synth())
        .unwrap()
        .expect("body FiLM decoder retains complete attribution");
    assert_eq!(
        max_abs_diff(
            body_film.total_effect().clone(),
            body_film.total_effect().zeros_like(),
        ),
        0.0
    );
    assert_eq!(
        max_abs_diff(
            body_film.waveform_without_body_film().clone(),
            body_film.waveform_with_zero_conditioning().clone(),
        ),
        0.0
    );
    assert_eq!(body_film.modulation().scale_delta().dims(), [1, 4, 12]);
}

#[test]
fn frame_energy_body_film_requires_features_and_streams_equivalently() {
    let mut cfg = matched_config();
    cfg.conditioning = VaeConditioningConfig::frame_energy_body_film(1);
    let vae = cfg.try_init(&crate::cpu_device()).unwrap();
    let latent = signal(1, 2, 5);
    let features = signal(1, 1, 5);
    assert!(vae.decode(latent.clone()).is_err());

    let full = vae
        .decoder()
        .forward_input(DecoderInput::frame_conditioned(
            latent.clone(),
            features.clone(),
        ))
        .unwrap()
        .into_amplitudes();
    let mut cache = vae.decoder().empty_cache(1, &crate::cpu_device());
    let first = vae
        .decoder()
        .forward_streaming_input(
            &mut cache,
            DecoderInput::frame_conditioned(
                latent.clone().narrow(2, 0, 2),
                features.clone().narrow(2, 0, 2),
            ),
        )
        .unwrap()
        .into_amplitudes();
    let second = vae
        .decoder()
        .forward_streaming_input(
            &mut cache,
            DecoderInput::frame_conditioned(latent.narrow(2, 2, 3), features.narrow(2, 2, 3)),
        )
        .unwrap()
        .into_amplitudes();

    assert!(max_abs_diff(Tensor::cat(vec![first, second], 2), full) <= 1e-5);
}

#[test]
fn direct_encoding_rejects_incompatible_waveforms_and_moved_parameters() {
    use burn::module::{ModuleMapper, Param};
    use helena::Error;

    struct MovePointwise;
    impl ModuleMapper for MovePointwise {
        fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
            let dims: [usize; D] = param.lazy_shape().dims();
            if matches!(dims.as_slice(), [_, _, 1]) {
                param.map(|weight| weight.autodiff())
            } else {
                param
            }
        }
    }

    let vae = matched_vae();
    let waveform = signal(1, 1, vae.encoder().total_stride());
    for bad in [
        waveform.clone().autodiff(),
        waveform.clone().cast(burn::tensor::DType::F64),
    ] {
        assert!(matches!(vae.encode(bad.clone()), Err(Error::Validation(_))));
        assert!(matches!(
            vae.encoder().forward(bad),
            Err(Error::Validation(_))
        ));
    }

    // The input projection stays on the waveform device.
    let mixed = vae.encoder().clone().map(&mut MovePointwise);
    assert!(matches!(mixed.forward(waveform), Err(Error::Validation(_))));
}

#[test]
fn decoder_input_rejects_mixed_placement_before_concatenation() {
    let mut cfg = matched_config();
    cfg.conditioning = VaeConditioningConfig::frame_energy(1);
    cfg.decoder.latent_dim = 3;
    let vae = cfg.try_init(&crate::cpu_device()).unwrap();
    let latent = signal(1, 2, 3);
    let features = signal(1, 1, 3);
    for bad in [
        features.clone().autodiff(),
        features.clone().cast(burn::tensor::DType::F64),
    ] {
        assert!(
            cfg.decoder_input(latent.clone(), Some(bad.clone()))
                .is_err()
        );
        assert!(vae.decoder_input(latent.clone(), Some(bad)).is_err());
    }
    assert!(
        vae.decoder_input(latent.autodiff(), Some(features.autodiff()))
            .is_err()
    );
}

fn assert_decoder_input_rejected(
    decoder: &Decoder,
    invalid: impl Fn() -> DecoderInput,
    valid: impl Fn() -> DecoderInput,
) {
    let device = crate::cpu_device();
    let mut cache = decoder.empty_cache(1, &device);
    let mut reference = decoder.empty_cache(1, &device);
    // An invalid block must neither advance a new stream nor reset a live one.
    for _ in 0..2 {
        assert!(matches!(
            decoder.forward_streaming_input(&mut cache, invalid()),
            Err(helena::Error::Validation(_))
        ));
        let retried = decoder
            .forward_streaming_input(&mut cache, valid())
            .unwrap();
        let expected = decoder
            .forward_streaming_input(&mut reference, valid())
            .unwrap();
        assert_eq!(
            max_abs_diff(retried.into_amplitudes(), expected.into_amplitudes()),
            0.0
        );
    }
    assert!(decoder.forward_input(invalid()).is_err());
    assert!(decoder.forward_attributed_input(invalid()).is_err());
    assert!(
        decoder
            .forward_with_latent_skip_ablation_input(invalid())
            .is_err()
    );
}

#[test]
fn empty_decoder_axes_are_rejected_before_film_or_cache_advance() {
    let device = crate::cpu_device();
    for conditioning in [
        VaeConditioningConfig::Disabled,
        VaeConditioningConfig::frame_energy_film(1),
        VaeConditioningConfig::frame_energy_body_film(1),
    ] {
        let cfg = matched_config().with_conditioning(conditioning);
        let decoder = cfg.try_init_decoder(&device).unwrap();
        for [batch, frames] in [[1, 0], [0, 2]] {
            let latent = Tensor::zeros([batch, 2, frames], &device);
            let features = (conditioning != VaeConditioningConfig::Disabled)
                .then(|| Tensor::zeros([batch, 1, frames], &device));
            assert_decoder_input_rejected(
                &decoder,
                || match &features {
                    Some(f) => DecoderInput::frame_conditioned(latent.clone(), f.clone()),
                    None => DecoderInput::latent_only(latent.clone()),
                },
                || {
                    cfg.decoder_input(signal(1, 2, 3), features.as_ref().map(|_| signal(1, 1, 3)))
                        .unwrap()
                },
            );
            assert!(cfg.decoder_input(latent, features).is_err());
        }
    }
}

#[test]
fn rejected_film_placement_does_not_advance_the_cache() {
    for conditioning in [
        VaeConditioningConfig::frame_energy_body_film(1),
        VaeConditioningConfig::frame_energy_film(1),
    ] {
        let mut cfg = matched_config();
        cfg.conditioning = conditioning;
        let vae = cfg.try_init(&crate::cpu_device()).unwrap();
        let latent = signal(1, 2, 3);
        let features = signal(1, 1, 3);
        for bad in [
            features.clone().autodiff(),
            features.clone().cast(burn::tensor::DType::F64),
        ] {
            assert_decoder_input_rejected(
                vae.decoder(),
                || DecoderInput::frame_conditioned(latent.clone(), bad.clone()),
                || DecoderInput::frame_conditioned(latent.clone(), features.clone()),
            );
            assert!(cfg.decoder_input(latent.clone(), Some(bad)).is_err());
        }
    }
}

#[test]
fn rejected_residual_placement_does_not_advance_the_cache() {
    let mut cfg = matched_config();
    cfg.encoder.latent_layout = EncoderLatentLayout::ResidualSplit { residual_dim: 1 };
    cfg.decoder.latent_dim = 1;
    cfg.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(1, 2, 0.25);
    cfg.decoder.fine_detail_head = DecoderFineDetailHead::bounded_latent_skip_mlp(
        vec![8],
        DecoderLatentSkipGain::new(0.25).unwrap(),
    );
    let vae = cfg.try_init(&crate::cpu_device()).unwrap();
    assert_decoder_input_rejected(
        vae.decoder(),
        || DecoderInput::residual_split(signal(1, 1, 3), signal(1, 1, 3).autodiff()),
        || DecoderInput::residual_split(signal(1, 1, 3), signal(1, 1, 3)),
    );
}

#[test]
fn plain_vae_rejects_autodiff_inputs_before_projection() {
    let vae = matched_vae();
    assert!(vae.forward(signal(1, 1, 16).autodiff()).is_err());
    assert_decoder_input_rejected(
        vae.decoder(),
        || DecoderInput::latent_only(signal(1, 2, 3).autodiff()),
        || DecoderInput::latent_only(signal(1, 2, 3)),
    );
}

#[test]
fn rejected_body_film_streaming_input_does_not_advance_the_cache() {
    let mut cfg = matched_config();
    cfg.conditioning = VaeConditioningConfig::frame_energy_body_film(1);
    let device = crate::cpu_device();
    let vae = cfg.try_init(&device).unwrap();
    let latent = signal(1, 2, 2);
    let valid_features = signal(1, 1, 2);
    let invalid_features = signal(1, 1, 1);
    let mut retried_cache = vae.decoder().empty_cache(1, &device);

    assert!(matches!(
        vae.decoder().forward_streaming_input(
            &mut retried_cache,
            DecoderInput::frame_conditioned(latent.clone(), invalid_features),
        ),
        Err(helena::Error::Shape { .. })
    ));
    let retried = vae
        .decoder()
        .forward_streaming_input(
            &mut retried_cache,
            DecoderInput::frame_conditioned(latent.clone(), valid_features.clone()),
        )
        .unwrap()
        .into_amplitudes();

    let mut fresh_cache = vae.decoder().empty_cache(1, &device);
    let fresh = vae
        .decoder()
        .forward_streaming_input(
            &mut fresh_cache,
            DecoderInput::frame_conditioned(latent, valid_features),
        )
        .unwrap()
        .into_amplitudes();

    assert_eq!(max_abs_diff(retried, fresh), 0.0);
}

#[test]
fn frame_energy_film_requires_features_and_streams_equivalently() {
    let mut cfg = matched_config();
    cfg.conditioning = VaeConditioningConfig::frame_energy_film(1);
    let vae = cfg.try_init(&crate::cpu_device()).unwrap();
    let latent = signal(1, 2, 5);
    let features = signal(1, 1, 5);
    assert!(vae.decode(latent.clone()).is_err());
    assert!(matches!(
        vae.decoder().forward(latent.clone()),
        Err(helena::Error::Validation(_))
    ));
    assert!(matches!(
        vae.decoder().forward_attributed(latent.clone()),
        Err(helena::Error::Validation(_))
    ));
    assert!(matches!(
        vae.decoder()
            .forward_with_latent_skip_ablation(latent.clone()),
        Err(helena::Error::Validation(_))
    ));

    let full = vae
        .decoder()
        .forward_input(DecoderInput::frame_conditioned(
            latent.clone(),
            features.clone(),
        ))
        .unwrap()
        .into_amplitudes();
    let mut cache = vae.decoder().empty_cache(1, &crate::cpu_device());
    let first = vae
        .decoder()
        .forward_streaming_input(
            &mut cache,
            DecoderInput::frame_conditioned(
                latent.clone().narrow(2, 0, 2),
                features.clone().narrow(2, 0, 2),
            ),
        )
        .unwrap()
        .into_amplitudes();
    let second = vae
        .decoder()
        .forward_streaming_input(
            &mut cache,
            DecoderInput::frame_conditioned(latent.narrow(2, 2, 3), features.narrow(2, 2, 3)),
        )
        .unwrap()
        .into_amplitudes();

    assert!(max_abs_diff(Tensor::cat(vec![first, second], 2), full) <= 1e-6);
}

#[test]
fn config_validate_rejects_channel_mismatch() {
    let mut cfg = matched_config();
    cfg.encoder.in_channels = 2;
    assert_invalid(&cfg);
}

#[test]
fn config_validate_rejects_direct_waveform_channel_mismatch() {
    let mut cfg = matched_config();
    cfg.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(2, 2, 0.25);
    assert_invalid(&cfg);
}

#[test]
fn config_validate_rejects_direct_waveform_hop_mismatch() {
    let mut cfg = matched_config();
    cfg.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(1, 4, 0.25);
    assert_invalid(&cfg);
}

fn assert_harmonic_synth_rejected(hop: usize, sample_rate: u32) {
    let device = crate::cpu_device();
    let mut cfg = matched_config();
    // The stretched fourth partial is exactly 4 kHz.
    cfg.decoder.fine_detail = DecoderFineDetailConfig::harmonic_source(1, 4, 2, 250.0, 2.0, 0.2);
    cfg.decoder.fine_detail_head = DecoderFineDetailHead::bounded_latent_skip_mlp(
        vec![8],
        DecoderLatentSkipGain::new(0.25).unwrap(),
    );
    cfg.synth.sample_rate = 8_001;
    let good = cfg.synth.try_init(&device).unwrap();
    let mut foreign = cfg.synth.clone().with_hop(hop);
    foreign.sample_rate = sample_rate;
    let bad = foreign.try_init(&device).unwrap();

    for conditioning in [
        VaeConditioningConfig::frame_energy_film(1),
        VaeConditioningConfig::frame_energy_body_film(1),
    ] {
        cfg.conditioning = conditioning;
        let decoder = cfg.try_init_decoder(&device).unwrap();
        let input = || DecoderInput::frame_conditioned(signal(1, 2, 3), signal(1, 1, 3));
        let attributed = decoder.forward_attributed_input(input()).unwrap();
        let output = attributed.output();
        assert!(output.render_fine_detail(&bad).is_err());
        assert!(output.render_carrier(&bad).is_err());
        assert!(
            attributed
                .render_carrier_projection_attribution(&bad)
                .is_err()
        );
        assert!(attributed.render_latent_skip_attribution(&bad).is_err());
        if conditioning == VaeConditioningConfig::frame_energy_film(1) {
            assert!(attributed.render_input_film_attribution(&bad).is_err());
        } else {
            assert!(attributed.render_body_film_attribution(&bad).is_err());
        }
        assert!(
            decoder
                .forward_with_latent_skip_ablation_input(input())
                .unwrap()
                .render_fine_detail_without_latent_skip(&bad)
                .is_err()
        );
        assert!(attributed.into_output().into_waveform(&bad).is_err());

        let mut cache = decoder.empty_cache(1, &device);
        let streamed = decoder
            .forward_streaming_input(&mut cache, input())
            .unwrap();
        assert!(streamed.render_fine_detail(&bad).is_err());
        let carrier = streamed.render_carrier(&good).unwrap();
        let detail = streamed.render_fine_detail(&good).unwrap().unwrap();
        let wave = streamed.into_waveform(&good).unwrap();
        assert_eq!(wave.dims(), [1, 1, 24]);
        assert_eq!(max_abs_diff(wave, carrier + detail), 0.0);
    }
}

#[test]
fn harmonic_outputs_require_the_configured_synth_hop() {
    assert_harmonic_synth_rejected(3, 8_001);
}

#[test]
fn harmonic_outputs_require_highest_partial_below_nyquist() {
    for sample_rate in [8_000, 7_999] {
        assert_harmonic_synth_rejected(2, sample_rate);
    }
}

fn harmonic_at(highest: f64, partials: usize) -> VaeConfig {
    let mut cfg = matched_config();
    cfg.synth.sample_rate = 48_000;
    let fundamental = highest / (partials * partials) as f64;
    cfg.decoder.fine_detail =
        DecoderFineDetailConfig::harmonic_source(1, partials, 2, fundamental, 2.0, 0.2);
    cfg
}

#[test]
fn harmonic_config_checks_requested_and_f32_nyquist() {
    for partials in [1, 4] {
        let cfg = harmonic_at(23_999.999_9, partials);
        assert!(
            matches!(cfg.validate(), Err(helena::Error::Validation(e)) if e.contains("Nyquist"))
        );
        let (encoder, decoder, synth) = parts(&cfg);
        assert!(matches!(Vae::from_parts(encoder, decoder, synth),
            Err(helena::Error::Validation(e)) if e.contains("Nyquist")));
        harmonic_at(f64::from(24_000_f32.next_down()), partials)
            .validate()
            .unwrap();
    }
    // Here the requested limit rounds down to 8_388_608 Hz in f32.
    let mut cfg = harmonic_at(8_388_608.5, 1);
    cfg.synth.sample_rate = 16_777_217;
    assert_invalid(&cfg);
}

#[test]
fn harmonic_standalone_checks_f32_nyquist() {
    for partials in [1, 4] {
        let (_, decoder, synth) = parts(&harmonic_at(23_999.999_9, partials));
        let output = decoder.forward(signal(1, 2, 3)).unwrap();
        assert!(matches!(output.render_fine_detail(&synth),
            Err(helena::Error::Validation(e)) if e.contains("Nyquist")));
        assert!(matches!(output.into_waveform(&synth),
            Err(helena::Error::Validation(e)) if e.contains("Nyquist")));

        let (_, decoder, synth) = parts(&harmonic_at(f64::from(24_000_f32.next_down()), partials));
        let output = decoder.forward(signal(1, 2, 3)).unwrap();
        assert_eq!(output.into_waveform(&synth).unwrap().dims(), [1, 1, 24]);
    }
}

proptest::proptest! {
    #[test]
    fn harmonic_rounding_boundary(rate in 8_000u32..=384_000, eighths in -16i32..=16) {
        // These integer and half-integer limits have an even f32 significand.
        // Exactly halfway from the predecessor rounds up to Nyquist.
        let limit = rate as f32 / 2.0;
        let step = f64::from(limit - limit.next_down());
        let highest = f64::from(limit) + f64::from(eighths) * step / 8.0;
        let mut cfg = harmonic_at(highest, 4);
        cfg.synth.sample_rate = rate;
        proptest::prop_assert_eq!(cfg.validate().is_ok(), eighths < -4);
    }
}

#[test]
fn config_validate_rejects_harmonic_source_channel_mismatch() {
    let mut cfg = matched_config();
    cfg.decoder.fine_detail = DecoderFineDetailConfig::harmonic_source(2, 3, 2, 220.0, 1.0, 0.2);
    assert_invalid(&cfg);
}

#[test]
fn config_validate_rejects_harmonic_source_hop_mismatch() {
    let mut cfg = matched_config();
    cfg.decoder.fine_detail = DecoderFineDetailConfig::harmonic_source(1, 3, 4, 220.0, 1.0, 0.2);
    assert_invalid(&cfg);
}

#[test]
fn config_validate_rejects_harmonic_source_above_nyquist() {
    let mut cfg = matched_config();
    cfg.decoder.fine_detail = DecoderFineDetailConfig::harmonic_source(1, 64, 2, 220.0, 1.0, 0.2);
    assert_invalid(&cfg);
}

#[test]
fn config_validate_rejects_energy_envelope_channel_mismatch() {
    let mut cfg = matched_config();
    cfg.decoder.energy_envelope = DecoderEnergyEnvelopeConfig::per_channel(2, 4.0);
    assert_invalid(&cfg);
}

#[test]
fn config_validate_rejects_weight_normalization_mismatch() {
    let mut cfg = matched_config();
    cfg.encoder.weight_normalization = CausalWeightNormalization::PerOutputChannel;
    assert_invalid(&cfg);
}

#[test]
fn config_validate_rejects_latent_mismatch() {
    let mut cfg = matched_config();
    cfg.decoder.latent_dim = 3;
    assert_invalid(&cfg);
}

#[test]
fn config_validate_rejects_frame_energy_channel_mismatch() {
    let mut cfg = matched_config();
    cfg.conditioning = VaeConditioningConfig::frame_energy(2);
    cfg.decoder.latent_dim = 4;
    assert_invalid(&cfg);
}

#[test]
fn config_validate_rejects_frame_energy_decoder_width_mismatch() {
    let mut cfg = matched_config();
    cfg.conditioning = VaeConditioningConfig::frame_energy(1);
    assert_invalid(&cfg);
}

#[test]
fn config_validate_rejects_frame_energy_film_decoder_width_mismatch() {
    let mut cfg = matched_config();
    cfg.conditioning = VaeConditioningConfig::frame_energy_film(1);
    cfg.decoder.latent_dim = 3;
    let err = cfg.validate().unwrap_err();
    let message = err.to_string();
    assert!(message.contains("resolved decoder input width 2"));
    assert!(message.contains("separate frame_energy_film"));
}

#[test]
fn config_validate_rejects_band_mismatch() {
    let mut cfg = matched_config();
    cfg.synth.bands = 8;
    assert_invalid(&cfg);
}

#[test]
fn config_validate_rejects_rate_mismatch() {
    let mut cfg = matched_config();
    cfg.synth.hop = 4;
    assert_invalid(&cfg);
}

#[test]
fn try_init_rejects_invalid_config() {
    let mut cfg = matched_config();
    cfg.synth.hop = 4;
    let device = crate::cpu_device();
    assert!(matches!(
        cfg.try_init(&device),
        Err(helena::Error::Validation(_))
    ));
}
