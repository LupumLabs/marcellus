use super::*;

#[test]
fn into_parts_yields_owned_submodules() {
    let vae = matched_vae();
    let stride = vae.encoder().total_stride();
    let (encoder, decoder, synth) = vae.into_parts();

    let posterior = encoder.forward(signal(1, 1, stride)).unwrap();
    let wave = decoder
        .forward(posterior.mean)
        .unwrap()
        .into_waveform(&synth)
        .unwrap();
    assert_eq!(wave.dims(), [1, 1, stride]);
}

#[test]
fn from_parts_round_trips_into_parts() {
    let (encoder, decoder, synth) = matched_vae().into_parts();
    let vae = Vae::from_parts(encoder, decoder, synth).expect("matched parts reassemble");
    let stride = vae.encoder().total_stride();
    let (recon, _) = vae.forward(signal(1, 1, 2 * stride)).unwrap();
    assert_eq!(recon.dims(), [1, 1, 2 * stride]);
}

#[test]
fn reassembly_rejects_combined_weight_budget_before_initialization() {
    use burn::module::{ModuleMapper, Param};

    struct Lazy;
    impl ModuleMapper for Lazy {
        fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
            let fail = |_: &Device, _: bool| -> Tensor<D> { panic!("oversized VAE initialized") };
            Param::uninitialized(p.id, fail, p.lazy_device(), false, p.lazy_shape())
        }
    }

    let mut cfg = matched_config();
    cfg.encoder.base_channels = 3_000;
    cfg.decoder.stages[1].out_channels = 3_000;
    assert!(cfg.validate().is_err());
    let (encoder, decoder, synth) = parts(&cfg);
    assert!(matches!(
        Vae::from_parts(encoder.map(&mut Lazy), decoder.map(&mut Lazy), synth),
        Err(helena::Error::Validation(msg)) if msg.contains("learned f32 parameters")
    ));
}

#[test]
fn from_parts_rejects_different_autodiff_modes_on_same_hardware() {
    let (encoder, decoder, synth) = matched_vae().into_parts();
    assert!(Vae::from_parts(encoder.train(), decoder, synth).is_err());
}

#[test]
fn from_conditioned_parts_rejects_film_feature_width_mismatch() {
    let device = crate::cpu_device();

    let mut mono = matched_config();
    mono.conditioning = VaeConditioningConfig::frame_energy_film(1);
    let (mono_encoder, _, mono_synth) = mono.try_init(&device).unwrap().into_parts();

    let mut stereo = matched_config();
    stereo.encoder.in_channels = 2;
    stereo.synth.channels = 2;
    stereo.synth.bands = 2;
    stereo.conditioning = VaeConditioningConfig::frame_energy_film(2);
    let (_, stereo_decoder, _) = stereo.try_init(&device).unwrap().into_parts();

    let err = Vae::from_conditioned_parts(
        mono_encoder,
        stereo_decoder,
        mono_synth,
        VaeConditioningConfig::frame_energy_film(1),
    )
    .err()
    .expect("mismatched FiLM feature widths must fail composition");
    assert!(err.to_string().contains(
        "decoder input FiLM feature width Some(2) must equal conditioning feature width Some(1)"
    ));
}

#[test]
fn from_conditioned_parts_rejects_body_film_feature_width_mismatch() {
    let device = crate::cpu_device();

    let mut mono = matched_config();
    mono.conditioning = VaeConditioningConfig::frame_energy_body_film(1);
    let (mono_encoder, _, mono_synth) = mono.try_init(&device).unwrap().into_parts();

    let mut stereo = matched_config();
    stereo.encoder.in_channels = 2;
    stereo.synth.channels = 2;
    stereo.synth.bands = 2;
    stereo.conditioning = VaeConditioningConfig::frame_energy_body_film(2);
    let (_, stereo_decoder, _) = stereo.try_init(&device).unwrap().into_parts();

    let err = Vae::from_conditioned_parts(
        mono_encoder,
        stereo_decoder,
        mono_synth,
        VaeConditioningConfig::frame_energy_body_film(1),
    )
    .err()
    .expect("mismatched body FiLM feature widths must fail composition");
    assert!(err.to_string().contains(
        "decoder body FiLM feature width Some(2) must equal conditioning feature width Some(1)"
    ));
}

#[test]
fn from_parts_rejects_channel_mismatch() {
    let mut cfg = matched_config();
    cfg.encoder.in_channels = 2;
    let (e, d, s) = parts(&cfg);
    assert!(Vae::from_parts(e, d, s).is_err());
}

#[test]
fn from_parts_rejects_weight_normalization_mismatch() {
    let mut cfg = matched_config();
    cfg.encoder.weight_normalization = CausalWeightNormalization::PerOutputChannel;
    let (e, d, s) = parts(&cfg);
    assert!(Vae::from_parts(e, d, s).is_err());
}

#[test]
fn from_parts_rejects_latent_mismatch() {
    let mut cfg = matched_config();
    cfg.decoder.latent_dim = 3;
    let (e, d, s) = parts(&cfg);
    assert!(Vae::from_parts(e, d, s).is_err());
}

#[test]
fn from_parts_rejects_band_mismatch() {
    let mut cfg = matched_config();
    cfg.synth.bands = 8;
    let (e, d, s) = parts(&cfg);
    assert!(Vae::from_parts(e, d, s).is_err());
}

#[test]
fn from_parts_rejects_factorized_carrier_channel_mismatch() {
    let mut cfg = matched_config();
    cfg.decoder.carrier =
        DecoderCarrierConfig::shape_and_level(2, DecoderCarrierLevel::new(0.25).unwrap());
    let (encoder, decoder, synth) = parts(&cfg);

    let error = Vae::from_parts(encoder, decoder, synth)
        .err()
        .expect("reload composition must reject a mismatched carrier channel count");
    assert!(
        error
            .to_string()
            .contains("shape_and_level carrier channels 2 must equal synth channels 1")
    );
}

#[test]
fn from_parts_rejects_rate_mismatch() {
    let mut cfg = matched_config();
    cfg.synth.hop = 4;
    let (e, d, s) = parts(&cfg);
    assert!(Vae::from_parts(e, d, s).is_err());
}

#[test]
fn from_parts_rejects_direct_waveform_fine_detail_mismatch() {
    let mut cfg = matched_config();
    cfg.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(1, 4, 0.25);
    let (e, d, s) = parts(&cfg);
    assert!(Vae::from_parts(e, d, s).is_err());
}

#[test]
fn from_parts_rejects_harmonic_source_fine_detail_mismatch() {
    let mut cfg = matched_config();
    cfg.decoder.fine_detail = DecoderFineDetailConfig::harmonic_source(1, 4, 4, 220.0, 1.0, 0.2);
    let (e, d, s) = parts(&cfg);
    assert!(Vae::from_parts(e, d, s).is_err());
}

#[test]
fn from_parts_rejects_harmonic_source_above_nyquist() {
    let mut cfg = matched_config();
    cfg.decoder.fine_detail = DecoderFineDetailConfig::harmonic_source(1, 64, 2, 220.0, 1.0, 0.2);
    let (e, d, s) = parts(&cfg);
    assert!(Vae::from_parts(e, d, s).is_err());
}
