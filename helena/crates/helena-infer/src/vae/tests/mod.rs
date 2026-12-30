use super::*;
use crate::LatentControlSurface;
use helena::laws::streaming_matches_offline;
use helena::{LatentBlock, PushOutcome, StreamSession, StreamingDecoder, TokenGrid, Tokens};
use helena_model::{
    DecoderConfig, DecoderEnergyEnvelopeConfig, DecoderFineDetailConfig, DecoderFineDetailHead,
    DecoderLatentSkipGain, DecoderStageConfig, EncoderConfig, EncoderLatentLayout,
    EncoderStageConfig, NoiseBandSynthConfig, VaeConditioningConfig, VaeConfig,
    VaeFrameConditioning,
};

mod stream_protocol;

/// A tiny VAE whose encoder total stride (`4 · 2 = 8`) equals decoder
/// `total_upsample (2 · 2 = 4)` · synth `hop (2)`, so a reconstruction
/// regains its input length.
fn tiny_config() -> VaeConfig {
    let encoder = EncoderConfig::new(
        2,
        vec![EncoderStageConfig::new(4, 4), EncoderStageConfig::new(8, 2)],
    )
    .with_in_channels(1)
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let decoder = DecoderConfig::new(
        2,
        vec![DecoderStageConfig::new(8, 2), DecoderStageConfig::new(4, 2)],
        4,
    )
    .with_base_channels(4)
    .with_dilations(vec![1])
    .with_kernel_size(3);
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    VaeConfig::new(encoder, decoder, synth)
}

#[test]
fn inference_rejects_an_autodiff_device_or_model_on_the_same_hardware() {
    let plain = helena_model::cpu_device();
    let training = plain.clone().autodiff();
    let plain_model = tiny_config().try_init(&plain).unwrap();
    let training_model = tiny_config().try_init(&training).unwrap();
    assert!(matches!(
        VaeCodec::new(plain_model, training),
        Err(Error::Validation(_))
    ));
    assert!(matches!(
        VaeCodec::new(training_model, plain),
        Err(Error::Validation(_))
    ));
}

#[test]
fn host_readback_rejects_a_wrong_dtype_without_converting_it() {
    let device = helena_model::cpu_device();
    let tensor = BurnTensor::<1>::ones([2], &device);
    assert!(tensor_vec(tensor.clone().cast(DType::F64), "test").is_err());
    assert_eq!(tensor_vec(tensor, "test").unwrap(), [1.0, 1.0]);
}

fn codec(seed: u64) -> VaeCodec {
    codec_with_block(seed, Frames(1))
}

fn codec_with_block(seed: u64, block: Frames) -> VaeCodec {
    let device = helena_model::cpu_device();
    device.seed(seed);
    VaeCodec::with_block(tiny_config().try_init(&device).unwrap(), device, block).unwrap()
}

fn attribution_codec(seed: u64) -> VaeCodec {
    let device = helena_model::cpu_device();
    device.seed(seed);
    let mut config = tiny_config();
    config.decoder = config
        .decoder
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 1.0))
        .with_energy_envelope(DecoderEnergyEnvelopeConfig::per_channel(1, 4.0));
    VaeCodec::new(config.try_init(&device).unwrap(), device).unwrap()
}

fn latent_skip_attribution_codec(seed: u64) -> VaeCodec {
    let device = helena_model::cpu_device();
    device.seed(seed);
    let mut config = tiny_config();
    config.decoder = config
        .decoder
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 1.0))
        .with_fine_detail_head(DecoderFineDetailHead::latent_skip_mlp(vec![4]));
    VaeCodec::new(config.try_init(&device).unwrap(), device).unwrap()
}

fn bounded_latent_skip_attribution_codec(seed: u64) -> VaeCodec {
    let device = helena_model::cpu_device();
    device.seed(seed);
    let mut config = tiny_config();
    config.decoder = config
        .decoder
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 1.0))
        .with_fine_detail_head(DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![4],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ));
    VaeCodec::new(config.try_init(&device).unwrap(), device).unwrap()
}

fn frame_conditioned_codec(seed: u64) -> VaeCodec {
    let device = helena_model::cpu_device();
    device.seed(seed);
    let mut config = tiny_config();
    config.conditioning = VaeConditioningConfig::frame_energy(1);
    config.decoder.latent_dim = 3;
    VaeCodec::new(config.try_init(&device).unwrap(), device).unwrap()
}

fn frame_film_codec(seed: u64) -> VaeCodec {
    let device = helena_model::cpu_device();
    device.seed(seed);
    let mut config = tiny_config();
    config.conditioning = VaeConditioningConfig::frame_energy_film(1);
    VaeCodec::new(config.try_init(&device).unwrap(), device).unwrap()
}

fn frame_body_film_codec(seed: u64) -> VaeCodec {
    let device = helena_model::cpu_device();
    device.seed(seed);
    let mut config = tiny_config();
    config.conditioning = VaeConditioningConfig::frame_energy_body_film(1);
    VaeCodec::new(config.try_init(&device).unwrap(), device).unwrap()
}

fn latent(codec: &VaeCodec, frames: usize, values: Vec<f32>) -> Latent<Continuous> {
    Latent::new(
        FrameSeq::new(frames, codec.latent_dim(), values).unwrap(),
        codec.time_base(),
    )
}

#[test]
fn decodes_continuous_latent_to_waveform() {
    let codec = codec(0);
    let latent = latent(&codec, 3, vec![0.0; 6]);

    let pcm = codec.decode(&latent).unwrap();

    assert_eq!(pcm.rate().get(), 16_000);
    assert_eq!(pcm.channels(), 1);
    // 3 latent frames * total_stride 8 samples/frame.
    assert_eq!(pcm.frames(), 24);
    assert!(pcm.samples().iter().all(|s| s.is_finite()));
}

#[test]
fn decode_rejects_a_clock_mismatch() {
    let codec = codec(4);
    let other = TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        std::num::NonZeroU32::new(8).unwrap(),
    );
    let latent = Latent::new(FrameSeq::new(1, 2, vec![0.0, 0.0]).unwrap(), other);
    assert!(matches!(
        codec.decode(&latent),
        Err(Error::ClockMismatch { .. })
    ));
}

#[test]
fn frame_conditioned_codec_rejects_latent_only_decode() {
    let codec = frame_conditioned_codec(12);
    let input = latent(&codec, 1, vec![0.0; 2]);

    assert_eq!(codec.latent_dim(), 2);
    assert!(matches!(codec.decode(&input), Err(Error::Validation(_))));
    assert!(matches!(
        codec.decode_attribution_batch(std::slice::from_ref(&input)),
        Err(Error::Validation(_))
    ));

    let session = codec.open();
    let block = LatentBlock::new(input.repr().clone());
    assert!(matches!(
        session.push(&block),
        PushOutcome::Refused {
            reason: VaePushRefusal::FrameConditioning,
            ..
        }
    ));
}

#[test]
fn frame_conditioned_codec_decodes_with_explicit_frame_energy() {
    let codec = frame_conditioned_codec(13);
    let input = latent(&codec, 2, vec![0.0, 0.1, 0.2, 0.3]);
    let original = Pcm::new(codec.rate, ChannelLayout::Mono, vec![0.25; 16]).unwrap();
    let samples_per_frame = usize::try_from(codec.time_base().stride().get()).unwrap();
    let conditioning =
        VaeFrameConditioning::frame_energy(1, original.samples(), samples_per_frame).unwrap();
    let inputs = [VaeDecodeInput::frame_conditioned(&input, &conditioning)];

    let decoded = codec.decode_conditioned_batch(&inputs).unwrap();
    let attribution = codec.decode_attribution_conditioned_batch(&inputs).unwrap();

    assert_eq!(decoded.len(), 1);
    assert_eq!(decoded[0].frames(), 16);
    assert_eq!(attribution[0].waveform(), &decoded[0]);
}

#[test]
fn frame_film_codec_decodes_and_attributes_explicit_frame_energy() {
    let codec = frame_film_codec(15);
    let input = latent(&codec, 2, vec![0.0, 0.1, 0.2, 0.3]);
    let original = Pcm::new(codec.rate, ChannelLayout::Mono, vec![0.25; 16]).unwrap();
    let samples_per_frame = usize::try_from(codec.time_base().stride().get()).unwrap();
    let conditioning =
        VaeFrameConditioning::frame_energy(1, original.samples(), samples_per_frame).unwrap();
    let inputs = [VaeDecodeInput::frame_conditioned(&input, &conditioning)];

    let decoded = codec.decode_conditioned_batch(&inputs).unwrap();
    let attribution = codec.decode_attribution_conditioned_batch(&inputs).unwrap();

    assert_eq!(decoded[0].frames(), 16);
    assert_eq!(attribution[0].waveform(), &decoded[0]);
    let input_film = attribution[0]
        .input_film()
        .expect("frame-energy FiLM decode retains attribution");
    assert_eq!(input_film.waveform_without_input_film(), &decoded[0]);
    assert_eq!(input_film.waveform_with_zero_conditioning(), &decoded[0]);
    assert!(
        input_film
            .total_effect()
            .samples()
            .iter()
            .all(|&x| x == 0.0)
    );
    assert!(
        input_film
            .zero_conditioning_effect()
            .samples()
            .iter()
            .all(|&x| x == 0.0)
    );
    assert!(
        input_film
            .feature_effect()
            .samples()
            .iter()
            .all(|&x| x == 0.0)
    );
    let modulation = input_film.modulation();
    assert_eq!(modulation.latent_dim(), 2);
    assert_eq!(modulation.frames(), 2);
    for stats in [
        modulation.scale_delta(),
        modulation.shift(),
        modulation.zero_conditioning_scale_delta(),
        modulation.zero_conditioning_shift(),
        modulation.feature_scale_delta(),
        modulation.feature_shift(),
    ] {
        assert_eq!(
            [stats.min(), stats.mean(), stats.max(), stats.rms()],
            [0.0; 4]
        );
    }
}

#[test]
fn frame_body_film_codec_attributes_post_upsampling_modulation() {
    let codec = frame_body_film_codec(16);
    let input = latent(&codec, 2, vec![0.0, 0.1, 0.2, 0.3]);
    let original = Pcm::new(codec.rate, ChannelLayout::Mono, vec![0.25; 16]).unwrap();
    let samples_per_frame = usize::try_from(codec.time_base().stride().get()).unwrap();
    let conditioning =
        VaeFrameConditioning::frame_energy(1, original.samples(), samples_per_frame).unwrap();
    let inputs = [VaeDecodeInput::frame_conditioned(&input, &conditioning)];

    let decoded = codec.decode_conditioned_batch(&inputs).unwrap();
    let attribution = codec.decode_attribution_conditioned_batch(&inputs).unwrap();

    assert!(attribution[0].input_film().is_none());
    let body_film = attribution[0]
        .body_film()
        .expect("frame-energy body FiLM decode retains attribution");
    assert_eq!(body_film.waveform_without_body_film(), &decoded[0]);
    assert_eq!(body_film.waveform_with_zero_conditioning(), &decoded[0]);
    assert!(body_film.total_effect().samples().iter().all(|&x| x == 0.0));
    let modulation = body_film.modulation();
    assert_eq!(modulation.body_channels(), 4);
    assert_eq!(modulation.frames(), 8);
    assert_eq!(modulation.scale_delta().rms(), 0.0);
    assert_eq!(modulation.feature_shift().rms(), 0.0);
}

#[test]
fn frame_conditioned_codec_decodes_generated_controls_with_constant_frame_energy() {
    let codec = frame_conditioned_codec(14);
    let input = latent(&codec, 2, vec![0.0, 0.1, 0.2, 0.3]);
    let conditioning = GeneratedDecodeConditioning::frame_energy_constant(1, 0.0).unwrap();

    let decoded = codec
        .decode_generated_batch(std::slice::from_ref(&input), conditioning)
        .unwrap();

    assert_eq!(decoded.len(), 1);
    assert_eq!(decoded[0].frames(), 16);
    assert!(matches!(
        codec.decode_generated_batch(&[input], GeneratedDecodeConditioning::latent_only()),
        Err(Error::Validation(_))
    ));
}

#[test]
fn frame_body_film_codec_decodes_generated_controls_with_constant_frame_energy() {
    let codec = frame_body_film_codec(17);
    let input = latent(&codec, 2, vec![0.0, 0.1, 0.2, 0.3]);
    let conditioning = GeneratedDecodeConditioning::frame_energy_constant(1, 0.0).unwrap();

    let decoded = codec
        .decode_generated_batch(std::slice::from_ref(&input), conditioning)
        .unwrap();

    assert_eq!(decoded[0].frames(), 16);
    assert!(matches!(
        codec.decode_generated_batch(&[input], GeneratedDecodeConditioning::latent_only()),
        Err(Error::Validation(_))
    ));
}

#[test]
fn decodes_projected_control_path() {
    let codec = codec(5);
    let surface = LatentControlSurface::new([0.0, 0.0], vec![vec![1.0, 0.0]]).unwrap();
    let controls = helena::Tensor::new([2, 1], vec![0.0, 0.5]).unwrap();
    let seq = surface.project_path(&controls).unwrap();
    let latent = Latent::new(seq, codec.time_base());

    let pcm = codec.decode(&latent).unwrap();

    assert_eq!(pcm.frames(), 16);
    assert!(pcm.samples().iter().all(|s| s.is_finite()));
}

#[test]
fn batched_decode_matches_single_decode_order() {
    let codec = codec(7);
    let first = latent(&codec, 2, vec![0.0, 0.1, 0.2, 0.3]);
    let second = latent(&codec, 2, vec![0.4, 0.5, 0.6, 0.7]);

    let expected = vec![
        codec.decode(&first).unwrap(),
        codec.decode(&second).unwrap(),
    ];
    let actual = codec.decode_batch(&[first, second]).unwrap();

    assert_eq!(actual, expected);
}

#[test]
fn attribution_waveform_matches_batched_decode_order() {
    let codec = codec(8);
    let first = latent(&codec, 2, vec![0.0, 0.1, 0.2, 0.3]);
    let second = latent(&codec, 2, vec![0.4, 0.5, 0.6, 0.7]);

    let expected = codec
        .decode_batch(&[first.clone(), second.clone()])
        .unwrap();
    let actual = codec
        .decode_attribution_batch(&[first, second])
        .unwrap()
        .into_iter()
        .map(|attribution| attribution.waveform().clone())
        .collect::<Vec<_>>();

    assert_eq!(actual, expected);
}

#[test]
fn attribution_reports_optional_strata_and_energy_stats() {
    let codec = attribution_codec(10);
    let input = latent(&codec, 2, vec![0.0, 0.1, 0.2, 0.3]);

    let attribution = codec.decode_attribution_batch(&[input]).unwrap().remove(0);

    assert_eq!(attribution.waveform().frames(), 16);
    assert_eq!(attribution.carrier().frames(), 16);
    let carrier_projection = attribution.carrier_projection();
    for component in [
        carrier_projection.weight_only(),
        carrier_projection.temporally_centered_weight_only(),
        carrier_projection.bias_only(),
    ] {
        assert_eq!(component.frames(), 16);
        assert!(component.samples().iter().all(|sample| sample.is_finite()));
    }
    for ((&carrier, &weight_only), &bias_only) in attribution
        .carrier()
        .samples()
        .iter()
        .zip(carrier_projection.weight_only().samples())
        .zip(carrier_projection.bias_only().samples())
    {
        assert!((carrier - weight_only - bias_only).abs() < 1e-6);
    }
    assert_eq!(attribution.fine_detail().unwrap().frames(), 16);
    let energy = attribution.energy_envelope().unwrap();
    assert_eq!(energy.frames(), 8);
    assert_eq!(energy.channels().len(), 1);
    let channel = energy.channels()[0];
    assert_eq!(channel.channel(), 0);
    assert!(channel.min() > 0.0);
    assert!(channel.min() <= channel.mean());
    assert!(channel.mean() <= channel.max());
}

#[test]
fn attribution_isolates_the_post_bound_latent_skip_effect() {
    let codec = latent_skip_attribution_codec(15);
    let input = latent(&codec, 2, vec![0.0, 0.1, 0.2, 0.3]);

    let attribution = codec.decode_attribution_batch(&[input]).unwrap().remove(0);
    let fine_detail = attribution.fine_detail().unwrap();
    let latent_skip = attribution.latent_skip().unwrap();

    assert_eq!(latent_skip.bounded_gain(), None);
    assert!(latent_skip.bounded().is_none());

    assert_eq!(
        latent_skip.fine_detail_without_latent_skip().frames(),
        fine_detail.frames()
    );
    for ((&combined, &without_skip), &effect) in fine_detail
        .samples()
        .iter()
        .zip(latent_skip.fine_detail_without_latent_skip().samples())
        .zip(latent_skip.effect().samples())
    {
        assert!((combined - without_skip - effect).abs() < 1e-6);
    }
}

#[test]
fn attribution_reports_bounded_latent_skip_gain_as_one_typed_value() {
    let codec = bounded_latent_skip_attribution_codec(16);
    let input = latent(&codec, 2, vec![0.0, 0.1, 0.2, 0.3]);

    let attribution = codec.decode_attribution_batch(&[input]).unwrap().remove(0);
    let gain = attribution
        .latent_skip()
        .unwrap()
        .bounded_gain()
        .expect("bounded head reports its gain");

    assert_eq!(gain.maximum_absolute(), 0.25);
    assert_eq!(gain.effective(), 0.0);
    assert_eq!(gain.absolute_fraction_of_maximum(), 0.0);
    let bounded = attribution
        .latent_skip()
        .unwrap()
        .bounded()
        .expect("bounded head reports its forced-gain effects");
    assert_eq!(bounded.gain(), gain);
    for effect in [
        bounded.positive_maximum_effect(),
        bounded.negative_maximum_effect(),
    ] {
        assert_eq!(effect.frames(), 16);
        assert!(effect.samples().iter().all(|sample| sample.is_finite()));
        assert!(effect.samples().iter().any(|sample| *sample != 0.0));
    }
    let decomposition = bounded
        .projection_decomposition()
        .expect("biased projection reports its parameter decomposition");
    assert_ne!(
        decomposition.weight_only().positive_maximum_effect(),
        bounded.positive_maximum_effect()
    );
    for component in [
        decomposition.temporally_centered_weight_only(),
        decomposition.bias_only(),
    ] {
        for effect in [
            component.positive_maximum_effect(),
            component.negative_maximum_effect(),
        ] {
            assert_eq!(effect.frames(), 16);
            assert!(effect.samples().iter().all(|sample| sample.is_finite()));
            assert!(effect.samples().iter().any(|sample| *sample != 0.0));
        }
    }
}

#[test]
fn encode_is_deterministic_posterior_mean() {
    let codec = codec(1);
    let pcm = Pcm::new(codec.rate, ChannelLayout::Mono, vec![0.1; 16]).unwrap();

    let first = codec.encode(&pcm).unwrap();
    let second = codec.encode(&pcm).unwrap();

    assert_eq!(first, second);
    assert_eq!((first.repr().frames(), first.repr().dim()), (2, 2));
    assert_eq!(first.time_base(), codec.time_base());
}

#[test]
fn encode_decode_clocks_agree() {
    let codec = codec(9);
    let pcm = Pcm::new(codec.rate, ChannelLayout::Mono, vec![0.05; 16]).unwrap();
    let encoded = codec.encode(&pcm).unwrap();
    // The roundtrip stays on one clock, so decode accepts the encoder output.
    assert!(codec.decode(&encoded).is_ok());
}

#[test]
fn samples_mean_kl_by_latent_dimension() {
    let codec = codec(6);
    let pcm = Pcm::new(codec.rate, ChannelLayout::Mono, vec![0.1; 16]).unwrap();

    let mean_kl = codec.mean_kl_by_latent_dim(&pcm).unwrap();

    assert_eq!(mean_kl.len(), 2);
    assert!(
        mean_kl
            .iter()
            .all(|value| value.is_finite() && *value >= 0.0)
    );
}

#[test]
fn rejects_invalid_decode_latents() {
    let codec = codec(2);
    // Wrong latent width (3 != 2) on the codec clock.
    let wrong_width = Latent::new(
        FrameSeq::new(1, 3, vec![0.0; 3]).unwrap(),
        codec.time_base(),
    );
    assert!(matches!(
        codec.decode(&wrong_width),
        Err(Error::Shape { .. })
    ));
    // Zero-frame latent.
    let empty = Latent::new(FrameSeq::new(0, 2, Vec::new()).unwrap(), codec.time_base());
    assert!(codec.decode(&empty).is_err());
}

#[test]
fn encode_rejects_incompatible_pcm() {
    let codec = codec(3);
    // Wrong rate.
    assert!(
        codec
            .encode(
                &Pcm::new(
                    SampleRate::try_from(8_000).unwrap(),
                    ChannelLayout::Mono,
                    vec![0.0; 8]
                )
                .unwrap()
            )
            .is_err()
    );
    // Wrong layout.
    assert!(
        codec
            .encode(&Pcm::new(codec.rate, ChannelLayout::Stereo, vec![0.0; 16]).unwrap())
            .is_err()
    );
    // Frame count not a multiple of the encoder stride (8).
    assert!(
        codec
            .encode(&Pcm::new(codec.rate, ChannelLayout::Mono, vec![0.0; 7]).unwrap())
            .is_err()
    );
}

// Token latents cannot even be constructed for a `VaeCodec` - it is
// `AudioDecoder<Continuous>`, so a `Latent<Tokens>` is a compile error at the
// seam, not a runtime rejection. This asserts the type-level guard exists.
#[allow(dead_code)]
fn token_latent_is_a_type_error() {
    let _ = |grid: TokenGrid, tb: TimeBase| Latent::<Tokens>::new(grid, tb);
}

// The pure-carrier fixture exercises the incremental implementation of the law.
#[test]
fn streaming_matches_offline_on_cpu() {
    // Block of 2 latent frames; a 6-frame latent is a whole 3 blocks.
    let codec = codec_with_block(11, Frames(2));
    assert!(
        codec.open().is_incremental(),
        "pure-carrier config must select the O(n) incremental path"
    );
    let values: Vec<f32> = (0..12).map(|i| (i as f32 * 0.13).sin() * 0.4).collect();
    let latent = latent(&codec, 6, values);

    streaming_matches_offline(&codec, &latent).expect("VAE streaming must equal offline decode");
}

#[test]
fn streaming_law_holds_for_single_frame_blocks() {
    // One latent frame expands to four amplitude frames in this fixture.
    let codec = codec(13);
    assert!(codec.open().is_incremental());
    let values: Vec<f32> = (0..8).map(|i| (i as f32 * 0.21).cos() * 0.3).collect();
    let latent = latent(&codec, 4, values);

    streaming_matches_offline(&codec, &latent).expect("single-frame-block streaming law");
}

#[test]
fn streaming_law_holds_across_the_noise_table_boundary() {
    // 10 latent frames × total stride 8 = 80 samples > noise_len 64, so
    // the incremental renders cross (and wrap) the noise-table boundary at
    // a nonzero phase - the tiling case `forward_from` must anchor.
    let codec = codec_with_block(19, Frames(2));
    assert!(codec.open().is_incremental());
    let values: Vec<f32> = (0..20).map(|i| (i as f32 * 0.17).sin() * 0.5).collect();
    let latent = latent(&codec, 10, values);

    streaming_matches_offline(&codec, &latent).expect("streaming law across the noise-table wrap");
}

/// A non-pure-carrier config (attenuated carrier) must fall back to the
/// recompute-from-start path - `forward_from` anchors only the raw noise
/// carrier - and the law must still hold there (the fallback reuses
/// `Vae::decode`, bit-exact for any config).
#[test]
fn fallback_streaming_law_holds_for_attenuated_carrier() {
    let device = helena_model::cpu_device();
    device.seed(23);
    let mut config = tiny_config();
    config.decoder = config.decoder.with_noise_band_gain(0.5);
    let codec = VaeCodec::with_block(config.try_init(&device).unwrap(), device, Frames(2)).unwrap();
    assert!(
        !codec.open().is_incremental(),
        "an attenuated carrier must select the recompute fallback"
    );
    let values: Vec<f32> = (0..12).map(|i| (i as f32 * 0.11).cos() * 0.4).collect();
    let latent = latent(&codec, 6, values);

    streaming_matches_offline(&codec, &latent).expect("fallback streaming law");
}

#[test]
fn fallback_streaming_law_holds_for_energy_envelope() {
    let device = helena_model::cpu_device();
    device.seed(29);
    let mut config = tiny_config();
    config.decoder.energy_envelope = DecoderEnergyEnvelopeConfig::per_channel(1, 4.0);
    let codec = VaeCodec::with_block(config.try_init(&device).unwrap(), device, Frames(2)).unwrap();
    assert!(
        !codec.open().is_incremental(),
        "an output-energy envelope must select the recompute fallback"
    );
    let values: Vec<f32> = (0..12).map(|i| (i as f32 * 0.13).sin() * 0.4).collect();
    let latent = latent(&codec, 6, values);

    streaming_matches_offline(&codec, &latent).expect("energy-envelope fallback streaming law");
}

#[test]
fn residual_split_fallback_streaming_matches_offline() {
    let device = helena_model::cpu_device();
    device.seed(31);
    let mut config = tiny_config();
    config.encoder.latent_dim = 3;
    config.encoder.latent_layout = EncoderLatentLayout::ResidualSplit { residual_dim: 1 };
    config.decoder.fine_detail = DecoderFineDetailConfig::direct_waveform(1, 2, 1.0);
    config.decoder.fine_detail_head = DecoderFineDetailHead::bounded_latent_skip_mlp(
        vec![4],
        DecoderLatentSkipGain::new(0.25).unwrap(),
    );
    let codec = VaeCodec::with_block(config.try_init(&device).unwrap(), device, Frames(2)).unwrap();
    assert!(
        !codec.open().is_incremental(),
        "a residual-split fine-detail decoder must select the recompute fallback"
    );
    let values: Vec<f32> = (0..18).map(|i| (i as f32 * 0.07).sin() * 0.4).collect();
    let latent = latent(&codec, 6, values);

    streaming_matches_offline(&codec, &latent).expect("residual-split fallback streaming law");
}

#[test]
fn stream_push_rejects_wrong_block_length() {
    let codec = codec_with_block(17, Frames(2));
    let session = codec.open();
    // One frame where the spec demands two.
    let block = LatentBlock::new(FrameSeq::new(1, 2, vec![0.0, 0.0]).unwrap());
    assert!(matches!(
        session.push(&block),
        PushOutcome::Refused {
            reason: VaePushRefusal::BlockFrames {
                expected: Frames(2),
                actual: Frames(1)
            },
            ..
        }
    ));
}

/// A test recipe fingerprint minted through serde (no full experiment spec
/// needed), matching the model crate's checkpoint tests.
fn recipe(hex: &str) -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(format!("sha256:{hex}"))).unwrap()
}

/// Reload a saved checkpoint as a codec via `load_trained_vae_codec`,
/// self-contained (no `helena-train`): build a VAE, stage its keyed weights
/// and a versioned sidecar carrying a typed recipe fingerprint (the model
/// crate's own checkpoint API), then reload gated on that fingerprint.
#[test]
fn loads_checkpoint_as_codec() {
    use helena_model::checkpoint::stage_weights;
    use helena_model::{CheckpointMeta, VaeCheckpointMeta, VaeParams};

    let device = helena_model::cpu_device();
    device.seed(3);
    let config = tiny_config();
    let vae = config.try_init(&device).unwrap();
    let latent = latent(
        &VaeCodec::new(config.try_init(&device).unwrap(), device).unwrap(),
        1,
        vec![0.0, 0.0],
    );

    let dir = tempfile::tempdir().unwrap();
    let (encoder, decoder, _synth) = vae.into_parts();
    let params = VaeParams::from_parts(encoder, decoder);
    let weights_file = stage_weights(dir.path(), &params, 1).unwrap();
    let recipe_fp = recipe(&"a".repeat(64));
    let meta = VaeCheckpointMeta {
        provenance: CheckpointMeta::new("run", 1, recipe_fp, weights_file).unwrap(),
        config,
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    };
    meta.save(dir.path().join(helena_model::VAE_META_FILE))
        .unwrap();

    let (meta, codec) = load_trained_vae_codec(dir.path(), &recipe_fp).unwrap();

    assert_eq!(meta.provenance.step, 1);
    assert_eq!(codec.latent_dim(), 2);
    assert!(codec.decode(&latent).is_ok());

    // A different recipe fingerprint is rejected before any weight loads.
    assert!(load_trained_vae_codec(dir.path(), &recipe(&"b".repeat(64))).is_err());
}

#[test]
fn residual_codec_checks_metadata_and_capacity_before_initialization() {
    use burn::module::{Module, ModuleMapper, Param};
    use helena_model::{
        CausalResidualDecoderConfig, CausalResidualDecoderStageConfig, CheckpointMeta,
        ResidualMaximumAmplitude, ResidualProbeCheckpointMeta, VaeCheckpointMeta,
    };

    struct WideResidual;
    impl ModuleMapper for WideResidual {
        fn map_float<const D: usize>(&mut self, p: Param<BurnTensor<D>>) -> Param<BurnTensor<D>> {
            let mut shape = p.lazy_shape();
            if shape.iter().copied().eq([4, 4, 9]) {
                shape = [16_384_usize, 16_384, 9].into();
            }
            Param::uninitialized(
                p.id,
                |_, _| panic!("residual decoder initialized before admission"),
                p.lazy_device(),
                false,
                shape,
            )
        }
    }

    let provenance =
        CheckpointMeta::new("probe", 1, recipe(&"a".repeat(64)), "weights.helw").unwrap();
    let source = VaeCheckpointMeta {
        provenance: provenance.clone(),
        config: tiny_config(),
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    };
    let config = CausalResidualDecoderConfig::new(
        2,
        vec![CausalResidualDecoderStageConfig::new(4, 2)],
        1,
        4,
        ResidualMaximumAmplitude::new(0.25).unwrap(),
    )
    .with_base_channels(4)
    .with_kernel_size(9);
    // Composition admits a 9 GiB residual kernel. Build only the tiny skeleton.
    let mut meta = ResidualProbeCheckpointMeta::new(
        provenance,
        config.clone().with_base_channels(16_384),
        source,
        helena::Fingerprint::of("source").unwrap(),
    )
    .unwrap();
    let device = helena_model::cpu_device();
    let sentinel = || config.try_init(&device).unwrap().map(&mut WideResidual);
    assert!(matches!(
        ResidualProbeCodec::new(&meta, sentinel(), device.clone()),
        Err(Error::Checkpoint(_))
    ));
    meta.config = config.clone();
    assert!(matches!(
        ResidualProbeCodec::new(&meta, sentinel(), device.clone()),
        Err(Error::Validation(msg)) if msg.contains("weight capacity")
    ));
    ResidualProbeCodec::new(&meta, config.try_init(&device).unwrap(), device).unwrap();
}
