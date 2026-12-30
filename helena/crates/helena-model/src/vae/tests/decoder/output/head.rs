use super::super::*;
use burn::tensor::TensorData;

use crate::noiseband::NoiseBandSynthConfig;
use crate::vae::decoder::{phase_expand_frames, repeat_frames, test_shape_and_level_amplitudes};

#[test]
fn latent_skip_repeats_each_frame_contiguously() {
    let device = crate::cpu_device();
    let values = Tensor::<3>::from_data(TensorData::new(vec![1.0f32, 2.0], [1, 1, 2]), &device);
    let repeated = repeat_frames(values, 3).into_data();

    assert_eq!(
        repeated.as_slice::<f32>().unwrap(),
        &[1.0, 1.0, 1.0, 2.0, 2.0, 2.0]
    );
}

#[test]
fn phase_expanded_latent_skip_preserves_frame_and_phase_order() {
    let device = crate::cpu_device();
    let values = Tensor::<3>::from_data(
        TensorData::new(
            vec![
                10.0f32, 20.0, 11.0, 21.0, 12.0, 22.0, 30.0, 40.0, 31.0, 41.0, 32.0, 42.0,
            ],
            [1, 6, 2],
        ),
        &device,
    );
    let expanded = phase_expand_frames(values, 3).into_data();

    assert_eq!(
        expanded.as_slice::<f32>().unwrap(),
        &[
            10.0, 11.0, 12.0, 20.0, 21.0, 22.0, 30.0, 31.0, 32.0, 40.0, 41.0, 42.0
        ]
    );
}

#[test]
fn output_shape_is_bands_by_upsampled_rate() {
    let decoder = seeded_decoder(3, 4, 5, &[(8, 4), (16, 2)], vec![1, 3], 3);
    assert_eq!(decoder.total_upsample(), 8);
    assert_eq!(decoder.bands(), 5);
    assert_eq!(
        decoder.amplitude_activation(),
        DecoderAmplitudeActivation::Linear
    );
    assert_eq!(decoder.fine_detail(), DecoderFineDetailConfig::Disabled);
    assert_eq!(decoder.head_channels(), 5);

    let amps = decoder.forward(signal(2, 3, 6)).unwrap().into_amplitudes();
    assert_eq!(amps.dims(), [2, 5, 48]);
}

#[test]
fn sigmoid_head_outputs_bounded_positive_envelopes() {
    let decoder = seeded_decoder_with_activation(
        2,
        3,
        4,
        &[(4, 2)],
        vec![1, 2],
        3,
        DecoderAmplitudeActivation::Sigmoid,
    );
    assert_eq!(
        decoder.amplitude_activation(),
        DecoderAmplitudeActivation::Sigmoid
    );

    let amps = decoder.forward(signal(1, 2, 7)).unwrap().into_amplitudes();
    let data = amps.into_data();
    let values = data.as_slice::<f32>().unwrap();
    assert!(
        values
            .iter()
            .all(|v| v.is_finite() && *v >= 0.0 && *v <= 1.0),
        "sigmoid amplitudes must be finite envelopes in [0, 1]"
    );
}

#[test]
fn shape_and_level_carrier_has_bounded_channel_norms() {
    let device = crate::cpu_device();
    device.seed(0);
    let carrier = DecoderCarrierConfig::shape_and_level(2, DecoderCarrierLevel::new(0.25).unwrap());
    let decoder = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 8)
        .with_base_channels(3)
        .with_dilations(vec![1, 2])
        .with_kernel_size(3)
        .with_carrier(carrier)
        .try_init(&device)
        .unwrap();

    assert_eq!(decoder.carrier(), carrier);
    assert_eq!(decoder.head_channels(), 10);
    assert_eq!(decoder.shared_head_channels(), 10);

    let amplitudes = decoder.forward(signal(2, 2, 7)).unwrap().into_amplitudes();
    assert_eq!(amplitudes.dims(), [2, 8, 14]);
    let data = amplitudes.into_data();
    let values = data.as_slice::<f32>().unwrap();
    for batch in 0..2 {
        for channel in 0..2 {
            for frame in 0..14 {
                let bands = (0..4).map(|band| {
                    let row = channel * 4 + band;
                    values[(batch * 8 + row) * 14 + frame]
                });
                let norm = bands.clone().map(|value| value * value).sum::<f32>().sqrt();
                assert!(norm.is_finite() && norm <= 0.25 + 1e-6);
                let mut signs = bands.filter(|value| value.abs() > 1e-8).map(f32::signum);
                if let Some(sign) = signs.next() {
                    assert!(signs.all(|other| other == sign));
                }
            }
        }
    }
}

#[test]
fn factorized_carrier_rejects_equal_rows_with_different_channel_groups() {
    let device = crate::cpu_device();
    let synth = |channels| {
        NoiseBandSynthConfig::new(16_000)
            .with_channels(channels)
            .with_bands(8 / channels)
            .with_filter_taps(65)
            .with_hop(3)
            .with_noise_len(128)
            .try_init(&device)
            .unwrap()
    };
    let mono = synth(1);
    let stereo = synth(2);
    let direct = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 8)
        .with_base_channels(3)
        .with_dilations(vec![1])
        .with_kernel_size(3);
    let grouped = direct
        .clone()
        .with_carrier(DecoderCarrierConfig::shape_and_level(
            2,
            DecoderCarrierLevel::new(0.25).unwrap(),
        ));
    let decoder = grouped.try_init(&device).unwrap();
    let input = signal(1, 2, 3);
    let output = decoder.forward(input.clone()).unwrap();
    assert!(matches!(
        output.render_carrier(&mono),
        Err(helena::Error::Validation(_))
    ));
    let expected = output.render_carrier(&stereo).unwrap();
    assert_eq!(expected.dims(), [1, 2, 18]);
    assert!(output.into_waveform(&mono).is_err());

    let attributed = decoder.forward_attributed(input.clone()).unwrap();
    assert!(
        attributed
            .render_carrier_projection_attribution(&mono)
            .is_err()
    );
    let projections = attributed
        .render_carrier_projection_attribution(&stereo)
        .unwrap();
    assert_eq!(projections.weight_only().dims(), expected.dims());
    assert!(attributed.into_output().into_waveform(&mono).is_err());

    let mut cache = decoder.empty_cache(1, &device);
    let streamed = decoder
        .forward_streaming(&mut cache, input.clone())
        .unwrap();
    assert!(streamed.render_carrier(&mono).is_err());
    assert!(max_abs_diff(streamed.into_waveform(&stereo).unwrap(), expected) <= 1e-5);

    // Direct logits have no grouping. A bypassed carrier contributes no rows.
    let independent = direct
        .try_init(&device)
        .unwrap()
        .forward(input.clone())
        .unwrap();
    assert_eq!(
        independent.render_carrier(&mono).unwrap().dims(),
        [1, 1, 18]
    );
    assert_eq!(
        independent.render_carrier(&stereo).unwrap().dims(),
        [1, 2, 18]
    );
    let bypass = grouped
        .with_noise_band_gain(0.0)
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 3, 0.25))
        .try_init(&device)
        .unwrap()
        .forward(input)
        .unwrap();
    let residual = bypass.render_fine_detail(&mono).unwrap().unwrap();
    assert_eq!(
        max_abs_diff(bypass.into_waveform(&mono).unwrap(), residual),
        0.0
    );
}

#[test]
fn shape_and_level_zero_is_exact_silence_with_a_live_level_gradient() {
    let device = crate::cpu_device().autodiff();
    let shape_logits = Tensor::<3>::from_data(
        TensorData::new(vec![0.5, -0.5, 1.0, -1.0], [1, 4, 1]),
        &device,
    );
    let level_logits = Tensor::<3>::zeros([1, 1, 1], &device).require_grad();
    let amplitudes = test_shape_and_level_amplitudes(shape_logits, level_logits.clone(), 1, 0.25);

    assert_eq!(
        max_abs_diff(
            amplitudes.clone().inner(),
            Tensor::<3>::zeros([1, 4, 1], &device).inner(),
        ),
        0.0
    );
    let grads = amplitudes.sum().backward();
    let gradient = level_logits
        .grad(&grads)
        .expect("signed level must receive a gradient")
        .into_data();
    let value = gradient.as_slice::<f32>().unwrap()[0];
    assert!(value.is_finite() && value.abs() > 0.0);
}

#[test]
fn direct_waveform_branch_emits_bounded_audio_rate_residual() {
    let decoder = seeded_decoder_with_options(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        DecoderAmplitudeActivation::Linear,
        DecoderFineDetailConfig::direct_waveform(2, 3, 0.25),
    );
    assert_eq!(decoder.bands(), 8);
    assert_eq!(decoder.head_channels(), 14);
    assert_eq!(
        decoder.fine_detail(),
        DecoderFineDetailConfig::direct_waveform(2, 3, 0.25)
    );

    let output = decoder.forward(signal(2, 2, 7)).unwrap();
    assert_eq!(output.amplitudes().dims(), [2, 8, 14]);
    {
        let residual = output
            .fine_detail()
            .direct_waveform()
            .expect("direct waveform branch present");
        assert_eq!(residual.dims(), [2, 2, 42]);

        let data = residual.clone().into_data();
        let values = data.as_slice::<f32>().unwrap();
        assert!(
            values
                .iter()
                .all(|v| v.is_finite() && *v >= -0.25 && *v <= 0.25),
            "direct waveform residual must be finite and bounded by max_abs"
        );
    }

    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(1_024)
        .try_init(&crate::cpu_device())
        .unwrap();
    let wave = output.into_waveform(&synth).unwrap();
    assert_eq!(wave.dims(), [2, 2, 42]);
}

#[test]
fn noise_band_gain_zero_bypasses_carrier_and_returns_residual() {
    let device = crate::cpu_device();
    device.seed(0);
    let decoder = DecoderConfig::new(
        2,
        vec![DecoderStageConfig::new(4, 2), DecoderStageConfig::new(5, 3)],
        8,
    )
    .with_base_channels(3)
    .with_dilations(vec![1, 2])
    .with_kernel_size(3)
    .with_fine_detail(DecoderFineDetailConfig::direct_waveform(2, 4, 0.5))
    .with_noise_band_gain(0.0)
    .try_init(&device)
    .unwrap();
    assert_eq!(decoder.noise_band_gain(), 0.0);

    let output = decoder.forward(signal(2, 2, 6)).unwrap();
    let residual = output
        .fine_detail()
        .direct_waveform()
        .expect("direct waveform branch present")
        .clone();

    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(8)
        .with_filter_taps(65)
        .with_hop(4)
        .with_noise_len(1_024)
        .try_init(&device)
        .unwrap();
    let wave = output.into_waveform(&synth).unwrap();

    assert_eq!(wave.dims(), residual.dims());
    assert!(
        max_abs_diff(wave, residual) < 1e-12,
        "noise_band_gain == 0 must return the residual unchanged"
    );
}

#[test]
fn zero_gain_solo_and_attributed_carrier_ignore_unused_band_width() {
    let device = crate::cpu_device();
    let decoder = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 8)
        .with_base_channels(3)
        .with_dilations(vec![1])
        .with_kernel_size(3)
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(2, 4, 0.5));
    // Sixteen synth rows are incompatible with the eight unused decoder rows.
    let config = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(8)
        .with_filter_taps(65)
        .with_hop(4)
        .with_noise_len(128);
    let synth = config.try_init(&device).unwrap();
    let input = signal(1, 2, 3);
    let active = decoder
        .clone()
        .try_init(&device)
        .unwrap()
        .forward(input.clone())
        .unwrap();
    assert!(active.into_waveform(&synth).is_err());

    let bypass = decoder
        .with_noise_band_gain(0.0)
        .try_init(&device)
        .unwrap()
        .forward_attributed(input)
        .unwrap();
    let ordinary = bypass.output().render_carrier(&synth).unwrap();
    let projections = bypass
        .render_carrier_projection_attribution(&synth)
        .unwrap();
    for silent in [
        &ordinary,
        projections.weight_only(),
        projections.temporally_centered_weight_only(),
        projections.bias_only(),
    ] {
        assert_eq!(silent.dims(), [1, 2, 24]);
        assert_eq!(silent.clone().abs().max().into_scalar::<f32>(), 0.0);
    }
    let foreign = config.try_init(&device.autodiff()).unwrap();
    assert!(bypass.output().render_carrier(&foreign).is_err());
    assert!(bypass.output().render_fine_detail(&foreign).is_err());
    assert!(
        bypass
            .render_carrier_projection_attribution(&foreign)
            .is_err()
    );
    assert!(bypass.into_output().into_waveform(&foreign).is_err());
}

#[test]
fn dedicated_fine_detail_head_keeps_head_width_and_bounds() {
    let fine_detail = DecoderFineDetailConfig::direct_waveform(2, 3, 0.25);
    let shared = seeded_decoder_with_options(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        DecoderAmplitudeActivation::Linear,
        fine_detail,
    );
    let dedicated = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        fine_detail,
        DecoderFineDetailHead::mlp(vec![16]),
    );

    // The refiner is in-place on the fine-detail slice, so the pointwise head width is
    // unchanged: no composition invariant shifts.
    assert!(!shared.has_dedicated_fine_detail_head());
    assert!(dedicated.has_dedicated_fine_detail_head());
    assert_eq!(dedicated.head_channels(), shared.head_channels());

    let output = dedicated.forward(signal(2, 2, 7)).unwrap();
    assert_eq!(output.amplitudes().dims(), [2, 8, 14]);
    let residual = output
        .fine_detail()
        .direct_waveform()
        .expect("direct waveform branch present");
    assert_eq!(residual.dims(), [2, 2, 42]);
    let data = residual.clone().into_data();
    let values = data.as_slice::<f32>().unwrap();
    assert!(
        values
            .iter()
            .all(|v| v.is_finite() && *v >= -0.25 && *v <= 0.25),
        "refined residual must stay finite and bounded by max_abs after the mlp"
    );
}

#[test]
fn body_fine_detail_head_owns_its_projection() {
    let fine_detail = DecoderFineDetailConfig::direct_waveform(2, 3, 0.25);
    let decoder = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        fine_detail,
        DecoderFineDetailHead::body_mlp(vec![16]),
    );

    assert!(decoder.has_dedicated_fine_detail_head());
    assert!(decoder.fine_detail_head().uses_body_features());
    assert_eq!(decoder.head_channels(), 14);
    assert_eq!(decoder.shared_head_channels(), 8);

    let output = decoder.forward(signal(2, 2, 7)).unwrap();
    assert_eq!(output.amplitudes().dims(), [2, 8, 14]);
    let residual = output
        .fine_detail()
        .direct_waveform()
        .expect("direct waveform branch present");
    assert_eq!(residual.dims(), [2, 2, 42]);
    assert!(
        residual
            .clone()
            .into_data()
            .as_slice::<f32>()
            .unwrap()
            .iter()
            .all(|v| v.is_finite() && *v >= -0.25 && *v <= 0.25)
    );
}

#[test]
fn latent_skip_preserves_shared_head_layout_and_output_bounds() {
    let fine_detail = DecoderFineDetailConfig::direct_waveform(2, 3, 0.25);
    let latent_skip = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        fine_detail,
        DecoderFineDetailHead::latent_skip_mlp(vec![16]),
    );
    let z = signal(2, 2, 7);
    let skipped = latent_skip.forward(z).unwrap();

    assert!(latent_skip.has_dedicated_fine_detail_head());
    assert!(latent_skip.fine_detail_head().uses_latent_skip());
    assert_eq!(latent_skip.head_channels(), 14);
    assert_eq!(latent_skip.shared_head_channels(), 14);
    assert_eq!(skipped.amplitudes().dims(), [2, 8, 14]);
    let skipped_residual = skipped
        .fine_detail()
        .direct_waveform()
        .expect("direct waveform branch present")
        .clone();
    assert_eq!(skipped_residual.dims(), [2, 2, 42]);
    assert!(
        skipped_residual
            .into_data()
            .as_slice::<f32>()
            .unwrap()
            .iter()
            .all(|v| v.is_finite() && *v >= -0.25 && *v <= 0.25)
    );
}
