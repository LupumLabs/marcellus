use super::super::*;
use burn::tensor::TensorData;

use crate::noiseband::NoiseBandSynthConfig;

#[test]
fn harmonic_source_branch_emits_frame_rate_envelopes() {
    let decoder = seeded_decoder_with_options(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        DecoderAmplitudeActivation::Linear,
        DecoderFineDetailConfig::harmonic_source(2, 4, 3, 220.0, 1.0, 0.2),
    );
    assert_eq!(decoder.bands(), 8);
    assert_eq!(decoder.head_channels(), 16);
    assert_eq!(
        decoder.fine_detail(),
        DecoderFineDetailConfig::harmonic_source(2, 4, 3, 220.0, 1.0, 0.2)
    );

    let output = decoder.forward(signal(2, 2, 7)).unwrap();
    assert_eq!(output.amplitudes().dims(), [2, 8, 14]);
    {
        let envelopes = output
            .fine_detail()
            .harmonic_source()
            .expect("harmonic source branch present");
        assert_eq!(envelopes.dims(), [2, 8, 14]);
        let data = envelopes.clone().into_data();
        assert!(
            data.as_slice::<f32>()
                .unwrap()
                .iter()
                .all(|v| v.is_finite())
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
fn energy_envelope_branch_emits_bounded_per_channel_gains() {
    let decoder = seeded_decoder_with_output_options(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        DecoderAmplitudeActivation::Linear,
        DecoderFineDetailConfig::Disabled,
        DecoderEnergyEnvelopeConfig::per_channel(2, 4.0),
    );
    assert_eq!(decoder.bands(), 8);
    assert_eq!(decoder.head_channels(), 10);
    assert_eq!(
        decoder.energy_envelope(),
        DecoderEnergyEnvelopeConfig::per_channel(2, 4.0)
    );

    let output = decoder.forward(signal(2, 2, 7)).unwrap();
    assert_eq!(output.amplitudes().dims(), [2, 8, 14]);
    {
        let gains = output
            .energy_envelope()
            .per_channel()
            .expect("energy envelope present");
        assert_eq!(gains.dims(), [2, 2, 14]);
        let data = gains.clone().into_data();
        let values = data.as_slice::<f32>().unwrap();
        assert!(
            values
                .iter()
                .all(|v| v.is_finite() && *v >= 0.25 && *v <= 4.0),
            "energy gains must stay inside [1 / max_gain, max_gain]"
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
fn is_differentiable() {
    let device = crate::cpu_device().autodiff();
    device.seed(0);
    let decoder = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 3)
        .with_base_channels(3)
        .with_dilations(vec![1, 2])
        .with_kernel_size(3)
        .try_init(&device)
        .unwrap();

    let latent_frames = 6;
    let data: Vec<f32> = (0..2 * latent_frames).map(|i| i as f32 * 0.1).collect();
    let z = Tensor::<3>::from_data(TensorData::new(data, [1, 2, latent_frames]), &device)
        .require_grad();

    let amps = decoder.forward(z.clone()).unwrap().into_amplitudes();
    let loss = amps.clone().mul(amps).sum();
    let grads = loss.backward();

    let gz = z.grad(&grads).expect("latent gradient exists");
    let g = gz
        .into_data()
        .try_to_vec::<f32>()
        .expect("f32 gradient data");
    assert!(g.iter().all(|v| v.is_finite()), "gradient must be finite");
    assert!(
        g.iter().any(|v| v.abs() > 0.0),
        "gradient must be non-trivial"
    );
}

#[test]
fn amplitudes_drive_the_noiseband_synth() {
    let bands = 4;
    let decoder = seeded_decoder(2, 3, bands, &[(4, 2)], vec![1], 3);
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(bands)
        .with_filter_taps(65)
        .with_hop(32)
        .with_noise_len(1_024)
        .try_init(&crate::cpu_device())
        .unwrap();

    let latent_frames = 5;
    let output = decoder.forward(signal(1, 2, latent_frames)).unwrap();
    assert_eq!(
        output.amplitudes().dims(),
        [1, bands, latent_frames * decoder.total_upsample()]
    );

    let wave = output.into_waveform(&synth).unwrap();
    let expected = latent_frames * decoder.total_upsample() * synth.hop();
    assert_eq!(wave.dims(), [1, 1, expected]);
    let data = wave.into_data();
    assert!(
        data.as_slice::<f32>()
            .unwrap()
            .iter()
            .all(|v| v.is_finite())
    );
}

#[test]
fn decoder_strata_reject_an_incompatible_synth() {
    let decoder = seeded_decoder_with_options(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1],
        3,
        DecoderAmplitudeActivation::Linear,
        DecoderFineDetailConfig::direct_waveform(2, 3, 0.25),
    );
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(128)
        .try_init(&crate::cpu_device().autodiff())
        .unwrap();
    let output = decoder.forward_attributed(signal(1, 2, 4)).unwrap();
    assert!(output.output().render_fine_detail(&synth).is_err());
    assert!(output.output().render_carrier(&synth).is_err());
    assert!(
        output
            .render_carrier_projection_attribution(&synth)
            .is_err()
    );
    assert!(output.into_output().into_waveform(&synth).is_err());
}

#[test]
fn strata_render_individually_and_sum_to_the_waveform() {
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
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(1_024)
        .try_init(&crate::cpu_device())
        .unwrap();

    let output = decoder.forward(signal(2, 2, 7)).unwrap();
    let carrier = output.render_carrier(&synth).unwrap();
    let residual = output
        .render_fine_detail(&synth)
        .unwrap()
        .expect("fine-detail branch present");
    let sum = carrier.clone() + residual.clone();
    let whole = output.into_waveform(&synth).unwrap();
    assert_eq!(whole.dims(), sum.dims());
    assert!(
        max_abs_diff(whole, sum) < 1e-6,
        "into_waveform must equal render_carrier + render_fine_detail"
    );

    let plain = seeded_decoder(2, 3, 4, &[(4, 2)], vec![1, 2], 3);
    let synth_plain = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(1_024)
        .try_init(&crate::cpu_device())
        .unwrap();
    let out = plain.forward(signal(1, 2, 5)).unwrap();
    assert!(out.render_fine_detail(&synth_plain).unwrap().is_none());
    let carrier = out.render_carrier(&synth_plain).unwrap();
    let whole = out.into_waveform(&synth_plain).unwrap();
    assert!(max_abs_diff(whole, carrier) < 1e-6);
}

#[test]
fn attributed_carrier_isolates_final_projection_components() {
    let decoder = seeded_decoder(2, 3, 4, &[(4, 2)], vec![1, 2], 3);
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(1_024)
        .try_init(&crate::cpu_device())
        .unwrap();

    let attributed = decoder.forward_attributed(signal(2, 2, 7)).unwrap();
    let ordinary = attributed.output().render_carrier(&synth).unwrap();
    let projection = attributed
        .render_carrier_projection_attribution(&synth)
        .unwrap();
    let recomposed = projection.weight_only().clone() + projection.bias_only().clone();

    assert_eq!(projection.weight_only().dims(), ordinary.dims());
    assert_eq!(
        projection.temporally_centered_weight_only().dims(),
        ordinary.dims()
    );
    assert_eq!(projection.bias_only().dims(), ordinary.dims());
    assert!(
        max_abs_diff(ordinary, recomposed) < 1e-6,
        "linear amplitude projection must decompose into weight and bias carriers"
    );
    for component in [
        projection.weight_only(),
        projection.temporally_centered_weight_only(),
        projection.bias_only(),
    ] {
        assert!(
            component
                .clone()
                .into_data()
                .as_slice::<f32>()
                .unwrap()
                .iter()
                .all(|value| value.is_finite())
        );
    }
}

#[test]
fn energy_envelope_preserves_stratum_additivity() {
    let decoder = seeded_decoder_with_output_options(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        DecoderAmplitudeActivation::Linear,
        DecoderFineDetailConfig::direct_waveform(2, 3, 0.25),
        DecoderEnergyEnvelopeConfig::per_channel(2, 4.0),
    );
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(1_024)
        .try_init(&crate::cpu_device())
        .unwrap();

    let output = decoder.forward(signal(2, 2, 7)).unwrap();
    let carrier = output.render_carrier(&synth).unwrap();
    let residual = output
        .render_fine_detail(&synth)
        .unwrap()
        .expect("fine-detail branch present");
    let sum = carrier.clone() + residual.clone();
    let whole = output.into_waveform(&synth).unwrap();
    assert_eq!(whole.dims(), sum.dims());
    assert!(
        max_abs_diff(whole, sum) < 1e-6,
        "energy envelope must scale carrier and fine-detail strata consistently"
    );
}
