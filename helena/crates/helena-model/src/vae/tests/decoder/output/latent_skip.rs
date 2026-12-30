use super::super::*;
use burn::tensor::TensorData;

use crate::noiseband::NoiseBandSynthConfig;
use crate::vae::Decoder;
use crate::vae::decoder::bounded_latent_skip_mix;

#[test]
fn identity_latent_skip_preserves_shared_head_layout_and_output_bounds() {
    let fine_detail = DecoderFineDetailConfig::direct_waveform(2, 3, 0.25);
    let decoder = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        fine_detail,
        DecoderFineDetailHead::identity_latent_skip_mlp(vec![16]),
    );
    let output = decoder.forward(signal(2, 2, 7)).unwrap();

    assert!(decoder.has_dedicated_fine_detail_head());
    assert!(decoder.fine_detail_head().uses_identity_latent_skip());
    assert_eq!(decoder.head_channels(), 14);
    assert_eq!(decoder.shared_head_channels(), 14);
    assert_eq!(output.amplitudes().dims(), [2, 8, 14]);
    let residual = output
        .fine_detail()
        .direct_waveform()
        .expect("identity latent-skip residual");
    assert_eq!(residual.dims(), [2, 2, 42]);
    assert!(
        residual
            .clone()
            .into_data()
            .as_slice::<f32>()
            .unwrap()
            .iter()
            .all(|value| value.is_finite() && *value >= -0.25 && *value <= 0.25)
    );
}

#[test]
fn bounded_latent_skip_starts_as_its_shared_slice_mlp() {
    let fine_detail = DecoderFineDetailConfig::direct_waveform(2, 3, 0.25);
    let bounded = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        fine_detail,
        DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![16],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
    );
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(1_024)
        .try_init(&crate::cpu_device())
        .unwrap();
    let input = signal(2, 2, 7);
    let ordinary = bounded
        .forward(input.clone())
        .unwrap()
        .render_fine_detail(&synth)
        .unwrap()
        .unwrap();
    let direct_path_ablation = bounded
        .forward_with_latent_skip_ablation(input.clone())
        .unwrap()
        .render_fine_detail_without_latent_skip(&synth)
        .unwrap()
        .unwrap();
    let output = bounded.forward_attributed(input).unwrap();
    let combined = output.output().render_fine_detail(&synth).unwrap().unwrap();
    let attribution = output
        .render_latent_skip_attribution(&synth)
        .unwrap()
        .unwrap();

    assert_eq!(
        max_abs_diff(
            combined.clone(),
            attribution.fine_detail_without_latent_skip().clone()
        ),
        0.0
    );
    let effect = attribution.effect().clone();
    assert_eq!(max_abs_diff(effect.clone(), effect.zeros_like()), 0.0);
    assert_eq!(max_abs_diff(ordinary, combined), 0.0);
    assert_eq!(
        max_abs_diff(
            direct_path_ablation,
            attribution.fine_detail_without_latent_skip().clone()
        ),
        0.0
    );
    let maximum = attribution
        .bounded_maximum_gain()
        .expect("bounded head retains its forced-gain counterfactual");
    for effect in [
        maximum.positive_maximum_effect(),
        maximum.negative_maximum_effect(),
    ] {
        assert_eq!(effect.dims(), [2, 2, 42]);
        let zero = effect.clone().zeros_like();
        assert!(max_abs_diff(effect.clone(), zero) > 0.0);
    }

    let gain = bounded
        .bounded_latent_skip_gain()
        .unwrap()
        .expect("bounded head owns a gain");
    assert_eq!(gain.maximum_absolute().get(), 0.25);
    assert_eq!(gain.effective(), 0.0);
    assert_eq!(gain.absolute_fraction_of_maximum(), 0.0);
}

#[test]
fn phase_expanded_bounded_latent_skip_starts_at_identity_and_owns_phase_logits() {
    let fine_detail = DecoderFineDetailConfig::direct_waveform(2, 3, 0.25);
    let decoder = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        fine_detail,
        DecoderFineDetailHead::phase_expanded_bounded_latent_skip_mlp(
            vec![16],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
    );
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(1_024)
        .try_init(&crate::cpu_device())
        .unwrap();
    let output = decoder.forward_attributed(signal(2, 2, 7)).unwrap();
    let attribution = output
        .render_latent_skip_attribution(&synth)
        .unwrap()
        .unwrap();

    assert!(decoder.fine_detail_head().uses_phase_expanded_latent_skip());
    assert_eq!(
        decoder
            .bounded_latent_skip_projection_weight()
            .unwrap()
            .dims(),
        [12, 2, 1]
    );
    let effect = attribution.effect().clone();
    assert_eq!(max_abs_diff(effect.clone(), effect.zeros_like()), 0.0);
    let maximum = attribution
        .bounded_maximum_gain()
        .expect("phase-expanded head retains its forced-gain counterfactual");
    for effect in [
        maximum.positive_maximum_effect(),
        maximum.negative_maximum_effect(),
    ] {
        assert_eq!(effect.dims(), [2, 2, 42]);
        assert!(max_abs_diff(effect.clone(), effect.clone().zeros_like()) > 0.0);
    }
}

#[test]
fn bias_free_bounded_latent_skip_omits_only_the_projection_bias() {
    let fine_detail = DecoderFineDetailConfig::direct_waveform(2, 3, 0.25);
    let biased = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        fine_detail,
        DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![16],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
    );
    let bias_free = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        fine_detail,
        DecoderFineDetailHead::bias_free_bounded_latent_skip_mlp(
            vec![16],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
    );

    assert_eq!(biased.bounded_latent_skip_projection_has_bias(), Some(true));
    assert_eq!(
        bias_free.bounded_latent_skip_projection_has_bias(),
        Some(false)
    );
    assert_eq!(
        bias_free
            .bounded_latent_skip_gain()
            .unwrap()
            .unwrap()
            .effective(),
        0.0
    );

    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(1_024)
        .try_init(&crate::cpu_device())
        .unwrap();
    let biased_output = biased.forward_attributed(signal(2, 2, 7)).unwrap();
    let biased_attribution = biased_output
        .render_latent_skip_attribution(&synth)
        .unwrap()
        .unwrap();
    let decomposition = biased_attribution
        .bounded_projection_decomposition()
        .expect("biased projection retains a parameter decomposition");
    let full = biased_attribution.bounded_maximum_gain().unwrap();
    assert!(
        max_abs_diff(
            full.positive_maximum_effect().clone(),
            decomposition
                .weight_only()
                .positive_maximum_effect()
                .clone(),
        ) > 0.0
    );
    for effect in [
        decomposition.bias_only().positive_maximum_effect(),
        decomposition.bias_only().negative_maximum_effect(),
    ] {
        assert_eq!(effect.dims(), [2, 2, 42]);
        assert!(max_abs_diff(effect.clone(), effect.clone().zeros_like()) > 0.0);
    }

    let constant_output = biased
        .forward_attributed(Tensor::ones([2, 2, 7], &crate::cpu_device()))
        .unwrap();
    let constant_attribution = constant_output
        .render_latent_skip_attribution(&synth)
        .unwrap()
        .unwrap();
    let centered = constant_attribution
        .bounded_projection_decomposition()
        .unwrap()
        .temporally_centered_weight_only();
    for effect in [
        centered.positive_maximum_effect(),
        centered.negative_maximum_effect(),
    ] {
        assert_eq!(effect.dims(), [2, 2, 42]);
        assert_eq!(
            max_abs_diff(effect.clone(), effect.clone().zeros_like()),
            0.0
        );
    }

    let bias_free_output = bias_free.forward_attributed(signal(2, 2, 7)).unwrap();
    let bias_free_attribution = bias_free_output
        .render_latent_skip_attribution(&synth)
        .unwrap()
        .unwrap();
    assert!(
        bias_free_attribution
            .bounded_projection_decomposition()
            .is_none()
    );
}

#[test]
fn bounded_latent_skip_reports_its_learned_effective_gain() {
    let mut decoder = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        DecoderFineDetailConfig::direct_waveform(2, 3, 0.25),
        DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![16],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
    );
    decoder.set_bounded_latent_skip_raw_gain(-0.75);

    let gain = decoder
        .bounded_latent_skip_gain()
        .unwrap()
        .expect("bounded head owns a gain");

    assert_eq!(gain.maximum_absolute().get(), 0.25);
    assert!((gain.effective() - (-0.75f64).tanh() * 0.25).abs() < 1e-12);
    assert!((gain.absolute_fraction_of_maximum() - 0.75f64.tanh()).abs() < 1e-12);
}

#[test]
fn bounded_latent_skip_counterfactual_matches_each_saturated_gate() {
    let mut decoder = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        DecoderFineDetailConfig::direct_waveform(2, 3, 0.25),
        DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![16],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
    );
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(1_024)
        .try_init(&crate::cpu_device())
        .unwrap();
    let input = signal(2, 2, 7);

    decoder.set_bounded_latent_skip_raw_gain(100.0);
    let positive = decoder.forward_attributed(input.clone()).unwrap();
    let positive = positive
        .render_latent_skip_attribution(&synth)
        .unwrap()
        .unwrap();
    assert_eq!(
        max_abs_diff(
            positive.effect().clone(),
            positive
                .bounded_maximum_gain()
                .unwrap()
                .positive_maximum_effect()
                .clone(),
        ),
        0.0
    );

    decoder.set_bounded_latent_skip_raw_gain(-100.0);
    let negative = decoder.forward_attributed(input).unwrap();
    let negative = negative
        .render_latent_skip_attribution(&synth)
        .unwrap()
        .unwrap();
    assert_eq!(
        max_abs_diff(
            negative.effect().clone(),
            negative
                .bounded_maximum_gain()
                .unwrap()
                .negative_maximum_effect()
                .clone(),
        ),
        0.0
    );
}

#[test]
fn bounded_latent_skip_rejects_non_finite_learned_gain_during_evaluation() {
    let mut decoder = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        DecoderFineDetailConfig::direct_waveform(2, 3, 0.25),
        DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![16],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
    );
    decoder.set_bounded_latent_skip_raw_gain(f64::NAN);

    assert!(matches!(
        decoder.bounded_latent_skip_gain(),
        Err(helena::Error::NonFinite {
            context: "bounded latent-skip raw gain"
        })
    ));
}

#[test]
fn bounded_latent_skip_perturbation_respects_the_typed_gain() {
    let device = crate::cpu_device();
    let projected = Tensor::<3>::from_data(
        TensorData::new(vec![-100.0f32, -1.0, 0.0, 1.0, 100.0], [1, 1, 5]),
        &device,
    );
    let raw_gain = Tensor::<1>::from_data(TensorData::new(vec![100.0f32], [1]), &device);
    let max_gain = DecoderLatentSkipGain::new(0.25).unwrap();
    let mixed = bounded_latent_skip_mix(projected, raw_gain, max_gain);

    assert!(
        mixed
            .into_data()
            .as_slice::<f32>()
            .unwrap()
            .iter()
            .all(|value| value.is_finite() && value.abs() <= 0.25)
    );
}

#[test]
fn bounded_latent_skip_correction_stages_gate_then_projection_gradients() {
    assert_bounded_latent_skip_correction_gradients(
        DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![8],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
    );
}

#[test]
fn phase_expanded_latent_skip_correction_stages_gate_then_projection_gradients() {
    assert_bounded_latent_skip_correction_gradients(
        DecoderFineDetailHead::phase_expanded_bounded_latent_skip_mlp(
            vec![8],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
    );
}

fn assert_bounded_latent_skip_correction_gradients(head: DecoderFineDetailHead) {
    let device = crate::cpu_device().autodiff();
    device.seed(0);
    let mut decoder = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 3)
        .with_base_channels(3)
        .with_dilations(vec![1, 2])
        .with_kernel_size(3)
        .with_fine_detail(DecoderFineDetailConfig::direct_waveform(1, 2, 0.25))
        .with_fine_detail_head(head)
        .try_init(&device)
        .unwrap();
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(3)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0)
        .try_init(&device)
        .unwrap();

    let gradients = |decoder: &Decoder| {
        let input = Tensor::<3>::ones([1, 2, 6], &device);
        let output = decoder.forward_with_latent_skip_ablation(input).unwrap();
        let without = output
            .render_fine_detail_without_latent_skip(&synth)
            .unwrap()
            .expect("bounded head retains its ablation");
        let combined = output
            .into_output()
            .render_fine_detail(&synth)
            .unwrap()
            .expect("bounded head emits fine detail");
        let target = combined.zeros_like();
        let effect = combined - without.clone();
        let correction_target = target - without.detach();
        let grads = (effect - correction_target).abs().mean().backward();
        let raw_gain = decoder
            .bounded_latent_skip_raw_gain()
            .expect("bounded head owns a learned gain");
        let projection = decoder
            .bounded_latent_skip_projection_weight()
            .expect("bounded head owns a projection");
        (
            raw_gain
                .grad(&grads)
                .expect("gain must participate in correction autodiff")
                .abs()
                .sum()
                .into_scalar::<f32>(),
            projection
                .grad(&grads)
                .expect("projection must participate in correction autodiff")
                .abs()
                .sum()
                .into_scalar::<f32>(),
        )
    };

    let (identity_gate_gradient, identity_projection_gradient) = gradients(&decoder);
    assert!(identity_gate_gradient.is_finite() && identity_gate_gradient > 0.0);
    assert_eq!(
        identity_projection_gradient, 0.0,
        "the zero gate must keep projection weights dormant on the identity step"
    );

    decoder.set_bounded_latent_skip_raw_gain(0.25);
    let (active_gate_gradient, active_projection_gradient) = gradients(&decoder);
    assert!(
        active_gate_gradient.is_finite() && active_gate_gradient > 0.0,
        "the gate must remain trainable after leaving identity"
    );
    assert!(
        active_projection_gradient.is_finite() && active_projection_gradient > 0.0,
        "projection weights must become trainable once the gate is nonzero"
    );
}

#[test]
fn latent_skip_attribution_is_post_bound_and_exactly_additive() {
    let fine_detail = DecoderFineDetailConfig::direct_waveform(2, 3, 0.25);
    let decoder = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        fine_detail,
        DecoderFineDetailHead::latent_skip_mlp(vec![16]),
    );
    let zero_skip_decoder = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        fine_detail,
        DecoderFineDetailHead::identity_latent_skip_mlp(vec![16]),
    );
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(1_024)
        .try_init(&crate::cpu_device())
        .unwrap();

    let input = signal(2, 2, 7);
    let direct_path_ablation = decoder
        .forward_with_latent_skip_ablation(input.clone())
        .unwrap()
        .render_fine_detail_without_latent_skip(&synth)
        .unwrap()
        .unwrap();
    let output = decoder.forward_attributed(input.clone()).unwrap();
    let combined = output.output().render_fine_detail(&synth).unwrap().unwrap();
    let attribution = output
        .render_latent_skip_attribution(&synth)
        .unwrap()
        .unwrap();
    let zero_skip_output = zero_skip_decoder.forward_attributed(input).unwrap();
    let independently_ablated = zero_skip_output
        .output()
        .render_fine_detail(&synth)
        .unwrap()
        .unwrap();
    let zero_skip_attribution = zero_skip_output
        .render_latent_skip_attribution(&synth)
        .unwrap()
        .unwrap();
    let recomposed =
        attribution.fine_detail_without_latent_skip().clone() + attribution.effect().clone();

    assert!(attribution.bounded_maximum_gain().is_none());
    assert_eq!(combined.dims(), [2, 2, 42]);
    assert_eq!(
        max_abs_diff(
            direct_path_ablation,
            attribution.fine_detail_without_latent_skip().clone()
        ),
        0.0
    );
    assert!(
        max_abs_diff(
            zero_skip_attribution
                .fine_detail_without_latent_skip()
                .clone(),
            independently_ablated,
        ) < 1e-6
    );
    let zero_effect = zero_skip_attribution.effect().clone();
    assert!(max_abs_diff(zero_effect.clone(), zero_effect.zeros_like()) < 1e-12);
    assert!(max_abs_diff(combined, recomposed) < 1e-6);
}

#[test]
fn attributed_forward_omits_latent_skip_state_for_other_heads() {
    let decoder = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2)],
        vec![1, 2],
        3,
        DecoderFineDetailConfig::direct_waveform(2, 3, 0.25),
        DecoderFineDetailHead::mlp(vec![16]),
    );
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(1_024)
        .try_init(&crate::cpu_device())
        .unwrap();

    let output = decoder.forward_attributed(signal(1, 2, 3)).unwrap();

    assert!(
        output
            .render_latent_skip_attribution(&synth)
            .unwrap()
            .is_none()
    );
}

#[test]
fn harmonic_bounded_latent_skip_counterfactual_includes_the_energy_envelope() {
    let device = crate::cpu_device();
    device.seed(0);
    let decoder = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 8)
        .with_base_channels(3)
        .with_dilations(vec![1, 2])
        .with_kernel_size(3)
        .with_fine_detail(DecoderFineDetailConfig::harmonic_source(
            2, 3, 3, 220.0, 1.0, 0.25,
        ))
        .with_fine_detail_head(DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![16],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ))
        .with_energy_envelope(DecoderEnergyEnvelopeConfig::per_channel(2, 4.0))
        .try_init(&device)
        .unwrap();
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(65)
        .with_hop(3)
        .with_noise_len(1_024)
        .try_init(&device)
        .unwrap();

    let output = decoder.forward_attributed(signal(2, 2, 7)).unwrap();
    let combined = output.output().render_fine_detail(&synth).unwrap().unwrap();
    let attribution = output
        .render_latent_skip_attribution(&synth)
        .unwrap()
        .unwrap();
    let recomposed =
        attribution.fine_detail_without_latent_skip().clone() + attribution.effect().clone();
    let maximum = attribution
        .bounded_maximum_gain()
        .expect("bounded head retains its forced-gain counterfactual");

    assert_eq!(combined.dims(), [2, 2, 42]);
    assert!(max_abs_diff(combined, recomposed) < 1e-6);
    assert_eq!(maximum.positive_maximum_effect().dims(), [2, 2, 42]);
    assert_eq!(maximum.negative_maximum_effect().dims(), [2, 2, 42]);
}
