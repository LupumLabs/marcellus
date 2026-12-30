use burn::optim::{AdamConfig, GradientsParams};
use burn::prelude::Tensor;
use helena::ChannelLayout;
use helena_dsp::{HaarBands, HaarNormalization, HaarNormalizationFitter};
use proptest::prelude::*;

use super::*;
use crate::testutil::{max_abs_diff, signal};

fn normalization() -> HaarNormalizationFingerprint {
    normalization_artifact().fingerprint()
}

fn normalization_artifact() -> HaarNormalization {
    normalization_artifact_with_factor(1.0)
}

fn normalization_artifact_with_factor(factor: f32) -> HaarNormalization {
    let bands = HaarBands::new(
        8,
        [
            vec![0.0, 1.0 * factor],
            vec![0.0, 2.0 * factor],
            vec![0.0, 3.0 * factor],
            vec![0.0, 4.0 * factor],
        ],
    )
    .unwrap();
    let mut fitter = HaarNormalizationFitter::new(2).unwrap();
    fitter.push(&bands).unwrap();
    fitter.finish().unwrap()
}

fn adapter() -> HaarDetailAdapter {
    HaarDetailAdapterConfig::new(2, ChannelLayout::Mono)
        .try_init(normalization(), &crate::cpu_device())
        .unwrap()
}

fn active_adapter() -> HaarDetailAdapter {
    HaarDetailAdapterConfig::new(2, ChannelLayout::Mono)
        .try_init_active_output(normalization(), &crate::cpu_device())
        .unwrap()
}

fn carrier_adapter(input_path: HaarDetailAdapterInputPath) -> HaarDetailAdapter {
    HaarDetailAdapterConfig::new(2, ChannelLayout::Mono)
        .with_input_path(input_path)
        .try_init_active_output(normalization(), &crate::cpu_device())
        .unwrap()
}

fn input(batch: usize, frames: usize) -> HaarDetailAdapterInput {
    HaarDetailAdapterInput::new(
        frames * DETAIL_ADAPTER_INPUT_STRIDE,
        signal(batch, 2, frames),
    )
    .unwrap()
}

fn carrier_samples(start: usize, samples: usize) -> Vec<f32> {
    (start..start + samples)
        .map(|index| {
            let time = index as f32;
            (time * 0.17).sin() * 0.2 + (time * 0.41).cos() * 0.05
        })
        .collect()
}

fn carrier_input(start: usize, frames: usize, latent: Tensor<3>) -> HaarDetailAdapterInput {
    let samples = frames * DETAIL_ADAPTER_INPUT_STRIDE;
    let device = latent.device();
    let features = HaarDetailCarrierFeatureBatch::analyze(
        ChannelLayout::Mono,
        &carrier_samples(start, samples),
        &normalization_artifact(),
    )
    .unwrap()
    .into_tensors(&device);
    HaarDetailAdapterInput::with_carrier_haar(samples, latent, features).unwrap()
}

#[test]
fn fixed_topology_validates_before_allocation() {
    assert!(
        HaarDetailAdapterConfig::new(0, ChannelLayout::Mono)
            .validate()
            .is_err()
    );
    assert!(
        HaarDetailAdapterConfig::new(2, ChannelLayout::Mono)
            .validate()
            .is_ok()
    );
    assert_eq!(DETAIL_ADAPTER_CLOCK_EXPANSION, 2);
    assert_eq!(
        (carrier::CARRIER_HAAR_HISTORY_FRAMES + crate::detail::DETAIL_PROBE_STAGE_CONTEXT_BLOCKS)
            * DETAIL_ADAPTER_OUTPUT_STRIDE,
        crate::detail::DETAIL_PROBE_RECEPTIVE_SAMPLES
    );
    assert_eq!(
        carrier::CARRIER_HAAR_TOWER_RECEPTIVE_FRAMES,
        carrier::CARRIER_HAAR_HISTORY_FRAMES
    );
    let stereo = HaarDetailAdapterConfig::new(2, ChannelLayout::Stereo);
    assert_eq!(
        serde_json::from_value::<HaarDetailAdapterConfig>(serde_json::to_value(&stereo).unwrap())
            .unwrap(),
        stereo
    );
    assert_eq!(
        serde_json::to_value(&stereo).unwrap(),
        serde_json::json!({"latent_dim": 2, "output_layout": "stereo"})
    );
    let carrier = stereo
        .clone()
        .with_input_path(HaarDetailAdapterInputPath::CarrierHaar);
    assert_eq!(
        serde_json::to_value(&carrier).unwrap(),
        serde_json::json!({
            "latent_dim": 2,
            "output_layout": "stereo",
            "input_path": "carrier_haar"
        })
    );
    let history = stereo.with_input_path(HaarDetailAdapterInputPath::CarrierHaarHistory);
    assert_eq!(
        serde_json::from_value::<HaarDetailAdapterConfig>(serde_json::to_value(&history).unwrap())
            .unwrap(),
        history
    );
    assert_eq!(
        serde_json::to_value(&history).unwrap(),
        serde_json::json!({
            "latent_dim": 2,
            "output_layout": "stereo",
            "input_path": "carrier_haar_history"
        })
    );
    let tower = HaarDetailAdapterConfig::new(2, ChannelLayout::Stereo)
        .with_input_path(HaarDetailAdapterInputPath::CarrierHaarCausalTower);
    assert_eq!(
        serde_json::from_value::<HaarDetailAdapterConfig>(serde_json::to_value(&tower).unwrap())
            .unwrap(),
        tower
    );
    assert_eq!(
        serde_json::to_value(&tower).unwrap(),
        serde_json::json!({
            "latent_dim": 2,
            "output_layout": "stereo",
            "input_path": "carrier_haar_causal_tower"
        })
    );
    assert!(serde_json::from_str::<HaarDetailAdapterConfig>(r#"{"latent_dim":2}"#).is_err());
    assert!(
        serde_json::from_str::<HaarDetailAdapterConfig>(r#"{"latent_dim":2,"hidden_channels":32}"#)
            .is_err()
    );
}

#[test]
fn carrier_path_requires_complete_matching_features() {
    let carrier_adapter = carrier_adapter(HaarDetailAdapterInputPath::CarrierHaar);
    let missing = carrier_adapter.forward(input(1, 2)).unwrap_err();
    assert!(missing.to_string().contains("requires carrier Haar"));

    let latent_only = adapter();
    let extra = carrier_input(0, 2, signal(1, 2, 2));
    let error = latent_only.forward(extra).unwrap_err();
    assert!(error.to_string().contains("rejects carrier Haar"));

    let features = HaarDetailCarrierFeatureBatch::analyze(
        ChannelLayout::Mono,
        &carrier_samples(0, 64),
        &normalization_artifact_with_factor(2.0),
    )
    .unwrap()
    .into_tensors(&crate::cpu_device());
    let wrong_normalization =
        HaarDetailAdapterInput::with_carrier_haar(64, signal(1, 2, 2), features).unwrap();
    let error = carrier_adapter.forward(wrong_normalization).unwrap_err();
    assert!(error.to_string().contains("normalization"));

    let features = HaarDetailCarrierFeatureBatch::analyze(
        ChannelLayout::Mono,
        &carrier_samples(0, 64),
        &normalization_artifact(),
    )
    .unwrap()
    .into_tensors(&crate::cpu_device());
    let error =
        HaarDetailAdapterInput::with_carrier_haar(64, signal(2, 2, 2), features).unwrap_err();
    assert!(error.to_string().contains("one example"));
}

#[test]
fn carrier_placement_rejection_preserves_the_entire_stream_prefix() {
    let adapter = carrier_adapter(HaarDetailAdapterInputPath::CarrierHaarCausalTower);
    let device = crate::cpu_device();
    let mut cache = adapter.empty_cache(1, &device);
    let features = HaarDetailCarrierFeatureBatch::analyze(
        ChannelLayout::Mono,
        &carrier_samples(0, 64),
        &normalization_artifact(),
    )
    .unwrap();
    let reject = HaarDetailAdapterInput::with_carrier_haar(
        64,
        signal(1, 2, 2),
        features.clone().into_tensors(&device.clone().autodiff()),
    )
    .and_then(|input| adapter.forward_streaming(&mut cache, input));
    assert!(reject.is_err());

    let retry = carrier_input(64, 2, signal(1, 2, 2));
    let actual = adapter
        .forward_streaming(&mut cache, retry.clone())
        .unwrap();
    let mut fresh = adapter.empty_cache(1, &device);
    let expected = adapter.forward_streaming(&mut fresh, retry).unwrap();
    for (a, b) in [
        (actual.low().tensor(), expected.low().tensor()),
        (actual.low_mid().tensor(), expected.low_mid().tensor()),
        (actual.high_mid().tensor(), expected.high_mid().tensor()),
        (actual.high().tensor(), expected.high().tensor()),
    ] {
        assert_eq!(max_abs_diff(a.clone(), b.clone()), 0.0);
    }

    let wide = Tensor::zeros([1, 2, 2], (&device, burn::tensor::DType::F64));
    assert!(
        HaarDetailAdapterInput::with_carrier_haar(64, wide, features.into_tensors(&device))
            .is_err()
    );
}

#[test]
fn mapped_late_branch_placement_rejection_keeps_earlier_stacks_fresh() {
    let adapter = active_adapter();
    let mut cache = adapter.empty_cache(1, &crate::cpu_device());
    let mixed = crate::detail::tests::widen_high_weight(adapter.clone());
    assert!(mixed.forward_streaming(&mut cache, input(1, 3)).is_err());
    let actual = adapter.forward_streaming(&mut cache, input(1, 2)).unwrap();
    let mut fresh = adapter.empty_cache(1, &crate::cpu_device());
    let expected = adapter.forward_streaming(&mut fresh, input(1, 2)).unwrap();
    assert_eq!(
        max_abs_diff(
            actual.low().tensor().clone(),
            expected.low().tensor().clone()
        ),
        0.0
    );
}

#[test]
fn mapped_adapter_caches_keep_uniform_history_for_retry() {
    let device = crate::cpu_device();
    let model = carrier_adapter(HaarDetailAdapterInputPath::CarrierHaarCausalTower);
    let mixed = crate::detail::tests::widen_high_weight(model.clone());
    let mut cache = mixed.empty_cache(1, &device);
    let input = carrier_input(0, 2, signal(1, 2, 2));
    assert!(mixed.forward_streaming(&mut cache, input.clone()).is_err());
    let retry = model.forward_streaming(&mut cache, input.clone()).unwrap();
    let expected = model.forward(input).unwrap();
    assert_eq!(
        max_abs_diff(retry.low.into_tensor(), expected.low.into_tensor()),
        0.0
    );
    assert_eq!(
        max_abs_diff(retry.high.into_tensor(), expected.high.into_tensor()),
        0.0
    );
}

#[test]
fn offline_adapter_rejects_incompatible_latent_placement() {
    let latent = Tensor::zeros([1, 2, 2], &crate::cpu_device().autodiff());
    assert!(
        adapter()
            .forward(HaarDetailAdapterInput::new(64, latent).unwrap())
            .is_err()
    );
}

#[test]
fn carrier_feature_analysis_is_band_local_and_clock_aligned() {
    let normalization = normalization_artifact();
    let samples = carrier_samples(0, 64);
    let features =
        HaarDetailCarrierFeatureBatch::analyze(ChannelLayout::Mono, &samples, &normalization)
            .unwrap();
    assert_eq!(features.waveform_samples(), 64);
    assert_eq!(features.frames(), 4);
    assert_eq!(features.layout(), ChannelLayout::Mono);
    assert_eq!(features.normalization(), normalization.fingerprint());
    for band in [
        helena_dsp::HaarBand::Low,
        helena_dsp::HaarBand::LowMid,
        helena_dsp::HaarBand::HighMid,
        helena_dsp::HaarBand::High,
    ] {
        assert_eq!(
            features.band(band).len(),
            CARRIER_HAAR_FEATURES_PER_CHANNEL * features.frames()
        );
    }
}

#[test]
fn input_binds_latent_frames_to_waveform_extent() {
    let error = HaarDetailAdapterInput::new(64, signal(1, 2, 3)).unwrap_err();
    assert!(error.to_string().contains("shape"));
    let error = HaarDetailAdapterInput::new(48, signal(1, 2, 2)).unwrap_err();
    assert!(error.to_string().contains("positive multiple"));
}

#[test]
fn carrier_path_changes_codes_without_changing_the_latent() {
    let adapter = carrier_adapter(HaarDetailAdapterInputPath::CarrierHaar);
    let latent = signal(1, 2, 2);
    let first = adapter
        .forward(carrier_input(0, 2, latent.clone()))
        .unwrap();
    let second = adapter.forward(carrier_input(64, 2, latent)).unwrap();

    assert!(
        [
            max_abs_diff(first.low().tensor().clone(), second.low().tensor().clone()),
            max_abs_diff(
                first.low_mid().tensor().clone(),
                second.low_mid().tensor().clone()
            ),
            max_abs_diff(
                first.high_mid().tensor().clone(),
                second.high_mid().tensor().clone()
            ),
            max_abs_diff(
                first.high().tensor().clone(),
                second.high().tensor().clone()
            ),
        ]
        .into_iter()
        .any(|difference| difference > 1e-6)
    );
}

#[test]
fn output_has_four_owned_groups_at_twice_the_latent_clock() {
    let output = adapter().forward(input(2, 3)).unwrap();
    assert_eq!(output.original_len(), 96);
    assert_eq!(output.normalization(), normalization());
    assert_eq!(output.batch(), 2);
    assert_eq!(output.frames(), 6);
    assert_eq!(output.low().tensor().dims(), [2, BAND_CODE_CHANNELS, 6]);
    assert_eq!(output.low_mid().tensor().dims(), [2, BAND_CODE_CHANNELS, 6]);
    assert_eq!(
        output.high_mid().tensor().dims(),
        [2, BAND_CODE_CHANNELS, 6]
    );
    assert_eq!(output.high().tensor().dims(), [2, BAND_CODE_CHANNELS, 6]);
    for tensor in [
        output.low().tensor(),
        output.low_mid().tensor(),
        output.high_mid().tensor(),
        output.high().tensor(),
    ] {
        assert!(
            tensor
                .clone()
                .into_data()
                .try_to_vec::<f32>()
                .unwrap()
                .iter()
                .all(|&value| value == 0.0)
        );
    }
}

#[test]
fn stereo_output_flattens_example_then_channel_into_code_batch() {
    let adapter = HaarDetailAdapterConfig::new(2, ChannelLayout::Stereo)
        .try_init(normalization(), &crate::cpu_device())
        .unwrap();
    let output = adapter.forward(input(3, 2)).unwrap();

    assert_eq!(output.batch(), 6);
    assert_eq!(output.frames(), 4);
    assert_eq!(output.low().tensor().dims(), [6, BAND_CODE_CHANNELS, 4]);
    assert_eq!(output.high().tensor().dims(), [6, BAND_CODE_CHANNELS, 4]);
}

#[test]
fn adapter_output_is_accepted_by_the_matching_decoder_capability() {
    let device = crate::cpu_device();
    let normalization = normalization();
    let adapter = HaarDetailAdapterConfig::new(2, ChannelLayout::Mono)
        .try_init(normalization, &device)
        .unwrap();
    let probe = super::super::HaarDetailProbeConfig::default()
        .try_init(normalization, &device)
        .unwrap();
    let (_, decoder) = probe.into_parts();

    let output = decoder
        .decode(adapter.forward(input(1, 2)).unwrap())
        .unwrap();
    assert_eq!(output.original_len(), 64);
    assert_eq!(output.frames(), 16);
}

#[test]
fn adapter_rejects_wrong_latent_width_and_stream_batch() {
    let adapter = adapter();
    let wrong_width = HaarDetailAdapterInput::new(64, signal(1, 3, 2)).unwrap();
    assert!(
        adapter
            .forward(wrong_width)
            .unwrap_err()
            .to_string()
            .contains("shape")
    );

    let mut cache = adapter.empty_cache(2, &crate::cpu_device());
    assert!(
        adapter
            .forward_streaming(&mut cache, input(1, 2))
            .unwrap_err()
            .to_string()
            .contains("shape")
    );
}

#[test]
fn cache_reset_restores_stream_start() {
    let adapter = active_adapter();
    let mut cache = adapter.empty_cache(1, &crate::cpu_device());
    let first = adapter.forward_streaming(&mut cache, input(1, 2)).unwrap();
    let _ = adapter.forward_streaming(&mut cache, input(1, 3)).unwrap();
    cache.reset();
    let reset = adapter.forward_streaming(&mut cache, input(1, 2)).unwrap();
    assert_eq!(
        max_abs_diff(first.low().tensor().clone(), reset.low().tensor().clone()),
        0.0
    );
}

#[test]
fn carrier_history_cache_is_causal_and_resettable() {
    let adapter = carrier_adapter(HaarDetailAdapterInputPath::CarrierHaarHistory);
    let device = crate::cpu_device();
    let latent = Tensor::<3>::zeros([1, 2, 2], &device);
    let mut cache = adapter.empty_cache(1, &device);
    let _ = adapter
        .forward_streaming(&mut cache, carrier_input(0, 2, latent.clone()))
        .unwrap();
    let with_history = adapter
        .forward_streaming(&mut cache, carrier_input(64, 2, latent.clone()))
        .unwrap();
    cache.reset();
    let after_reset = adapter
        .forward_streaming(&mut cache, carrier_input(64, 2, latent))
        .unwrap();

    let differences = [
        max_abs_diff(
            with_history.low().tensor().clone(),
            after_reset.low().tensor().clone(),
        ),
        max_abs_diff(
            with_history.low_mid().tensor().clone(),
            after_reset.low_mid().tensor().clone(),
        ),
        max_abs_diff(
            with_history.high_mid().tensor().clone(),
            after_reset.high_mid().tensor().clone(),
        ),
        max_abs_diff(
            with_history.high().tensor().clone(),
            after_reset.high().tensor().clone(),
        ),
    ];
    assert!(differences.into_iter().any(|difference| difference > 1e-6));
}

#[test]
fn carrier_tower_cache_is_causal_and_resettable() {
    let adapter = carrier_adapter(HaarDetailAdapterInputPath::CarrierHaarCausalTower);
    let device = crate::cpu_device();
    let latent = Tensor::<3>::zeros([1, 2, 2], &device);
    let mut cache = adapter.empty_cache(1, &device);
    let _ = adapter
        .forward_streaming(&mut cache, carrier_input(0, 2, latent.clone()))
        .unwrap();
    let with_history = adapter
        .forward_streaming(&mut cache, carrier_input(64, 2, latent.clone()))
        .unwrap();
    cache.reset();
    let after_reset = adapter
        .forward_streaming(&mut cache, carrier_input(64, 2, latent))
        .unwrap();

    let differences = [
        max_abs_diff(
            with_history.low().tensor().clone(),
            after_reset.low().tensor().clone(),
        ),
        max_abs_diff(
            with_history.low_mid().tensor().clone(),
            after_reset.low_mid().tensor().clone(),
        ),
        max_abs_diff(
            with_history.high_mid().tensor().clone(),
            after_reset.high_mid().tensor().clone(),
        ),
        max_abs_diff(
            with_history.high().tensor().clone(),
            after_reset.high().tensor().clone(),
        ),
    ];
    assert!(differences.into_iter().any(|difference| difference > 1e-6));
}

#[test]
fn fresh_carrier_tower_preserves_the_exact_zero_baseline() {
    let adapter = HaarDetailAdapterConfig::new(2, ChannelLayout::Mono)
        .with_input_path(HaarDetailAdapterInputPath::CarrierHaarCausalTower)
        .try_init(normalization(), &crate::cpu_device())
        .unwrap();
    let output = adapter
        .forward(carrier_input(0, 3, signal(1, 2, 3)))
        .unwrap();

    for tensor in [
        output.low().tensor(),
        output.low_mid().tensor(),
        output.high_mid().tensor(),
        output.high().tensor(),
    ] {
        assert!(
            tensor
                .clone()
                .into_data()
                .try_to_vec::<f32>()
                .unwrap()
                .iter()
                .all(|&value| value == 0.0)
        );
    }
}

#[test]
fn optimizer_activates_zero_initialized_outputs() {
    let device = crate::cpu_device().autodiff();
    let normalization = normalization();
    let mut adapter = HaarDetailAdapterConfig::new(2, ChannelLayout::Mono)
        .try_init(normalization, &device)
        .unwrap();
    let mut optimizer = AdamConfig::new().init();
    let latent = Tensor::<3>::ones([1, 2, 3], &device);

    for _ in 0..4 {
        let output = adapter
            .forward(
                HaarDetailAdapterInput::new(3 * DETAIL_ADAPTER_INPUT_STRIDE, latent.clone())
                    .unwrap(),
            )
            .unwrap();
        let target = output.low().tensor().ones_like();
        let loss = (output.low().tensor().clone() - target.clone())
            .square()
            .mean()
            + (output.low_mid().tensor().clone() - target.clone())
                .square()
                .mean()
            + (output.high_mid().tensor().clone() - target.clone())
                .square()
                .mean()
            + (output.high().tensor().clone() - target).square().mean();
        let grads = GradientsParams::from_grads(loss.backward(), &adapter);
        adapter = optimizer.step(1e-3, adapter, grads);
    }

    let output = adapter
        .forward(HaarDetailAdapterInput::new(96, latent).unwrap())
        .unwrap();
    for tensor in [
        output.low().tensor(),
        output.low_mid().tensor(),
        output.high_mid().tensor(),
        output.high().tensor(),
    ] {
        let values = tensor.clone().into_data().try_to_vec::<f32>().unwrap();
        assert!(values.iter().all(|value| value.is_finite()));
        assert!(values.iter().any(|value| value.abs() > 1e-4));
    }
}

#[test]
fn optimizer_activates_zero_initialized_carrier_history_projection() {
    let device = crate::cpu_device().autodiff();
    let normalization = normalization();
    let mut adapter = HaarDetailAdapterConfig::new(2, ChannelLayout::Mono)
        .with_input_path(HaarDetailAdapterInputPath::CarrierHaarHistory)
        .try_init(normalization, &device)
        .unwrap();
    let mut optimizer = AdamConfig::new().init();
    let latent = Tensor::<3>::zeros([1, 2, 3], &device);

    for _ in 0..4 {
        let input = carrier_input(0, 3, latent.clone());
        let output = adapter.forward(input).unwrap();
        let target = output.low().tensor().ones_like();
        let loss = (output.low().tensor().clone() - target.clone())
            .square()
            .mean()
            + (output.low_mid().tensor().clone() - target.clone())
                .square()
                .mean()
            + (output.high_mid().tensor().clone() - target.clone())
                .square()
                .mean()
            + (output.high().tensor().clone() - target).square().mean();
        let grads = GradientsParams::from_grads(loss.backward(), &adapter);
        adapter = optimizer.step(1e-3, adapter, grads);
    }

    let output = adapter.forward(carrier_input(0, 3, latent)).unwrap();
    for tensor in [
        output.low().tensor(),
        output.low_mid().tensor(),
        output.high_mid().tensor(),
        output.high().tensor(),
    ] {
        let values = tensor.clone().into_data().try_to_vec::<f32>().unwrap();
        assert!(values.iter().all(|value| value.is_finite()));
        assert!(values.iter().any(|value| value.abs() > 1e-4));
    }
}

#[test]
fn optimizer_activates_zero_initialized_carrier_tower_output() {
    let device = crate::cpu_device().autodiff();
    let normalization = normalization();
    let mut adapter = HaarDetailAdapterConfig::new(2, ChannelLayout::Mono)
        .with_input_path(HaarDetailAdapterInputPath::CarrierHaarCausalTower)
        .try_init(normalization, &device)
        .unwrap();
    let mut optimizer = AdamConfig::new().init();
    let latent = Tensor::<3>::zeros([1, 2, 3], &device);

    for _ in 0..4 {
        let input = carrier_input(0, 3, latent.clone());
        let output = adapter.forward(input).unwrap();
        let target = output.low().tensor().ones_like();
        let loss = (output.low().tensor().clone() - target.clone())
            .square()
            .mean()
            + (output.low_mid().tensor().clone() - target.clone())
                .square()
                .mean()
            + (output.high_mid().tensor().clone() - target.clone())
                .square()
                .mean()
            + (output.high().tensor().clone() - target).square().mean();
        let grads = GradientsParams::from_grads(loss.backward(), &adapter);
        adapter = optimizer.step(1e-3, adapter, grads);
    }

    let output = adapter.forward(carrier_input(0, 3, latent)).unwrap();
    for tensor in [
        output.low().tensor(),
        output.low_mid().tensor(),
        output.high_mid().tensor(),
        output.high().tensor(),
    ] {
        let values = tensor.clone().into_data().try_to_vec::<f32>().unwrap();
        assert!(values.iter().all(|value| value.is_finite()));
        assert!(values.iter().any(|value| value.abs() > 1e-4));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn streamed_adapter_matches_full(blocks in prop::collection::vec(1usize..6, 1..6)) {
        let adapter = active_adapter();
        let total_frames: usize = blocks.iter().sum();
        let latent = signal(1, 2, total_frames);
        let full = adapter.forward(
            HaarDetailAdapterInput::new(total_frames * DETAIL_ADAPTER_INPUT_STRIDE, latent.clone())
                .unwrap()
        ).unwrap();
        let mut cache = adapter.empty_cache(1, &crate::cpu_device());
        let mut offset = 0;
        let mut low = Vec::new();
        let mut low_mid = Vec::new();
        let mut high_mid = Vec::new();
        let mut high = Vec::new();
        for &frames in &blocks {
            let chunk = HaarDetailAdapterInput::new(
                frames * DETAIL_ADAPTER_INPUT_STRIDE,
                latent.clone().narrow(2, offset, frames),
            ).unwrap();
            let output = adapter.forward_streaming(&mut cache, chunk).unwrap();
            low.push(output.low().tensor().clone());
            low_mid.push(output.low_mid().tensor().clone());
            high_mid.push(output.high_mid().tensor().clone());
            high.push(output.high().tensor().clone());
            offset += frames;
        }
        for (streamed, expected) in [
            (Tensor::cat(low, 2), full.low().tensor().clone()),
            (Tensor::cat(low_mid, 2), full.low_mid().tensor().clone()),
            (Tensor::cat(high_mid, 2), full.high_mid().tensor().clone()),
            (Tensor::cat(high, 2), full.high().tensor().clone()),
        ] {
            prop_assert_eq!(streamed.dims(), expected.dims());
            prop_assert_eq!(max_abs_diff(streamed, expected), 0.0);
        }
    }

    #[test]
    fn streamed_carrier_adapter_matches_full(blocks in prop::collection::vec(1usize..6, 1..6)) {
        let adapter = carrier_adapter(HaarDetailAdapterInputPath::CarrierHaar);
        let total_frames: usize = blocks.iter().sum();
        let latent = signal(1, 2, total_frames);
        let full = adapter.forward(carrier_input(0, total_frames, latent.clone())).unwrap();
        let mut cache = adapter.empty_cache(1, &crate::cpu_device());
        let mut offset = 0;
        let mut low = Vec::new();
        let mut low_mid = Vec::new();
        let mut high_mid = Vec::new();
        let mut high = Vec::new();
        for &frames in &blocks {
            let chunk = carrier_input(
                offset * DETAIL_ADAPTER_INPUT_STRIDE,
                frames,
                latent.clone().narrow(2, offset, frames),
            );
            let output = adapter.forward_streaming(&mut cache, chunk).unwrap();
            low.push(output.low().tensor().clone());
            low_mid.push(output.low_mid().tensor().clone());
            high_mid.push(output.high_mid().tensor().clone());
            high.push(output.high().tensor().clone());
            offset += frames;
        }
        for (streamed, expected) in [
            (Tensor::cat(low, 2), full.low().tensor().clone()),
            (Tensor::cat(low_mid, 2), full.low_mid().tensor().clone()),
            (Tensor::cat(high_mid, 2), full.high_mid().tensor().clone()),
            (Tensor::cat(high, 2), full.high().tensor().clone()),
        ] {
            prop_assert_eq!(streamed.dims(), expected.dims());
            prop_assert_eq!(max_abs_diff(streamed, expected), 0.0);
        }
    }


    #[test]
    fn streamed_carrier_history_adapter_matches_full(blocks in prop::collection::vec(1usize..6, 1..6)) {
        let adapter = carrier_adapter(HaarDetailAdapterInputPath::CarrierHaarHistory);
        let total_frames: usize = blocks.iter().sum();
        let latent = signal(1, 2, total_frames);
        let full = adapter.forward(carrier_input(0, total_frames, latent.clone())).unwrap();
        let mut cache = adapter.empty_cache(1, &crate::cpu_device());
        let mut offset = 0;
        let mut low = Vec::new();
        let mut low_mid = Vec::new();
        let mut high_mid = Vec::new();
        let mut high = Vec::new();
        for &frames in &blocks {
            let chunk = carrier_input(
                offset * DETAIL_ADAPTER_INPUT_STRIDE,
                frames,
                latent.clone().narrow(2, offset, frames),
            );
            let output = adapter.forward_streaming(&mut cache, chunk).unwrap();
            low.push(output.low().tensor().clone());
            low_mid.push(output.low_mid().tensor().clone());
            high_mid.push(output.high_mid().tensor().clone());
            high.push(output.high().tensor().clone());
            offset += frames;
        }
        for (streamed, expected) in [
            (Tensor::cat(low, 2), full.low().tensor().clone()),
            (Tensor::cat(low_mid, 2), full.low_mid().tensor().clone()),
            (Tensor::cat(high_mid, 2), full.high_mid().tensor().clone()),
            (Tensor::cat(high, 2), full.high().tensor().clone()),
        ] {
            prop_assert_eq!(streamed.dims(), expected.dims());
            prop_assert_eq!(max_abs_diff(streamed, expected), 0.0);
        }
    }

    #[test]
    fn streamed_carrier_tower_adapter_matches_full(blocks in prop::collection::vec(1usize..6, 1..6)) {
        let adapter = carrier_adapter(HaarDetailAdapterInputPath::CarrierHaarCausalTower);
        let total_frames: usize = blocks.iter().sum();
        let latent = signal(1, 2, total_frames);
        let full = adapter.forward(carrier_input(0, total_frames, latent.clone())).unwrap();
        let mut cache = adapter.empty_cache(1, &crate::cpu_device());
        let mut offset = 0;
        let mut low = Vec::new();
        let mut low_mid = Vec::new();
        let mut high_mid = Vec::new();
        let mut high = Vec::new();
        for &frames in &blocks {
            let chunk = carrier_input(
                offset * DETAIL_ADAPTER_INPUT_STRIDE,
                frames,
                latent.clone().narrow(2, offset, frames),
            );
            let output = adapter.forward_streaming(&mut cache, chunk).unwrap();
            low.push(output.low().tensor().clone());
            low_mid.push(output.low_mid().tensor().clone());
            high_mid.push(output.high_mid().tensor().clone());
            high.push(output.high().tensor().clone());
            offset += frames;
        }
        for (streamed, expected) in [
            (Tensor::cat(low, 2), full.low().tensor().clone()),
            (Tensor::cat(low_mid, 2), full.low_mid().tensor().clone()),
            (Tensor::cat(high_mid, 2), full.high_mid().tensor().clone()),
            (Tensor::cat(high, 2), full.high().tensor().clone()),
        ] {
            prop_assert_eq!(streamed.dims(), expected.dims());
            prop_assert_eq!(max_abs_diff(streamed, expected), 0.0);
        }
    }
}
