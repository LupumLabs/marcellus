use helena_dsp::{HaarBands, HaarNormalizationFitter};

use super::*;
use helena::Fingerprint;

fn normalization() -> HaarNormalizationFingerprint {
    normalization_with_factor(1.0)
}

fn source_identity() -> HaarMacroAttentionSourceIdentity {
    HaarMacroAttentionSourceIdentity(Fingerprint::of("macro-test-source").unwrap())
}

fn normalization_with_factor(factor: f32) -> HaarNormalizationFingerprint {
    let bands = HaarBands::new(
        8,
        [
            vec![0.0, factor],
            vec![0.0, 2.0 * factor],
            vec![0.0, 3.0 * factor],
            vec![0.0, 4.0 * factor],
        ],
    )
    .unwrap();
    let mut fitter = HaarNormalizationFitter::new(2).unwrap();
    fitter.push(&bands).unwrap();
    fitter.finish().unwrap().fingerprint()
}

fn codes(frames: usize) -> BandCodeSet {
    codes_with_phase(frames, 0.0)
}

fn codes_with_phase(frames: usize, phase_offset: f32) -> BandCodeSet {
    let config = HaarDetailProbeConfig::four_channel_v1();
    let device = crate::cpu_device();
    let tensor = |phase: f32| {
        let values = (0..2 * 4 * frames)
            .map(|index| (index as f32 * 0.071 + phase + phase_offset).sin())
            .collect::<Vec<_>>();
        Tensor::from_data(TensorData::new(values, [2, 4, frames]), &device)
    };
    BandCodeSet::new(
        config,
        frames * config.block_samples(),
        normalization(),
        tensor(0.1),
        tensor(0.3),
        tensor(0.5),
        tensor(0.7),
    )
    .unwrap()
}

fn slice_codes(codes: &BandCodeSet, offset: usize, frames: usize) -> BandCodeSet {
    BandCodeSet::new(
        codes.config(),
        frames * codes.config().block_samples(),
        codes.normalization(),
        codes.low().tensor().clone().narrow(2, offset, frames),
        codes.low_mid().tensor().clone().narrow(2, offset, frames),
        codes.high_mid().tensor().clone().narrow(2, offset, frames),
        codes.high().tensor().clone().narrow(2, offset, frames),
    )
    .unwrap()
}

fn max_abs(a: Tensor<3>, b: Tensor<3>) -> f32 {
    (a - b).abs().max().into_scalar::<f32>()
}

fn set_linear_weight(linear: &mut Linear, weight: Tensor<2>) {
    linear.weight = Param::from_tensor(weight);
    if let Some(bias) = &linear.bias {
        linear.bias = Some(Param::from_tensor(bias.val().zeros_like()));
    }
}

#[test]
fn production_config_pins_macro_clock_and_horizon() {
    let config = HaarMacroAttentionConfig::default();
    assert_eq!(config, HaarMacroAttentionConfig::macro_64x1024_v1());
    assert_eq!(
        config.topology(),
        HaarMacroAttentionTopology::Macro64x1024V1
    );
    assert_eq!(config.code_frames_per_token(), 64);
    assert_eq!(config.token_waveform_samples(), 1_024);
    assert_eq!(config.context_tokens(), 1_024);
    assert_eq!(config.context_code_frames(), 65_536);
    assert_eq!(config.context_waveform_samples(), 1_048_576);
    assert_eq!(
        serde_json::to_string(&config).unwrap(),
        r#"{"topology":"macro64x1024_v1"}"#
    );
    assert!(serde_json::from_str::<HaarMacroAttentionConfig>(r#"{"tokens":128}"#).is_err());
}

#[test]
fn zero_initialized_sidecar_is_exact_identity() {
    let device = crate::cpu_device();
    let model = HaarMacroAttentionConfig::default()
        .try_init(normalization(), source_identity(), &device)
        .unwrap();
    let input = codes(128);
    let output = model.forward(input.clone()).unwrap();
    for (actual, expected) in [
        (output.low.into_tensor(), input.low.into_tensor()),
        (output.low_mid.into_tensor(), input.low_mid.into_tensor()),
        (output.high_mid.into_tensor(), input.high_mid.into_tensor()),
        (output.high.into_tensor(), input.high.into_tensor()),
    ] {
        assert_eq!(max_abs(actual, expected), 0.0);
    }
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn macro_attention_f32_i8_preserves_causality_past_token_127() {
    crate::testutil::with_f32_i8_device(|device| {
        // The correction at token 129 consumes the complete 129-record prefix.
        let tokens = 130;
        let mut model = HaarMacroAttentionConfig::default()
            .try_init(normalization(), source_identity(), &device)
            .unwrap();
        model.set_raw_gain(0.4);
        // Zero queries leave only the age penalty. The newest key is the unique maximum.
        let zero = model.to_q.weight.val().zeros_like();
        set_linear_weight(&mut model.to_q, zero);
        let input = codes(tokens * CODE_FRAMES_PER_TOKEN);
        let full = model.forward(input.clone()).unwrap();
        let mut cache = model.empty_cache(input.batch(), &device);
        let streamed = model.forward_streaming(&mut cache, input).unwrap();
        assert_eq!(cache.records(), tokens);
        assert_eq!(cache.pending_frames(), 0);
        let difference = (full.low.into_tensor() - streamed.low.into_tensor())
            .into_data()
            .try_into_vec::<f32>()
            .unwrap();
        assert!(difference.iter().all(|d| d.abs() <= 1e-5));

        let ages = streaming_age_bias(1, 1, tokens, &device, FloatDType::F32)
            .into_data()
            .try_into_vec::<f32>()
            .unwrap();
        for (position, age) in ages.into_iter().enumerate() {
            assert_eq!(age, (tokens - 1 - position) as f32 / 16.0);
        }
    });
}

#[test]
fn streamed_chunks_match_full_sequence_with_active_correction() {
    let device = crate::cpu_device();
    let mut model = HaarMacroAttentionConfig::default()
        .try_init(normalization(), source_identity(), &device)
        .unwrap();
    model.set_raw_gain(0.4);
    let input = codes(192);
    let full = model.forward(input.clone()).unwrap();
    let mut cache = model.empty_cache(2, &device);
    let mut offset = 0;
    let mut chunks = Vec::new();
    for frames in [17, 83, 29, 63] {
        let chunk = slice_codes(&input, offset, frames);
        chunks.push(model.forward_streaming(&mut cache, chunk).unwrap());
        offset += frames;
    }
    assert_eq!(offset, input.frames());
    assert_eq!(cache.records(), 3);
    assert_eq!(cache.pending_frames(), 0);
    for (actual, expected) in [
        (
            Tensor::cat(chunks.iter().map(|c| c.low().tensor().clone()).collect(), 2),
            full.low.into_tensor(),
        ),
        (
            Tensor::cat(
                chunks
                    .iter()
                    .map(|c| c.low_mid().tensor().clone())
                    .collect(),
                2,
            ),
            full.low_mid.into_tensor(),
        ),
        (
            Tensor::cat(
                chunks
                    .iter()
                    .map(|c| c.high_mid().tensor().clone())
                    .collect(),
                2,
            ),
            full.high_mid.into_tensor(),
        ),
        (
            Tensor::cat(
                chunks.iter().map(|c| c.high().tensor().clone()).collect(),
                2,
            ),
            full.high.into_tensor(),
        ),
    ] {
        let difference = max_abs(actual, expected);
        assert!(difference <= 1e-5, "maximum difference was {difference}");
    }
}

#[test]
fn mapped_macro_attention_preserves_f64_through_rejection_and_reset() {
    use burn::tensor::DType;

    let device = crate::cpu_device();
    assert_eq!(DType::from(device.settings().float_dtype), DType::F32);
    let mut model = HaarMacroAttentionConfig::default()
        .try_init(normalization(), source_identity(), &device)
        .unwrap();
    model.set_raw_gain(0.4);
    let mut stale = model.empty_cache(2, &device);
    let model = model.map(&mut crate::testutil::WiderWeights);
    let (identity, fine) = unpack_codes(codes(192));
    let input = repack_codes(identity, fine.cast(DType::F64)).unwrap();
    let full = unpack_codes(model.forward(input.clone()).unwrap()).1;
    assert_eq!(full.dtype(), DType::F64);
    assert!(model.forward_streaming(&mut stale, input.clone()).is_err());

    let mut cache = model.empty_cache(2, &device);
    let first = model
        .forward_streaming(&mut cache, slice_codes(&input, 0, 81))
        .unwrap();
    assert!(model.forward_streaming(&mut cache, codes(1)).is_err());
    assert_eq!((cache.records(), cache.pending_frames()), (1, 17));
    let rest = model
        .forward_streaming(&mut cache, slice_codes(&input, 81, 111))
        .unwrap();
    let streamed = Tensor::cat(vec![unpack_codes(first).1, unpack_codes(rest).1], 2);
    cache.reset();
    let replay = unpack_codes(model.forward_streaming(&mut cache, input).unwrap()).1;
    for output in [streamed, replay] {
        assert_eq!(output.dtype(), DType::F64);
        assert!((output - full.clone()).abs().max().into_scalar::<f64>() <= 1e-9);
    }
}

#[test]
fn active_sidecar_has_no_startup_audio_sink() {
    let device = crate::cpu_device();
    let mut model = HaarMacroAttentionConfig::default()
        .try_init(normalization(), source_identity(), &device)
        .unwrap();
    model.set_raw_gain(0.4);
    let input = codes(64);
    let output = model.forward(input.clone()).unwrap();
    for (actual, expected) in [
        (output.low.into_tensor(), input.low.into_tensor()),
        (output.low_mid.into_tensor(), input.low_mid.into_tensor()),
        (output.high_mid.into_tensor(), input.high_mid.into_tensor()),
        (output.high.into_tensor(), input.high.into_tensor()),
    ] {
        assert_eq!(max_abs(actual, expected), 0.0);
    }
}

#[test]
fn causal_mask_excludes_future_values_below_any_finite_logit() {
    let device = crate::cpu_device();
    let mut model = HaarMacroAttentionConfig::default()
        .try_init(normalization(), source_identity(), &device)
        .unwrap();
    let identity = Tensor::<2>::eye(MODEL_CHANNELS, &device);
    set_linear_weight(&mut model.to_q, identity.clone());
    set_linear_weight(&mut model.to_k, identity.clone().mul_scalar(-1.0));
    set_linear_weight(&mut model.to_v, identity.clone());
    set_linear_weight(&mut model.to_out, identity);
    set_linear_weight(
        &mut model.mlp_out,
        Tensor::zeros([MLP_CHANNELS, MODEL_CHANNELS], &device),
    );

    let tokens = |future_coordinate: usize| {
        let mut values = vec![0.0; 3 * MODEL_CHANNELS];
        values[0] = 1.0e12;
        values[MODEL_CHANNELS + 1] = 1.0e12;
        values[2 * MODEL_CHANNELS + future_coordinate] = 1.0e12;
        Tensor::from_data(TensorData::new(values, [1, 3, MODEL_CHANNELS]), &device)
    };
    let first = model.attend_full(tokens(2)).narrow(1, 0, 1);
    let second = model.attend_full(tokens(3)).narrow(1, 0, 1);
    assert!(first.clone().is_finite().all().into_scalar::<bool>());
    assert!(second.clone().is_finite().all().into_scalar::<bool>());
    assert!(max_abs(first, second) <= 1e-6);
}

#[test]
fn streaming_memory_is_bounded_and_reset_is_idempotent() {
    let device = crate::cpu_device();
    let shape = MacroAttentionShape {
        code_frames_per_token: 2,
        context_tokens: 3,
        model_channels: 8,
        heads: 2,
        mlp_channels: 16,
    };
    let model = HaarMacroAttention::try_init_with(
        HaarMacroAttentionConfig::default(),
        shape,
        normalization(),
        source_identity(),
        &device,
    )
    .unwrap();
    assert!(model.forward(codes(8)).is_err());
    let mut cache = model.empty_cache(2, &device);
    model.forward_streaming(&mut cache, codes(11)).unwrap();
    assert_eq!(cache.records(), 3);
    assert_eq!(cache.pending_frames(), 1);
    cache.reset();
    cache.reset();
    assert_eq!(cache.records(), 0);
    assert_eq!(cache.pending_frames(), 0);
}

#[test]
fn evicted_records_cannot_influence_later_output() {
    let device = crate::cpu_device();
    let shape = MacroAttentionShape {
        code_frames_per_token: 2,
        context_tokens: 3,
        model_channels: 8,
        heads: 2,
        mlp_channels: 16,
    };
    let mut model = HaarMacroAttention::try_init_with(
        HaarMacroAttentionConfig::default(),
        shape,
        normalization(),
        source_identity(),
        &device,
    )
    .unwrap();
    model.set_raw_gain(0.4);
    let mut first = model.empty_cache(2, &device);
    let mut second = model.empty_cache(2, &device);
    model
        .forward_streaming(&mut first, codes_with_phase(6, 0.0))
        .unwrap();
    model
        .forward_streaming(&mut second, codes_with_phase(6, 1.7))
        .unwrap();
    for phase in [0.2, 0.4, 0.6] {
        model
            .forward_streaming(&mut first, codes_with_phase(2, phase))
            .unwrap();
        model
            .forward_streaming(&mut second, codes_with_phase(2, phase))
            .unwrap();
    }
    let probe = codes_with_phase(2, 0.8);
    let first_output = model.forward_streaming(&mut first, probe.clone()).unwrap();
    let second_output = model.forward_streaming(&mut second, probe).unwrap();
    for (actual, expected) in [
        (
            first_output.low.into_tensor(),
            second_output.low.into_tensor(),
        ),
        (
            first_output.low_mid.into_tensor(),
            second_output.low_mid.into_tensor(),
        ),
        (
            first_output.high_mid.into_tensor(),
            second_output.high_mid.into_tensor(),
        ),
        (
            first_output.high.into_tensor(),
            second_output.high.into_tensor(),
        ),
    ] {
        assert!(max_abs(actual, expected) <= 1e-6);
    }
}

#[test]
fn mapped_context_gate_placement_must_match_the_attention_input() {
    let device = crate::cpu_device();
    let mut model = HaarMacroAttentionConfig::default()
        .try_init(normalization(), source_identity(), &device)
        .unwrap();
    let mut cache = model.empty_cache(2, &device);
    model.context_gate.weight = model
        .context_gate
        .weight
        .map(|t| t.cast(burn::tensor::DType::F64));
    assert!(model.forward_streaming(&mut cache, codes(7)).is_err());
    assert_eq!(cache.pending_frames(), 0);
}

#[test]
fn macro_cache_rejects_incompatible_placement_before_accumulating_frames() {
    let device = crate::cpu_device();
    let model = HaarMacroAttentionConfig::default()
        .try_init(normalization(), source_identity(), &device)
        .unwrap();
    let mut cache = model.empty_cache(2, &device.autodiff());
    assert!(model.forward_streaming(&mut cache, codes(7)).is_err());
    assert_eq!(cache.records(), 0);
    assert_eq!(cache.pending_frames(), 0);
}

#[test]
fn topology_normalization_batch_and_cache_brand_are_enforced() {
    let device = crate::cpu_device();
    let model = HaarMacroAttentionConfig::default()
        .try_init(normalization(), source_identity(), &device)
        .unwrap();
    let mut cache = model.empty_cache(1, &device);
    assert!(model.forward_streaming(&mut cache, codes(4)).is_err());

    let other = HaarMacroAttentionConfig::default()
        .try_init(normalization(), source_identity(), &device)
        .unwrap();
    let mut other_cache = other.empty_cache(2, &device);
    assert!(model.forward_streaming(&mut other_cache, codes(4)).is_err());

    let mismatched_normalization = HaarMacroAttentionConfig::default()
        .try_init(normalization_with_factor(1.5), source_identity(), &device)
        .unwrap();
    assert!(mismatched_normalization.forward(codes(64)).is_err());

    let narrow = HaarDetailProbeConfig::two_channel_v1();
    let tensor = Tensor::<3>::zeros([1, 2, 4], &device);
    let narrow = BandCodeSet::new(
        narrow,
        4 * narrow.block_samples(),
        normalization(),
        tensor.clone(),
        tensor.clone(),
        tensor.clone(),
        tensor,
    )
    .unwrap();
    assert!(model.forward(narrow).is_err());
}
