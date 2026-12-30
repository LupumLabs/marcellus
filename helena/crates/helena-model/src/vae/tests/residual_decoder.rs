use burn::prelude::*;
use proptest::prelude::*;

use super::*;
use crate::causal::CausalWeightNormalization;
use crate::testutil::{WiderWeights, max_abs_diff, signal};
use burn::tensor::DType;

fn config() -> CausalResidualDecoderConfig {
    CausalResidualDecoderConfig::new(
        3,
        vec![
            CausalResidualDecoderStageConfig::new(5, 2),
            CausalResidualDecoderStageConfig::new(4, 2),
        ],
        2,
        3,
        ResidualMaximumAmplitude::new(0.25).unwrap(),
    )
    .with_base_channels(6)
    .with_latent_dilations(vec![1])
    .with_stage_dilations(vec![1, 2])
}

fn decoder() -> CausalResidualDecoder {
    let device = crate::cpu_device();
    device.seed(7);
    config().try_init(&device).unwrap()
}

fn active_decoder() -> CausalResidualDecoder {
    let device = crate::cpu_device();
    device.seed(7);
    config().try_init_active_output(&device).unwrap()
}

#[test]
fn residual_block_rejects_aggregate_weights_before_initialization() {
    // The two kernels exactly fill 4 GiB before bias. Raw kernels stay lazy on regression.
    let block = CausalResBlockConfig::new(16_384)
        .with_weight_normalization(CausalWeightNormalization::None);
    block.validate().unwrap();
    assert!(matches!(
        block.try_init(&crate::cpu_device()),
        Err(helena::Error::Validation(msg)) if msg.contains("causal residual block exceeds")
    ));
}

#[test]
fn residual_decoder_rejects_aggregate_weights_before_initialization() {
    // Four residual blocks and the two-phase upsampler fill 4 GiB before input and output.
    let mut decoder = config()
        .with_base_channels(8192)
        .with_kernel_size(2)
        .with_stage_dilations(vec![1, 2, 4])
        .with_weight_normalization(CausalWeightNormalization::None);
    decoder.stages = vec![CausalResidualDecoderStageConfig::new(8192, 2)];
    decoder.validate().unwrap();
    assert!(matches!(
        decoder.try_init(&crate::cpu_device()),
        Err(helena::Error::Validation(msg)) if msg.contains("residual decoder exceeds")
    ));
}

#[test]
fn residual_parameter_budget_counts_normalization_bias_and_phases() {
    let config = config()
        .with_bias(true)
        .with_weight_normalization(CausalWeightNormalization::PerOutputChannel);
    let decoder = config.try_init(&crate::cpu_device()).unwrap();
    assert_eq!(config.parameter_elements().unwrap(), decoder.num_params());
}

#[test]
fn residual_checkpoint_size_matches_encoded_decoder() {
    let mut single = config().with_stage_dilations(vec![1]);
    single.stages.truncate(1);
    for topology in [single, config().with_latent_dilations(vec![1, 2])] {
        for bias in [false, true] {
            for normalization in [
                CausalWeightNormalization::None,
                CausalWeightNormalization::PerOutputChannel,
            ] {
                let config = topology
                    .clone()
                    .with_bias(bias)
                    .with_weight_normalization(normalization);
                let decoder = config.try_init(&crate::cpu_device()).unwrap();
                assert_eq!(
                    config.checkpoint_bytes().unwrap(),
                    crate::weights::encode(&decoder).unwrap().len()
                );
            }
        }
    }
}

#[test]
#[cfg(target_pointer_width = "64")]
fn normalized_residual_checkpoint_rejects_header_only_overflow() {
    // Host arithmetic only. The normalized payload fills 4 GiB before 13 record headers.
    let mut config = CausalResidualDecoderConfig::new(
        115,
        vec![CausalResidualDecoderStageConfig::new(8162, 2)],
        1,
        2,
        ResidualMaximumAmplitude::new(0.25).unwrap(),
    )
    .with_base_channels(12_445)
    .with_kernel_size(2)
    .with_stage_dilations(vec![1])
    .with_weight_normalization(CausalWeightNormalization::PerOutputChannel);
    assert_eq!(config.parameter_elements().unwrap(), 1 << 30);
    assert!(
        matches!(config.validate_checkpoint_capacity(), Err(helena::Error::Validation(msg)) if msg.contains("weight capacity"))
    );
    config.latent_dim -= 1;
    assert_eq!(
        config.checkpoint_bytes().unwrap(),
        (1usize << 32) - 2 * 12_445 * 4 + 311
    );
}

#[test]
fn validates_topology_and_resource_bounds() {
    assert!(config().validate().is_ok());
    assert_eq!(config().total_upsample(), 4);
    assert_eq!(config().samples_out(5), 60);

    let bound = ResidualMaximumAmplitude::new(0.25).unwrap();
    assert!(
        CausalResidualDecoderConfig::new(0, config().stages, 2, 3, bound)
            .validate()
            .is_err()
    );
    assert!(
        CausalResidualDecoderConfig::new(3, vec![], 2, 3, bound)
            .validate()
            .is_err()
    );
    assert!(
        CausalResidualDecoderConfig::new(3, config().stages, 0, 3, bound)
            .validate()
            .is_err()
    );
    assert!(
        CausalResidualDecoderConfig::new(3, config().stages, 2, 0, bound)
            .validate()
            .is_err()
    );
    assert!(config().with_latent_dilations(vec![]).validate().is_err());
    assert!(config().with_stage_dilations(vec![]).validate().is_err());
    assert!(
        config()
            .with_latent_dilations(vec![1; 17])
            .validate()
            .is_err()
    );
    assert!(
        config()
            .with_stage_dilations(vec![1; 17])
            .validate()
            .is_err()
    );
    let seven_stages = (0..7)
        .map(|_| CausalResidualDecoderStageConfig::new(4, 1))
        .collect();
    assert!(
        CausalResidualDecoderConfig::new(3, seven_stages, 2, 3, bound)
            .with_latent_dilations(vec![1])
            .with_stage_dilations(vec![1; 16])
            .validate()
            .is_ok()
    );
    let eight_stages = (0..8)
        .map(|_| CausalResidualDecoderStageConfig::new(4, 1))
        .collect();
    assert!(
        CausalResidualDecoderConfig::new(3, eight_stages, 2, 3, bound)
            .with_latent_dilations(vec![1])
            .with_stage_dilations(vec![1; 16])
            .validate()
            .is_err()
    );
    assert!(
        CausalResidualDecoderConfig::new(
            3,
            vec![CausalResidualDecoderStageConfig::new(4, usize::MAX)],
            2,
            3,
            bound,
        )
        .validate()
        .is_err()
    );
}

#[test]
fn amplitude_bound_is_validated_during_deserialization() {
    for value in [0.0, -0.1, 1.1, f64::NAN] {
        assert!(ResidualMaximumAmplitude::new(value).is_err());
    }
    let bound = ResidualMaximumAmplitude::new(0.25).unwrap();
    let json = serde_json::to_value(bound).unwrap();
    assert_eq!(
        serde_json::from_value::<ResidualMaximumAmplitude>(json).unwrap(),
        bound
    );
}

#[test]
fn residual_projection_rejects_mismatched_execution_context() {
    let decoder = decoder();
    let latent = signal(1, 3, 2).autodiff();
    assert!(decoder.forward(latent.clone()).is_err());
    assert!(decoder.forward_attributed(latent).is_err());
}

#[test]
fn starts_as_exact_bounded_no_op() {
    let output = decoder().forward(signal(2, 3, 5)).unwrap();
    assert_eq!(output.dims(), [2, 2, 60]);
    assert_eq!(
        output.into_data().try_to_vec::<f32>().unwrap(),
        vec![0.0; 240]
    );
}

#[test]
fn attribution_is_exact_after_the_bounded_activation() {
    let device = crate::cpu_device();
    device.seed(19);
    let decoder = config()
        .with_bias(true)
        .try_init_active_output(&device)
        .unwrap();
    let latent = signal(2, 3, 5);
    let expected = decoder.forward(latent.clone()).unwrap();
    let attribution = decoder.forward_attributed(latent).unwrap();

    assert!(max_abs_diff(expected, attribution.residual().clone()) <= 1e-7);
    assert!(
        max_abs_diff(
            attribution.residual().clone(),
            attribution.bias_only().clone() + attribution.weight_conditioned_effect().clone(),
        ) <= 1e-7
    );
    assert!(
        attribution
            .bias_only()
            .clone()
            .abs()
            .max()
            .into_scalar::<f32>()
            > 1e-6
    );
    assert!(
        attribution
            .weight_conditioned_effect()
            .clone()
            .abs()
            .max()
            .into_scalar::<f32>()
            > 1e-6
    );
}

#[test]
fn cast_residual_attribution_preserves_projection_precision() {
    let device = crate::cpu_device();
    let decoder = config()
        .with_bias(true)
        .try_init_active_output(&device)
        .unwrap()
        .map(&mut WiderWeights);
    let latent = signal(2, 3, 5).cast(DType::F64);
    let full = decoder.forward(latent.clone()).unwrap();
    let parts = decoder.forward_attributed(latent).unwrap();
    for part in [
        parts.residual(),
        parts.bias_only(),
        parts.weight_conditioned_effect(),
    ] {
        assert_eq!(part.dtype(), DType::F64);
        assert_eq!(part.dims(), full.dims());
        assert!(part.clone().abs().max().into_scalar::<f64>() > 0.0);
    }
    assert_eq!(
        parts.residual().clone().into_data(),
        full.clone().into_data()
    );
    let sum = parts.bias_only().clone() + parts.weight_conditioned_effect().clone();
    assert!((full - sum).abs().max().into_scalar::<f64>() < 1e-12);
}

#[test]
fn cast_stack_streams_at_weight_precision_after_rejection_and_reset() {
    let device = crate::cpu_device();
    let decoder = active_decoder();
    let mut stale = decoder.empty_cache(1, &device);
    let decoder = decoder.map(&mut WiderWeights);
    let latent = signal(1, 3, 5).cast(DType::F64);
    let full = decoder.forward(latent.clone()).unwrap();
    assert!(
        decoder
            .forward_streaming(&mut stale, latent.clone())
            .is_err()
    );
    let mut cache = decoder.empty_cache(1, &device);
    for _ in 0..2 {
        assert!(
            decoder
                .forward_streaming(&mut cache, signal(1, 3, 5))
                .is_err()
        );
        let output = decoder
            .forward_streaming(&mut cache, latent.clone())
            .unwrap();
        assert_eq!(output.dtype(), DType::F64);
        assert_eq!(output.into_data(), full.clone().into_data());
        cache.reset();
    }
}

#[test]
fn attribution_makes_absent_output_bias_an_exact_zero() {
    let attribution = active_decoder()
        .forward_attributed(signal(1, 3, 5))
        .unwrap();

    let bias_only = attribution
        .bias_only()
        .clone()
        .into_data()
        .try_to_vec::<f32>()
        .unwrap();
    assert_eq!(bias_only.len(), 120);
    assert!(bias_only.into_iter().all(|value| value == 0.0));
}

#[test]
fn rejects_wrong_latent_width_before_convolution() {
    let error = decoder().forward(signal(1, 2, 3)).unwrap_err();
    assert!(error.to_string().contains("shape"));
}

#[test]
fn rejects_empty_latent_sequences_before_convolution() {
    let device = crate::cpu_device();
    let decoder = decoder();
    assert!(decoder.forward(Tensor::zeros([1, 3, 0], &device)).is_err());
    let mut cache = decoder.empty_cache(1, &device);
    assert!(
        decoder
            .forward_streaming(&mut cache, Tensor::zeros([1, 3, 0], &device))
            .is_err()
    );
}

#[test]
fn residual_decoder_rejects_empty_batches_before_projection() {
    let device = crate::cpu_device();
    let decoder = decoder();
    let empty = Tensor::zeros([0, 3, 2], &device);
    assert!(decoder.forward(empty.clone()).is_err());
    assert!(decoder.forward_attributed(empty.clone()).is_err());
    let mut cache = decoder.empty_cache(1, &device);
    assert!(decoder.forward_streaming(&mut cache, empty).is_err());
    let latent = signal(1, 3, 2);
    assert_eq!(
        decoder
            .forward_streaming(&mut cache, latent.clone())
            .unwrap()
            .into_data(),
        decoder.forward(latent).unwrap().into_data()
    );
}

#[test]
fn rejects_streaming_batch_that_does_not_match_cache() {
    let decoder = decoder();
    let mut cache = decoder.empty_cache(1, &crate::cpu_device());
    let error = decoder
        .forward_streaming(&mut cache, signal(2, 3, 2))
        .unwrap_err();
    assert!(error.to_string().contains("shape"));
}

#[test]
fn plan_is_causal_and_matches_upsampling() {
    let plan = config().plan().unwrap();
    assert_eq!(plan.lookahead(), helena::Frames(0));
    assert_eq!(plan.total_stride().unwrap(), 1);
    assert_eq!(plan.total_upsample().unwrap(), 12);
    assert_eq!(
        plan.total_upsample().unwrap() as usize,
        config().samples_out(1)
    );
}

proptest! {
    #[test]
    fn streaming_matches_full(blocks in prop::collection::vec(1usize..7, 1..6)) {
        let decoder = active_decoder();
        let total = blocks.iter().sum();
        let latent = signal(1, 3, total);
        let full = decoder.forward(latent.clone()).unwrap();
        prop_assert!(full.clone().abs().max().into_scalar::<f32>() > 1e-6);
        let mut cache = decoder.empty_cache(1, &crate::cpu_device());
        let mut offset = 0;
        let mut pieces = Vec::with_capacity(blocks.len());
        for &len in &blocks {
            pieces.push(
                decoder
                    .forward_streaming(&mut cache, latent.clone().narrow(2, offset, len))
                    .unwrap(),
            );
            offset += len;
        }
        let streamed = Tensor::cat(pieces, 2);
        prop_assert_eq!(streamed.dims(), full.dims());
        prop_assert!(max_abs_diff(streamed, full) <= 1e-5);
    }
}

#[test]
fn cache_is_instance_branded_and_resettable() {
    let first = active_decoder();
    let second = active_decoder();
    let mut cache = first.empty_cache(1, &crate::cpu_device());
    assert!(
        second
            .forward_streaming(&mut cache, signal(1, 3, 2))
            .is_err()
    );

    let mut cache = first.empty_cache(1, &crate::cpu_device());
    let input = signal(1, 3, 3);
    let expected = first.forward(input.clone()).unwrap();
    assert!(expected.clone().abs().max().into_scalar::<f32>() > 1e-6);
    let _ = first
        .forward_streaming(&mut cache, signal(1, 3, 2))
        .unwrap();
    cache.reset();
    let actual = first.forward_streaming(&mut cache, input).unwrap();
    assert!(max_abs_diff(actual, expected) <= 1e-6);
}
