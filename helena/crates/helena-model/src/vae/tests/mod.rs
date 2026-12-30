use std::num::NonZeroU64;

mod composite;
mod decoder;
mod encoder;
mod residual_decoder;

use burn::prelude::*;
use burn::tensor::TensorData;
use proptest::prelude::*;

use super::*;

fn seeded_block(channels: usize, kernel: usize, dilation: usize) -> CausalResBlock {
    let device = crate::cpu_device();
    device.seed(0);
    CausalResBlockConfig::new(channels)
        .with_kernel_size(kernel)
        .with_dilation(dilation)
        .try_init(&device)
        .unwrap()
}

use crate::testutil::{max_abs_diff, signal};

proptest! {
    /// Streaming the residual unit over any block decomposition reproduces the
    /// full-sequence forward: the block inherits the cached-convolution guarantee
    /// because pre-activation, the residual add, and the pointwise mix are all
    /// pointwise, and the only memory is the dilated convolution's cache.
    #[test]
    fn streaming_equals_full(
        channels in 1usize..4,
        kernel in 1usize..6,
        dilation in 1usize..5,
        blocks in prop::collection::vec(1usize..9, 1..6),
    ) {
        let block = seeded_block(channels, kernel, dilation);
        let total: usize = blocks.iter().sum();
        let full_in = signal(1, channels, total);
        let full_out = block.forward(full_in.clone()).unwrap();

        let mut cache = block.empty_cache(1, &crate::cpu_device());
        let mut offset = 0;
        let mut pieces = Vec::with_capacity(blocks.len());
        for &len in &blocks {
            let piece = full_in.clone().narrow(2, offset, len);
            pieces.push(block.forward_streaming(&mut cache, piece).unwrap());
            offset += len;
        }
        let streamed = Tensor::cat(pieces, 2);

        prop_assert_eq!(streamed.dims(), full_out.dims());
        let diff = max_abs_diff(streamed, full_out);
        prop_assert!(diff <= 1e-5, "max abs diff {diff}");
    }
}

#[test]
fn preserves_shape() {
    let block = seeded_block(3, 3, 2);
    let x = signal(2, 3, 20);
    assert_eq!(block.forward(x.clone()).unwrap().dims(), [2, 3, 20]);
    let mut cache = block.empty_cache(2, &crate::cpu_device());
    assert_eq!(
        block.forward_streaming(&mut cache, x).unwrap().dims(),
        [2, 3, 20]
    );
}

#[test]
fn first_block_matches_full() {
    let block = seeded_block(2, 4, 3);
    let x = signal(1, 2, 12);
    let full = block.forward(x.clone()).unwrap();
    let mut cache = block.empty_cache(1, &crate::cpu_device());
    let streamed = block.forward_streaming(&mut cache, x).unwrap();
    assert!(max_abs_diff(streamed, full) <= 1e-6);
}

#[test]
fn reset_restores_stream_start() {
    let block = seeded_block(2, 3, 2);
    let x = signal(1, 2, 8);
    let full = block.forward(x.clone()).unwrap();

    let mut cache = block.empty_cache(1, &crate::cpu_device());
    let _ = block
        .forward_streaming(&mut cache, signal(1, 2, 5))
        .unwrap();
    cache.reset();
    let streamed = block.forward_streaming(&mut cache, x).unwrap();
    assert!(max_abs_diff(streamed, full) <= 1e-6);
}

#[test]
fn beta_schedule_linear_warmup_saturates_at_target() {
    let schedule = VaeBetaSchedule::linear_warmup(NonZeroU64::new(4).unwrap());
    assert_eq!(schedule.beta_for_completed_steps(0.2, 0), 0.05);
    assert_eq!(schedule.beta_for_completed_steps(0.2, 1), 0.1);
    assert_eq!(schedule.beta_for_completed_steps(0.2, 3), 0.2);
    assert_eq!(schedule.beta_for_completed_steps(0.2, 100), 0.2);
}

#[test]
fn beta_schedule_rejects_zero_warmup() {
    let err = serde_json::from_value::<VaeBetaSchedule>(serde_json::json!({
        "type": "linear_warmup",
        "warmup_steps": 0
    }))
    .unwrap_err();

    assert!(
        err.to_string().contains("warmup_steps"),
        "error should name warmup_steps: {err}"
    );
}

#[test]
fn latent_spread_rejects_disabled_or_non_finite_values() {
    for value in [
        serde_json::json!({"min_std": 0.0, "weight": 1.0}),
        serde_json::json!({"min_std": -0.1, "weight": 1.0}),
        serde_json::json!({"min_std": 0.1, "weight": 0.0}),
        serde_json::json!({"min_std": 0.1, "weight": -1.0}),
        serde_json::json!({"min_std": null, "weight": 1.0}),
    ] {
        assert!(
            serde_json::from_value::<VaeLatentSpread>(value).is_err(),
            "invalid latent spread policy should be rejected"
        );
    }
}

#[test]
fn latent_spread_round_trips() {
    let policy = VaeLatentSpread::new(0.05, 0.25).unwrap();
    let json = serde_json::to_value(policy).unwrap();

    assert_eq!(json["min_std"], 0.05);
    assert_eq!(json["weight"], 0.25);
    assert_eq!(
        serde_json::from_value::<VaeLatentSpread>(json).unwrap(),
        policy
    );
}

#[test]
fn is_differentiable() {
    // The encoder trains through the residual unit; confirm gradients flow to the
    // input through silu, the residual add, and both causal convolutions.
    let device = crate::cpu_device().autodiff();
    device.seed(0);
    let block = CausalResBlockConfig::new(2)
        .with_kernel_size(3)
        .with_dilation(2)
        .try_init(&device)
        .unwrap();

    let data: Vec<f32> = (0..2 * 2 * 9).map(|i| i as f32 * 0.1).collect();
    let x = Tensor::<3>::from_data(TensorData::new(data, [2, 2, 9]), &device).require_grad();

    let y = block.forward(x.clone()).unwrap();
    let loss = y.clone().mul(y).sum();
    let grads = loss.backward();

    let gx = x.grad(&grads).expect("input gradient exists");
    let g = gx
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
fn validation_delegates_to_causal_caps() {
    assert!(CausalResBlockConfig::new(0).validate().is_err());
    assert!(
        CausalResBlockConfig::new(4)
            .with_kernel_size(0)
            .validate()
            .is_err()
    );
    assert!(
        CausalResBlockConfig::new(4)
            .with_dilation(0)
            .validate()
            .is_err()
    );
    assert!(CausalResBlockConfig::new(4).validate().is_ok());
    assert!(
        CausalResBlockConfig::new(8)
            .with_dilation(4)
            .validate()
            .is_ok()
    );
}

#[test]
fn residual_block_validates_both_convolutions_before_advancing() {
    use burn::module::{ModuleMapper, Param};
    struct MovePointwise;
    impl ModuleMapper for MovePointwise {
        fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
            let shape: [usize; D] = param.lazy_shape().dims();
            if matches!(shape.as_slice(), [_, _, 1]) {
                param.map(|t| t.autodiff())
            } else {
                param
            }
        }
    }
    let block = seeded_block(2, 3, 1);
    let mut cache = block.empty_cache(1, &crate::cpu_device());
    let mixed = block.clone().map(&mut MovePointwise);
    let x = signal(1, 2, 8);
    assert!(mixed.forward(x.clone()).is_err());
    assert!(matches!(
        mixed.forward_streaming(&mut cache, x.clone()),
        Err(helena::Error::Validation(_))
    ));
    let retry = block.forward_streaming(&mut cache, x.clone()).unwrap();
    assert!(max_abs_diff(retry, block.forward(x).unwrap()) <= 1e-6);
}
