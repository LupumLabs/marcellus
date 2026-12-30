use burn::module::{ModuleMapper, Param};
use burn::tensor::DType;
use proptest::prelude::*;

use crate::vae::{CausalResBlockConfig, DecoderConfig, DecoderStageConfig};

use super::super::{CausalConv1dConfig, CausalStack, StackLayer};
use super::*;

/// A seeded stack of `n` stride-1 residual convolutions plus one strided
/// downsample, over a single channel width. The strided layer sets the stack's
/// block modulus, exercising the multiple-of-stride streaming contract.
fn seeded_stack(channels: usize, kernel: usize, stride: usize) -> CausalStack {
    let device = crate::cpu_device();
    device.seed(0);
    let residual = CausalConv1dConfig::new(channels, channels, kernel)
        .try_init(&device)
        .unwrap();
    let downsample = CausalConv1dConfig::new(channels, channels, kernel)
        .with_stride(stride)
        .try_init(&device)
        .unwrap();
    CausalStack::new(vec![
        StackLayer::Conv(residual),
        StackLayer::Conv(downsample),
    ])
}

proptest! {
    /// Streaming a stack over any decomposition into multiple-of-modulus blocks
    /// reproduces the full-sequence forward bit-exactly: the stack composes the
    /// per-layer cached-convolution guarantee.
    #[test]
    fn streaming_equals_full(
        channels in 1usize..4,
        kernel in 1usize..5,
        stride in 2usize..5,
        units in prop::collection::vec(1usize..5, 1..5),
    ) {
        let stack = seeded_stack(channels, kernel, stride);
        prop_assert_eq!(stack.block_modulus(), stride);
        let blocks: Vec<usize> = units.iter().map(|u| u * stride).collect();
        let total: usize = blocks.iter().sum();
        let full_in = signal(1, channels, total);
        let full_out = stack.forward(full_in.clone()).unwrap();

        let mut cache = stack.empty_cache(1, &crate::cpu_device());
        let mut offset = 0;
        let mut pieces = Vec::with_capacity(blocks.len());
        for &len in &blocks {
            let block = full_in.clone().narrow(2, offset, len);
            pieces.push(stack.forward_streaming(&mut cache, block).unwrap());
            offset += len;
        }
        let streamed = Tensor::cat(pieces, 2);

        prop_assert_eq!(streamed.dims(), full_out.dims());
        let diff = max_abs_diff(streamed, full_out);
        prop_assert!(diff <= 1e-5, "max abs diff {diff}");
    }
}

#[test]
fn block_modulus_is_product_of_conv_strides() {
    // Residual (stride 1) + downsample (stride 3): modulus 3, not 1 or 4.
    let stack = seeded_stack(2, 3, 3);
    assert_eq!(stack.len(), 2);
    assert_eq!(stack.block_modulus(), 3);
}

#[test]
fn streaming_addressability_checks_residual_context_at_the_upsampled_rate() {
    let up = seeded_up_conv(1, 2, 1, 3, 1);
    let residual = CausalResBlockConfig::new(2)
        .with_kernel_size(3)
        .with_dilation(7)
        .try_init(&crate::cpu_device())
        .unwrap();
    let max_padded_frames = isize::MAX as usize / (2 * std::mem::size_of::<f32>());
    let max_block_frames = (max_padded_frames - residual.left_context()) / up.stride();
    let stack = CausalStack::new(vec![StackLayer::Up(up), StackLayer::ResBlock(residual)]);

    // Only the residual convolution's padded input exceeds the byte extent.
    assert!((max_block_frames + 1) * 3 <= max_padded_frames);
    assert!(stack.streaming_block_is_addressable(max_block_frames));
    assert!(!stack.streaming_block_is_addressable(max_block_frames + 1));
}

#[test]
fn final_layer_input_tap_preserves_full_and_streaming_outputs() {
    let stack = seeded_stack(2, 3, 2);
    let x = signal(1, 2, 8);
    let full = stack.forward(x.clone()).unwrap();
    let (full_tap, tapped_full) = stack
        .forward_with_input_to_last(x.clone())
        .expect("test stack is non-empty");
    assert!(max_abs_diff(tapped_full, full.clone()) <= 1e-6);

    let mut cache = stack.empty_cache(1, &crate::cpu_device());
    let mut taps = Vec::new();
    let mut outputs = Vec::new();
    for (offset, len) in [(0, 2), (2, 6)] {
        let (tap, output) = stack
            .forward_streaming_with_input_to_last(&mut cache, x.clone().narrow(2, offset, len))
            .unwrap()
            .expect("test stack is non-empty");
        taps.push(tap);
        outputs.push(output);
    }
    assert!(max_abs_diff(Tensor::cat(taps, 2), full_tap) <= 1e-6);
    assert!(max_abs_diff(Tensor::cat(outputs, 2), full) <= 1e-6);
}

#[test]
fn rejects_cache_from_a_topologically_identical_twin() {
    // Two stacks built the same way have identical topology and weights layout,
    // yet distinct instance brands. A cache minted by one must be rejected by the
    // other — the silent-desync class the old count-assert design admitted. This
    // is a fallible Err, not a panic.
    let stack = seeded_stack(2, 3, 2);
    let twin = seeded_stack(2, 3, 2);
    let mut twin_cache = twin.empty_cache(1, &crate::cpu_device());
    let err = stack.forward_streaming(&mut twin_cache, signal(1, 2, 4));
    assert!(
        matches!(err, Err(helena::Error::Validation(_))),
        "a cache from a topologically identical twin must be rejected as a validation error"
    );
    // The stack's own cache is accepted.
    let mut own = stack.empty_cache(1, &crate::cpu_device());
    assert!(stack.forward_streaming(&mut own, signal(1, 2, 4)).is_ok());
}

#[test]
fn rejects_block_not_a_multiple_of_modulus() {
    // A block that splits a stride period desyncs the stride grid: an Err, not a
    // panic, at the fallible stack boundary.
    let stack = seeded_stack(2, 3, 2);
    let mut cache = stack.empty_cache(1, &crate::cpu_device());
    let err = stack.forward_streaming(&mut cache, signal(1, 2, 5));
    assert!(matches!(err, Err(helena::Error::Validation(_))));
}

#[test]
fn a_clone_shares_the_brand() {
    // A clone is the same instance logically, so it accepts the original's cache
    // (and vice versa) — distinct from a separately built twin.
    let stack = seeded_stack(2, 3, 2);
    let clone = stack.clone();
    let mut cache = stack.empty_cache(1, &crate::cpu_device());
    assert!(clone.forward_streaming(&mut cache, signal(1, 2, 4)).is_ok());
}

#[test]
fn mixed_streaming_placement_rejects_before_any_slot_advances() {
    let device = crate::cpu_device();
    let mixed = CausalStack::new(vec![
        StackLayer::Conv(seeded_conv(2, 3, 1)),
        StackLayer::Conv(seeded_conv(2, 3, 1).train()),
    ]);
    let plain = mixed.valid();
    let x = signal(1, 2, 8);
    let mut cache = plain.empty_cache(1, &device);
    let mut training_cache = plain.empty_cache(1, &device.clone().autodiff());

    assert!(
        plain
            .forward_streaming(&mut training_cache, x.clone())
            .is_err()
    );
    for bad in [
        x.clone().autodiff(),
        x.clone().cast(burn::tensor::DType::F64),
    ] {
        assert!(plain.forward_streaming(&mut cache, bad).is_err());
    }
    // Only the second layer differs from the cache. The first must stay fresh.
    assert!(matches!(
        mixed.forward(x.clone()),
        Err(helena::Error::Validation(_))
    ));
    assert!(mixed.forward_streaming(&mut cache, x.clone()).is_err());
    let expected = plain.forward(x.clone()).unwrap();
    let after = plain.forward_streaming(&mut cache, x).unwrap();
    assert!(max_abs_diff(after, expected) <= 1e-6);
}

struct LazyWide;

impl ModuleMapper for LazyWide {
    fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
        let shape = p.lazy_shape();
        Param::uninitialized(
            p.id,
            move |device, _| Tensor::<D>::ones(shape, (device, DType::F64)),
            p.lazy_device(),
            false,
            p.lazy_shape(),
        )
    }
}

#[test]
fn decoder_addressability_resolves_lazy_float_precision_at_the_byte_limit() {
    let device = crate::cpu_device();
    assert_eq!(DType::from(device.settings().float_dtype), DType::F32);
    let config = DecoderConfig::new(1, vec![DecoderStageConfig::new(1, 2)], 1)
        .with_base_channels(1)
        .with_kernel_size(3)
        .with_dilations(vec![1]);
    for (decoder, dtype) in [
        (config.try_init(&device).unwrap(), DType::F32),
        (
            config.try_init(&device).unwrap().map(&mut LazyWide),
            DType::F64,
        ),
    ] {
        // The residual convolution pads the upsampled signal to 2 * frames + 2.
        let limit = (isize::MAX as usize / dtype.size() - 2) / 2;
        assert!(!decoder.carrier_streaming_block_is_addressable(limit + 1));
        assert!(decoder.carrier_streaming_block_is_addressable(limit));
    }
}

#[test]
fn cache_resolves_lazy_weight_precision_before_first_forward() {
    let device = crate::cpu_device();
    let block = CausalResBlockConfig::new(2)
        .try_init(&device)
        .unwrap()
        .map(&mut LazyWide);
    let mut cache = block.empty_cache(1, &device);
    let x = signal(1, 2, 4).cast(DType::F64);
    let full = block.forward(x.clone()).unwrap();
    let streamed = block.forward_streaming(&mut cache, x).unwrap();
    assert_eq!(streamed.into_data(), full.into_data());
}

#[test]
fn mapped_clones_cannot_inherit_mixed_history_precisions() {
    use crate::testutil::WiderWeights;
    let device = crate::cpu_device();
    let mixed = CausalStack::new(vec![
        StackLayer::Up(seeded_up_conv(2, 2, 3, 2, 1).map(&mut WiderWeights)),
        StackLayer::ResBlock(CausalResBlockConfig::new(2).try_init(&device).unwrap()),
    ]);
    let mut cache = mixed.empty_cache(1, &device);
    let x = signal(1, 2, 4).cast(burn::tensor::DType::F64);
    assert!(mixed.forward_streaming(&mut cache, x.clone()).is_err());

    let uniform = mixed.map(&mut WiderWeights);
    let full = uniform.forward(x.clone()).unwrap();
    let streamed = uniform.forward_streaming(&mut cache, x).unwrap();
    assert_eq!(streamed.into_data(), full.into_data());
}

#[test]
fn reset_restores_stream_start() {
    let stack = seeded_stack(2, 3, 2);
    let x = signal(1, 2, 8);
    let full = stack.forward(x.clone()).unwrap();

    let mut cache = stack.empty_cache(1, &crate::cpu_device());
    let _ = stack
        .forward_streaming(&mut cache, signal(1, 2, 4))
        .unwrap();
    cache.reset();
    let streamed = stack.forward_streaming(&mut cache, x).unwrap();
    assert!(max_abs_diff(streamed, full) <= 1e-6);
}
