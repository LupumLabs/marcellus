use proptest::prelude::*;

use super::*;

proptest! {
    /// Streaming over an arbitrary block decomposition reproduces the
    /// full-sequence forward (the cached-convolution guarantee, SYNTH-1's reason
    /// to exist). The diff is floating-point identity, not approximation: every
    /// output is the same dot product over the same inputs in either path.
    #[test]
    fn streaming_equals_full(
        channels in 1usize..4,
        kernel in 1usize..6,
        dilation in 1usize..5,
        blocks in prop::collection::vec(1usize..9, 1..6),
    ) {
        let conv = seeded_conv(channels, kernel, dilation);
        let total: usize = blocks.iter().sum();
        let full_in = signal(1, channels, total);
        let full_out = conv.forward(full_in.clone()).unwrap();

        let mut cache = conv.empty_cache(1, &crate::cpu_device());
        let mut offset = 0;
        let mut pieces = Vec::with_capacity(blocks.len());
        for &len in &blocks {
            let block = full_in.clone().narrow(2, offset, len);
            pieces.push(conv.forward_streaming(&mut cache, block).unwrap());
            offset += len;
        }
        let streamed = Tensor::cat(pieces, 2);

        prop_assert_eq!(streamed.dims(), full_out.dims());
        let diff = max_abs_diff(streamed, full_out);
        prop_assert!(diff <= 1e-5, "max abs diff {diff}");
    }
}

proptest! {
    /// Weight normalization reparameterizes weights only. It must not introduce
    /// activation-time state that would make block boundaries observable.
    #[test]
    fn weight_normalized_streaming_equals_full(
        channels in 1usize..4,
        kernel in 1usize..6,
        dilation in 1usize..5,
        blocks in prop::collection::vec(1usize..9, 1..6),
    ) {
        let conv = seeded_weight_norm_conv(channels, kernel, dilation);
        let total: usize = blocks.iter().sum();
        let full_in = signal(1, channels, total);
        let full_out = conv.forward(full_in.clone()).unwrap();

        let mut cache = conv.empty_cache(1, &crate::cpu_device());
        let mut offset = 0;
        let mut pieces = Vec::with_capacity(blocks.len());
        for &len in &blocks {
            let block = full_in.clone().narrow(2, offset, len);
            pieces.push(conv.forward_streaming(&mut cache, block).unwrap());
            offset += len;
        }
        let streamed = Tensor::cat(pieces, 2);

        prop_assert_eq!(streamed.dims(), full_out.dims());
        let diff = max_abs_diff(streamed, full_out);
        prop_assert!(diff <= 1e-5, "max abs diff {diff}");
    }
}

#[test]
fn output_length_equals_input_length() {
    let conv = seeded_conv(2, 3, 2);
    let x = signal(2, 2, 17);
    assert_eq!(conv.forward(x.clone()).unwrap().dims(), [2, 2, 17]);
    let mut cache = conv.empty_cache(2, &crate::cpu_device());
    assert_eq!(
        conv.forward_streaming(&mut cache, x).unwrap().dims(),
        [2, 2, 17]
    );
}

#[test]
fn first_streamed_block_matches_full() {
    let conv = seeded_conv(2, 4, 3);
    let x = signal(1, 2, 12);
    let full = conv.forward(x.clone()).unwrap();
    let mut cache = conv.empty_cache(1, &crate::cpu_device());
    let streamed = conv.forward_streaming(&mut cache, x).unwrap();
    assert!(max_abs_diff(streamed, full) <= 1e-6);
}

#[test]
fn pointwise_kernel_has_no_memory() {
    let conv = seeded_conv(3, 1, 1);
    assert_eq!(conv.left_context(), 0);
    // With no memory, block boundaries cannot matter.
    let x = signal(1, 3, 10);
    let full = conv.forward(x.clone()).unwrap();
    let mut cache = conv.empty_cache(1, &crate::cpu_device());
    let a = conv
        .forward_streaming(&mut cache, x.clone().narrow(2, 0, 4))
        .unwrap();
    let b = conv
        .forward_streaming(&mut cache, x.narrow(2, 4, 6))
        .unwrap();
    let streamed = Tensor::cat(vec![a, b], 2);
    assert!(max_abs_diff(streamed, full) <= 1e-6);
}

#[test]
fn future_input_does_not_change_past_output() {
    // Causality: perturbing only the final input sample leaves every earlier
    // output bit-identical.
    let conv = seeded_conv(1, 3, 2);
    let x = signal(1, 1, 20);
    let y = conv.forward(x.clone()).unwrap();

    let mut bump = vec![0.0f32; 20];
    bump[19] = 1.0;
    let bump = Tensor::<3>::from_data(TensorData::new(bump, [1, 1, 20]), &crate::cpu_device());
    let y2 = conv.forward(x + bump).unwrap();

    let head = y.narrow(2, 0, 19);
    let head2 = y2.narrow(2, 0, 19);
    assert!(max_abs_diff(head, head2) <= 1e-6);
}

#[test]
fn rejects_cache_from_a_different_layer() {
    // Same channel width, different kernel -> different left_context (2 vs 4).
    // The channel-only debug check this replaced would have passed and silently
    // returned a wrong-length output.
    let conv_a = seeded_conv(2, 3, 1);
    let conv_b = seeded_conv(2, 5, 1);
    let mut cache = conv_a.empty_cache(1, &crate::cpu_device());
    assert!(matches!(
        conv_b.forward_streaming(&mut cache, signal(1, 2, 8)),
        Err(helena::Error::Shape { .. })
    ));
}

#[test]
fn rejects_cache_with_wrong_batch() {
    let conv = seeded_conv(2, 3, 1);
    let mut cache = conv.empty_cache(2, &crate::cpu_device());
    assert!(matches!(
        conv.forward_streaming(&mut cache, signal(1, 2, 8)),
        Err(helena::Error::Shape { .. })
    ));
}

#[test]
fn reset_restores_stream_start() {
    let conv = seeded_conv(2, 3, 1);
    let x = signal(1, 2, 8);
    let full = conv.forward(x.clone()).unwrap();

    let mut cache = conv.empty_cache(1, &crate::cpu_device());
    // Pollute the cache with an unrelated block, then reset and stream `x`.
    let _ = conv.forward_streaming(&mut cache, signal(1, 2, 5)).unwrap();
    cache.reset();
    let streamed = conv.forward_streaming(&mut cache, x).unwrap();
    assert!(max_abs_diff(streamed, full) <= 1e-6);
}

#[test]
fn direct_causal_filters_reject_foreign_inputs_and_caches_before_advancing() {
    let device = crate::cpu_device();
    let conv = seeded_weight_norm_conv(2, 3, 1);
    let up = seeded_up_conv(2, 2, 3, 2, 1);
    let x = signal(1, 2, 8);
    let mut history = conv.empty_cache(1, &device);
    let mut expanded = up.empty_cache(1, &device);
    let mut foreign = conv.empty_cache(1, &device.clone().autodiff());
    assert!(matches!(
        conv.forward_streaming(&mut foreign, x.clone()),
        Err(helena::Error::Validation(_))
    ));
    assert!(up.forward_streaming(&mut foreign, x.clone()).is_err());
    for bad in [
        x.clone().autodiff(),
        x.clone().cast(burn::tensor::DType::F64),
    ] {
        assert!(conv.forward(bad.clone()).is_err());
        assert!(up.forward(bad.clone()).is_err());
        assert!(conv.forward_streaming(&mut history, bad.clone()).is_err());
        assert!(up.forward_streaming(&mut expanded, bad).is_err());
    }
    let retried = conv.forward_streaming(&mut history, x.clone()).unwrap();
    assert!(max_abs_diff(retried, conv.forward(x.clone()).unwrap()) <= 1e-6);
    let retried = up.forward_streaming(&mut expanded, x.clone()).unwrap();
    assert!(max_abs_diff(retried, up.forward(x).unwrap()) <= 1e-6);
}
