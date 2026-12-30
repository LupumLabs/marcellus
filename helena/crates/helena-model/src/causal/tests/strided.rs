use proptest::prelude::*;

use super::*;

proptest! {
    /// Strided downsampling streams bit-exactly over any decomposition into
    /// multiple-of-stride blocks: the alignment invariant SYNTH-4a adds on top of
    /// the stride-1 cached-convolution guarantee. Each block carries a whole
    /// number of stride periods, so the streamed output is the same dot product
    /// over the same inputs as the full forward, not an approximation.
    #[test]
    fn strided_streaming_equals_full(
        channels in 1usize..4,
        kernel in 1usize..5,
        dilation in 1usize..4,
        stride in 2usize..5,
        units in prop::collection::vec(1usize..6, 1..5),
    ) {
        let conv = seeded_strided_conv(channels, kernel, dilation, stride);
        let blocks: Vec<usize> = units.iter().map(|u| u * stride).collect();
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
    /// The weight-normalized path uses the same stride-grid contract as raw
    /// weights; only the effective kernel values change.
    #[test]
    fn weight_normalized_strided_streaming_equals_full(
        channels in 1usize..4,
        kernel in 1usize..5,
        dilation in 1usize..4,
        stride in 2usize..5,
        units in prop::collection::vec(1usize..6, 1..5),
    ) {
        let conv = seeded_weight_norm_strided_conv(channels, kernel, dilation, stride);
        let blocks: Vec<usize> = units.iter().map(|u| u * stride).collect();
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
fn strided_output_length_is_input_over_stride() {
    let conv = seeded_strided_conv(2, 3, 1, 2);
    let x = signal(2, 2, 16);
    assert_eq!(conv.forward(x.clone()).unwrap().dims(), [2, 2, 8]);
    let mut cache = conv.empty_cache(2, &crate::cpu_device());
    assert_eq!(
        conv.forward_streaming(&mut cache, x).unwrap().dims(),
        [2, 2, 8]
    );
}

#[test]
fn strided_first_block_matches_full() {
    // left_context (kernel 4, dilation 2 -> 6) exceeds the first block (3), so
    // the cache must already cover the zero-pad boundary correctly.
    let conv = seeded_strided_conv(2, 4, 2, 3);
    let x = signal(1, 2, 12);
    let full = conv.forward(x.clone()).unwrap();
    let mut cache = conv.empty_cache(1, &crate::cpu_device());
    let streamed = conv.forward_streaming(&mut cache, x).unwrap();
    assert!(max_abs_diff(streamed, full) <= 1e-6);
}

#[test]
fn strided_pointwise_decimates_by_picking() {
    // Kernel 1, stride 2: no memory, decimate by 2. Exercises the
    // `left_context == 0` fast path under a stride.
    let conv = seeded_strided_conv(3, 1, 1, 2);
    assert_eq!(conv.left_context(), 0);
    let x = signal(1, 3, 10);
    let full = conv.forward(x.clone()).unwrap();
    assert_eq!(full.dims(), [1, 3, 5]);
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
fn rejects_non_multiple_block() {
    // A block that splits a stride period would desync the global stride grid.
    let conv = seeded_strided_conv(2, 3, 1, 2);
    let mut cache = conv.empty_cache(1, &crate::cpu_device());
    assert!(matches!(
        conv.forward_streaming(&mut cache, signal(1, 2, 5)),
        Err(helena::Error::Validation(_))
    ));
}
