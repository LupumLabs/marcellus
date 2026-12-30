use burn::tensor::TensorData;
use proptest::prelude::*;

use super::*;
use crate::testutil::WiderWeights;

proptest! {
    /// Sub-pixel upsampling streams bit-exactly over *any* block decomposition
    /// (no multiple-of-stride constraint: each input frame yields exactly
    /// `stride` outputs, so a block never splits a stride period). The guarantee
    /// is inherited from the stride-1 inner convolution, since the phase shuffle
    /// is a stateless per-block reshape.
    #[test]
    fn upsample_streaming_equals_full(
        channels_in in 1usize..4,
        channels_out in 1usize..4,
        kernel in 1usize..5,
        stride in 2usize..5,
        dilation in 1usize..4,
        blocks in prop::collection::vec(1usize..7, 1..6),
    ) {
        let conv = seeded_up_conv(channels_in, channels_out, kernel, stride, dilation);
        let total: usize = blocks.iter().sum();
        let full_in = signal(1, channels_in, total);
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
    /// Weight normalization lives inside the inner stride-1 conv, so the
    /// sub-pixel shuffle remains stateless across block boundaries.
    #[test]
    fn weight_normalized_upsample_streaming_equals_full(
        channels_in in 1usize..4,
        channels_out in 1usize..4,
        kernel in 1usize..5,
        stride in 2usize..5,
        dilation in 1usize..4,
        blocks in prop::collection::vec(1usize..7, 1..6),
    ) {
        let conv = seeded_weight_norm_up_conv(channels_in, channels_out, kernel, stride, dilation);
        let total: usize = blocks.iter().sum();
        let full_in = signal(1, channels_in, total);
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
fn upsample_output_length_is_input_times_stride() {
    let conv = seeded_up_conv(2, 3, 3, 4, 1);
    let x = signal(2, 2, 7);
    assert_eq!(conv.forward(x.clone()).unwrap().dims(), [2, 3, 28]);
    let mut cache = conv.empty_cache(2, &crate::cpu_device());
    assert_eq!(
        conv.forward_streaming(&mut cache, x).unwrap().dims(),
        [2, 3, 28]
    );
}

#[test]
fn streaming_addressability_counts_subpixel_phases_and_backend_element_bytes() {
    let conv = CausalConvUp1dConfig::new(1, 2, 1, 3)
        .try_init(&crate::cpu_device())
        .unwrap();
    let conv = conv.map(&mut WiderWeights);
    let max_frames = isize::MAX as usize / (2 * 3 * std::mem::size_of::<f64>());

    assert_eq!(
        conv.addressable_streaming_output_frames(max_frames),
        Some(max_frames * 3)
    );
    assert_eq!(
        conv.addressable_streaming_output_frames(max_frames + 1),
        None
    );
}

#[test]
fn cast_upsampler_cache_matches_full_after_reset() {
    use burn::tensor::DType;
    let device = crate::cpu_device();
    assert_eq!(DType::from(device.settings().float_dtype), DType::F32);
    let conv = seeded_up_conv(2, 2, 4, 3, 2).map(&mut WiderWeights);
    let x = signal(1, 2, 9).cast(DType::F64);
    let full = conv.forward(x.clone()).unwrap();
    let mut cache = conv.empty_cache(1, &device);
    for _ in 0..2 {
        let output = conv.forward_streaming(&mut cache, x.clone()).unwrap();
        assert_eq!(output.dtype(), DType::F64);
        assert_eq!(output.into_data(), full.clone().into_data());
        cache.reset();
    }
}

#[test]
fn upsample_first_block_matches_full() {
    let conv = seeded_up_conv(2, 2, 4, 3, 2);
    let x = signal(1, 2, 9);
    let full = conv.forward(x.clone()).unwrap();
    let mut cache = conv.empty_cache(1, &crate::cpu_device());
    let streamed = conv.forward_streaming(&mut cache, x).unwrap();
    assert!(max_abs_diff(streamed, full) <= 1e-6);
}

#[test]
fn phase_shuffle_interleaves_polyphase_outputs() {
    // Kernel 1, stride 2, no bias: the inner conv is a 1->2 pointwise map, so
    // phase p is a fixed scalar w_p times the input. The shuffle must place
    // phase p at output index t*2 + p, so the even and odd output streams are
    // each a scalar multiple of the same input. Pinning that proportionality
    // (with a nonzero x[0]) verifies the channel-to-time interleave, the
    // keystone of the new reshape.
    let device = crate::cpu_device();
    device.seed(0);
    let conv = CausalConvUp1dConfig::new(1, 1, 1, 2)
        .with_bias(false)
        .try_init(&device)
        .unwrap();

    let xs = [1.0f32, 2.0, 3.0, 4.0, 5.0, 6.0];
    let x = Tensor::<3>::from_data(TensorData::new(xs.to_vec(), [1, 1, xs.len()]), &device);
    let y = conv
        .forward(x)
        .unwrap()
        .into_data()
        .try_to_vec::<f32>()
        .expect("f32 output");
    assert_eq!(y.len(), 2 * xs.len());

    let (even0, odd0) = (y[0], y[1]);
    for t in 0..xs.len() {
        let even_t = y[2 * t];
        let odd_t = y[2 * t + 1];
        // even[t] = w0 * x[t], odd[t] = w1 * x[t]  =>  even[t]*x[0] == even[0]*x[t].
        assert!(
            (even_t * xs[0] - even0 * xs[t]).abs() <= 1e-5,
            "even phase not proportional to input at {t}"
        );
        assert!(
            (odd_t * xs[0] - odd0 * xs[t]).abs() <= 1e-5,
            "odd phase not proportional to input at {t}"
        );
    }
    // The two phases use distinct filters (else the shuffle would be vacuous).
    assert!(
        (even0 - odd0).abs() > 1e-6,
        "phases collapsed to one filter: {even0} vs {odd0}"
    );
}

#[test]
fn upsample_is_differentiable() {
    // The decoder trains through the sub-pixel shuffle; confirm gradients flow to
    // the input through reshape/swap_dims/reshape, the SYNTH-4a autodiff de-risk.
    let device = crate::cpu_device().autodiff();
    device.seed(0);
    let conv = CausalConvUp1dConfig::new(2, 2, 3, 2)
        .with_dilation(2)
        .try_init(&device)
        .unwrap();

    let data: Vec<f32> = (0..2 * 2 * 6).map(|i| i as f32 * 0.1).collect();
    let x = Tensor::<3>::from_data(TensorData::new(data, [2, 2, 6]), &device).require_grad();

    let y = conv.forward(x.clone()).unwrap();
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
