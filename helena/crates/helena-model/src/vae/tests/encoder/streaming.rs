use super::*;
use proptest::prelude::*;

proptest! {
    #[test]
    fn streaming_equals_full(
        in_channels in 1usize..3,
        base in 1usize..5,
        latent in 1usize..4,
        stage_specs in prop::collection::vec((1usize..6, 1usize..4), 1..3),
        dilations in prop::collection::vec(1usize..4, 1..3),
        kernel in 1usize..4,
        block_mults in prop::collection::vec(1usize..4, 1..5),
    ) {
        let encoder = seeded_encoder(in_channels, base, latent, &stage_specs, dilations, kernel);
        let stride = encoder.total_stride();

        let lengths: Vec<usize> = block_mults.iter().map(|m| m * stride).collect();
        let total: usize = lengths.iter().sum();
        let full_in = signal(1, in_channels, total);
        let full = encoder.forward(full_in.clone()).unwrap();

        let mut cache = encoder.empty_cache(1, &crate::cpu_device());
        let mut offset = 0;
        let mut means = Vec::with_capacity(lengths.len());
        let mut logvars = Vec::with_capacity(lengths.len());
        for &len in &lengths {
            let piece = full_in.clone().narrow(2, offset, len);
            let post = encoder.forward_streaming(&mut cache, piece).unwrap();
            means.push(post.mean);
            logvars.push(post.logvar);
            offset += len;
        }
        let mean = Tensor::cat(means, 2);
        let logvar = Tensor::cat(logvars, 2);

        prop_assert_eq!(mean.dims(), full.mean.dims());
        let mean_diff = max_abs_diff(mean, full.mean);
        let logvar_diff = max_abs_diff(logvar, full.logvar);
        prop_assert!(mean_diff <= 1e-5, "mean max abs diff {mean_diff}");
        prop_assert!(logvar_diff <= 1e-5, "logvar max abs diff {logvar_diff}");
    }
}

#[test]
fn streaming_equals_full_with_wide_downsample_kernels() {
    let device = crate::cpu_device();
    device.seed(0);
    let encoder = EncoderConfig::new(
        3,
        vec![
            EncoderStageConfig::new(8, 4).with_downsample_kernel_size(8),
            EncoderStageConfig::new(16, 2).with_downsample_kernel_size(4),
        ],
    )
    .with_base_channels(4)
    .with_dilations(vec![1, 3])
    .with_kernel_size(3)
    .try_init(&device)
    .unwrap();
    let stride = encoder.total_stride();
    let x = signal(1, 1, 5 * stride);

    let full = encoder.forward(x.clone()).unwrap();
    let mut cache = encoder.empty_cache(1, &device);
    let first = encoder
        .forward_streaming(&mut cache, x.clone().narrow(2, 0, 2 * stride))
        .unwrap();
    let second = encoder
        .forward_streaming(&mut cache, x.narrow(2, 2 * stride, 3 * stride))
        .unwrap();
    let mean = Tensor::cat(vec![first.mean, second.mean], 2);
    let logvar = Tensor::cat(vec![first.logvar, second.logvar], 2);

    assert!(max_abs_diff(mean, full.mean) <= 1e-5);
    assert!(max_abs_diff(logvar, full.logvar) <= 1e-5);
}

#[test]
fn first_block_matches_full() {
    let encoder = seeded_encoder(1, 3, 2, &[(4, 2)], vec![1, 2], 3);
    let stride = encoder.total_stride();
    let x = signal(1, 1, 4 * stride);

    let full = encoder.forward(x.clone()).unwrap();
    let mut cache = encoder.empty_cache(1, &crate::cpu_device());
    let streamed = encoder.forward_streaming(&mut cache, x).unwrap();

    assert!(max_abs_diff(streamed.mean, full.mean) <= 1e-6);
    assert!(max_abs_diff(streamed.logvar, full.logvar) <= 1e-6);
}

#[test]
fn reset_restores_stream_start() {
    let encoder = seeded_encoder(1, 3, 2, &[(4, 2)], vec![1, 2], 3);
    let stride = encoder.total_stride();
    let x = signal(1, 1, 3 * stride);
    let full = encoder.forward(x.clone()).unwrap();

    let mut cache = encoder.empty_cache(1, &crate::cpu_device());
    let _ = encoder
        .forward_streaming(&mut cache, signal(1, 1, 2 * stride))
        .unwrap();
    cache.reset();
    let streamed = encoder.forward_streaming(&mut cache, x).unwrap();

    assert!(max_abs_diff(streamed.mean, full.mean) <= 1e-6);
    assert!(max_abs_diff(streamed.logvar, full.logvar) <= 1e-6);
}

#[test]
fn streaming_rejects_non_multiple_block() {
    let encoder = seeded_encoder(1, 3, 2, &[(4, 4)], vec![1], 3);
    let mut cache = encoder.empty_cache(1, &crate::cpu_device());
    assert!(matches!(
        encoder.forward_streaming(&mut cache, signal(1, 1, 6)),
        Err(helena::Error::Validation(_))
    ));
}

#[test]
fn streaming_rejects_mismatched_cache_topology() {
    let two_stage = seeded_encoder(1, 3, 2, &[(4, 2), (8, 2)], vec![1], 3);
    let one_stage = seeded_encoder(1, 3, 2, &[(4, 2)], vec![1], 3);
    let mut foreign = one_stage.empty_cache(1, &crate::cpu_device());
    assert!(matches!(
        two_stage.forward_streaming(&mut foreign, signal(1, 1, 4)),
        Err(helena::Error::Validation(_))
    ));
}
