use super::*;
use proptest::prelude::*;

proptest! {
    #[test]
    fn streaming_equals_full(
        latent in 1usize..4,
        base in 1usize..5,
        bands in 1usize..5,
        stage_specs in prop::collection::vec((1usize..6, 1usize..4), 1..3),
        dilations in prop::collection::vec(1usize..4, 1..3),
        kernel in 1usize..4,
        block_lengths in prop::collection::vec(1usize..6, 1..5),
    ) {
        let decoder = seeded_decoder(latent, base, bands, &stage_specs, dilations, kernel);

        let total: usize = block_lengths.iter().sum();
        let full_in = signal(1, latent, total);
        let full = decoder.forward(full_in.clone()).unwrap().into_amplitudes();

        let mut cache = decoder.empty_cache(1, &crate::cpu_device());
        let mut offset = 0;
        let mut pieces = Vec::with_capacity(block_lengths.len());
        for &len in &block_lengths {
            let piece = full_in.clone().narrow(2, offset, len);
            pieces.push(decoder.forward_streaming(&mut cache, piece).unwrap().into_amplitudes());
            offset += len;
        }
        let streamed = Tensor::cat(pieces, 2);

        prop_assert_eq!(streamed.dims(), full.dims());
        let diff = max_abs_diff(streamed, full);
        prop_assert!(diff <= 1e-5, "max abs diff {diff}");
    }
}

#[test]
fn sigmoid_streaming_matches_full() {
    let decoder = seeded_decoder_with_activation(
        2,
        3,
        4,
        &[(4, 2), (5, 3)],
        vec![1, 2],
        3,
        DecoderAmplitudeActivation::Sigmoid,
    );
    let z = signal(1, 2, 6);
    let full = decoder.forward(z.clone()).unwrap().into_amplitudes();

    let mut cache = decoder.empty_cache(1, &crate::cpu_device());
    let first = decoder
        .forward_streaming(&mut cache, z.clone().narrow(2, 0, 2))
        .unwrap()
        .into_amplitudes();
    let second = decoder
        .forward_streaming(&mut cache, z.narrow(2, 2, 4))
        .unwrap()
        .into_amplitudes();
    let streamed = Tensor::cat(vec![first, second], 2);

    assert_eq!(streamed.dims(), full.dims());
    assert!(max_abs_diff(streamed, full) <= 1e-5);
}

#[test]
fn shape_and_level_streaming_matches_full() {
    let device = crate::cpu_device();
    device.seed(0);
    let decoder = DecoderConfig::new(
        2,
        vec![DecoderStageConfig::new(4, 2), DecoderStageConfig::new(5, 3)],
        8,
    )
    .with_base_channels(3)
    .with_dilations(vec![1, 2])
    .with_kernel_size(3)
    .with_carrier(DecoderCarrierConfig::shape_and_level(
        2,
        DecoderCarrierLevel::new(0.25).unwrap(),
    ))
    .try_init(&device)
    .unwrap();
    let z = signal(1, 2, 6);
    let full = decoder.forward(z.clone()).unwrap().into_amplitudes();

    let mut cache = decoder.empty_cache(1, &device);
    let first = decoder
        .forward_streaming(&mut cache, z.clone().narrow(2, 0, 2))
        .unwrap()
        .into_amplitudes();
    let second = decoder
        .forward_streaming(&mut cache, z.narrow(2, 2, 4))
        .unwrap()
        .into_amplitudes();
    let streamed = Tensor::cat(vec![first, second], 2);

    assert_eq!(streamed.dims(), full.dims());
    assert!(max_abs_diff(streamed, full) <= 1e-5);
}

#[test]
fn direct_waveform_streaming_matches_full() {
    let decoder = seeded_decoder_with_options(
        2,
        3,
        8,
        &[(4, 2), (5, 3)],
        vec![1, 2],
        3,
        DecoderAmplitudeActivation::Linear,
        DecoderFineDetailConfig::direct_waveform(2, 4, 0.1),
    );
    let z = signal(1, 2, 6);
    let full = decoder.forward(z.clone()).unwrap();
    let full_amplitudes = full.amplitudes().clone();
    let full_residual = full
        .fine_detail()
        .direct_waveform()
        .expect("direct waveform branch present")
        .clone();

    let mut cache = decoder.empty_cache(1, &crate::cpu_device());
    let first = decoder
        .forward_streaming(&mut cache, z.clone().narrow(2, 0, 2))
        .unwrap();
    let second = decoder
        .forward_streaming(&mut cache, z.narrow(2, 2, 4))
        .unwrap();
    let streamed_amplitudes = Tensor::cat(
        vec![first.amplitudes().clone(), second.amplitudes().clone()],
        2,
    );
    let streamed_residual = Tensor::cat(
        vec![
            first
                .fine_detail()
                .direct_waveform()
                .expect("direct waveform branch present")
                .clone(),
            second
                .fine_detail()
                .direct_waveform()
                .expect("direct waveform branch present")
                .clone(),
        ],
        2,
    );

    assert_eq!(streamed_amplitudes.dims(), full_amplitudes.dims());
    assert_eq!(streamed_residual.dims(), full_residual.dims());
    assert!(max_abs_diff(streamed_amplitudes, full_amplitudes) <= 1e-5);
    assert!(max_abs_diff(streamed_residual, full_residual) <= 1e-5);
}

#[test]
fn dedicated_fine_detail_head_streaming_matches_full() {
    // The refiner is pointwise, so it is stateless across time and the streamed
    // residual must remain a bit-exact slice of the full-sequence residual.
    let decoder = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2), (5, 3)],
        vec![1, 2],
        3,
        DecoderFineDetailConfig::direct_waveform(2, 4, 0.1),
        DecoderFineDetailHead::mlp(vec![12, 12]),
    );
    let z = signal(1, 2, 6);
    let full_residual = decoder
        .forward(z.clone())
        .unwrap()
        .fine_detail()
        .direct_waveform()
        .expect("direct waveform branch present")
        .clone();

    let mut cache = decoder.empty_cache(1, &crate::cpu_device());
    let first = decoder
        .forward_streaming(&mut cache, z.clone().narrow(2, 0, 2))
        .unwrap();
    let second = decoder
        .forward_streaming(&mut cache, z.narrow(2, 2, 4))
        .unwrap();
    let streamed_residual = Tensor::cat(
        vec![
            first
                .fine_detail()
                .direct_waveform()
                .expect("direct waveform branch present")
                .clone(),
            second
                .fine_detail()
                .direct_waveform()
                .expect("direct waveform branch present")
                .clone(),
        ],
        2,
    );

    assert_eq!(streamed_residual.dims(), full_residual.dims());
    assert!(max_abs_diff(streamed_residual, full_residual) <= 1e-5);
}

#[test]
fn body_fine_detail_head_streaming_matches_full() {
    let decoder = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2), (5, 3)],
        vec![1, 2],
        3,
        DecoderFineDetailConfig::direct_waveform(2, 4, 0.1),
        DecoderFineDetailHead::body_mlp(vec![12, 12]),
    );
    let z = signal(1, 2, 6);
    let full = decoder.forward(z.clone()).unwrap();
    let full_amplitudes = full.amplitudes().clone();
    let full_residual = full
        .fine_detail()
        .direct_waveform()
        .expect("direct waveform branch present")
        .clone();

    let mut cache = decoder.empty_cache(1, &crate::cpu_device());
    let first = decoder
        .forward_streaming(&mut cache, z.clone().narrow(2, 0, 2))
        .unwrap();
    let second = decoder
        .forward_streaming(&mut cache, z.narrow(2, 2, 4))
        .unwrap();
    let streamed_amplitudes = Tensor::cat(
        vec![first.amplitudes().clone(), second.amplitudes().clone()],
        2,
    );
    let streamed_residual = Tensor::cat(
        vec![
            first
                .fine_detail()
                .direct_waveform()
                .expect("direct waveform branch present")
                .clone(),
            second
                .fine_detail()
                .direct_waveform()
                .expect("direct waveform branch present")
                .clone(),
        ],
        2,
    );

    assert!(max_abs_diff(streamed_amplitudes, full_amplitudes) <= 1e-5);
    assert!(max_abs_diff(streamed_residual, full_residual) <= 1e-5);
}

#[test]
fn latent_skip_heads_streaming_match_full() {
    assert_latent_skip_streaming(DecoderFineDetailHead::latent_skip_mlp(vec![12, 12]), None);
    assert_latent_skip_streaming(
        DecoderFineDetailHead::identity_latent_skip_mlp(vec![12, 12]),
        None,
    );
    assert_latent_skip_streaming(
        DecoderFineDetailHead::bounded_latent_skip_mlp(
            vec![12, 12],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
        Some(0.75),
    );
    assert_latent_skip_streaming(
        DecoderFineDetailHead::bias_free_bounded_latent_skip_mlp(
            vec![12, 12],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
        Some(0.75),
    );
    assert_latent_skip_streaming(
        DecoderFineDetailHead::phase_expanded_bounded_latent_skip_mlp(
            vec![12, 12],
            DecoderLatentSkipGain::new(0.25).unwrap(),
        ),
        Some(0.75),
    );
}

fn assert_latent_skip_streaming(head: DecoderFineDetailHead, raw_gain: Option<f64>) {
    let mut decoder = seeded_decoder_with_fine_detail_head(
        2,
        3,
        8,
        &[(4, 2), (5, 3)],
        vec![1, 2],
        3,
        DecoderFineDetailConfig::direct_waveform(2, 4, 0.1),
        head,
    );
    if let Some(raw_gain) = raw_gain {
        decoder.set_bounded_latent_skip_raw_gain(raw_gain);
    }
    let z = signal(1, 2, 6);
    let full = decoder.forward(z.clone()).unwrap();
    let full_amplitudes = full.amplitudes().clone();
    let full_residual = full
        .fine_detail()
        .direct_waveform()
        .expect("direct waveform branch present")
        .clone();

    let mut cache = decoder.empty_cache(1, &crate::cpu_device());
    let first = decoder
        .forward_streaming(&mut cache, z.clone().narrow(2, 0, 2))
        .unwrap();
    let second = decoder
        .forward_streaming(&mut cache, z.narrow(2, 2, 4))
        .unwrap();
    let streamed_amplitudes = Tensor::cat(
        vec![first.amplitudes().clone(), second.amplitudes().clone()],
        2,
    );
    let streamed_residual = Tensor::cat(
        vec![
            first
                .fine_detail()
                .direct_waveform()
                .expect("direct waveform branch present")
                .clone(),
            second
                .fine_detail()
                .direct_waveform()
                .expect("direct waveform branch present")
                .clone(),
        ],
        2,
    );

    assert_eq!(streamed_amplitudes.dims(), full_amplitudes.dims());
    assert_eq!(streamed_residual.dims(), full_residual.dims());
    assert!(max_abs_diff(streamed_amplitudes, full_amplitudes) <= 1e-5);
    assert!(max_abs_diff(streamed_residual, full_residual) <= 1e-5);
}

#[test]
fn harmonic_source_streaming_matches_full() {
    let decoder = seeded_decoder_with_options(
        2,
        3,
        8,
        &[(4, 2), (5, 3)],
        vec![1, 2],
        3,
        DecoderAmplitudeActivation::Linear,
        DecoderFineDetailConfig::harmonic_source(2, 3, 4, 220.0, 1.0, 0.1),
    );
    let z = signal(1, 2, 6);
    let full = decoder.forward(z.clone()).unwrap();
    let full_amplitudes = full.amplitudes().clone();
    let full_envelopes = full
        .fine_detail()
        .harmonic_source()
        .expect("harmonic source branch present")
        .clone();

    let mut cache = decoder.empty_cache(1, &crate::cpu_device());
    let first = decoder
        .forward_streaming(&mut cache, z.clone().narrow(2, 0, 2))
        .unwrap();
    let second = decoder
        .forward_streaming(&mut cache, z.narrow(2, 2, 4))
        .unwrap();
    let streamed_amplitudes = Tensor::cat(
        vec![first.amplitudes().clone(), second.amplitudes().clone()],
        2,
    );
    let streamed_envelopes = Tensor::cat(
        vec![
            first
                .fine_detail()
                .harmonic_source()
                .expect("harmonic source branch present")
                .clone(),
            second
                .fine_detail()
                .harmonic_source()
                .expect("harmonic source branch present")
                .clone(),
        ],
        2,
    );

    assert_eq!(streamed_amplitudes.dims(), full_amplitudes.dims());
    assert_eq!(streamed_envelopes.dims(), full_envelopes.dims());
    assert!(max_abs_diff(streamed_amplitudes, full_amplitudes) <= 1e-5);
    assert!(max_abs_diff(streamed_envelopes, full_envelopes) <= 1e-5);
}

#[test]
fn first_block_matches_full() {
    let decoder = seeded_decoder(2, 3, 4, &[(4, 2)], vec![1, 2], 3);
    let z = signal(1, 2, 7);

    let full = decoder.forward(z.clone()).unwrap().into_amplitudes();
    let mut cache = decoder.empty_cache(1, &crate::cpu_device());
    let streamed = decoder
        .forward_streaming(&mut cache, z)
        .unwrap()
        .into_amplitudes();

    assert!(max_abs_diff(streamed, full) <= 1e-6);
}

#[test]
fn reset_restores_stream_start() {
    let decoder = seeded_decoder(2, 3, 4, &[(4, 2)], vec![1, 2], 3);
    let z = signal(1, 2, 6);
    let full = decoder.forward(z.clone()).unwrap().into_amplitudes();

    let mut cache = decoder.empty_cache(1, &crate::cpu_device());
    let _ = decoder
        .forward_streaming(&mut cache, signal(1, 2, 4))
        .unwrap();
    cache.reset();
    let streamed = decoder
        .forward_streaming(&mut cache, z)
        .unwrap()
        .into_amplitudes();

    assert!(max_abs_diff(streamed, full) <= 1e-6);
}

#[test]
fn streaming_rejects_mismatched_cache_topology() {
    let two_stage = seeded_decoder(2, 3, 4, &[(4, 2), (8, 2)], vec![1], 3);
    let one_stage = seeded_decoder(2, 3, 4, &[(4, 2)], vec![1], 3);
    let mut foreign = one_stage.empty_cache(1, &crate::cpu_device());
    assert!(matches!(
        two_stage.forward_streaming(&mut foreign, signal(1, 2, 4)),
        Err(helena::Error::Validation(_))
    ));
}
