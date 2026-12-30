use burn::prelude::*;
use helena::{Fingerprint, RecipeFingerprint};
use helena_dsp::{
    HaarBands, HaarNormalization, HaarNormalizationFingerprint, HaarNormalizationFitter,
};

use super::*;
use crate::detail::{BandCodeSet, HaarDetailProbeSource};
use crate::noiseband::NoiseBandSynthConfig;
use crate::vae::{
    DecoderCarrierConfig, DecoderCarrierLevel, DecoderConfig, DecoderStageConfig, EncoderConfig,
    EncoderStageConfig, VaeCheckpointMeta, VaeConfig,
};

pub(crate) fn recipe(byte: char) -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(format!(
        "sha256:{}",
        byte.to_string().repeat(64)
    )))
    .unwrap()
}

fn normalization_with_factor(factor: f32) -> HaarNormalization {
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
    fitter.finish().unwrap()
}

pub(crate) fn normalization() -> HaarNormalization {
    normalization_with_factor(1.0)
}

fn source_vae() -> VaeCheckpointMeta {
    let encoder = EncoderConfig::new(2, vec![EncoderStageConfig::new(4, 4)])
        .with_in_channels(1)
        .with_base_channels(4)
        .with_dilations(vec![1]);
    let decoder = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 4)
        .with_base_channels(4)
        .with_dilations(vec![1])
        .with_carrier(DecoderCarrierConfig::shape_and_level(
            1,
            DecoderCarrierLevel::new(0.1).unwrap(),
        ));
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", 7, recipe('a'), "source.helw").unwrap(),
        config: VaeConfig::new(encoder, decoder, synth),
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    }
}

fn teacher_meta(config: HaarDetailProbeConfig) -> HaarDetailProbeCheckpointMeta {
    HaarDetailProbeCheckpointMeta::new(
        CheckpointMeta::new("teacher", 9, recipe('b'), "teacher.helw").unwrap(),
        config,
        normalization(),
        HaarDetailProbeSource::new(source_vae(), Fingerprint::of("source-weights").unwrap())
            .unwrap(),
    )
    .unwrap()
}

pub(crate) fn source() -> HaarMacroAttentionSource {
    HaarMacroAttentionSource::new(
        teacher_meta(HaarDetailProbeConfig::four_channel_v1()),
        Fingerprint::of("teacher-weights").unwrap(),
    )
    .unwrap()
}

pub(crate) fn publish_teacher(
    directory: &Path,
    seed: u64,
    run_id: &str,
) -> HaarMacroAttentionSource {
    let device = crate::cpu_device();
    device.seed(seed);
    let normalization = normalization();
    let probe = HaarDetailProbeConfig::four_channel_v1()
        .try_init(normalization.fingerprint(), &device)
        .unwrap();
    let meta = HaarDetailProbeCheckpointMeta::save_probe(
        directory,
        &probe,
        normalization,
        HaarDetailProbeSource::new(source_vae(), Fingerprint::of("source-weights").unwrap())
            .unwrap(),
        run_id,
        seed,
        recipe('b'),
    )
    .unwrap();
    let weights = meta.provenance.weights_fingerprint(directory).unwrap();
    HaarMacroAttentionSource::new(meta, weights).unwrap()
}

pub(crate) fn codes(frames: usize) -> BandCodeSet {
    let config = HaarDetailProbeConfig::four_channel_v1();
    let device = crate::cpu_device();
    let tensor = |phase: f32| {
        let values = (0..2 * 4 * frames)
            .map(|index| (index as f32 * 0.071 + phase).sin())
            .collect::<Vec<_>>();
        Tensor::from_data(TensorData::new(values, [2, 4, frames]), &device)
    };
    BandCodeSet::new(
        config,
        frames * config.block_samples(),
        normalization().fingerprint(),
        tensor(0.1),
        tensor(0.3),
        tensor(0.5),
        tensor(0.7),
    )
    .unwrap()
}

pub(crate) fn bands(
    batch: usize,
    frames: usize,
    normalization: HaarNormalizationFingerprint,
) -> BandSignalSet {
    let device = crate::cpu_device();
    let tensor = |phase: f32| {
        let values = (0..batch * frames)
            .map(|index| (index as f32 * 0.037 + phase).sin())
            .collect::<Vec<_>>();
        Tensor::from_data(TensorData::new(values, [batch, 1, frames]), &device)
    };
    BandSignalSet::new(
        frames * helena_dsp::HAAR_DECIMATION,
        normalization,
        OwnedBandTensor::new(tensor(0.1)),
        OwnedBandTensor::new(tensor(0.3)),
        OwnedBandTensor::new(tensor(0.5)),
        OwnedBandTensor::new(tensor(0.7)),
    )
    .unwrap()
}

pub(crate) fn signal_slice(input: &BandSignalSet, start: usize, frames: usize) -> BandSignalSet {
    BandSignalSet::new(
        frames * helena_dsp::HAAR_DECIMATION,
        input.normalization(),
        OwnedBandTensor::new(input.low().tensor().clone().narrow(2, start, frames)),
        OwnedBandTensor::new(input.low_mid().tensor().clone().narrow(2, start, frames)),
        OwnedBandTensor::new(input.high_mid().tensor().clone().narrow(2, start, frames)),
        OwnedBandTensor::new(input.high().tensor().clone().narrow(2, start, frames)),
    )
    .unwrap()
}

fn max_abs(a: Tensor<3>, b: Tensor<3>) -> f32 {
    (a - b).abs().max().into_scalar::<f32>()
}

#[test]
fn source_requires_the_four_channel_teacher() {
    let error = HaarMacroAttentionSource::new(
        teacher_meta(HaarDetailProbeConfig::two_channel_v1()),
        Fingerprint::of("teacher-weights").unwrap(),
    )
    .unwrap_err();
    assert!(error.to_string().contains("four_channel_v1"));
}

#[test]
fn checkpoint_round_trip_restores_weights_and_source_identity() {
    let directory = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let expected_source = source();
    device.seed(31);
    let mut attention = HaarMacroAttentionConfig::default()
        .try_init(
            normalization().fingerprint(),
            expected_source.identity().unwrap(),
            &device,
        )
        .unwrap();
    attention.set_raw_gain(0.4);
    let input = codes(128);
    let expected = attention.forward(input.clone()).unwrap();
    let saved = HaarMacroAttentionCheckpointMeta::save_attention(
        directory.path(),
        &attention,
        expected_source.clone(),
        "macro",
        17,
        recipe('c'),
    )
    .unwrap();
    let expected_weights = saved
        .provenance
        .weights_fingerprint(directory.path())
        .unwrap();

    let (loaded_meta, loaded, loaded_weights) = load_haar_macro_attention_with_weights_fingerprint(
        directory.path(),
        &recipe('c'),
        &expected_source,
        &device,
    )
    .unwrap();
    assert_eq!(loaded_weights, expected_weights);
    assert_eq!(loaded_meta.weights, expected_weights);
    expected_source
        .verify_loaded_source(
            loaded_meta.source.probe(),
            loaded_meta.source.probe_weights(),
        )
        .unwrap();
    let actual = loaded.forward(input).unwrap();
    for (actual, expected) in [
        (actual.low.into_tensor(), expected.low.into_tensor()),
        (actual.low_mid.into_tensor(), expected.low_mid.into_tensor()),
        (
            actual.high_mid.into_tensor(),
            expected.high_mid.into_tensor(),
        ),
        (actual.high.into_tensor(), expected.high.into_tensor()),
    ] {
        assert!(max_abs(actual, expected) <= 1e-6);
    }
    assert!(
        load_haar_macro_attention(directory.path(), &recipe('d'), &expected_source, &device,)
            .is_err()
    );
}

#[test]
fn load_rejects_substituted_same_topology_weights() {
    let first_directory = tempfile::tempdir().unwrap();
    let second_directory = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = source();
    device.seed(41);
    let first = HaarMacroAttentionConfig::default()
        .try_init(
            normalization().fingerprint(),
            source.identity().unwrap(),
            &device,
        )
        .unwrap();
    let first_meta = HaarMacroAttentionCheckpointMeta::save_attention(
        first_directory.path(),
        &first,
        source.clone(),
        "first",
        1,
        recipe('c'),
    )
    .unwrap();
    device.seed(43);
    let second = HaarMacroAttentionConfig::default()
        .try_init(
            normalization().fingerprint(),
            source.identity().unwrap(),
            &device,
        )
        .unwrap();
    let second_meta = HaarMacroAttentionCheckpointMeta::save_attention(
        second_directory.path(),
        &second,
        source.clone(),
        "second",
        1,
        recipe('d'),
    )
    .unwrap();
    let substituted = std::fs::read(
        second_meta
            .provenance
            .resolve_weights(second_directory.path())
            .unwrap(),
    )
    .unwrap();
    std::fs::write(
        first_meta
            .provenance
            .resolve_weights(first_directory.path())
            .unwrap(),
        substituted,
    )
    .unwrap();

    let error = load_haar_macro_attention(first_directory.path(), &recipe('c'), &source, &device)
        .unwrap_err();
    assert!(error.to_string().contains("authenticated weights"));
}

#[test]
fn save_rejects_normalization_drift_before_creating_the_directory() {
    let root = tempfile::tempdir().unwrap();
    let output = root.path().join("macro");
    let device = crate::cpu_device();
    let source = source();
    let attention = HaarMacroAttentionConfig::default()
        .try_init(
            normalization_with_factor(1.5).fingerprint(),
            source.identity().unwrap(),
            &device,
        )
        .unwrap();
    let error = HaarMacroAttentionCheckpointMeta::save_attention(
        &output,
        &attention,
        source,
        "macro",
        1,
        recipe('c'),
    )
    .unwrap_err();
    assert!(error.to_string().contains("normalization"));
    assert!(!output.exists());
}

#[test]
fn save_rejects_same_topology_teacher_with_different_weights() {
    let first_directory = tempfile::tempdir().unwrap();
    let second_directory = tempfile::tempdir().unwrap();
    let output_root = tempfile::tempdir().unwrap();
    let output = output_root.path().join("macro");
    let device = crate::cpu_device();
    let first = publish_teacher(first_directory.path(), 79, "first");
    let second = publish_teacher(second_directory.path(), 83, "second");
    let attention = HaarMacroAttentionConfig::default()
        .try_init(
            normalization().fingerprint(),
            first.identity().unwrap(),
            &device,
        )
        .unwrap();

    let error = HaarMacroAttentionCheckpointMeta::save_attention(
        &output,
        &attention,
        second,
        "macro",
        1,
        recipe('c'),
    )
    .unwrap_err();
    assert!(error.to_string().contains("source identity"));
    assert!(!output.exists());
}

#[test]
fn load_rejects_sidecar_source_substitution_with_unchanged_macro_weights() {
    let first_teacher = tempfile::tempdir().unwrap();
    let second_teacher = tempfile::tempdir().unwrap();
    let macro_directory = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let first = publish_teacher(first_teacher.path(), 97, "first");
    let second = publish_teacher(second_teacher.path(), 101, "second");
    let attention = HaarMacroAttentionConfig::default()
        .try_init(
            normalization().fingerprint(),
            first.identity().unwrap(),
            &device,
        )
        .unwrap();
    let mut meta = HaarMacroAttentionCheckpointMeta::save_attention(
        macro_directory.path(),
        &attention,
        first.clone(),
        "macro",
        1,
        recipe('c'),
    )
    .unwrap();
    meta.source = second;
    meta.save(macro_directory.path().join(HAAR_MACRO_ATTENTION_META_FILE))
        .unwrap();

    let error = load_haar_macro_attention(macro_directory.path(), &recipe('c'), &first, &device)
        .unwrap_err();
    assert!(error.to_string().contains("metadata no longer matches"));
}

#[test]
fn save_rejects_generic_weight_transplant_onto_another_teacher_brand() {
    let first_teacher = tempfile::tempdir().unwrap();
    let second_teacher = tempfile::tempdir().unwrap();
    let weights_directory = tempfile::tempdir().unwrap();
    let output_root = tempfile::tempdir().unwrap();
    let output = output_root.path().join("macro");
    let weights = weights_directory.path().join("attention.helw");
    let device = crate::cpu_device();
    let first = publish_teacher(first_teacher.path(), 103, "first");
    let second = publish_teacher(second_teacher.path(), 107, "second");
    let first_attention = HaarMacroAttentionConfig::default()
        .try_init(
            normalization().fingerprint(),
            first.identity().unwrap(),
            &device,
        )
        .unwrap();
    crate::save_weights(&first_attention, &weights).unwrap();
    let second_skeleton = HaarMacroAttentionConfig::default()
        .try_init(
            normalization().fingerprint(),
            second.identity().unwrap(),
            &device,
        )
        .unwrap();
    let transplanted = crate::load_weights(second_skeleton, &weights).unwrap();
    assert!(!transplanted.source_marker.is_require_grad());

    let error = HaarMacroAttentionCheckpointMeta::save_attention(
        &output,
        &transplanted,
        second,
        "macro",
        1,
        recipe('c'),
    )
    .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("different Haar teacher identity")
    );
    assert!(!output.exists());
}

#[test]
fn source_verification_rejects_teacher_metadata_and_weight_drift() {
    let source = source();
    let mut drifted_meta = source.probe().clone();
    drifted_meta.provenance = CheckpointMeta::new("other", 9, recipe('b'), "teacher.helw").unwrap();
    assert!(
        source
            .verify_loaded_source(&drifted_meta, source.probe_weights())
            .is_err()
    );
    assert!(
        source
            .verify_loaded_source(
                source.probe(),
                Fingerprint::of("different-weights").unwrap(),
            )
            .is_err()
    );
}

#[test]
fn source_verifies_a_published_teacher_checkpoint() {
    let directory = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = publish_teacher(directory.path(), 37, "teacher");
    source.verify_checkpoint(directory.path()).unwrap();
    let (loaded_source, loaded_teacher) =
        HaarMacroAttentionSource::load_teacher_checkpoint(directory.path(), &recipe('b'), &device)
            .unwrap();
    assert_eq!(
        loaded_source.identity().unwrap(),
        source.identity().unwrap()
    );
    assert_eq!(
        loaded_teacher.source_identity(),
        loaded_source.identity().unwrap()
    );
    let teacher = source.load_teacher(directory.path(), &device).unwrap();
    assert_eq!(teacher.source_identity(), source.identity().unwrap());
    assert_eq!(teacher.normalization(), normalization().fingerprint());
    let decoded = teacher.into_decoder().decode(codes(128)).unwrap();
    assert_eq!(decoded.original_len(), 2_048);
}

#[test]
fn authenticated_encoder_state_preserves_history_and_rejects_cross_source_use() {
    let first_dir = tempfile::tempdir().unwrap();
    let second_dir = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let first_source = publish_teacher(first_dir.path(), 37, "first");
    let second_source = publish_teacher(second_dir.path(), 41, "second");
    let first = first_source
        .load_teacher(first_dir.path(), &device)
        .unwrap();
    let second = second_source
        .load_teacher(second_dir.path(), &device)
        .unwrap();
    let input = bands(2, 3 * 256, first.normalization());
    let expected = first.encode(input.clone()).unwrap();
    let mut state = first.empty_encoder_state(2).unwrap();
    let prefix = first
        .encode_streaming(&mut state, signal_slice(&input, 0, 2 * 256))
        .unwrap();
    let token = first
        .encode_streaming(&mut state, signal_slice(&input, 2 * 256, 256))
        .unwrap();
    for (actual, expected) in [
        (
            Tensor::cat(
                vec![prefix.low().tensor().clone(), token.low().tensor().clone()],
                2,
            ),
            expected.low().tensor().clone(),
        ),
        (
            Tensor::cat(
                vec![
                    prefix.low_mid().tensor().clone(),
                    token.low_mid().tensor().clone(),
                ],
                2,
            ),
            expected.low_mid().tensor().clone(),
        ),
        (
            Tensor::cat(
                vec![
                    prefix.high_mid().tensor().clone(),
                    token.high_mid().tensor().clone(),
                ],
                2,
            ),
            expected.high_mid().tensor().clone(),
        ),
        (
            Tensor::cat(
                vec![
                    prefix.high().tensor().clone(),
                    token.high().tensor().clone(),
                ],
                2,
            ),
            expected.high().tensor().clone(),
        ),
    ] {
        assert_eq!(max_abs(actual, expected), 0.0);
    }

    state.reset();
    let reset = first.encode_streaming(&mut state, input.clone()).unwrap();
    for (actual, expected) in [
        (reset.low().tensor(), expected.low().tensor()),
        (reset.low_mid().tensor(), expected.low_mid().tensor()),
        (reset.high_mid().tensor(), expected.high_mid().tensor()),
        (reset.high().tensor(), expected.high().tensor()),
    ] {
        assert_eq!(max_abs(actual.clone(), expected.clone()), 0.0);
    }
    state.reset();
    state.reset();
    assert!(
        second
            .encode_streaming(&mut state, signal_slice(&input, 0, 256))
            .is_err()
    );
    assert!(first.empty_encoder_state(0).is_err());
    let mut wrong_batch = first.empty_encoder_state(1).unwrap();
    assert!(
        first
            .encode_streaming(&mut wrong_batch, signal_slice(&input, 0, 256))
            .is_err()
    );
}

#[test]
fn token_decode_rejects_placement_drift_before_joining_the_prefix() {
    let directory = tempfile::tempdir().unwrap();
    let source = publish_teacher(directory.path(), 41, "teacher");
    let teacher = source
        .load_teacher(directory.path(), &crate::cpu_device())
        .unwrap();
    let valid = codes(64);
    for foreign in crate::detail::tests::misplaced_codes(&valid) {
        assert!(
            teacher
                .decode_token_with_prefix(&valid, foreign.clone())
                .is_err()
        );
        assert!(
            teacher
                .decode_token_with_prefix(&foreign, valid.clone())
                .is_err()
        );
        assert!(
            teacher
                .decode_token_with_prefix(&foreign, foreign.clone())
                .is_err()
        );
    }
}

#[test]
fn token_decode_reuses_the_exact_bounded_causal_prefix() {
    let directory = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = publish_teacher(directory.path(), 41, "teacher");
    let teacher = source.load_teacher(directory.path(), &device).unwrap();
    let decoder = teacher.into_decoder();
    let all = codes(128);
    let slice = |start: usize, frames: usize| {
        BandCodeSet::from_bands(
            all.config(),
            frames * all.config().block_samples(),
            all.normalization(),
            OwnedBandTensor::<LowBand>::new(all.low().tensor().clone().narrow(2, start, frames)),
            OwnedBandTensor::<LowMidBand>::new(
                all.low_mid().tensor().clone().narrow(2, start, frames),
            ),
            OwnedBandTensor::<HighMidBand>::new(
                all.high_mid().tensor().clone().narrow(2, start, frames),
            ),
            OwnedBandTensor::<HighBand>::new(all.high().tensor().clone().narrow(2, start, frames)),
        )
        .unwrap()
    };
    let prefix = slice(0, 64);
    let token = slice(64, 64);
    let expected = decoder.decode(all).unwrap();
    let actual = decoder.decode_token_with_prefix(&prefix, token).unwrap();
    let start = expected.frames() - actual.frames();
    for (actual, expected) in [
        (actual.low().tensor(), expected.low().tensor()),
        (actual.low_mid().tensor(), expected.low_mid().tensor()),
        (actual.high_mid().tensor(), expected.high_mid().tensor()),
        (actual.high().tensor(), expected.high().tensor()),
    ] {
        let expected = expected.clone().narrow(2, start, actual.dims()[2]);
        assert!((actual.clone() - expected).abs().max().into_scalar::<f32>() <= 1e-6);
    }
}

#[test]
fn source_rejects_same_topology_teacher_with_different_weights_before_freeze() {
    let first_directory = tempfile::tempdir().unwrap();
    let second_directory = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let first = publish_teacher(first_directory.path(), 71, "first");
    let second = publish_teacher(second_directory.path(), 73, "second");
    assert_ne!(first.probe_weights(), second.probe_weights());

    let Err(error) = first.load_teacher(second_directory.path(), &device) else {
        panic!("a source must not mint capabilities for different teacher weights");
    };
    assert!(
        error.to_string().contains("metadata no longer matches")
            || error.to_string().contains("do not match frozen weights")
    );
}

#[test]
fn source_rejects_corrupt_teacher_payload_before_deserialization() {
    let directory = tempfile::tempdir().unwrap();
    let device = crate::cpu_device();
    let source = publish_teacher(directory.path(), 89, "teacher");
    let weights = source
        .probe()
        .provenance
        .resolve_weights(directory.path())
        .unwrap();
    std::fs::write(weights, b"not a tensor archive").unwrap();

    let Err(error) = source.load_teacher(directory.path(), &device) else {
        panic!("corrupt teacher bytes must not reach tensor deserialization");
    };
    assert!(error.to_string().contains("do not match frozen weights"));
}
