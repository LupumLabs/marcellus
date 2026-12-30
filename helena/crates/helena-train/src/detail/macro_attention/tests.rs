use helena::{Fingerprint, RecipeFingerprint};
use helena_model::{
    CheckpointMeta, HaarDetailProbeCheckpointMeta, HaarDetailProbeSource, HaarMacroAttentionSource,
    HaarMacroAttentionTeacher,
};

use super::*;
use crate::detail::{HaarDetailResidualBatch, HaarDetailTrainingCorpus};
use helena_model::noiseband::NoiseBandSynthConfig;
use helena_model::vae::{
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

pub(crate) fn published_teacher(
    normalization: helena_dsp::HaarNormalization,
    seed: u64,
) -> (HaarMacroAttentionSource, HaarMacroAttentionTeacher) {
    let directory = tempfile::tempdir().unwrap();
    published_teacher_in(&directory, normalization, seed)
}

pub(crate) fn published_teacher_in(
    directory: &tempfile::TempDir,
    normalization: helena_dsp::HaarNormalization,
    seed: u64,
) -> (HaarMacroAttentionSource, HaarMacroAttentionTeacher) {
    let device = helena_model::cpu_device().autodiff();
    device.seed(seed);
    let probe = HaarDetailProbeConfig::four_channel_v1()
        .try_init(normalization.fingerprint(), &device)
        .unwrap();
    let meta = HaarDetailProbeCheckpointMeta::save_probe(
        directory.path(),
        &probe,
        normalization,
        HaarDetailProbeSource::new(source_vae(), Fingerprint::of("source-weights").unwrap())
            .unwrap(),
        format!("teacher-{seed}"),
        seed,
        recipe('b'),
    )
    .unwrap();
    let weights = meta
        .provenance
        .weights_fingerprint(directory.path())
        .unwrap();
    let source = HaarMacroAttentionSource::new(meta, weights).unwrap();
    let teacher = source.load_teacher(directory.path(), &device).unwrap();
    (source, teacher)
}

fn residual(phase: f32, samples: usize) -> HaarDetailResidualBatch {
    HaarDetailResidualBatch::new(
        1,
        (0..samples)
            .map(|index| {
                let time = index as f32;
                (time * 0.071 + phase).sin() * 0.2 + (time * 0.193 + phase * 0.7).cos() * 0.05
            })
            .collect(),
    )
    .unwrap()
}

pub(crate) fn corpus(samples: usize) -> HaarDetailTrainingCorpus {
    HaarDetailTrainingCorpus::fit(vec![residual(0.0, samples), residual(0.8, samples)]).unwrap()
}

fn weights(trainer: &HaarMacroAttentionTrainer) -> Vec<u8> {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("attention.helw");
    helena_model::save_weights(trainer.attention(), &path).unwrap();
    std::fs::read(path).unwrap()
}

#[test]
fn loss_tokens_are_validated_and_round_trip() {
    assert!(HaarMacroAttentionLossTokens::new(0).is_err());
    assert!(HaarMacroAttentionLossTokens::new(1_024).is_err());
    let tokens = HaarMacroAttentionLossTokens::new(64).unwrap();
    assert_eq!(tokens.get(), 64);
    assert_eq!(serde_json::to_string(&tokens).unwrap(), "64");
    assert_eq!(
        serde_json::from_str::<HaarMacroAttentionLossTokens>("64").unwrap(),
        tokens
    );
}

#[test]
fn freeze_materializes_capability_free_long_codes_and_targets() {
    let corpus = corpus(2_048);
    let normalization = corpus.normalization().clone();
    let device = helena_model::cpu_device().autodiff();
    let (_, teacher) = published_teacher(normalization.clone(), 47);
    let source_identity = teacher.source_identity();
    let targets = corpus.batches()[0].tensors(&device).unwrap();
    let codes = teacher.encode(targets).unwrap();
    assert!(!codes.low().tensor().is_require_grad());
    assert!(!codes.low_mid().tensor().is_require_grad());
    assert!(!codes.high_mid().tensor().is_require_grad());
    assert!(!codes.high().tensor().is_require_grad());
    let batch = freeze_haar_macro_attention_batch(&teacher, &corpus.batches()[0]).unwrap();
    assert_eq!(batch.waveform_samples(), 2_048);
    assert_eq!(batch.channels(), 1);
    assert_eq!(batch.tokens(), 2);
    assert_eq!(batch.code_frames(), 128);
    assert_eq!(batch.normalization(), normalization.fingerprint());
    assert_eq!(batch.source_identity(), source_identity);
    let (codes, targets) = batch.tensors(&device).unwrap();
    assert_eq!(codes.low().tensor().dims(), [1, 4, 128]);
    assert_eq!(targets.low().tensor().dims(), [1, 1, 512]);
}

#[test]
fn freeze_rejects_non_macro_aligned_windows() {
    let corpus = corpus(64);
    let normalization = corpus.normalization().clone();
    let (_, teacher) = published_teacher(normalization, 49);
    assert!(freeze_haar_macro_attention_batch(&teacher, &corpus.batches()[0]).is_err());
}

#[test]
fn freeze_rejects_over_context_residual_before_teacher_execution() {
    let fitting_corpus = corpus(2_048);
    let (_, teacher) = published_teacher(fitting_corpus.normalization().clone(), 50);
    let samples = (HaarMacroAttentionConfig::default().context_tokens() + 1)
        * HaarMacroAttentionConfig::default().token_waveform_samples();
    let oversized = HaarDetailProbeBatch::from_residual(
        residual(1.9, samples),
        teacher.normalization_artifact(),
    )
    .unwrap();

    let error = freeze_haar_macro_attention_batch(&teacher, &oversized).unwrap_err();
    assert!(error.to_string().contains("exceeds the 1024-token context"));
}

#[test]
fn existing_teacher_normalizes_and_freezes_independent_long_residuals() {
    let fitting_corpus = corpus(2_048);
    let (_, teacher) = published_teacher(fitting_corpus.normalization().clone(), 51);
    let independent =
        HaarDetailProbeBatch::from_residual(residual(2.3, 2_048), teacher.normalization_artifact())
            .unwrap();

    let batch = freeze_haar_macro_attention_batch(&teacher, &independent).unwrap();
    assert_eq!(batch.waveform_samples(), 2_048);
    assert_eq!(batch.normalization(), teacher.normalization());
    assert_eq!(batch.source_identity(), teacher.source_identity());
}

#[test]
fn authenticated_decoder_is_frozen_before_trainer_construction() {
    let fitting_corpus = corpus(2_048);
    let device = helena_model::cpu_device().autodiff();
    let (_, teacher) = published_teacher(fitting_corpus.normalization().clone(), 52);
    let independent =
        HaarDetailProbeBatch::from_residual(residual(2.7, 2_048), teacher.normalization_artifact())
            .unwrap();
    let targets = independent.tensors(&device).unwrap();
    let codes = teacher.encode(targets).unwrap();
    let decoded = teacher.into_decoder().decode(codes).unwrap();

    assert!(!decoded.low().tensor().is_require_grad());
    assert!(!decoded.low_mid().tensor().is_require_grad());
    assert!(!decoded.high_mid().tensor().is_require_grad());
    assert!(!decoded.high().tensor().is_require_grad());
}

#[test]
fn trainer_updates_only_attention_and_reports_suffix_losses() {
    let corpus = corpus(2_048);
    let normalization = corpus.normalization().clone();
    let (_, teacher) = published_teacher(normalization, 53);
    let batch = freeze_haar_macro_attention_batch(&teacher, &corpus.batches()[0]).unwrap();
    let mut trainer =
        HaarMacroAttentionTrainerConfig::new(1e-3, HaarMacroAttentionLossTokens::new(1).unwrap())
            .init(teacher.into_decoder())
            .unwrap();

    let before = weights(&trainer);
    let metrics = trainer.train_step(&batch).unwrap();
    let after = weights(&trainer);
    assert_ne!(before, after);
    assert!(metrics.loss().is_finite());
    assert_eq!(metrics.scalars().len(), 6);
    assert!(
        metrics
            .scalars()
            .contains_key(HAAR_MACRO_ATTENTION_BAND_L1_LOSS)
    );
    assert!(
        metrics
            .scalars()
            .contains_key(HAAR_MACRO_ATTENTION_WAVEFORM_L1_LOSS)
    );
}

#[test]
fn trainer_rejects_a_loss_suffix_longer_than_the_batch() {
    let corpus = corpus(2_048);
    let normalization = corpus.normalization().clone();
    let (_, teacher) = published_teacher(normalization, 59);
    let batch = freeze_haar_macro_attention_batch(&teacher, &corpus.batches()[0]).unwrap();
    let mut trainer =
        HaarMacroAttentionTrainerConfig::new(1e-3, HaarMacroAttentionLossTokens::new(3).unwrap())
            .init(teacher.into_decoder())
            .unwrap();
    assert!(trainer.train_step(&batch).is_err());
}

#[test]
fn trainer_rejects_same_topology_codes_from_different_teacher_weights() {
    let corpus = corpus(2_048);
    let normalization = corpus.normalization().clone();
    let (_, first) = published_teacher(normalization.clone(), 61);
    let (_, second) = published_teacher(normalization, 67);
    assert_ne!(first.source_identity(), second.source_identity());
    let batch = freeze_haar_macro_attention_batch(&first, &corpus.batches()[0]).unwrap();
    let mut trainer =
        HaarMacroAttentionTrainerConfig::new(1e-3, HaarMacroAttentionLossTokens::new(1).unwrap())
            .init(second.into_decoder())
            .unwrap();

    let error = trainer.train_step(&batch).unwrap_err();
    assert!(error.to_string().contains("trainer identity"));
}
