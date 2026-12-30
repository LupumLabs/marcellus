use helena::{Fingerprint, RecipeFingerprint};
use helena_dsp::{HaarBands, HaarNormalization, HaarNormalizationFitter};
use helena_model::{
    CheckpointMeta, DecoderCarrierConfig, DecoderCarrierLevel, DecoderConfig, DecoderStageConfig,
    EncoderConfig, EncoderStageConfig, HaarDetailAdapterSource, HaarDetailProbeCheckpointMeta,
    HaarDetailProbeConfig, HaarDetailProbeSource, NoiseBandSynthConfig, VaeCheckpointMeta,
    VaeConfig,
};

use super::*;

fn recipe(byte: char) -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(format!(
        "sha256:{}",
        byte.to_string().repeat(64)
    )))
    .unwrap()
}

fn normalization(offset: f32) -> HaarNormalization {
    let bands = HaarBands::new(
        8,
        [
            vec![offset, offset + 1.0],
            vec![offset, offset + 2.0],
            vec![offset, offset + 3.0],
            vec![offset, offset + 4.0],
        ],
    )
    .unwrap();
    let mut fitter = HaarNormalizationFitter::new(2).unwrap();
    fitter.push(&bands).unwrap();
    fitter.finish().unwrap()
}

fn vae_config(stride_32: bool) -> VaeConfig {
    let encoder_stages = if stride_32 {
        vec![EncoderStageConfig::new(4, 4), EncoderStageConfig::new(4, 8)]
    } else {
        vec![EncoderStageConfig::new(4, 4)]
    };
    let decoder_stages = if stride_32 {
        vec![DecoderStageConfig::new(4, 4), DecoderStageConfig::new(4, 4)]
    } else {
        vec![DecoderStageConfig::new(4, 2)]
    };
    let encoder = EncoderConfig::new(2, encoder_stages)
        .with_in_channels(2)
        .with_base_channels(4)
        .with_dilations(vec![1]);
    let decoder = DecoderConfig::new(2, decoder_stages, 8)
        .with_base_channels(4)
        .with_dilations(vec![1])
        .with_carrier(DecoderCarrierConfig::shape_and_level(
            2,
            DecoderCarrierLevel::new(0.1).unwrap(),
        ));
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(2)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    VaeConfig::new(encoder, decoder, synth)
}

fn adapter_source(normalization: HaarNormalization) -> HaarDetailAdapterSource {
    let vae = VaeCheckpointMeta {
        provenance: CheckpointMeta::new("vae", 7, recipe('a'), "vae.helw").unwrap(),
        config: vae_config(true),
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    };
    let probe = HaarDetailProbeCheckpointMeta::new(
        CheckpointMeta::new("teacher", 9, recipe('b'), "teacher.helw").unwrap(),
        HaarDetailProbeConfig::default(),
        normalization,
        HaarDetailProbeSource::new(vae, Fingerprint::of("vae-weights").unwrap()).unwrap(),
    )
    .unwrap();
    HaarDetailAdapterSource::new(probe, Fingerprint::of("teacher-weights").unwrap()).unwrap()
}

fn waveform() -> WaveformBatch {
    WaveformBatch::new(
        2,
        (0..64)
            .flat_map(|index| {
                let time = index as f32;
                [
                    (time * 0.17).sin() * 0.2 + (time * 0.41).cos() * 0.05,
                    (time * 0.13 + 0.2).cos() * 0.17 - (time * 0.37).sin() * 0.04,
                ]
            })
            .collect(),
    )
    .unwrap()
    .with_source(TrainingBatchSource::waveform_window(2, 96, 160))
}

fn freeze(source: &HaarDetailAdapterSource) -> HaarDetailAdapterBatch {
    let device = helena_model::cpu_device();
    device.seed(31);
    let vae = vae_config(true).try_init(&device).unwrap();
    let probe = HaarDetailProbeConfig::default()
        .try_init(source.probe().normalization.fingerprint(), &device)
        .unwrap();
    let (teacher, _) = probe.into_parts();
    freeze_haar_detail_adapter_batch(
        source,
        &source.adapter_config(),
        &vae,
        &teacher,
        &waveform(),
        &device,
    )
    .unwrap()
}

fn weights(trainer: &HaarDetailAdapterTrainer) -> Vec<u8> {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("adapter.helw");
    helena_model::save_weights(trainer.adapter(), &path).unwrap();
    std::fs::read(path).unwrap()
}

#[test]
fn freeze_releases_models_into_a_validated_inert_batch() {
    let source = adapter_source(normalization(0.0));
    let batch = freeze(&source);
    assert_eq!(batch.waveform_samples(), 64);
    assert_eq!(batch.latent_dim(), 2);
    assert_eq!(batch.output_layout(), helena::ChannelLayout::Stereo);
    assert_eq!(batch.latent_frames(), 2);
    assert_eq!(batch.code_frames(), 4);
    assert_eq!(
        batch.normalization(),
        source.probe().normalization.fingerprint()
    );
    assert_eq!(
        batch.batch_source(),
        Some(TrainingBatchSource::waveform_window(2, 96, 160))
    );

    let (input, target) = batch.tensors(&helena_model::cpu_device()).unwrap();
    assert_eq!(input.frames(), 2);
    assert_eq!(target.batch(), 2);
    assert_eq!(target.frames(), 4);
}

#[test]
fn freeze_rejects_live_capabilities_that_do_not_match_the_source() {
    let source = adapter_source(normalization(0.0));
    let device = helena_model::cpu_device();
    let wrong_vae = vae_config(false).try_init(&device).unwrap();
    let probe = HaarDetailProbeConfig::default()
        .try_init(source.probe().normalization.fingerprint(), &device)
        .unwrap();
    let (teacher, _) = probe.into_parts();
    let config = source.adapter_config();
    assert!(
        freeze_haar_detail_adapter_batch(
            &source,
            &config,
            &wrong_vae,
            &teacher,
            &waveform(),
            &device,
        )
        .is_err()
    );
    assert!(
        freeze_haar_detail_adapter_batches(
            &source,
            &config,
            &wrong_vae,
            &teacher,
            &[waveform()],
            &device,
        )
        .is_err()
    );

    let vae = vae_config(true).try_init(&device).unwrap();
    let (tracked_teacher, _) = HaarDetailProbeConfig::default()
        .try_init(
            source.probe().normalization.fingerprint(),
            &device.clone().autodiff(),
        )
        .unwrap()
        .into_parts();
    assert!(matches!(
        freeze_haar_detail_adapter_batch(&source, &config, &vae, &tracked_teacher, &waveform(), &device),
        Err(Error::Validation(message)) if message.contains("autodiff")
    ));
    let wrong_probe = HaarDetailProbeConfig::default()
        .try_init(normalization(1.0).fingerprint(), &device)
        .unwrap();
    let (wrong_teacher, _) = wrong_probe.into_parts();
    assert!(
        freeze_haar_detail_adapter_batch(
            &source,
            &config,
            &vae,
            &wrong_teacher,
            &waveform(),
            &device,
        )
        .is_err()
    );
    assert!(
        freeze_haar_detail_adapter_batches(
            &source,
            &config,
            &vae,
            &wrong_teacher,
            &[waveform()],
            &device,
        )
        .is_err()
    );
}

#[test]
fn grouped_freeze_matches_independent_windows_in_source_order() {
    let source = adapter_source(normalization(0.0));
    let device = helena_model::cpu_device();
    device.seed(31);
    let vae = vae_config(true).try_init(&device).unwrap();
    let probe = HaarDetailProbeConfig::default()
        .try_init(source.probe().normalization.fingerprint(), &device)
        .unwrap();
    let (teacher, _) = probe.into_parts();
    let first = waveform();
    let second = WaveformBatch::new(
        2,
        first
            .samples()
            .iter()
            .enumerate()
            .map(|(index, sample)| sample + (index as f32 * 0.07).sin() * 0.01)
            .collect(),
    )
    .unwrap()
    .with_source(TrainingBatchSource::waveform_window(1, 32, 96));
    let third = WaveformBatch::new(
        2,
        first
            .samples()
            .iter()
            .enumerate()
            .map(|(index, sample)| sample - (index as f32 * 0.11).cos() * 0.015)
            .collect(),
    )
    .unwrap()
    .with_source(TrainingBatchSource::waveform_window(0, 64, 128));
    let inputs = [first, second, third];
    let config =
        source.adapter_config_with_input_path(HaarDetailAdapterInputPath::CarrierHaarCausalTower);
    let independent = inputs
        .iter()
        .map(|batch| {
            freeze_haar_detail_adapter_batch(&source, &config, &vae, &teacher, batch, &device)
                .unwrap()
        })
        .collect::<Vec<_>>();
    let grouped =
        freeze_haar_detail_adapter_batches(&source, &config, &vae, &teacher, &inputs, &device)
            .unwrap();

    for (expected, actual) in independent.iter().zip(&grouped) {
        assert_eq!(actual.waveform_samples, expected.waveform_samples);
        assert_eq!(actual.latent_dim, expected.latent_dim);
        assert_eq!(actual.normalization, expected.normalization);
        assert_eq!(actual.input_path, expected.input_path);
        assert_eq!(
            actual.input_path,
            HaarDetailAdapterInputPath::CarrierHaarCausalTower
        );
        assert_eq!(actual.source, expected.source);
        for (left, right) in actual.latent.iter().zip(&expected.latent) {
            assert!((left - right).abs() < 1e-6);
        }
        for (actual_band, expected_band) in actual.codes.iter().zip(&expected.codes) {
            for (left, right) in actual_band.iter().zip(expected_band) {
                assert!((left - right).abs() < 1e-6);
            }
        }
        let actual_features = actual.carrier_haar.as_ref().unwrap();
        let expected_features = expected.carrier_haar.as_ref().unwrap();
        for band in [
            HaarBand::Low,
            HaarBand::LowMid,
            HaarBand::HighMid,
            HaarBand::High,
        ] {
            for (left, right) in actual_features
                .band(band)
                .iter()
                .zip(expected_features.band(band))
            {
                assert!((left - right).abs() < 1e-6);
            }
        }
    }
}

#[test]
fn trainer_updates_only_the_adapter_and_reports_band_losses() {
    let source = adapter_source(normalization(0.0));
    let batch = freeze(&source);
    let device = helena_model::cpu_device().autodiff();
    device.seed(37);
    let mut trainer = HaarDetailAdapterTrainerConfig::new(1e-3)
        .init(&source, &source.adapter_config(), &device)
        .unwrap();
    let before = weights(&trainer);
    let metrics = trainer.train_step(&batch).unwrap();
    let after = weights(&trainer);

    assert_ne!(before, after);
    assert!(metrics.loss().is_finite());
    assert_eq!(metrics.scalars().len(), 5);
    assert!(
        metrics
            .scalars()
            .contains_key(HAAR_DETAIL_ADAPTER_CODE_L1_LOSS)
    );
}

#[test]
fn trainer_rejects_a_batch_from_another_teacher_identity() {
    let first = adapter_source(normalization(0.0));
    let second = adapter_source(normalization(1.0));
    let batch = freeze(&second);
    let device = helena_model::cpu_device().autodiff();
    let mut trainer = HaarDetailAdapterTrainerConfig::new(1e-3)
        .init(&first, &first.adapter_config(), &device)
        .unwrap();
    assert!(trainer.train_step(&batch).is_err());
}
