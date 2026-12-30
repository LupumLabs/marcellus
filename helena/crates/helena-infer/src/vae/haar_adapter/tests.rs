use helena::{ChannelLayout, Fingerprint, Pcm, RecipeFingerprint, SampleRate};
use helena_dsp::{HaarBand, HaarBands, HaarNormalization, HaarNormalizationFitter};
use helena_model::{
    CheckpointMeta, DecoderCarrierConfig, DecoderCarrierLevel, DecoderConfig, DecoderStageConfig,
    EncoderConfig, EncoderStageConfig, HaarDetailAdapterCheckpointMeta, HaarDetailAdapterConfig,
    HaarDetailAdapterInputPath, HaarDetailAdapterSource, HaarDetailCarrierFeatureBatch,
    HaarDetailProbeConfig, HaarDetailProbeSource, NoiseBandSynthConfig, VaeCheckpointMeta,
    VaeConfig,
};
use helena_train::{WaveformBatch, freeze_haar_detail_adapter_batch};

use super::{HaarDetailAdapterEvaluator, evaluation::BANDS};

#[test]
fn evaluator_matches_training_targets_and_keeps_the_carrier_fixed() {
    let device = helena_model::cpu_device();
    let vae_meta = source_meta();
    let normalization = normalization();
    let teacher_meta = helena_model::HaarDetailProbeCheckpointMeta::new(
        CheckpointMeta::new("teacher", 2, recipe('b'), "teacher.helw").unwrap(),
        HaarDetailProbeConfig::default(),
        normalization.clone(),
        HaarDetailProbeSource::new(vae_meta.clone(), Fingerprint::of("source-weights").unwrap())
            .unwrap(),
    )
    .unwrap();
    let source = HaarDetailAdapterSource::new(
        teacher_meta.clone(),
        Fingerprint::of("teacher-weights").unwrap(),
    )
    .unwrap();
    let meta = HaarDetailAdapterCheckpointMeta::new(
        CheckpointMeta::new("adapter", 3, recipe('c'), "adapter.helw").unwrap(),
        HaarDetailAdapterConfig::new(2, ChannelLayout::Stereo)
            .with_input_path(HaarDetailAdapterInputPath::CarrierHaarCausalTower),
        source,
    )
    .unwrap();
    let vae = vae_meta.config.try_init(&device).unwrap();
    let probe = HaarDetailProbeConfig::default()
        .try_init(normalization.fingerprint(), &device)
        .unwrap();
    let (teacher, decoder) = probe.into_parts();
    let adapter = meta
        .config
        .try_init(normalization.fingerprint(), &device)
        .unwrap();
    let originals = [
        Pcm::new(
            SampleRate::try_from(16_000).unwrap(),
            ChannelLayout::Stereo,
            (0..64)
                .flat_map(|index| {
                    [
                        (index as f32 * 0.1).sin(),
                        (index as f32 * 0.13 + 0.2).cos(),
                    ]
                })
                .collect(),
        )
        .unwrap(),
        Pcm::new(
            SampleRate::try_from(16_000).unwrap(),
            ChannelLayout::Stereo,
            (0..64)
                .flat_map(|index| {
                    [
                        (index as f32 * 0.17 + 0.3).cos(),
                        (index as f32 * 0.19).sin() * 0.7,
                    ]
                })
                .collect(),
        )
        .unwrap(),
    ];
    let frozen_targets = originals
        .iter()
        .map(|original| {
            let batch = WaveformBatch::new(2, original.samples().to_vec()).expect("valid waveform");
            freeze_haar_detail_adapter_batch(
                &meta.source,
                &meta.config,
                &vae,
                &teacher,
                &batch,
                &device,
            )
            .expect("training target freeze")
        })
        .collect::<Vec<_>>();
    let evaluator =
        HaarDetailAdapterEvaluator::new(&meta, vae, adapter, teacher, decoder, device).unwrap();

    let code_pairs = evaluator.evaluate_code_pairs(&originals).unwrap();
    let evaluated = evaluator.evaluate_batch(&originals, &[1, 0]).unwrap();

    assert_eq!(evaluated.carriers().len(), originals.len());
    assert_eq!(evaluated.code_pairs().len(), originals.len());
    for (direct, controlled) in code_pairs.iter().zip(evaluated.code_pairs()) {
        for band in BANDS {
            assert_eq!(
                direct.band(band).predicted(),
                controlled.band(band).predicted()
            );
            assert_eq!(direct.band(band).teacher(), controlled.band(band).teacher());
        }
    }
    for (pair, frozen) in evaluated.code_pairs().iter().zip(&frozen_targets) {
        assert_eq!(pair.original_len(), 64);
        assert_eq!(pair.channels(), 2);
        assert_eq!(pair.frames(), 4);
        for band in BANDS {
            assert_eq!(pair.band(band).predicted().len(), 16);
            assert_eq!(pair.band(band).teacher().len(), 16);
            for (&evaluated, &training) in pair
                .band(band)
                .teacher()
                .iter()
                .zip(frozen.band_codes(band))
            {
                assert!((evaluated - training).abs() < 1e-6);
            }
        }
    }
    for (carrier, frozen) in evaluated.carriers().iter().zip(&frozen_targets) {
        let evaluated_features = HaarDetailCarrierFeatureBatch::analyze(
            carrier.layout(),
            carrier.samples(),
            &normalization,
        )
        .unwrap();
        let training_features = frozen.carrier_haar_features().unwrap();
        for band in BANDS {
            for (&evaluated, &training) in evaluated_features
                .band(band)
                .iter()
                .zip(training_features.band(band))
            {
                assert!((evaluated - training).abs() < 1e-6);
            }
        }
    }
    for outputs in [
        evaluated.identity(),
        evaluated.zero(),
        evaluated.temporal_mean(),
        evaluated.mismatch(),
        evaluated.band_ablation(HaarBand::Low),
        evaluated.band_ablation(HaarBand::High),
    ] {
        assert_eq!(outputs.len(), originals.len());
        assert!(outputs.iter().all(|output| output.frames() == 64));
        assert!(
            outputs
                .iter()
                .all(|output| output.layout() == ChannelLayout::Stereo)
        );
    }
}

fn recipe(byte: char) -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(format!(
        "sha256:{}",
        byte.to_string().repeat(64)
    )))
    .unwrap()
}

fn normalization() -> HaarNormalization {
    let bands = HaarBands::new(
        8,
        [
            vec![1.0, 2.0],
            vec![2.0, 4.0],
            vec![3.0, 6.0],
            vec![4.0, 8.0],
        ],
    )
    .unwrap();
    let mut fitter = HaarNormalizationFitter::new(bands.frames()).unwrap();
    fitter.push(&bands).unwrap();
    fitter.finish().unwrap()
}

fn source_meta() -> VaeCheckpointMeta {
    let encoder = EncoderConfig::new(
        2,
        vec![EncoderStageConfig::new(4, 4), EncoderStageConfig::new(4, 8)],
    )
    .with_in_channels(2)
    .with_base_channels(4)
    .with_dilations(vec![1]);
    let decoder = DecoderConfig::new(
        2,
        vec![DecoderStageConfig::new(4, 4), DecoderStageConfig::new(4, 4)],
        8,
    )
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
    VaeCheckpointMeta {
        provenance: CheckpointMeta::new("source", 1, recipe('a'), "source.helw").unwrap(),
        config: VaeConfig::new(encoder, decoder, synth),
        beta: 0.1,
        beta_schedule: Default::default(),
        latent_spread: None,
        free_bits: None,
        logvar_clamp: None,
    }
}
