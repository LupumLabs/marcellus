use std::num::{NonZeroU64, NonZeroUsize};
use std::path::Path;

use helena::RecipeFingerprint;
use helena_dsp::{HaarBands, HaarNormalization, HaarNormalizationFitter};
use helena_model::{
    DecoderCarrierConfig, DecoderCarrierLevel, DecoderConfig, DecoderStageConfig, EncoderConfig,
    EncoderStageConfig, HaarDetailProbeCheckpointMeta, HaarDetailProbeConfig,
    HaarDetailProbeSource, HaarMacroAttentionCheckpointMeta, HaarMacroAttentionSource,
    HaarMacroPriorConfig, HaarMacroPriorSource, NoiseBandSynthConfig, VaeBetaSchedule,
    VaeCheckpointMeta, VaeConfig,
};
use helena_train::{
    CheckpointSchedule, VaeReconstructionSpec, VaeStepDiagnostics, VaeTrainSpec, VaeTrainerConfig,
    VaeTrainingBackend, WaveformBatch, train_vae,
};

use super::super::{VaeInferenceBackend, VaeInferenceRuntime};
use super::*;

#[test]
fn explicit_seed_fully_determines_bounded_noise() {
    let first = standard_noise(&mut StdRng::seed_from_u64(41), 1).unwrap();
    let repeated = standard_noise(&mut StdRng::seed_from_u64(41), 1).unwrap();
    let different = standard_noise(&mut StdRng::seed_from_u64(42), 1).unwrap();
    assert_eq!(first, repeated);
    assert_ne!(first, different);
}

#[test]
fn rollout_horizon_is_closed_at_the_accepted_suffix() {
    assert_eq!(HaarMacroPriorRolloutTokens::new(32).unwrap().get(), 32);
    assert!(HaarMacroPriorRolloutTokens::new(0).is_err());
    assert!(HaarMacroPriorRolloutTokens::new(33).is_err());
}

#[test]
fn stochastic_noise_uses_the_stereo_code_batch() {
    let actual = standard_noise(&mut StdRng::seed_from_u64(43), 2).unwrap();
    let expected =
        HaarMacroNoise::new(2, seeded_values(43, 2 * HaarMacroNoise::values_per_batch())).unwrap();
    assert_eq!(actual, expected);
}

#[test]
fn cpu_runtime_reloads_the_chain_and_replays_a_32_token_continuation() {
    let root = tempfile::tempdir().unwrap();
    let source_dir = root.path().join("source");
    let teacher_dir = root.path().join("teacher");
    let wrong_teacher_dir = root.path().join("wrong-teacher");
    let attention_dir = root.path().join("attention");
    let prior_dir = root.path().join("prior");
    publish_source(&source_dir, 1);
    let source_meta = VaeCheckpointMeta::load_from_dir(&source_dir).unwrap();
    let source_weights = source_meta
        .provenance
        .weights_fingerprint(&source_dir)
        .unwrap();
    let normalization = normalization();
    publish_teacher(
        &teacher_dir,
        &source_meta,
        source_weights,
        normalization.clone(),
        11,
    );
    publish_teacher(
        &wrong_teacher_dir,
        &source_meta,
        source_weights,
        normalization,
        12,
    );

    let device = helena_model::cpu_device();
    let (attention_source, teacher) =
        HaarMacroAttentionSource::load_teacher_checkpoint(&teacher_dir, &recipe('b'), &device)
            .unwrap();
    let attention = teacher
        .into_decoder()
        .init_attention(HaarMacroAttentionConfig::default())
        .unwrap();
    let attention_meta = HaarMacroAttentionCheckpointMeta::save_attention(
        &attention_dir,
        &attention,
        attention_source,
        "attention",
        1,
        recipe('c'),
    )
    .unwrap();
    let prior_source = HaarMacroPriorSource::new(attention_meta).unwrap();
    let context = prior_source.load_context(&attention_dir, &device).unwrap();
    let prior = context.init_prior(HaarMacroPriorConfig::default()).unwrap();
    HaarMacroPriorCheckpointMeta::save_prior(
        &prior_dir,
        &prior,
        helena_model::HaarMacroPriorObjectiveProfile::GaussianNllV1,
        prior_source,
        "prior",
        1,
        recipe('d'),
    )
    .unwrap();

    let runtime = VaeInferenceRuntime::new(VaeInferenceBackend::Cpu, NonZeroUsize::new(1).unwrap());
    let (_, codec) = load_trained_haar_macro_prior_codec_with_runtime(
        &prior_dir,
        &recipe('d'),
        HaarMacroPriorConfig::gaussian_64_v1(),
        &attention_dir,
        &teacher_dir,
        &source_dir,
        runtime,
    )
    .unwrap();
    let token_samples = HaarMacroAttentionConfig::default().token_waveform_samples();
    let frames = 33 * token_samples;
    let residual = Pcm::new(
        SampleRate::try_from(16_000).unwrap(),
        ChannelLayout::Mono,
        (0..frames)
            .map(|index| (index as f32 * 0.013).sin() * 0.1)
            .collect(),
    )
    .unwrap();
    let evaluated = codec
        .evaluate(
            &residual,
            HaarMacroPriorRolloutTokens::new(32).unwrap(),
            &[77, 77],
        )
        .unwrap();
    assert_eq!(evaluated.teacher_identity().frames(), frames);
    assert_eq!(evaluated.macro_context().frames(), frames);
    assert_eq!(evaluated.teacher_forced_mean().frames(), frames);
    assert_eq!(evaluated.deterministic_mean().frames(), frames);
    assert_eq!(evaluated.samples().len(), 2);
    assert_eq!(evaluated.teacher_forced_token_diagnostics().len(), 32);
    assert_eq!(evaluated.deterministic_mean_token_diagnostics().len(), 32);
    assert_eq!(evaluated.samples()[0].token_diagnostics().len(), 32);
    assert_eq!(
        evaluated.samples()[0].residual().samples(),
        evaluated.samples()[1].residual().samples()
    );
    assert_eq!(
        evaluated.samples()[0].token_diagnostics(),
        evaluated.samples()[1].token_diagnostics()
    );
    assert_eq!(
        &evaluated.deterministic_mean().samples()[..token_samples],
        &evaluated.macro_context().samples()[..token_samples]
    );
    assert_eq!(
        &evaluated.teacher_forced_mean().samples()[..token_samples],
        &evaluated.macro_context().samples()[..token_samples]
    );
    let error = match load_trained_haar_macro_prior_codec_with_runtime(
        &prior_dir,
        &recipe('d'),
        HaarMacroPriorConfig::gaussian_64_v1(),
        &attention_dir,
        &wrong_teacher_dir,
        &source_dir,
        runtime,
    ) {
        Ok(_) => panic!("substituted teacher checkpoint was accepted"),
        Err(error) => error,
    };
    assert!(error.to_string().contains("checkpoint"));
}

#[test]
fn direct_physical_runtime_synthesizes_without_code_prediction() {
    run_physical_runtime(VaeInferenceBackend::Cpu);
}

#[test]
#[ignore = "requires a visible WGPU adapter"]
fn wgpu_stochastic_physical_evaluator_smoke() {
    run_physical_runtime(VaeInferenceBackend::Wgpu);
}

fn run_physical_runtime(backend: VaeInferenceBackend) {
    let root = tempfile::tempdir().unwrap();
    let source_dir = root.path().join("source");
    let teacher_dir = root.path().join("teacher");
    let attention_dir = root.path().join("attention");
    let prior_dir = root.path().join("prior");
    let factorized_prior_dir = root.path().join("factorized-prior");
    let stochastic_prior_dir = root.path().join("stochastic-prior");
    publish_source(&source_dir, 2);
    let source_meta = VaeCheckpointMeta::load_from_dir(&source_dir).unwrap();
    let source_weights = source_meta
        .provenance
        .weights_fingerprint(&source_dir)
        .unwrap();
    publish_teacher(
        &teacher_dir,
        &source_meta,
        source_weights,
        normalization(),
        21,
    );

    let device = helena_model::cpu_device();
    let (attention_source, teacher) =
        HaarMacroAttentionSource::load_teacher_checkpoint(&teacher_dir, &recipe('b'), &device)
            .unwrap();
    let attention = teacher
        .into_decoder()
        .init_attention(HaarMacroAttentionConfig::default())
        .unwrap();
    let attention_meta = HaarMacroAttentionCheckpointMeta::save_attention(
        &attention_dir,
        &attention,
        attention_source,
        "attention",
        1,
        recipe('c'),
    )
    .unwrap();
    let prior_source = HaarMacroPriorSource::new(attention_meta).unwrap();
    let context = prior_source.load_context(&attention_dir, &device).unwrap();
    let config = HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();
    HaarMacroPriorCheckpointMeta::save_prior(
        &prior_dir,
        &prior,
        helena_model::HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1,
        prior_source.clone(),
        "prior",
        1,
        recipe('d'),
    )
    .unwrap();

    let runtime = VaeInferenceRuntime::new(backend, NonZeroUsize::new(1).unwrap());
    let (_, codec) = load_trained_haar_macro_prior_codec_with_runtime(
        &prior_dir,
        &recipe('d'),
        config,
        &attention_dir,
        &teacher_dir,
        &source_dir,
        runtime,
    )
    .unwrap();
    let token_samples = HaarMacroAttentionConfig::default().token_waveform_samples();
    let oversized = Pcm::new(
        SampleRate::try_from(16_000).unwrap(),
        ChannelLayout::Stereo,
        vec![0.0; 2 * 482 * token_samples],
    )
    .unwrap();
    let error = match codec.evaluate(
        &oversized,
        HaarMacroPriorRolloutTokens::new(32).unwrap(),
        &[],
    ) {
        Ok(_) => panic!("aggregate direct physical work was accepted"),
        Err(error) => error,
    };
    assert!(error.to_string().contains("aggregate bound"));

    let frames = 4 * token_samples;
    let residual = Pcm::new(
        SampleRate::try_from(16_000).unwrap(),
        ChannelLayout::Stereo,
        (0..2 * frames)
            .map(|index| {
                let channel = index % 2;
                let frame = index / 2;
                (frame as f32 * (0.017 + channel as f32 * 0.006)).sin() * 0.1
            })
            .collect(),
    )
    .unwrap();
    let evaluated = codec
        .evaluate(&residual, HaarMacroPriorRolloutTokens::new(2).unwrap(), &[])
        .unwrap();

    assert_eq!(evaluated.teacher_forced_mean().frames(), frames);
    assert_eq!(evaluated.deterministic_mean().frames(), frames);
    assert_eq!(evaluated.teacher_forced_token_diagnostics().len(), 2);
    assert_eq!(evaluated.deterministic_mean_token_diagnostics().len(), 2);
    assert!(evaluated.samples().is_empty());
    for output in [
        evaluated.teacher_forced_mean(),
        evaluated.deterministic_mean(),
    ] {
        let prefix_samples = 2 * token_samples * ChannelLayout::Stereo.channels();
        let maximum_prefix_error = output.samples()[..prefix_samples]
            .iter()
            .zip(&residual.samples()[..prefix_samples])
            .map(|(actual, expected)| (actual - expected).abs())
            .fold(0.0_f32, f32::max);
        assert!(maximum_prefix_error < 1e-5, "{maximum_prefix_error}");
    }

    let factorized_config =
        HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1();
    let factorized_prior = context.init_prior(factorized_config).unwrap();
    HaarMacroPriorCheckpointMeta::save_prior(
        &factorized_prior_dir,
        &factorized_prior,
        helena_model::HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1,
        prior_source.clone(),
        "factorized-prior",
        1,
        recipe('d'),
    )
    .unwrap();
    let (_, factorized_codec) = load_trained_haar_macro_prior_codec_with_runtime(
        &factorized_prior_dir,
        &recipe('d'),
        factorized_config,
        &attention_dir,
        &teacher_dir,
        &source_dir,
        runtime,
    )
    .unwrap();
    let factorized = factorized_codec
        .evaluate(&residual, HaarMacroPriorRolloutTokens::new(2).unwrap(), &[])
        .unwrap();
    assert_eq!(factorized.teacher_forced_mean().frames(), frames);
    assert_eq!(factorized.deterministic_mean().frames(), frames);
    assert_eq!(factorized.teacher_forced_token_diagnostics().len(), 2);
    assert_eq!(factorized.deterministic_mean_token_diagnostics().len(), 2);
    assert!(factorized.samples().is_empty());

    let stochastic_config = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1();
    let stochastic_prior = context.init_prior(stochastic_config).unwrap();
    HaarMacroPriorCheckpointMeta::save_prior(
        &stochastic_prior_dir,
        &stochastic_prior,
        helena_model::HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1,
        prior_source,
        "stochastic-prior",
        1,
        recipe('d'),
    )
    .unwrap();
    let (_, stochastic_codec) = load_trained_haar_macro_prior_codec_with_runtime(
        &stochastic_prior_dir,
        &recipe('d'),
        stochastic_config,
        &attention_dir,
        &teacher_dir,
        &source_dir,
        runtime,
    )
    .unwrap();
    let error = match stochastic_codec.evaluate(
        &residual,
        HaarMacroPriorRolloutTokens::new(2).unwrap(),
        &[11, 22, 33],
    ) {
        Ok(_) => panic!("stochastic topology entered the code evaluator"),
        Err(error) => error,
    };
    assert!(error.to_string().contains("physical-sample evaluator"));

    let physical = stochastic_codec
        .evaluate_stochastic_physical(
            &codec,
            &residual,
            HaarMacroPriorRolloutTokens::new(2).unwrap(),
            &[11, 22, 33],
        )
        .unwrap();
    assert_eq!(physical.teacher_identity().frames(), frames);
    assert_eq!(physical.macro_context().frames(), frames);
    assert_eq!(physical.direct_baseline_teacher_forced().frames(), frames);
    assert_eq!(physical.direct_baseline_autoregressive().frames(), frames);
    assert_eq!(physical.samples().len(), 3);
    assert_eq!(physical.teacher_forced_energy().len(), 2);
    assert_eq!(physical.autoregressive_energy().len(), 2);
    for (sample, seed) in physical.samples().iter().zip([11, 22, 33]) {
        assert_eq!(sample.seed(), seed);
        assert_eq!(sample.teacher_forced().frames(), frames);
        assert_eq!(sample.autoregressive().frames(), frames);
        assert_eq!(sample.teacher_forced_token_diagnostics().len(), 2);
        assert_eq!(sample.autoregressive_token_diagnostics().len(), 2);
    }
    for energy in physical
        .teacher_forced_energy()
        .iter()
        .chain(physical.autoregressive_energy())
    {
        assert!(energy.target_distance().is_finite());
        assert!(energy.repulsive_distance().is_finite());
        assert!(energy.direct_baseline_distance().is_finite());
        assert_eq!(
            energy.score(),
            energy.target_distance() - energy.repulsive_distance()
        );
    }
    assert!(
        stochastic_codec
            .evaluate_stochastic_physical(
                &codec,
                &residual,
                HaarMacroPriorRolloutTokens::new(2).unwrap(),
                &[11, 11],
            )
            .is_err()
    );
}

fn seeded_values(seed: u64, count: usize) -> Vec<f32> {
    let mut rng = StdRng::seed_from_u64(seed);
    (0..count)
        .map(|_| rng.sample::<f32, _>(StandardNormal).clamp(-4.0, 4.0))
        .collect()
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
            vec![0.0, 1.0],
            vec![0.0, 2.0],
            vec![0.0, 3.0],
            vec![0.0, 4.0],
        ],
    )
    .unwrap();
    let mut fitter = HaarNormalizationFitter::new(2).unwrap();
    fitter.push(&bands).unwrap();
    fitter.finish().unwrap()
}

fn source_config(channels: usize) -> VaeConfig {
    let encoder = EncoderConfig::new(2, vec![EncoderStageConfig::new(4, 4)])
        .with_in_channels(channels)
        .with_base_channels(4)
        .with_dilations(vec![1]);
    let decoder = DecoderConfig::new(2, vec![DecoderStageConfig::new(4, 2)], 4 * channels)
        .with_base_channels(4)
        .with_dilations(vec![1])
        .with_carrier(DecoderCarrierConfig::shape_and_level(
            channels,
            DecoderCarrierLevel::new(0.1).unwrap(),
        ));
    let synth = NoiseBandSynthConfig::new(16_000)
        .with_channels(channels)
        .with_bands(4)
        .with_filter_taps(17)
        .with_hop(2)
        .with_noise_len(64)
        .with_low_hz(20.0);
    VaeConfig::new(encoder, decoder, synth)
}

fn publish_source(directory: &Path, channels: usize) {
    let config = source_config(channels);
    let data = [WaveformBatch::new(
        channels as u16,
        (0..32 * channels)
            .map(|index| (index as f32 * 0.17).sin() * 0.2)
            .collect(),
    )
    .unwrap()];
    train_vae(VaeTrainSpec {
        config: &config,
        data: &data,
        trainer: VaeTrainerConfig::new().with_learning_rate(1e-3),
        beta: 0.1,
        beta_schedule: VaeBetaSchedule::Constant,
        latent_spread: None,
        free_bits: None,
        reconstruction: VaeReconstructionSpec::spectral(&[(16, 4)]),
        smoothness: None,
        diagnostics: VaeStepDiagnostics::none(),
        max_steps: NonZeroU64::new(1).unwrap(),
        log_every: NonZeroU64::new(1).unwrap(),
        step_timing_warmup_steps: None,
        seed: 0,
        backend: VaeTrainingBackend::Cpu,
        checkpoints: CheckpointSchedule::new(directory, NonZeroU64::new(1).unwrap(), recipe('a'))
            .unwrap(),
        resume_from: None,
        run_id: "source".to_owned(),
    })
    .unwrap();
}

fn publish_teacher(
    directory: &Path,
    source_meta: &VaeCheckpointMeta,
    source_weights: helena::Fingerprint,
    normalization: HaarNormalization,
    seed: u64,
) {
    let device = helena_model::cpu_device();
    device.seed(seed);
    let probe = HaarDetailProbeConfig::four_channel_v1()
        .try_init(normalization.fingerprint(), &device)
        .unwrap();
    HaarDetailProbeCheckpointMeta::save_probe(
        directory,
        &probe,
        normalization,
        HaarDetailProbeSource::new(source_meta.clone(), source_weights).unwrap(),
        "teacher",
        seed,
        recipe('b'),
    )
    .unwrap();
}
