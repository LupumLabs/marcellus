use std::sync::Arc;

use helena_dsp::{
    HAAR_BANDS, HaarBand, HaarBands, HaarFilterbank, HaarNormalization, HaarNormalizationFitter,
};
use helena_model::{
    BandSignalSet, HaarMacroAttentionCheckpointMeta, HaarMacroAttentionConfig,
    HaarMacroAttentionDecoder, HaarMacroPriorCheckpointMeta, HaarMacroPriorConfig,
    HaarMacroPriorSource, HaarMacroStochasticPhysicalSupport, HaarPhysicalGainBounds, HighBand,
    HighMidBand, LowBand, LowMidBand, OwnedBandTensor,
};

use rand::Rng;
use rand_chacha::ChaCha12Rng;
use rand_core::SeedableRng;
use rand_distr::StandardNormal;

use super::config::validate_decoded_objective_capability;
use super::*;
use crate::detail::macro_attention::tests::{corpus, published_teacher, recipe};
use crate::detail::{
    HaarMacroAttentionLossTokens, HaarMacroAttentionTrainerConfig,
    freeze_haar_macro_attention_batch,
};

fn frozen_prior_example(
    samples: usize,
    seed: u64,
) -> (
    HaarMacroAttentionBatch,
    HaarMacroPriorSource,
    HaarMacroPriorContext,
    HaarMacroAttentionDecoder,
) {
    frozen_prior_example_with_correction(samples, seed, false)
}

fn frozen_prior_example_with_correction(
    samples: usize,
    seed: u64,
    active_correction: bool,
) -> (
    HaarMacroAttentionBatch,
    HaarMacroPriorSource,
    HaarMacroPriorContext,
    HaarMacroAttentionDecoder,
) {
    let corpus = corpus(samples);
    let (attention_source, teacher) = published_teacher(corpus.normalization().clone(), seed);
    let batch = freeze_haar_macro_attention_batch(&teacher, &corpus.batches()[0]).unwrap();
    let device = teacher.device().clone();
    device.seed(seed + 1);
    let directory = tempfile::tempdir().unwrap();
    let (meta, decoder) = if active_correction {
        let mut trainer = HaarMacroAttentionTrainerConfig::new(
            3e-2,
            HaarMacroAttentionLossTokens::new(1).unwrap(),
        )
        .init(teacher.into_decoder())
        .unwrap();
        for _ in 0..4 {
            trainer.train_step(&batch).unwrap();
        }
        let meta = HaarMacroAttentionCheckpointMeta::save_attention(
            directory.path(),
            trainer.attention(),
            attention_source,
            format!("attention-{seed}"),
            seed,
            recipe('c'),
        )
        .unwrap();
        (meta, trainer.into_decoder())
    } else {
        let decoder = teacher.into_decoder();
        let attention = decoder
            .init_attention(HaarMacroAttentionConfig::default())
            .unwrap();
        let meta = HaarMacroAttentionCheckpointMeta::save_attention(
            directory.path(),
            &attention,
            attention_source,
            format!("attention-{seed}"),
            seed,
            recipe('c'),
        )
        .unwrap();
        (meta, decoder)
    };
    let source = HaarMacroPriorSource::new(meta).unwrap();
    let context = source.load_context(directory.path(), &device).unwrap();
    (batch, source, context, decoder)
}

fn weights(trainer: &HaarMacroPriorTrainer) -> Vec<u8> {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("prior.helw");
    helena_model::save_weights(trainer.prior(), &path).unwrap();
    std::fs::read(path).unwrap()
}

fn optimizer_state(trainer: &HaarMacroPriorTrainer) -> Vec<u8> {
    trainer.optimizer.snapshot()
}

struct FirstUnitGradient {
    gradients: GradientsParams,
    registered: bool,
}

impl FirstUnitGradient {
    fn new() -> Self {
        Self {
            gradients: GradientsParams::new(),
            registered: false,
        }
    }
}

impl ModuleVisitor for FirstUnitGradient {
    fn visit_float<const D: usize>(&mut self, param: &Param<Tensor<D>>) {
        if !self.registered {
            let tensor = param.val().inner();
            self.gradients
                .register(param.id, Tensor::<D>::ones(tensor.dims(), &tensor.device()));
            self.registered = true;
        }
    }
}

fn first_unit_gradient(prior: &HaarMacroPrior) -> GradientsParams {
    let mut visitor = FirstUnitGradient::new();
    prior.visit(&mut visitor);
    assert!(visitor.registered, "macro prior has a trainable parameter");
    visitor.gradients
}

fn shared_codes(batch: &HaarMacroPriorBatch) -> &Arc<[Vec<f32>; HAAR_BANDS]> {
    match &batch.storage {
        HaarMacroPriorStorage::Shared { codes, .. } => codes,
        HaarMacroPriorStorage::Compact(_) => panic!("suffix batch used compact storage"),
    }
}

fn shared_physical(batch: &HaarMacroPriorBatch) -> &Arc<[Vec<f32>; HAAR_BANDS]> {
    match &batch.storage {
        HaarMacroPriorStorage::Shared { physical, .. } => physical,
        HaarMacroPriorStorage::Compact(_) => panic!("suffix batch used compact storage"),
    }
}

fn normalized_physical_signal(
    waveform: &[f32],
    normalization: &HaarNormalization,
) -> BandSignalSet {
    let device = helena_model::cpu_device().autodiff();
    let bands = normalization
        .normalize(&HaarFilterbank::analyze(waveform))
        .unwrap();
    let tensor = |band| {
        Tensor::from_data(
            TensorData::new(bands.band(band).to_vec(), [1, 1, bands.frames()]),
            &device,
        )
    };
    BandSignalSet::new(
        waveform.len(),
        normalization.fingerprint(),
        OwnedBandTensor::<LowBand>::new(tensor(HaarBand::Low)),
        OwnedBandTensor::<LowMidBand>::new(tensor(HaarBand::LowMid)),
        OwnedBandTensor::<HighMidBand>::new(tensor(HaarBand::HighMid)),
        OwnedBandTensor::<HighBand>::new(tensor(HaarBand::High)),
    )
    .unwrap()
}

#[test]
fn prefix_tokens_are_validated_and_round_trip() {
    assert!(HaarMacroPriorPrefixTokens::new(0).is_err());
    assert!(HaarMacroPriorPrefixTokens::new(1_024).is_err());
    let prefix = HaarMacroPriorPrefixTokens::new(3).unwrap();
    assert_eq!(prefix.get(), 3);
    assert_eq!(serde_json::to_string(&prefix).unwrap(), "3");
    assert_eq!(
        serde_json::from_str::<HaarMacroPriorPrefixTokens>("3").unwrap(),
        prefix
    );
    assert!(HaarMacroPriorTargetTokens::new(0).is_err());
    assert!(HaarMacroPriorTargetTokens::new(1_024).is_err());
    let targets = HaarMacroPriorTargetTokens::new(2).unwrap();
    assert_eq!(serde_json::to_string(&targets).unwrap(), "2");
    assert_eq!(
        serde_json::from_str::<HaarMacroPriorTargetTokens>("2").unwrap(),
        targets
    );
}

#[test]
fn freeze_separates_a_prefix_from_exactly_one_following_token() {
    let (attention_batch, source, _, _) = frozen_prior_example(3_072, 173);
    let prefix_tokens = HaarMacroPriorPrefixTokens::new(2).unwrap();
    let batch = freeze_haar_macro_prior_batch(&attention_batch, &source, prefix_tokens).unwrap();
    assert_eq!(batch.channels(), 1);
    assert_eq!(batch.prefix_tokens(), prefix_tokens);
    assert_eq!(batch.source_identity(), source.identity().unwrap());
    let HaarMacroPriorStorage::Compact(compact) = &batch.storage else {
        panic!("single-target batch retained the full shared backing");
    };
    let HaarMacroPriorCompactStorage {
        prefix,
        target_codes,
        target_physical,
    } = compact.as_ref();
    assert_eq!(prefix[0].len(), 4 * 128);
    assert_eq!(target_codes[0].len(), 4 * 64);
    assert_eq!(target_physical[0].len(), 256);

    let device = helena_model::cpu_device().autodiff();
    let tensors = batch.tensors(&device).unwrap();
    assert_eq!(tensors.prefix.frames(), 128);
    assert_eq!(tensors.target_codes.frames(), 64);
    assert_eq!(tensors.target_physical.frames(), 256);
    assert_eq!(tensors.prefix.original_len(), 2_048);
    assert_eq!(tensors.target_codes.original_len(), 1_024);
    assert_eq!(tensors.target_physical.original_len(), 1_024);
    let expected_target = attention_batch.code_values()[0]
        .as_chunks::<192>()
        .0
        .iter()
        .flat_map(|lane| lane[128..192].iter().copied())
        .collect::<Vec<_>>();
    assert_eq!(
        tensors
            .target_codes
            .low()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap(),
        expected_target
    );
    assert_eq!(
        tensors
            .target_physical
            .low()
            .tensor()
            .clone()
            .into_data()
            .try_to_vec::<f32>()
            .unwrap(),
        attention_batch.target_values()[0][512..768]
    );

    let no_target = HaarMacroPriorPrefixTokens::new(3).unwrap();
    assert!(freeze_haar_macro_prior_batch(&attention_batch, &source, no_target).is_err());
}

#[test]
fn suffix_views_share_one_bounded_backing_and_cover_each_target() {
    let (attention_batch, source, _, decoder) = frozen_prior_example(4_096, 177);
    let normalization = decoder.normalization().clone();
    let bounds = HaarPhysicalGainBounds::from_normalization(&normalization).unwrap();
    let batches = freeze_haar_macro_prior_suffix(
        &attention_batch,
        &source,
        HaarMacroPriorTargetTokens::new(3).unwrap(),
    )
    .unwrap();
    assert_eq!(batches.len(), 3);
    assert_eq!(
        batches
            .iter()
            .map(|batch| batch.prefix_tokens().get())
            .collect::<Vec<_>>(),
        vec![1, 2, 3]
    );
    assert!(Arc::ptr_eq(
        shared_codes(&batches[0]),
        shared_codes(&batches[1])
    ));
    assert!(Arc::ptr_eq(
        shared_codes(&batches[1]),
        shared_codes(&batches[2])
    ));
    assert!(Arc::ptr_eq(
        shared_physical(&batches[0]),
        shared_physical(&batches[1])
    ));
    assert!(Arc::ptr_eq(
        shared_physical(&batches[1]),
        shared_physical(&batches[2])
    ));
    let device = helena_model::cpu_device().autodiff();
    for batch in &batches {
        batch
            .validate_physical_gain_bounds(&normalization, &bounds)
            .unwrap();
        let prefix_frames = batch.prefix_tokens().get() * 64;
        let physical_prefix_frames = batch.prefix_tokens().get() * 256;
        let tensors = batch.tensors(&device).unwrap();
        let expected = attention_batch.code_values()[0]
            .as_chunks::<256>()
            .0
            .iter()
            .flat_map(|lane| lane[prefix_frames..prefix_frames + 64].iter().copied())
            .collect::<Vec<_>>();
        assert_eq!(
            tensors
                .target_codes
                .low()
                .tensor()
                .clone()
                .into_data()
                .try_to_vec::<f32>()
                .unwrap(),
            expected
        );
        assert_eq!(
            tensors
                .target_physical
                .low()
                .tensor()
                .clone()
                .into_data()
                .try_to_vec::<f32>()
                .unwrap(),
            attention_batch.target_values()[0]
                [physical_prefix_frames..physical_prefix_frames + 256]
        );
    }
}

#[test]
fn physical_target_rms_pools_audio_lanes_and_frames() {
    let mean = 2.0;
    let scale = 3.0;
    let physical = [0.0, 0.0, 6.0, 6.0];
    let normalized = physical
        .map(|value| ((value - mean) / scale) as f32)
        .to_vec();

    let rms = normalized_token_physical_rms(&normalized, 2, 2, 0, 2, mean, scale).unwrap();

    assert!((rms - 3.0 * 2.0_f64.sqrt()).abs() < 1e-6);
    assert!(normalized_token_physical_rms(&normalized, 2, 2, 1, 2, mean, scale).is_err());
}

#[test]
fn innovation_policy_is_versioned_and_draws_sample_major() {
    assert_eq!(
        serde_json::to_string(&HAAR_MACRO_INNOVATION_DRAW_POLICY).unwrap(),
        "\"haar_macro_innovation_chacha12_rand_chacha_0_9_0_rand_core_0_9_5_rand_distr_0_5_1_normal_f32_clamp_v1\""
    );
    let seed = HaarMacroInnovationSeed::new(197);
    let mut stream = HaarMacroInnovationStream::new(seed);
    let (first, second) = stream.draw_pair(2).unwrap();
    let count = 2 * HaarMacroInnovation::values_per_batch();
    let mut expected_rng = ChaCha12Rng::seed_from_u64(seed.get());
    let expected = (0..2 * count)
        .map(|_| {
            expected_rng
                .sample::<f32, _>(StandardNormal)
                .clamp(-4.0, 4.0)
        })
        .collect::<Vec<_>>();

    assert_eq!(first.batch(), 2);
    assert_eq!(second.batch(), 2);
    assert_eq!(first.values(), &expected[..count]);
    assert_eq!(second.values(), &expected[count..]);
    assert_eq!(
        first.values()[..16]
            .iter()
            .map(|value| value.to_bits())
            .collect::<Vec<_>>(),
        [
            1_068_272_051,
            3_199_931_996,
            3_189_068_262,
            1_064_251_987,
            3_198_093_778,
            3_210_753_203,
            3_211_193_424,
            3_195_547_890,
            1_060_585_404,
            1_063_599_958,
            3_200_686_773,
            3_200_832_080,
            3_155_716_296,
            3_192_541_423,
            3_202_231_976,
            3_221_627_669,
        ]
    );
    assert_ne!(first.values(), second.values());
    let different = HaarMacroInnovationStream::new(HaarMacroInnovationSeed::new(198))
        .draw(2)
        .unwrap();
    assert_ne!(first.values(), different.values());
}

#[test]
fn smoothed_physical_distance_is_zero_with_zero_gradient_at_coincidence() {
    let device = helena_model::cpu_device().autodiff();
    let tracked = Tensor::<3>::zeros([1, 1, 4], &device).require_grad();
    let zero = || Tensor::<3>::zeros([1, 1, 4], &device);
    let normalization = corpus(3_072).normalization().clone();
    let signal = |bands: [Tensor<3>; 4]| {
        let [low, low_mid, high_mid, high] = bands;
        BandSignalSet::new(
            16,
            normalization.fingerprint(),
            OwnedBandTensor::<LowBand>::new(low),
            OwnedBandTensor::<LowMidBand>::new(low_mid),
            OwnedBandTensor::<HighMidBand>::new(high_mid),
            OwnedBandTensor::<HighBand>::new(high),
        )
        .unwrap()
    };
    let left = signal([tracked.clone(), zero(), zero(), zero()]);
    let right = signal([zero(), zero(), zero(), zero()]);

    let distance = physical_haar_energy_distance(&left, &right, &normalization).unwrap();
    assert_eq!(distance.clone().into_scalar::<f32>(), 0.0);
    let grads = distance.backward();
    let gradient = tracked.grad(&grads).expect("distance gradient exists");
    assert_eq!(
        gradient.into_data().try_to_vec::<f32>().unwrap(),
        vec![0.0; 4]
    );
}

#[test]
fn physical_distance_pools_all_bands_in_denormalized_units() {
    let device = helena_model::cpu_device().autodiff();
    let one = || Tensor::<3>::ones([1, 1, 4], &device);
    let zero = || Tensor::<3>::zeros([1, 1, 4], &device);
    let normalization = corpus(3_072).normalization().clone();
    let signal = |bands: [Tensor<3>; 4]| {
        let [low, low_mid, high_mid, high] = bands;
        BandSignalSet::new(
            16,
            normalization.fingerprint(),
            OwnedBandTensor::<LowBand>::new(low),
            OwnedBandTensor::<LowMidBand>::new(low_mid),
            OwnedBandTensor::<HighMidBand>::new(high_mid),
            OwnedBandTensor::<HighBand>::new(high),
        )
        .unwrap()
    };
    let left = signal([one(), one(), one(), one()]);
    let right = signal([zero(), zero(), zero(), zero()]);
    let mean_scale_squared = [
        HaarBand::Low,
        HaarBand::LowMid,
        HaarBand::HighMid,
        HaarBand::High,
    ]
    .into_iter()
    .map(|band| normalization.band(band).scale().powi(2))
    .sum::<f64>()
        / HAAR_BANDS as f64;
    let epsilon = f64::from(HAAR_MACRO_PHYSICAL_ENERGY_DISTANCE_EPSILON_SQUARED);
    let expected = (mean_scale_squared + epsilon).sqrt() - epsilon.sqrt();

    let actual = physical_haar_energy_distance(&left, &right, &normalization)
        .unwrap()
        .into_scalar::<f32>();

    assert!((f64::from(actual) - expected).abs() <= 1e-6);
}

#[test]
fn waveform_variogram_is_zero_at_identity_and_detects_static_like_dependence() {
    let normalization = corpus(3_072).normalization().clone();
    let target_waveform = (0..token_waveform_samples())
        .map(|index| (index as f32 * 0.013).sin() * 0.1)
        .collect::<Vec<_>>();
    let static_waveform = (0..token_waveform_samples())
        .map(|index| if index.is_multiple_of(2) { 0.1 } else { -0.1 })
        .collect::<Vec<_>>();
    let target = normalized_physical_signal(&target_waveform, &normalization);
    let static_like = normalized_physical_signal(&static_waveform, &normalization);
    let objective = PhysicalHaarEnergyVariogramScoreObjective::new(
        normalization.clone(),
        HaarMacroInnovationSeed::new(1),
    )
    .unwrap();

    let identity = waveform_variogram_score(
        &target,
        &target,
        &target,
        &normalization,
        objective.waveform_scale(),
    )
    .unwrap()
    .into_scalar::<f32>();
    let mismatched = waveform_variogram_score(
        &static_like,
        &static_like,
        &target,
        &normalization,
        objective.waveform_scale(),
    )
    .unwrap()
    .into_scalar::<f32>();

    assert!(identity.abs() <= 1e-12, "identity score was {identity}");
    assert!(mismatched.is_finite() && mismatched > 0.1);
}

#[test]
fn first_difference_score_is_offset_invariant_and_detects_static_like_output() {
    let normalization = corpus(3_072).normalization().clone();
    let target_waveform = (0..token_waveform_samples())
        .map(|index| (index as f32 * 0.013).sin() * 0.1)
        .collect::<Vec<_>>();
    let shifted_waveform = target_waveform
        .iter()
        .map(|value| value + 0.2)
        .collect::<Vec<_>>();
    let static_waveform = (0..token_waveform_samples())
        .map(|index| if index.is_multiple_of(2) { 0.1 } else { -0.1 })
        .collect::<Vec<_>>();
    let target = normalized_physical_signal(&target_waveform, &normalization);
    let shifted = normalized_physical_signal(&shifted_waveform, &normalization);
    let static_like = normalized_physical_signal(&static_waveform, &normalization);

    let identity =
        waveform_first_difference_energy_score(&target, &target, &target, &normalization)
            .unwrap()
            .score
            .into_scalar::<f32>();
    let shifted =
        waveform_first_difference_energy_score(&shifted, &shifted, &target, &normalization)
            .unwrap()
            .score
            .into_scalar::<f32>();
    let mismatched =
        waveform_first_difference_energy_score(&static_like, &static_like, &target, &normalization)
            .unwrap()
            .score
            .into_scalar::<f32>();

    assert!(identity.abs() <= 1e-12, "identity score was {identity}");
    assert!(shifted.abs() <= 1e-6, "offset score was {shifted}");
    assert!(mismatched.is_finite() && mismatched > 0.05);
}

#[test]
fn first_difference_energy_score_prefers_a_calibrated_two_point_forecast() {
    let device = helena_model::cpu_device().autodiff();
    let distance =
        |left: f32, right: f32| Tensor::<1>::from_floats([(left - right).abs()], &device);
    let score = |target: f32, first: f32, second: f32| {
        energy_score_terms(
            distance(first, target),
            distance(second, target),
            distance(first, second),
        )
        .score
        .into_scalar::<f32>()
    };
    let mut calibrated = 0.0;
    let mut cases = 0;
    for target in [0.0, 2.0] {
        for first in [0.0, 2.0] {
            for second in [0.0, 2.0] {
                calibrated += score(target, first, second);
                cases += 1;
            }
        }
    }
    calibrated /= cases as f32;
    let collapsed = [0.0, 2.0]
        .into_iter()
        .map(|target| score(target, 1.0, 1.0))
        .sum::<f32>()
        / 2.0;

    assert!((calibrated - 0.5).abs() <= 1e-6);
    assert!((collapsed - 1.0).abs() <= 1e-6);
}

#[test]
fn variogram_estimator_does_not_penalize_calibrated_forecast_dispersion() {
    let device = helena_model::cpu_device().autodiff();
    let score = |target, first, second| {
        unbiased_squared_expectation_error(
            Tensor::<1>::from_floats([target], &device),
            Tensor::<1>::from_floats([first], &device),
            Tensor::<1>::from_floats([second], &device),
        )
        .into_scalar::<f32>()
    };
    let mut calibrated = 0.0;
    let mut calibrated_cases = 0;
    for target in [0.0, 2.0] {
        for first in [0.0, 2.0] {
            for second in [0.0, 2.0] {
                calibrated += score(target, first, second);
                calibrated_cases += 1;
            }
        }
    }
    calibrated /= calibrated_cases as f32;
    let collapsed = [0.0, 2.0]
        .into_iter()
        .map(|target| score(target, 1.0, 1.0))
        .sum::<f32>()
        / 2.0;

    assert!((calibrated - 1.0).abs() <= 1e-6);
    assert!((calibrated - collapsed).abs() <= 1e-6);
}

#[test]
fn variogram_objective_trains_the_cap64_sampler_and_reports_both_scores() {
    let (attention_batch, source, context, decoder) = frozen_prior_example(3_072, 197);
    let batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    let config = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1();
    let objective = PhysicalHaarEnergyVariogramScoreObjective::new(
        decoder.normalization().clone(),
        HaarMacroInnovationSeed::new(199),
    )
    .unwrap();
    let mut trainer = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            config,
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyVariogramScore(Box::new(objective)),
        )
        .unwrap();
    let before = weights(&trainer);

    let metrics = trainer.train_step(&batch).unwrap();

    assert_ne!(before, weights(&trainer));
    assert_eq!(
        metrics
            .scalars()
            .get(HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_VARIOGRAM_SCORE_LOSS),
        Some(&f64::from(metrics.loss()))
    );
    for name in [
        HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_SCORE_LOSS,
        HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_SCORE,
        HAAR_MACRO_PRIOR_WAVEFORM_VARIOGRAM_CONTRIBUTION,
    ] {
        assert!(
            metrics
                .scalars()
                .get(name)
                .is_some_and(|value| value.is_finite()),
            "missing or invalid {name}"
        );
    }
    assert_eq!(
        trainer.objective(),
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1
    );
}

#[test]
fn first_difference_objective_trains_the_cap64_sampler_and_reports_both_scores() {
    let (attention_batch, source, context, decoder) = frozen_prior_example(3_072, 201);
    let batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    let config = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1();
    let objective = PhysicalHaarEnergyFirstDifferenceScoreObjective::new(
        decoder.normalization().clone(),
        HaarMacroInnovationSeed::new(203),
    );
    let mut trainer = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            config,
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyFirstDifferenceScore(Box::new(
                objective,
            )),
        )
        .unwrap();
    let before = weights(&trainer);

    let metrics = trainer.train_step(&batch).unwrap();

    assert_ne!(before, weights(&trainer));
    assert_eq!(
        metrics
            .scalars()
            .get(HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_FIRST_DIFFERENCE_SCORE_LOSS),
        Some(&f64::from(metrics.loss()))
    );
    for name in [
        HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_SCORE_LOSS,
        HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_ENERGY_SCORE,
        HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_TARGET_DISTANCE,
        HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSIVE_DISTANCE,
        HAAR_MACRO_PRIOR_WAVEFORM_FIRST_DIFFERENCE_REPULSION_TO_TARGET_RATIO,
    ] {
        assert!(
            metrics
                .scalars()
                .get(name)
                .is_some_and(|value| value.is_finite()),
            "missing or invalid {name}"
        );
    }
    assert_eq!(
        trainer.objective(),
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1
    );
}

#[test]
fn physical_gain_preflight_rejects_an_unrepresentable_target() {
    let (attention_batch, source, _, decoder) = frozen_prior_example(3_072, 190);
    let normalization = decoder.normalization().clone();
    let bounds = HaarPhysicalGainBounds::from_normalization(&normalization).unwrap();
    let mut batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    batch
        .validate_physical_gain_bounds(&normalization, &bounds)
        .unwrap();

    let low = normalization.band(HaarBand::Low);
    let physical = 2.0 * f64::from(bounds.maximum(HaarBand::Low).get());
    let normalized = ((physical - low.mean()) / low.scale()) as f32;
    let HaarMacroPriorStorage::Compact(compact) = &mut batch.storage else {
        panic!("single-target batch retained shared storage");
    };
    compact.target_physical[HaarBand::Low.index()].fill(normalized);

    let error = batch
        .validate_physical_gain_bounds(&normalization, &bounds)
        .unwrap_err();
    assert!(error.to_string().contains("outside representable range"));
}

#[test]
fn stochastic_target_preflight_rejects_the_open_cap() {
    let (attention_batch, source, _, decoder) = frozen_prior_example(3_072, 198);
    let normalization = decoder.normalization().clone();
    let support = HaarMacroStochasticPhysicalSupport::Cap8V1;
    let mut batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    batch
        .validate_stochastic_physical_target(&normalization, support)
        .unwrap();
    let HaarMacroPriorStorage::Compact(compact) = &mut batch.storage else {
        panic!("single-target batch retained shared storage");
    };
    compact.target_physical[HaarBand::High.index()][7] = support.limit();

    let error = batch
        .validate_stochastic_physical_target(&normalization, support)
        .unwrap_err();
    assert!(error.to_string().contains("strictly inside"));
    assert!(error.to_string().contains("frame 7"));
}

#[test]
fn cap64_target_preflight_accepts_the_observed_corpus_extreme() {
    let (attention_batch, source, _, decoder) = frozen_prior_example(3_072, 198);
    let normalization = decoder.normalization().clone();
    let mut batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    let HaarMacroPriorStorage::Compact(compact) = &mut batch.storage else {
        panic!("single-target batch retained shared storage");
    };
    compact.target_physical[HaarBand::HighMid.index()][7] = -31.318_995;

    assert!(
        batch
            .validate_stochastic_physical_target(
                &normalization,
                HaarMacroStochasticPhysicalSupport::Cap8V1,
            )
            .is_err()
    );
    batch
        .validate_stochastic_physical_target(
            &normalization,
            HaarMacroStochasticPhysicalSupport::Cap64V1,
        )
        .unwrap();
}

#[test]
fn trainer_updates_only_the_prior_and_reports_likelihood() {
    let (attention_batch, source, context, _) = frozen_prior_example(3_072, 179);
    let batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    let mut trainer = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            HaarMacroPriorConfig::gaussian_64_v1(),
            HaarMacroPriorTrainerObjective::GaussianNll,
        )
        .unwrap();
    assert!(trainer.validate_batches(&[]).is_err());
    trainer
        .validate_batches(std::slice::from_ref(&batch))
        .unwrap();

    let before = weights(&trainer);
    let metrics = trainer.train_step(&batch).unwrap();
    let after = weights(&trainer);
    assert_ne!(before, after);
    assert!(metrics.loss().is_finite());
    assert_eq!(
        metrics.scalars().get(HAAR_MACRO_PRIOR_NLL_LOSS),
        Some(&f64::from(metrics.loss()))
    );

    let directory = tempfile::tempdir().unwrap();
    HaarMacroPriorCheckpointMeta::save_prior(
        directory.path(),
        trainer.prior(),
        trainer.objective(),
        source,
        "trained-prior",
        1,
        recipe('d'),
    )
    .unwrap();
}

#[test]
fn deterministic_trainer_reports_only_location_error() {
    let (attention_batch, source, context, _) = frozen_prior_example(3_072, 180);
    let batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    let mut trainer = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            HaarMacroPriorConfig::deterministic_location_64_v1(),
            HaarMacroPriorTrainerObjective::CodeMse,
        )
        .unwrap();

    let metrics = trainer.train_step(&batch).unwrap();

    assert!(metrics.loss().is_finite());
    assert_eq!(
        metrics.scalars().get(HAAR_MACRO_PRIOR_LOCATION_MSE_LOSS),
        Some(&f64::from(metrics.loss()))
    );
    assert!(!metrics.scalars().contains_key(HAAR_MACRO_PRIOR_NLL_LOSS));
    assert_eq!(
        trainer.prior().config(),
        HaarMacroPriorConfig::deterministic_location_64_v1()
    );
}

#[test]
fn nonlinear_deterministic_trainer_reports_only_location_error() {
    let (attention_batch, source, context, _) = frozen_prior_example(3_072, 181);
    let batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    let config = HaarMacroPriorConfig::deterministic_location_mlp_256_v1();
    let mut trainer = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(context, config, HaarMacroPriorTrainerObjective::CodeMse)
        .unwrap();

    let metrics = trainer.train_step(&batch).unwrap();

    assert!(metrics.loss().is_finite());
    assert_eq!(
        metrics.scalars().get(HAAR_MACRO_PRIOR_LOCATION_MSE_LOSS),
        Some(&f64::from(metrics.loss()))
    );
    assert!(!metrics.scalars().contains_key(HAAR_MACRO_PRIOR_NLL_LOSS));
    assert_eq!(trainer.prior().config(), config);
}

#[test]
fn direct_physical_trainer_optimizes_the_exact_frozen_target() {
    let (attention_batch, source, context, decoder) = frozen_prior_example(3_072, 182);
    let batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    let device = helena_model::cpu_device().autodiff();
    let config = HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1();
    let normalization = decoder.normalization().clone();
    let mut trainer = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            config,
            HaarMacroPriorTrainerObjective::DirectPhysicalHaarMse(Box::new(normalization.clone())),
        )
        .unwrap();
    let tensors = batch.tensors(&device).unwrap();
    let predicted = trainer
        .prior()
        .physical_prediction(trainer.context.observe_prefix(tensors.prefix).unwrap())
        .unwrap()
        .mean()
        .unwrap()
        .into_bands();
    let normalized_mse = [
        (predicted.low().tensor().clone() - tensors.target_physical.low().tensor().clone())
            .square()
            .mean()
            .into_scalar::<f32>(),
        (predicted.low_mid().tensor().clone() - tensors.target_physical.low_mid().tensor().clone())
            .square()
            .mean()
            .into_scalar::<f32>(),
        (predicted.high_mid().tensor().clone()
            - tensors.target_physical.high_mid().tensor().clone())
        .square()
        .mean()
        .into_scalar::<f32>(),
        (predicted.high().tensor().clone() - tensors.target_physical.high().tensor().clone())
            .square()
            .mean()
            .into_scalar::<f32>(),
    ];
    let scales_squared = [
        normalization.band(HaarBand::Low).scale().powi(2),
        normalization.band(HaarBand::LowMid).scale().powi(2),
        normalization.band(HaarBand::HighMid).scale().powi(2),
        normalization.band(HaarBand::High).scale().powi(2),
    ];
    assert!(scales_squared.windows(2).any(|pair| pair[0] != pair[1]));
    let expected = normalized_mse
        .into_iter()
        .zip(scales_squared)
        .map(|(mse, scale)| f64::from(mse) * scale)
        .sum::<f64>()
        / scales_squared.into_iter().sum::<f64>();
    let before = weights(&trainer);

    let metrics = trainer.train_step(&batch).unwrap();

    assert_ne!(before, weights(&trainer));
    assert!((f64::from(metrics.loss()) - expected).abs() <= 1e-6);
    assert_eq!(
        metrics
            .scalars()
            .get(HAAR_MACRO_PRIOR_DIRECT_PHYSICAL_HAAR_MSE_LOSS),
        Some(&f64::from(metrics.loss()))
    );
    for name in [
        HAAR_MACRO_PRIOR_PHYSICAL_BAND_MSE,
        *DECODED_BAND_MSE_METRICS.first().unwrap(),
        *DECODED_BAND_MSE_METRICS.last().unwrap(),
    ] {
        assert!(
            metrics
                .scalars()
                .get(name)
                .is_some_and(|value| value.is_finite())
        );
    }
    assert!(
        !metrics
            .scalars()
            .contains_key(HAAR_MACRO_PRIOR_LOCATION_MSE_LOSS)
    );
    assert!(
        !metrics
            .scalars()
            .contains_key(HAAR_MACRO_PRIOR_CODE_MSE_DIAGNOSTIC)
    );
    assert_eq!(
        trainer.objective(),
        HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
    );
    assert_eq!(trainer.prior().config(), config);
}

#[test]
fn direct_physical_objective_rejects_another_normalization_artifact() {
    let (_, _, context, _) = frozen_prior_example(3_072, 186);
    let bands = HaarBands::new(
        8,
        [
            vec![0.0, 10.0],
            vec![0.0, 20.0],
            vec![0.0, 30.0],
            vec![0.0, 40.0],
        ],
    )
    .unwrap();
    let mut fitter = HaarNormalizationFitter::new(2).unwrap();
    fitter.push(&bands).unwrap();
    let other = fitter.finish().unwrap();

    let error = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1(),
            HaarMacroPriorTrainerObjective::DirectPhysicalHaarMse(Box::new(other)),
        )
        .err()
        .expect("another normalization artifact must be rejected");

    assert!(error.to_string().contains("does not match"));
}

#[test]
fn factorized_physical_trainer_optimizes_only_the_composed_token() {
    let (attention_batch, source, context, decoder) = frozen_prior_example(3_072, 188);
    let batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    let normalization = decoder.normalization().clone();
    let objective = FactorizedPhysicalHaarObjective::new(normalization).unwrap();
    let config = HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1();
    let mut trainer = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            config,
            HaarMacroPriorTrainerObjective::FactorizedPhysicalHaarMse(Box::new(objective)),
        )
        .unwrap();
    trainer
        .validate_batches(std::slice::from_ref(&batch))
        .unwrap();
    let before = weights(&trainer);

    let metrics = trainer.train_step(&batch).unwrap();

    assert_ne!(before, weights(&trainer));
    assert!(metrics.loss().is_finite());
    assert_eq!(
        metrics
            .scalars()
            .get(HAAR_MACRO_PRIOR_FACTORIZED_PHYSICAL_HAAR_MSE_LOSS),
        Some(&f64::from(metrics.loss()))
    );
    for name in FACTORIZED_GAIN_MSE_METRICS
        .into_iter()
        .chain(FACTORIZED_SHAPE_COSINE_METRICS)
    {
        assert!(
            metrics
                .scalars()
                .get(name)
                .is_some_and(|value| value.is_finite())
        );
    }
    assert!(
        !metrics
            .scalars()
            .contains_key(HAAR_MACRO_PRIOR_DIRECT_PHYSICAL_HAAR_MSE_LOSS)
    );
    assert!(
        !metrics
            .scalars()
            .contains_key(HAAR_MACRO_PRIOR_CODE_MSE_DIAGNOSTIC)
    );
    assert_eq!(
        trainer.objective(),
        HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1
    );
    assert_eq!(trainer.prior().config(), config);
}

#[test]
fn stochastic_energy_trainer_is_seeded_transactional_and_reports_repulsion() {
    let (attention_batch, source, context, decoder) = frozen_prior_example(3_072, 199);
    let batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    let normalization = decoder.normalization().clone();
    let config = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1();
    let innovation_seed = HaarMacroInnovationSeed::new(211);
    let device = context.device();
    device.seed(223);
    let mut first = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            config,
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(Box::new(
                PhysicalHaarEnergyScoreObjective::new(normalization.clone(), innovation_seed),
            )),
        )
        .unwrap();
    first
        .validate_batches(std::slice::from_ref(&batch))
        .unwrap();

    let mut invalid = batch.clone();
    let HaarMacroPriorStorage::Compact(compact) = &mut invalid.storage else {
        panic!("single-target batch retained shared storage");
    };
    compact.target_physical[HaarBand::Low.index()][0] =
        config.stochastic_physical_support().unwrap().limit();
    let initial = weights(&first);
    let initial_optimizer = optimizer_state(&first);
    let HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(objective) = &first.objective
    else {
        panic!("trainer lost its stochastic objective capability");
    };
    let mut expected_innovation = objective.innovation.clone();
    assert!(first.train_step(&invalid).is_err());
    assert_eq!(initial, weights(&first));
    assert_eq!(initial_optimizer, optimizer_state(&first));
    let HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(objective) = &first.objective
    else {
        panic!("trainer lost its stochastic objective capability");
    };
    let mut actual_innovation = objective.innovation.clone();
    let expected_pair = expected_innovation.draw_pair(batch.channels()).unwrap();
    let actual_pair = actual_innovation.draw_pair(batch.channels()).unwrap();
    assert_eq!(expected_pair.0, actual_pair.0);
    assert_eq!(expected_pair.1, actual_pair.1);

    let initial = weights(&first);
    let initial_optimizer = optimizer_state(&first);
    let HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(objective) = &first.objective
    else {
        panic!("trainer lost its stochastic objective capability");
    };
    let mut expected_innovation = objective.innovation.clone();
    let error = first
        .train_step_with_transaction_hooks(
            &batch,
            |_, _, _, _| {
                Err(Error::validation(
                    "injected stochastic-forward readback failure",
                ))
            },
            |_| Ok(()),
            validate_staged_training_state,
        )
        .unwrap_err();
    assert!(
        error
            .to_string()
            .contains("stochastic-forward readback failure")
    );
    assert_eq!(initial, weights(&first));
    assert_eq!(initial_optimizer, optimizer_state(&first));
    let HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(objective) = &first.objective
    else {
        panic!("trainer lost its stochastic objective capability");
    };
    let mut actual_innovation = objective.innovation.clone();
    let expected_pair = expected_innovation.draw_pair(batch.channels()).unwrap();
    let actual_pair = actual_innovation.draw_pair(batch.channels()).unwrap();
    assert_eq!(expected_pair.0, actual_pair.0);
    assert_eq!(expected_pair.1, actual_pair.1);

    let initial = weights(&first);
    let initial_optimizer = optimizer_state(&first);
    let HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(objective) = &first.objective
    else {
        panic!("trainer lost its stochastic objective capability");
    };
    let mut expected_innovation = objective.innovation.clone();
    let error = first
        .train_step_with_synchronizer(&batch, |_| {
            Err(Error::validation("injected post-update sync failure"))
        })
        .unwrap_err();
    assert!(error.to_string().contains("post-update sync failure"));
    assert_eq!(initial, weights(&first));
    assert_eq!(initial_optimizer, optimizer_state(&first));
    let HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(objective) = &first.objective
    else {
        panic!("trainer lost its stochastic objective capability");
    };
    let mut actual_innovation = objective.innovation.clone();
    let expected_pair = expected_innovation.draw_pair(batch.channels()).unwrap();
    let actual_pair = actual_innovation.draw_pair(batch.channels()).unwrap();
    assert_eq!(expected_pair.0, actual_pair.0);
    assert_eq!(expected_pair.1, actual_pair.1);

    let initial = weights(&first);
    let initial_optimizer = optimizer_state(&first);
    let HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(objective) = &first.objective
    else {
        panic!("trainer lost its stochastic objective capability");
    };
    let mut expected_innovation = objective.innovation.clone();
    let error = first
        .train_step_with_transaction_guards(
            &batch,
            |_| Ok(()),
            |_, _| Err(Error::validation("injected staged readback failure")),
        )
        .unwrap_err();
    assert!(error.to_string().contains("staged readback failure"));
    assert_eq!(initial, weights(&first));
    assert_eq!(initial_optimizer, optimizer_state(&first));
    let HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(objective) = &first.objective
    else {
        panic!("trainer lost its stochastic objective capability");
    };
    let mut actual_innovation = objective.innovation.clone();
    let expected_pair = expected_innovation.draw_pair(batch.channels()).unwrap();
    let actual_pair = actual_innovation.draw_pair(batch.channels()).unwrap();
    assert_eq!(expected_pair.0, actual_pair.0);
    assert_eq!(expected_pair.1, actual_pair.1);

    let first_metrics = first.train_step(&batch).unwrap();

    assert_ne!(initial, weights(&first));
    assert_eq!(
        first_metrics
            .scalars()
            .get(HAAR_MACRO_PRIOR_PHYSICAL_HAAR_ENERGY_SCORE_LOSS),
        Some(&f64::from(first_metrics.loss()))
    );
    let target_distance = first_metrics
        .scalars()
        .get(HAAR_MACRO_PRIOR_PHYSICAL_HAAR_TARGET_DISTANCE)
        .copied()
        .unwrap();
    let repulsive_distance = first_metrics
        .scalars()
        .get(HAAR_MACRO_PRIOR_PHYSICAL_HAAR_REPULSIVE_DISTANCE)
        .copied()
        .unwrap();
    let ratio = first_metrics
        .scalars()
        .get(HAAR_MACRO_PRIOR_PHYSICAL_HAAR_REPULSION_TO_TARGET_RATIO)
        .copied()
        .unwrap();
    assert!(target_distance.is_finite() && target_distance > 0.0);
    assert!(repulsive_distance.is_finite() && repulsive_distance > 0.0);
    assert!(ratio.is_finite() && ratio > 0.0 && ratio <= 1.001);
    assert_eq!(
        first.objective(),
        HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1
    );
    let HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(objective) = &first.objective
    else {
        panic!("trainer lost its stochastic objective capability");
    };
    assert_eq!(objective.draw_policy(), HAAR_MACRO_INNOVATION_DRAW_POLICY);
}

#[test]
fn overflowing_staged_update_discards_model_optimizer_and_innovation() {
    let (_, _, context, decoder) = frozen_prior_example(3_072, 231);
    let normalization = decoder.normalization().clone();
    let mut trainer = HaarMacroPriorTrainerConfig::new(f64::from(f32::MAX))
        .init(
            context,
            HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1(),
            HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(Box::new(
                PhysicalHaarEnergyScoreObjective::new(
                    normalization,
                    HaarMacroInnovationSeed::new(233),
                ),
            )),
        )
        .unwrap();

    for attempt in 0..2 {
        let initial_weights = weights(&trainer);
        let initial_optimizer = optimizer_state(&trainer);
        let HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(objective) = &trainer.objective
        else {
            panic!("trainer lost its stochastic objective capability");
        };
        let mut expected_innovation = objective.innovation.clone();
        let mut staged_innovation = objective.innovation.clone();
        staged_innovation.draw_pair(1).unwrap();
        let mut staged_prior = trainer.prior.clone();
        let mut staged_optimizer = trainer.optimizer.clone();
        let gradients = first_unit_gradient(staged_prior.get());
        staged_prior.step(|prior| staged_optimizer.step(f64::from(f32::MAX), prior, gradients));

        match trainer.commit_stochastic_transaction(
            staged_prior,
            staged_optimizer,
            staged_innovation,
            TrainStepMetrics::new(0.0).unwrap(),
            |_| Ok(()),
            validate_staged_training_state,
        ) {
            Ok(_) => continue,
            Err(error) => {
                assert_eq!(attempt, 1, "the first maximum-rate Adam update is finite");
                assert!(
                    error.to_string().contains("non-finite"),
                    "unexpected staged update error: {error}"
                );
                assert_eq!(initial_weights, weights(&trainer));
                assert_eq!(initial_optimizer, optimizer_state(&trainer));
                let HaarMacroPriorTrainerObjective::PhysicalHaarEnergyScore(objective) =
                    &trainer.objective
                else {
                    panic!("trainer lost its stochastic objective capability");
                };
                let mut actual_innovation = objective.innovation.clone();
                let expected_pair = expected_innovation.draw_pair(1).unwrap();
                let actual_pair = actual_innovation.draw_pair(1).unwrap();
                assert_eq!(expected_pair.0, actual_pair.0);
                assert_eq!(expected_pair.1, actual_pair.1);
                return;
            }
        }
    }
    panic!("the second maximum-rate Adam update did not overflow");
}

#[test]
fn factorized_objective_rejects_another_normalization_artifact() {
    let (_, _, context, _) = frozen_prior_example(3_072, 190);
    let bands = HaarBands::new(
        8,
        [
            vec![0.0, 10.0],
            vec![0.0, 20.0],
            vec![0.0, 30.0],
            vec![0.0, 40.0],
        ],
    )
    .unwrap();
    let mut fitter = HaarNormalizationFitter::new(2).unwrap();
    fitter.push(&bands).unwrap();
    let objective = FactorizedPhysicalHaarObjective::new(fitter.finish().unwrap()).unwrap();

    let error = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1(),
            HaarMacroPriorTrainerObjective::FactorizedPhysicalHaarMse(Box::new(objective)),
        )
        .err()
        .expect("another normalization artifact must be rejected");

    assert!(error.to_string().contains("does not match"));
}

#[test]
fn decoded_physical_trainer_reports_alignment_and_code_diagnostics() {
    let (attention_batch, source, context, decoder) = frozen_prior_example(3_072, 183);
    let batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    let config = HaarMacroPriorConfig::deterministic_location_mlp_256_v1();
    let mut trainer = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            config,
            HaarMacroPriorTrainerObjective::DecodedPhysicalMse(Box::new(decoder)),
        )
        .unwrap();

    let metrics = trainer.train_step(&batch).unwrap();

    assert!(metrics.loss().is_finite());
    assert_eq!(
        metrics
            .scalars()
            .get(HAAR_MACRO_PRIOR_DECODED_PHYSICAL_MSE_LOSS),
        Some(&f64::from(metrics.loss()))
    );
    for name in [
        HAAR_MACRO_PRIOR_PHYSICAL_BAND_MSE,
        HAAR_MACRO_PRIOR_CODE_MSE_DIAGNOSTIC,
        *DECODED_BAND_MSE_METRICS.first().unwrap(),
        *DECODED_BAND_MSE_METRICS.last().unwrap(),
    ] {
        assert!(
            metrics
                .scalars()
                .get(name)
                .is_some_and(|value| value.is_finite())
        );
    }
    assert_eq!(
        trainer.objective(),
        HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
    );
}

#[test]
fn deployed_one_step_trainer_uses_a_distinct_persisted_objective() {
    let (attention_batch, source, context, decoder) =
        frozen_prior_example_with_correction(3_072, 184, true);
    let batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    let device = decoder.device().clone();
    let tensors = batch.tensors(&device).unwrap();
    let prefix = tensors.prefix;
    let target = tensors.target_codes;
    let raw_target = decoder
        .decode_token_with_prefix(&prefix, target.clone())
        .unwrap();
    let corrected_target = context.correct_target_one_step(prefix, target).unwrap();
    let corrected_target = decoder.decode_corrected_step(corrected_target).unwrap();
    let correction_effect = [
        (raw_target.low().tensor(), corrected_target.low().tensor()),
        (
            raw_target.low_mid().tensor(),
            corrected_target.low_mid().tensor(),
        ),
        (
            raw_target.high_mid().tensor(),
            corrected_target.high_mid().tensor(),
        ),
        (raw_target.high().tensor(), corrected_target.high().tensor()),
    ]
    .into_iter()
    .map(|(raw, corrected)| {
        (raw.clone() - corrected.clone())
            .abs()
            .max()
            .into_scalar::<f32>()
    })
    .fold(0.0_f32, f32::max);
    assert!(correction_effect > 1e-6);

    let config = HaarMacroPriorConfig::deterministic_location_mlp_256_v1();
    device.seed(211);
    let mut trainer = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            config,
            HaarMacroPriorTrainerObjective::DeployedOneStepPhysicalMse(Box::new(decoder)),
        )
        .unwrap();
    let deployed_before = weights(&trainer);
    let (expected_deployed_loss, raw_loss) = {
        let HaarMacroPriorTrainerObjective::DeployedOneStepPhysicalMse(decoder) =
            &trainer.objective
        else {
            panic!("trainer lost its deployed objective capability");
        };
        let tensors = batch.tensors(&device).unwrap();
        let prefix = tensors.prefix;
        let target = tensors.target_codes;
        let prediction = trainer
            .prior
            .get()
            .prediction(trainer.context.observe_prefix(prefix.clone()).unwrap())
            .unwrap();
        let code_mse = prediction.location_mean_squared_error(&target).unwrap();
        let predicted = trainer
            .context
            .correct_prediction_one_step(prefix.clone(), prediction.mean().unwrap())
            .unwrap();
        let predicted = decoder.decode_corrected_step(predicted).unwrap();
        let corrected_target = trainer
            .context
            .correct_target_one_step(prefix.clone(), target.clone())
            .unwrap();
        let corrected_target = decoder.decode_corrected_step(corrected_target).unwrap();
        let deployed = decoded_physical_loss(
            predicted,
            corrected_target,
            decoder.normalization(),
            code_mse,
            HAAR_MACRO_PRIOR_DEPLOYED_ONE_STEP_PHYSICAL_MSE_LOSS,
        )
        .unwrap()
        .total
        .into_scalar::<f32>();

        let prediction = trainer
            .prior
            .get()
            .prediction(trainer.context.observe_prefix(prefix.clone()).unwrap())
            .unwrap();
        let code_mse = prediction.location_mean_squared_error(&target).unwrap();
        let predicted = decoder
            .decode_token_with_prefix(&prefix, prediction.mean().unwrap().into_codes())
            .unwrap();
        let target = decoder.decode_token_with_prefix(&prefix, target).unwrap();
        let raw = decoded_physical_loss(
            predicted,
            target,
            decoder.normalization(),
            code_mse,
            HAAR_MACRO_PRIOR_DECODED_PHYSICAL_MSE_LOSS,
        )
        .unwrap()
        .total
        .into_scalar::<f32>();
        (deployed, raw)
    };

    let metrics = trainer.train_step(&batch).unwrap();
    let deployed_after = weights(&trainer);

    assert_ne!(deployed_before, deployed_after);
    assert!((expected_deployed_loss - metrics.loss()).abs() <= 1e-6);
    assert!((expected_deployed_loss - raw_loss).abs() > 1e-6);
    assert!(metrics.loss().is_finite());
    assert_eq!(
        metrics
            .scalars()
            .get(HAAR_MACRO_PRIOR_DEPLOYED_ONE_STEP_PHYSICAL_MSE_LOSS),
        Some(&f64::from(metrics.loss()))
    );
    assert!(
        !metrics
            .scalars()
            .contains_key(HAAR_MACRO_PRIOR_DECODED_PHYSICAL_MSE_LOSS)
    );
    assert_eq!(
        trainer.objective(),
        HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
    );
}

#[test]
fn decoded_objective_rejects_a_decoder_from_another_teacher() {
    let (_, _, context, _) = frozen_prior_example(3_072, 185);
    let corpus = corpus(3_072);
    let (_, other_teacher) = published_teacher(corpus.normalization().clone(), 187);
    let error = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            HaarMacroPriorConfig::deterministic_location_mlp_256_v1(),
            HaarMacroPriorTrainerObjective::DecodedPhysicalMse(Box::new(
                other_teacher.into_decoder(),
            )),
        )
        .err()
        .expect("a different teacher decoder must be rejected");
    assert!(error.to_string().contains("does not match"));
}

#[test]
fn decoded_objective_rejects_the_same_teacher_on_another_device() {
    let (_, _, context, decoder) = frozen_prior_example(3_072, 189);
    let device = context.device();
    for other in [
        Device::wgpu(DeviceKind::DefaultDevice),
        device.clone().inner(),
        device.clone().gradient_checkpointing(),
    ] {
        let error = validate_decoded_objective_capability(
            context.teacher_source_identity(),
            context.normalization(),
            &device,
            decoder.source_identity(),
            decoder.normalization().fingerprint(),
            &other,
        )
        .unwrap_err();
        assert!(error.to_string().contains("share one device"));
    }
}

#[test]
fn trainer_rejects_a_batch_from_another_exact_attention_checkpoint() {
    let corpus = corpus(3_072);
    let (attention_source, teacher) = published_teacher(corpus.normalization().clone(), 181);
    let attention_batch =
        freeze_haar_macro_attention_batch(&teacher, &corpus.batches()[0]).unwrap();
    let decoder = teacher.into_decoder();
    let device = decoder.device().clone();
    let first_dir = tempfile::tempdir().unwrap();
    let second_dir = tempfile::tempdir().unwrap();

    device.seed(191);
    let first = decoder
        .init_attention(HaarMacroAttentionConfig::default())
        .unwrap();
    let first_meta = HaarMacroAttentionCheckpointMeta::save_attention(
        first_dir.path(),
        &first,
        attention_source.clone(),
        "first-attention",
        1,
        recipe('c'),
    )
    .unwrap();
    device.seed(193);
    let second = decoder
        .init_attention(HaarMacroAttentionConfig::default())
        .unwrap();
    let second_meta = HaarMacroAttentionCheckpointMeta::save_attention(
        second_dir.path(),
        &second,
        attention_source,
        "second-attention",
        1,
        recipe('c'),
    )
    .unwrap();
    let first_source = HaarMacroPriorSource::new(first_meta).unwrap();
    let second_source = HaarMacroPriorSource::new(second_meta).unwrap();
    let batch = freeze_haar_macro_prior_batch(
        &attention_batch,
        &first_source,
        HaarMacroPriorPrefixTokens::new(2).unwrap(),
    )
    .unwrap();
    let context = second_source
        .load_context(second_dir.path(), &device)
        .unwrap();
    let mut trainer = HaarMacroPriorTrainerConfig::new(1e-3)
        .init(
            context,
            HaarMacroPriorConfig::gaussian_64_v1(),
            HaarMacroPriorTrainerObjective::GaussianNll,
        )
        .unwrap();

    let preflight_error = trainer
        .validate_batches(std::slice::from_ref(&batch))
        .unwrap_err();
    assert!(
        preflight_error
            .to_string()
            .contains("different attention checkpoint")
    );
    let error = trainer.train_step(&batch).unwrap_err();
    assert!(error.to_string().contains("different attention checkpoint"));
}
