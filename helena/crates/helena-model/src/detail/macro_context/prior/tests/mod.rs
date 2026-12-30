use burn::module::Param;
use burn::tensor::DType;
use helena::Fingerprint;
use helena_dsp::{HAAR_BANDS, HaarBand, HaarBands, HaarNormalizationFitter};

use super::*;
use crate::detail::{HaarDetailProbeConfig, HaarMacroAttentionSourceIdentity, OwnedBandTensor};

fn source_identity(seed: &str) -> HaarMacroAttentionSourceIdentity {
    HaarMacroAttentionSourceIdentity(Fingerprint::of(seed).unwrap())
}

fn normalization_artifact() -> HaarNormalization {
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

fn normalization() -> helena_dsp::HaarNormalizationFingerprint {
    normalization_artifact().fingerprint()
}

fn codes(
    frames: usize,
    source: HaarMacroAttentionSourceIdentity,
    prior_source: &str,
) -> (HaarMacroPriorContext, BandCodeSet) {
    codes_with_batch(1, frames, source, prior_source)
}

fn codes_with_batch(
    batch: usize,
    frames: usize,
    source: HaarMacroAttentionSourceIdentity,
    prior_source: &str,
) -> (HaarMacroPriorContext, BandCodeSet) {
    let device = crate::cpu_device();
    let config = HaarDetailProbeConfig::four_channel_v1();
    let tensor = |phase: f32| {
        let values = (0..batch * 4 * frames)
            .map(|index| (index as f32 * 0.071 + phase).sin())
            .collect::<Vec<_>>();
        Tensor::from_data(TensorData::new(values, [batch, 4, frames]), &device)
    };
    let attention = super::super::HaarMacroAttentionConfig::default()
        .try_init(normalization(), source, &device)
        .unwrap();
    let codes = BandCodeSet::new(
        config,
        frames * config.block_samples(),
        normalization(),
        tensor(0.1),
        tensor(0.3),
        tensor(0.5),
        tensor(0.7),
    )
    .unwrap();
    (
        HaarMacroPriorContext::from_identity(
            attention,
            normalization_artifact(),
            HaarMacroPriorSourceIdentity(Fingerprint::of(prior_source).unwrap()),
        ),
        codes,
    )
}

fn physical(batch: usize, frames: usize) -> BandSignalSet {
    let device = crate::cpu_device();
    let tensor = |phase: f32| {
        let values = (0..batch * frames)
            .map(|index| (index as f32 * 0.031 + phase).sin())
            .collect::<Vec<_>>();
        Tensor::from_data(TensorData::new(values, [batch, 1, frames]), &device)
    };
    BandSignalSet::new(
        frames * helena_dsp::HAAR_DECIMATION,
        normalization(),
        OwnedBandTensor::new(tensor(0.1)),
        OwnedBandTensor::new(tensor(0.3)),
        OwnedBandTensor::new(tensor(0.5)),
        OwnedBandTensor::new(tensor(0.7)),
    )
    .unwrap()
}

#[test]
fn macro_prior_loss_rejects_mixed_autodiff_or_dtype_before_arithmetic() {
    let (_, target) = codes(64, source_identity("source"), "attention checkpoint");
    let (output, packed) = unpack_codes(target.clone());
    let plain = crate::cpu_device();
    for (device, dtype) in [(plain.clone().autodiff(), DType::F32), (plain, DType::F64)] {
        let prediction = HaarMacroPriorPrediction {
            location: Tensor::zeros(packed.dims(), (&device, dtype)),
            diagonal_scale: None,
            output,
            source_identity: HaarMacroPriorSourceIdentity(Fingerprint::of("checkpoint").unwrap()),
        };
        assert!(prediction.location_mean_squared_error(&target).is_err());
        assert!(prediction.diagnose(target.clone(), None).is_err());
    }
}

#[test]
fn config_and_noise_are_closed_boundaries() {
    let config = HaarMacroPriorConfig::default();
    assert_eq!(config, HaarMacroPriorConfig::gaussian_64_v1());
    assert_eq!(
        serde_json::to_string(&config).unwrap(),
        r#"{"topology":"gaussian64_v1"}"#
    );
    assert!(HaarMacroNoise::zeros(0).is_err());
    assert!(HaarMacroNoise::zeros(MAX_HAAR_MACRO_PRIOR_LANES + 1).is_err());
    assert!(HaarMacroNoise::zeros(usize::MAX / 4 / 1_024 + 1).is_err());
    assert!(HaarMacroNoise::new(1, vec![f32::NAN; 1_024]).is_err());
    assert!(HaarMacroNoise::new(1, vec![4.1; 1_024]).is_err());
    assert!(HaarMacroNoise::zeros(1).is_ok());
    assert!(HaarMacroInnovation::zeros(0).is_err());
    assert!(HaarMacroInnovation::zeros(MAX_HAAR_MACRO_PRIOR_LANES + 1).is_err());
    assert!(HaarMacroInnovation::new(1, vec![0.0; 63]).is_err());
    assert!(HaarMacroInnovation::new(1, vec![f32::INFINITY; 64]).is_err());
    assert!(HaarMacroInnovation::new(1, vec![-4.1; 64]).is_err());
    assert_eq!(HaarMacroInnovation::values_per_batch(), MODEL_CHANNELS);
    assert!(HaarMacroInnovation::zeros(1).is_ok());
}

#[test]
fn context_requires_room_for_exactly_one_future_token() {
    let source = source_identity("source");
    let (context, partial) = codes(65, source, "attention checkpoint");
    assert!(context.observe_prefix(partial).is_err());
    let (_, full) = codes(64 * 1_024, source, "attention checkpoint");
    assert!(context.observe_prefix(full).is_err());
}

#[test]
fn context_rejects_oversized_batch_before_attention() {
    let source = source_identity("source");
    let (context, _) = codes(64, source, "attention checkpoint");
    let (_, oversized) = codes_with_batch(
        MAX_HAAR_MACRO_PRIOR_LANES + 1,
        64,
        source,
        "attention checkpoint",
    );
    let error = match context.observe_prefix(oversized) {
        Ok(_) => panic!("oversized prefix batch was accepted"),
        Err(error) => error,
    };
    assert!(error.to_string().contains("prefix batch"));
}

#[test]
fn physical_macro_slices_preserve_token_identity() {
    let source = source_identity("source");
    let (context, _) = codes(64, source, "attention checkpoint");
    let bands = physical(2, 4 * 256);

    let prefix = context.physical_prefix(bands.clone(), 3).unwrap();
    assert_eq!(prefix.batch(), 2);
    assert_eq!(prefix.frames(), 3 * 256);
    assert_eq!(prefix.original_len(), 3 * 1_024);
    assert_eq!(prefix.normalization(), normalization());

    let token = context.next_physical_token(bands.clone(), 3).unwrap();
    assert_eq!(token.batch(), 2);
    assert_eq!(token.frames(), 256);
    assert_eq!(token.original_len(), 1_024);
    assert!(context.next_physical_token(bands, 4).is_err());
}

#[test]
fn combined_attention_work_is_bounded() {
    assert!(validate_prior_attention_extent(1, 1_023, 4).is_ok());
    assert!(validate_prior_attention_extent(64, 255, 4).is_ok());
    let error = validate_prior_attention_extent(64, 256, 4).unwrap_err();
    assert!(error.to_string().contains("score evaluations"));
}

#[test]
fn aggregate_rollout_work_is_bounded_before_generation() {
    let source = source_identity("source");
    let (context, _) = codes(64, source, "attention checkpoint");
    let observed = (160..192)
        .map(|tokens| rollout_prefix_attention_scores(2, tokens, 4).unwrap())
        .sum::<usize>()
        * 4;
    let corrected = full_attention_scores(2, 192, 4).unwrap() * 5;
    assert_eq!(observed + corrected, 17_377_792);
    assert!(context.validate_rollout_extent(2, 160, 32, 4, 5).is_ok());
    let error = context
        .validate_rollout_extent(2, 1, 1_023, 9, 10)
        .unwrap_err();
    assert!(error.to_string().contains("aggregate bound"));
}

#[test]
fn aggregate_bound_does_not_charge_observation_only_passes_as_corrections() {
    let source = source_identity("source");
    let (context, _) = codes(64, source, "attention checkpoint");

    assert!(context.validate_rollout_extent(1, 968, 6, 2, 2).is_ok());
    assert!(context.validate_rollout_extent(1, 968, 6, 2, 3).is_err());
}

#[test]
fn aggregate_bound_rejects_independent_controls_near_the_context_limit() {
    let source = source_identity("source");
    let (context, _) = codes(64, source, "attention checkpoint");

    assert!(context.validate_rollout_extent(2, 914, 2, 2, 3).is_ok());
    assert!(context.validate_rollout_extent(2, 914, 2, 2, 5).is_err());
}

#[test]
fn physical_feedback_declares_and_preflights_aggregate_work() {
    assert!(HaarMacroPhysicalFeedbackTokens::new(0).is_err());
    assert!(HaarMacroPhysicalFeedbackTokens::new(1_024).is_err());
    assert_eq!(HaarMacroPhysicalFeedbackTokens::new(32).unwrap().get(), 32);
    assert!(validate_physical_feedback_extent(2, 160, 32, 1_024, 4).is_ok());

    let attention = validate_physical_feedback_extent(64, 1, 99, 1_024, 4).unwrap_err();
    assert!(attention.to_string().contains("attention-score"));
    let reencoding = validate_physical_feedback_extent(64, 1, 255, 1_024, 4).unwrap_err();
    assert!(reencoding.to_string().contains("physical values"));
    let context = validate_physical_feedback_extent(1, 1_000, 25, 1_024, 4).unwrap_err();
    assert!(context.to_string().contains("exceeds its context"));
}

#[test]
fn stochastic_physical_evaluation_preflights_all_seeded_paths() {
    let source = source_identity("source");
    let (context, _) = codes(2, source, "attention checkpoint");
    let budget = HaarMacroPhysicalFeedbackTokens::new(32).unwrap();

    assert!(
        context
            .validate_stochastic_physical_evaluation_extent(2, 160, budget, 8)
            .is_ok()
    );
    assert!(
        context
            .validate_stochastic_physical_evaluation_extent(2, 160, budget, 0)
            .is_err()
    );
    let error = context
        .validate_stochastic_physical_evaluation_extent(64, 160, budget, 8)
        .unwrap_err();
    assert!(error.to_string().contains("aggregate bound"));
}

#[test]
fn physical_feedback_rejects_device_drift_before_tensor_execution() {
    let plain = crate::cpu_device();
    let ad = plain.clone().autodiff();
    let teacher_source = source_identity("teacher");
    let prior_source = HaarMacroPriorSourceIdentity(Fingerprint::of("prior").unwrap());
    let teacher_error = validate_feedback_teacher(
        teacher_source,
        normalization(),
        &plain,
        teacher_source,
        normalization(),
        &ad,
    )
    .unwrap_err();
    assert!(teacher_error.to_string().contains("share one device"));

    let prior_error = validate_feedback_advance(
        prior_source,
        prior_source,
        teacher_source,
        normalization(),
        &plain,
        teacher_source,
        normalization(),
        &plain,
        prior_source,
        &ad,
    )
    .unwrap_err();
    assert!(prior_error.to_string().contains("context and device"));
}

#[test]
fn deployed_one_step_preflights_both_correction_branches() {
    let source = source_identity("source");
    let (context, _) = codes(64, source, "attention checkpoint");

    assert!(context.validate_deployed_one_step_extent(2, 1_023).is_ok());
    let error = context
        .validate_deployed_one_step_extent(4, 1_023)
        .unwrap_err();
    assert!(error.to_string().contains("aggregate bound"));
    assert!(validate_one_step_correction_extent(2, 1_023, 1_024, 4).is_ok());
    assert!(validate_one_step_correction_extent(4, 1_023, 1_024, 4).is_err());
}

#[test]
fn explicit_zero_noise_is_exactly_the_distribution_mean() {
    let source = source_identity("source");
    let (context, prefix) = codes(128, source, "attention checkpoint");
    let prior = context.init_prior(HaarMacroPriorConfig::default()).unwrap();
    let first = prior
        .prediction(context.observe_prefix(prefix.clone()).unwrap())
        .unwrap()
        .mean()
        .unwrap()
        .into_codes();
    let second = prior
        .prediction(context.observe_prefix(prefix).unwrap())
        .unwrap()
        .sample(&HaarMacroNoise::zeros(1).unwrap())
        .unwrap()
        .into_codes();
    assert_eq!(
        (first.low.into_tensor() - second.low.into_tensor())
            .abs()
            .max()
            .into_scalar::<f32>(),
        0.0
    );
}

#[test]
fn next_token_is_exactly_one_complete_token_after_the_prefix() {
    let source = source_identity("source");
    let (context, full) = codes(192, source, "attention checkpoint");
    let target = context.next_token(full.clone(), 2).unwrap();
    assert_eq!(target.frames(), 64);
    assert_eq!(target.original_len(), 1_024);
    assert!(context.next_token(full, 3).is_err());
}

#[test]
fn diagnostics_keep_mean_prediction_and_calibration_distinct() {
    let source = source_identity("source");
    let (context, full) = codes(128, source, "attention checkpoint");
    let prefix = context.causal_prefix(full.clone(), 1).unwrap();
    let target = context.next_token(full, 1).unwrap();
    let prior = context.init_prior(HaarMacroPriorConfig::default()).unwrap();
    let (_, diagnostics) = prior
        .prediction(context.observe_prefix(prefix).unwrap())
        .unwrap()
        .diagnose(target, Some(&HaarMacroNoise::zeros(1).unwrap()))
        .unwrap();

    assert_eq!(
        diagnostics.location_rms_error(),
        diagnostics.prediction_rms_error()
    );
    let calibration = diagnostics.calibration().unwrap();
    assert!(calibration.negative_log_likelihood().is_finite());
    assert!(calibration.standardized_location_rms_error().is_finite());
    assert!(calibration.minimum_scale() > 0.0);
    assert!(calibration.minimum_scale() <= calibration.mean_scale());
    assert!(calibration.mean_scale() <= calibration.maximum_scale());
}

#[test]
fn deterministic_location_has_no_sampling_or_calibration_state() {
    let source = source_identity("source");
    let (context, full) = codes(128, source, "attention checkpoint");
    let prefix = context.causal_prefix(full.clone(), 1).unwrap();
    let target = context.next_token(full, 1).unwrap();
    let config = HaarMacroPriorConfig::deterministic_location_64_v1();
    assert!(!config.supports_sampling());
    let prior = context.init_prior(config).unwrap();
    let prediction = prior
        .prediction(context.observe_prefix(prefix).unwrap())
        .unwrap();
    let (_, diagnostics) = prediction.diagnose(target, None).unwrap();

    assert!(diagnostics.location_rms_error().is_finite());
    assert_eq!(
        diagnostics.location_rms_error(),
        diagnostics.prediction_rms_error()
    );
    assert_eq!(diagnostics.calibration(), None);

    let (context, full) = codes(128, source, "attention checkpoint");
    let prefix = context.causal_prefix(full, 1).unwrap();
    let result = context
        .init_prior(config)
        .unwrap()
        .prediction(context.observe_prefix(prefix).unwrap())
        .unwrap()
        .sample(&HaarMacroNoise::zeros(1).unwrap());
    let error = match result {
        Ok(_) => panic!("deterministic prior sampled"),
        Err(error) => error,
    };
    assert!(error.to_string().contains("cannot sample"));
}

#[test]
fn nonlinear_deterministic_location_owns_only_its_mlp_projection() {
    let source = source_identity("source");
    let (context, full) = codes(128, source, "attention checkpoint");
    let prefix = context.causal_prefix(full, 1).unwrap();
    let config = HaarMacroPriorConfig::deterministic_location_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();

    assert!(!config.supports_sampling());
    assert!(prior.location_mlp.is_some());
    assert!(
        context
            .init_prior(HaarMacroPriorConfig::deterministic_location_64_v1())
            .unwrap()
            .location_mlp
            .is_none()
    );
    let predicted = prior
        .prediction(context.observe_prefix(prefix).unwrap())
        .unwrap()
        .mean()
        .unwrap()
        .into_codes();
    assert_eq!(predicted.frames(), CODE_FRAMES_PER_TOKEN);
}

#[test]
fn physical_topology_emits_only_typed_complete_physical_tokens() {
    let source = source_identity("source");
    let (context, prefix) = codes(128, source, "attention checkpoint");
    let config = HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();
    let target = physical(1, 256);

    assert!(!config.supports_sampling());
    assert!(
        prior
            .prediction(context.observe_prefix(prefix.clone()).unwrap())
            .is_err()
    );
    let prediction = prior
        .physical_prediction(context.observe_prefix(prefix).unwrap())
        .unwrap();
    let (predicted, diagnostics) = prediction.diagnose(target).unwrap();
    assert_eq!(predicted.bands().original_len(), 1_024);
    assert_eq!(predicted.bands().frames(), 256);
    assert_eq!(predicted.bands().normalization(), normalization());
    assert_eq!(diagnostics.calibration(), None);
    assert_eq!(
        diagnostics.location_rms_error(),
        diagnostics.prediction_rms_error()
    );

    let (context, prefix) = codes(128, source, "attention checkpoint");
    let result = prior
        .physical_prediction(context.observe_prefix(prefix).unwrap())
        .unwrap()
        .diagnose(physical(1, 512));
    let Err(error) = result else {
        panic!("mismatched physical target was accepted");
    };
    assert!(error.to_string().contains("predicted token identity"));

    let (context, prefix) = codes(128, source, "attention checkpoint");
    assert!(
        context
            .init_prior(HaarMacroPriorConfig::deterministic_location_mlp_256_v1())
            .unwrap()
            .physical_prediction(context.observe_prefix(prefix).unwrap())
            .is_err()
    );
}

#[test]
fn factorized_topology_starts_at_one_scale_with_its_exact_gain_head_delta() {
    let source = source_identity("teacher");
    let (context, prefix) = codes(128, source, "attention checkpoint");
    let normalization = context.normalization_artifact().clone();
    let config = HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1();
    let prior = context.init_prior(config).unwrap();
    let head = prior.location_mlp.as_ref().unwrap();
    let gain = head.gain_output.as_ref().unwrap();

    assert_eq!(
        gain.weight.val().dims(),
        [LOCATION_MLP_CHANNELS, HAAR_BANDS]
    );
    assert_eq!(gain.bias.as_ref().unwrap().val().dims(), [HAAR_BANDS]);
    assert_eq!(LOCATION_MLP_CHANNELS * HAAR_BANDS + HAAR_BANDS, 1_028);
    assert_eq!(gain.weight.val().abs().max().into_scalar::<f32>(), 0.0);
    assert!(
        prior
            .prediction(context.observe_prefix(prefix.clone()).unwrap())
            .is_err()
    );
    assert!(
        prior
            .physical_prediction(context.observe_prefix(prefix.clone()).unwrap())
            .is_err()
    );

    let token = prior
        .factorized_physical_prediction(context.observe_prefix(prefix).unwrap())
        .unwrap()
        .mean()
        .into_token();
    assert_eq!(token.normalization(), normalization.fingerprint());
    for (tensor, band) in [
        (token.low().tensor(), HaarBand::Low),
        (token.low_mid().tensor(), HaarBand::LowMid),
        (token.high_mid().tensor(), HaarBand::HighMid),
        (token.high().tensor(), HaarBand::High),
    ] {
        let rms = tensor.clone().square().mean().sqrt().into_scalar::<f32>();
        assert!((f64::from(rms) - normalization.band(band).scale()).abs() <= 1e-5);
    }
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn stochastic_physical_f32_i8_autodiff_validates_every_value() {
    crate::testutil::with_f32_i8_device(|device| {
        let (context, prefix) = codes(64, source_identity("teacher"), "attention checkpoint");
        let mut state = context.observe_prefix(prefix).unwrap();
        state.context = state.context.autodiff();
        let device = device.autodiff();
        let mut prior = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1()
            .init(
                context.source_identity(),
                context.normalization_artifact(),
                &device,
            )
            .unwrap();
        let sample = |prior: &HaarMacroPrior| {
            prior.stochastic_physical_sample(state.clone(), HaarMacroInnovation::zeros(1).unwrap())
        };
        let valid = sample(&prior).unwrap();
        assert_eq!(valid.bands().frames(), 256);
        assert!(valid.bands().device().is_autodiff());

        let width = joint_code_channels() * CODE_FRAMES_PER_TOKEN;
        // A count differing by exactly 256 aliases the all-finite count in eight bits.
        for (bad, count) in [(f32::NAN, 1), (f32::INFINITY, 1), (f32::INFINITY, 256)] {
            let mut values = vec![0.0; width];
            values[width - count..].fill(bad);
            prior.location_mlp.as_mut().unwrap().output.bias =
                Some(Param::from_data(TensorData::new(values, [width]), &device));
            assert!(matches!(sample(&prior), Err(Error::NonFinite { .. })));
        }
    });
}

#[test]
fn stochastic_physical_topology_requires_explicit_bounded_innovation() {
    let source = source_identity("teacher");
    let (context, prefix) = codes(128, source, "attention checkpoint");
    let config = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1();
    let support = config.stochastic_physical_support().unwrap();
    let mut prior = context.init_prior(config).unwrap();
    let head = prior.location_mlp.as_ref().unwrap();
    let innovation_input = head.innovation_input.as_ref().unwrap();

    assert!(config.supports_sampling());
    assert_eq!(
        innovation_input.weight.val().dims(),
        [STOCHASTIC_INNOVATION_VALUES, LOCATION_MLP_CHANNELS]
    );
    assert!(innovation_input.bias.is_none());
    assert_eq!(HAAR_MACRO_STOCHASTIC_INNOVATION_PARAMETER_DELTA, 16_384);
    assert!(head.gain_output.is_none());
    assert!(
        prior
            .prediction(context.observe_prefix(prefix.clone()).unwrap())
            .is_err()
    );
    assert!(
        prior
            .physical_prediction(context.observe_prefix(prefix.clone()).unwrap())
            .is_err()
    );

    let zero = prior
        .stochastic_physical_sample(
            context.observe_prefix(prefix.clone()).unwrap(),
            HaarMacroInnovation::zeros(1).unwrap(),
        )
        .unwrap();
    assert_eq!(zero.source_identity(), context.source_identity());
    assert_eq!(zero.bands().original_len(), 1_024);
    assert_eq!(zero.bands().frames(), 256);
    assert_eq!(zero.bands().normalization(), normalization());

    let varied = prior
        .stochastic_physical_sample(
            context.observe_prefix(prefix.clone()).unwrap(),
            HaarMacroInnovation::new(1, vec![1.0; MODEL_CHANNELS]).unwrap(),
        )
        .unwrap();
    let pairs = [
        (zero.bands().low().tensor(), varied.bands().low().tensor()),
        (
            zero.bands().low_mid().tensor(),
            varied.bands().low_mid().tensor(),
        ),
        (
            zero.bands().high_mid().tensor(),
            varied.bands().high_mid().tensor(),
        ),
        (zero.bands().high().tensor(), varied.bands().high().tensor()),
    ];
    assert!(pairs.iter().any(|(zero, varied)| {
        ((*zero).clone() - (*varied).clone())
            .abs()
            .max()
            .into_scalar::<f32>()
            > f32::EPSILON
    }));
    for (zero, varied) in pairs {
        for tensor in [zero, varied] {
            let values = tensor.clone().into_data().try_to_vec::<f32>().unwrap();
            assert!(
                values
                    .iter()
                    .all(|value| { value.is_finite() && value.abs() < support.limit() })
            );
        }
    }

    let error = match prior.stochastic_physical_sample(
        context.observe_prefix(prefix.clone()).unwrap(),
        HaarMacroInnovation::zeros(2).unwrap(),
    ) {
        Ok(_) => panic!("mismatched innovation batch was accepted"),
        Err(error) => error,
    };
    assert!(error.to_string().contains("shape mismatch"));

    let device = prior.device();
    prior.location_mlp.as_mut().unwrap().output.bias = Some(Param::from_data(
        TensorData::new(
            vec![f32::NAN; joint_code_channels() * CODE_FRAMES_PER_TOKEN],
            [joint_code_channels() * CODE_FRAMES_PER_TOKEN],
        ),
        &device,
    ));
    let error = match prior.stochastic_physical_sample(
        context.observe_prefix(prefix.clone()).unwrap(),
        HaarMacroInnovation::zeros(1).unwrap(),
    ) {
        Ok(_) => panic!("non-finite stochastic physical sample was accepted"),
        Err(error) => error,
    };
    assert!(matches!(error, Error::NonFinite { .. }));

    let mut non_finite = vec![0.0; joint_code_channels() * CODE_FRAMES_PER_TOKEN];
    non_finite[0] = f32::INFINITY;
    non_finite[1] = f32::NEG_INFINITY;
    prior.location_mlp.as_mut().unwrap().output.bias = Some(Param::from_data(
        TensorData::new(non_finite, [joint_code_channels() * CODE_FRAMES_PER_TOKEN]),
        &device,
    ));
    let error = match prior.stochastic_physical_sample(
        context.observe_prefix(prefix).unwrap(),
        HaarMacroInnovation::zeros(1).unwrap(),
    ) {
        Ok(_) => panic!("infinite stochastic physical head output was accepted"),
        Err(error) => error,
    };
    assert!(matches!(error, Error::NonFinite { .. }));
}

#[test]
fn local_innovation_topology_separates_context_center_from_causal_excitation() {
    let source = source_identity("teacher");
    let (context, prefix) = codes(128, source, "attention checkpoint");
    let config = HaarMacroPriorConfig::stochastic_physical_haar_local_innovation_mlp_256_cap64_v1();
    let prior = context.init_prior(config).unwrap();
    let head = prior.location_mlp.as_ref().unwrap();
    let local = head.local_innovation.as_ref().unwrap();
    let state = context.observe_prefix(prefix).unwrap();
    let center = head.forward(state.context.clone());
    let zero = Tensor::<2>::zeros([1, STOCHASTIC_INNOVATION_VALUES], &prior.device());

    assert!(head.innovation_input.is_none());
    assert!(!local.input.has_bias());
    assert!(!local.hidden.has_bias());
    assert!(!local.output.has_bias());
    assert_eq!(HAAR_MACRO_LOCAL_INNOVATION_PARAMETER_DELTA, 7_840);
    assert_eq!(
        local.input.raw_weight().dims(),
        [LOCAL_INNOVATION_CHANNELS, 1, 5]
    );
    assert_eq!(
        local.hidden.raw_weight().dims(),
        [LOCAL_INNOVATION_CHANNELS, LOCAL_INNOVATION_CHANNELS, 5]
    );
    assert_eq!(
        local.output.raw_weight().dims(),
        [joint_code_channels(), LOCAL_INNOVATION_CHANNELS, 5]
    );
    assert_eq!(
        (head.forward_local_stochastic(state.context, zero).unwrap() - center)
            .abs()
            .max()
            .into_scalar::<f32>(),
        0.0
    );

    let mut impulse = vec![0.0; STOCHASTIC_INNOVATION_VALUES];
    *impulse.last_mut().unwrap() = 1.0;
    let response = local
        .forward(Tensor::from_data(
            TensorData::new(impulse, [1, STOCHASTIC_INNOVATION_VALUES]),
            &prior.device(),
        ))
        .reshape([1, joint_code_channels(), CODE_FRAMES_PER_TOKEN]);
    assert_eq!(
        response
            .clone()
            .narrow(2, 0, CODE_FRAMES_PER_TOKEN - 1)
            .abs()
            .max()
            .into_scalar::<f32>(),
        0.0
    );
    assert!(
        response
            .narrow(2, CODE_FRAMES_PER_TOKEN - 1, 1)
            .abs()
            .max()
            .into_scalar::<f32>()
            > 0.0
    );
}

#[test]
fn stochastic_physical_bounds_keep_rounded_saturation_inside_open_intervals() {
    let device = crate::cpu_device();
    for support in [
        HaarMacroStochasticPhysicalSupport::Cap8V1,
        HaarMacroStochasticPhysicalSupport::Cap64V1,
    ] {
        let raw = Tensor::<2>::from_data(
            TensorData::new(vec![640.0, -640.0, f32::MAX, -f32::MAX], [1, 4]),
            &device,
        );
        let values = bound_stochastic_physical(raw, support)
            .into_data()
            .try_to_vec::<f32>()
            .unwrap();
        let interior = support.interior_maximum();

        assert_eq!(values, vec![interior, -interior, interior, -interior]);
        assert!(
            values
                .iter()
                .all(|value| value.is_finite() && value.abs() < support.limit())
        );
    }
}

#[test]
fn cap64_topology_can_represent_the_observed_cap8_violation_range() {
    let source = source_identity("teacher");
    let (context, prefix) = codes(128, source, "attention checkpoint");
    let config = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1();
    let support = config.stochastic_physical_support().unwrap();
    let mut prior = context.init_prior(config).unwrap();
    let device = prior.device();
    let output = &mut prior.location_mlp.as_mut().unwrap().output;
    let weight_shape = output.weight.val().dims();
    output.weight = Param::from_data(TensorData::zeros::<f32, _>(weight_shape), &device);
    output.bias = Some(Param::from_data(
        TensorData::new(
            vec![36.0; joint_code_channels() * CODE_FRAMES_PER_TOKEN],
            [joint_code_channels() * CODE_FRAMES_PER_TOKEN],
        ),
        &device,
    ));

    let sample = prior
        .stochastic_physical_sample(
            context.observe_prefix(prefix).unwrap(),
            HaarMacroInnovation::zeros(1).unwrap(),
        )
        .unwrap();
    let values = sample
        .bands()
        .low()
        .tensor()
        .clone()
        .into_data()
        .try_to_vec::<f32>()
        .unwrap();
    assert!(values.iter().all(|value| {
        value.is_finite() && value.abs() > 31.318_995 && value.abs() < support.limit()
    }));
}

#[test]
fn stochastic_physical_topology_rejects_unbounded_normalization() {
    let band = serde_json::json!({
        "mean_bits": 0.0f64.to_bits(),
        "scale_bits": f64::MAX.to_bits(),
    });
    let normalization: HaarNormalization = serde_json::from_value(serde_json::json!({
        "observations": 2,
        "bands": [band.clone(), band.clone(), band.clone(), band],
    }))
    .unwrap();
    let device = crate::cpu_device();
    let teacher = source_identity("teacher");
    let attention = super::super::HaarMacroAttentionConfig::default()
        .try_init(normalization.fingerprint(), teacher, &device)
        .unwrap();
    let context = HaarMacroPriorContext::from_identity(
        attention,
        normalization,
        HaarMacroPriorSourceIdentity(Fingerprint::of("attention checkpoint").unwrap()),
    );
    let error = context
        .init_prior(HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1())
        .unwrap_err();
    assert!(error.to_string().contains("finite f32 output"));
}

#[test]
fn physical_pack_layout_round_trips_without_code_type_erasure() {
    let expected = physical(2, 256);
    let (identity, packed) = pack_physical(expected.clone()).unwrap();
    assert_eq!(packed.dims(), [2, 16, 64]);
    let actual = repack_physical(identity, packed).unwrap();
    for (actual, expected) in [
        (actual.low().tensor(), expected.low().tensor()),
        (actual.low_mid().tensor(), expected.low_mid().tensor()),
        (actual.high_mid().tensor(), expected.high_mid().tensor()),
        (actual.high().tensor(), expected.high().tensor()),
    ] {
        assert_eq!(
            (actual.clone() - expected.clone())
                .abs()
                .max()
                .into_scalar::<f32>(),
            0.0
        );
    }
}

#[test]
fn macro_continuation_rejects_incompatible_token_or_prefix_placement() {
    let (context, valid) = codes(64, source_identity("teacher"), "checkpoint");
    for foreign in crate::detail::tests::misplaced_codes(&valid) {
        assert!(
            context
                .correct_target_one_step(valid.clone(), foreign.clone())
                .is_err()
        );
        assert!(
            context
                .correct_target_one_step(foreign, valid.clone())
                .is_err()
        );
    }
}

#[test]
fn continuation_keeps_prefix_geometry_and_exact_source_brand() {
    let teacher = source_identity("teacher");
    let (context, full) = codes(192, teacher, "first checkpoint");
    let prefix = context.causal_prefix(full, 2).unwrap();
    assert_eq!(prefix.frames(), 128);
    assert_eq!(prefix.original_len(), 2_048);
    let prior = context.init_prior(HaarMacroPriorConfig::default()).unwrap();
    let predicted = prior
        .prediction(context.observe_prefix(prefix.clone()).unwrap())
        .unwrap()
        .mean()
        .unwrap();
    let continued = context.append_prediction(prefix, predicted).unwrap();
    assert_eq!(continued.frames(), 192);
    assert_eq!(continued.original_len(), 3_072);
    assert_eq!(context.correct(continued).unwrap().frames(), 192);

    let (other_context, other_full) = codes(192, teacher, "second checkpoint");
    let other_prefix = other_context.causal_prefix(other_full, 2).unwrap();
    let (_, first_prefix) = codes(128, teacher, "first checkpoint");
    let predicted = prior
        .prediction(context.observe_prefix(first_prefix).unwrap())
        .unwrap()
        .mean()
        .unwrap();
    assert!(
        other_context
            .append_prediction(other_prefix, predicted)
            .is_err()
    );
}

#[test]
fn likelihood_requires_exactly_one_matching_target_token() {
    let source = source_identity("source");
    let (context, prefix) = codes(64, source, "attention checkpoint");
    let prior = context.init_prior(HaarMacroPriorConfig::default()).unwrap();
    let (_, target) = codes(64, source, "attention checkpoint");
    let loss = prior
        .prediction(context.observe_prefix(prefix.clone()).unwrap())
        .unwrap()
        .negative_log_likelihood(target)
        .unwrap()
        .into_scalar::<f32>();
    assert!(loss.is_finite());

    let (_, oversized_target) = codes(128, source, "attention checkpoint");
    let error = prior
        .prediction(context.observe_prefix(prefix).unwrap())
        .unwrap()
        .negative_log_likelihood(oversized_target)
        .unwrap_err();
    assert!(error.to_string().contains("predicted token identity"));
}

#[test]
fn macro_prior_rejects_mapped_projection_with_unchanged_source_marker() {
    use burn::module::ModuleMapper;

    struct MoveProjection {
        autodiff: bool,
        moved: bool,
    }
    impl ModuleMapper for MoveProjection {
        fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
            if D != 2 || self.moved {
                return p;
            }
            self.moved = true;
            p.map(|t| {
                if self.autodiff {
                    t.autodiff()
                } else {
                    t.cast(DType::F64)
                }
            })
        }
    }

    let (context, prefix) = codes(64, source_identity("teacher"), "checkpoint");
    let prior = context.init_prior(HaarMacroPriorConfig::default()).unwrap();
    let state = context.observe_prefix(prefix).unwrap();
    for autodiff in [true, false] {
        let mut mapper = MoveProjection {
            autodiff,
            moved: false,
        };
        let mixed = prior.clone().map(&mut mapper);
        assert!(mapper.moved);
        mixed.validate_source_marker().unwrap();
        assert!(crate::same_execution_device(
            &state.context.device(),
            &mixed.device()
        ));
        assert!(matches!(
            mixed.prediction(state.clone()),
            Err(Error::Validation(_))
        ));
    }
}

#[test]
fn prior_rejects_state_from_another_source() {
    let teacher = source_identity("teacher");
    let (first_context, first_codes) = codes(64, teacher, "first checkpoint");
    let (second_context, _) = codes(64, teacher, "second checkpoint");
    let prior = second_context
        .init_prior(HaarMacroPriorConfig::default())
        .unwrap();
    let error = match prior.prediction(first_context.observe_prefix(first_codes).unwrap()) {
        Ok(_) => panic!("cross-source prior state was accepted"),
        Err(error) => error,
    };
    assert!(error.to_string().contains("different attention source"));
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn narrow_index_reductions_macro_calibration_keeps_late_scale_extrema() {
    crate::testutil::with_f32_i8_device(|device| {
        let (_, codes) = codes(64, source_identity("source"), "attention checkpoint");
        let (output, target) = unpack_codes(codes);
        let target = target.autodiff();
        let mut values = vec![1.0f32; target.dims().iter().product()];
        values[255] = 0.25;
        values[256] = 2.0;
        let scale = Tensor::from_data(TensorData::new(values, target.dims()), &device.autodiff())
            .require_grad();
        let prediction = HaarMacroPriorPrediction {
            location: target.clone(),
            diagonal_scale: Some(scale),
            output,
            source_identity: HaarMacroPriorSourceIdentity(Fingerprint::of("checkpoint").unwrap()),
        };
        let target = repack_codes(output, target).unwrap();
        let (_, diagnostics) = prediction.diagnose(target, None).unwrap();
        let calibration = diagnostics.calibration().unwrap();
        assert_eq!(calibration.minimum_scale(), 0.25);
        assert_eq!(calibration.maximum_scale(), 2.0);
    });
}
