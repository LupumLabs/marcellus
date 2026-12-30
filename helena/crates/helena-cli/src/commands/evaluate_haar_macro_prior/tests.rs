use std::num::NonZeroU32;
use std::num::NonZeroUsize;
use std::path::Path;

use clap::Parser;
use helena::{ChannelLayout, SampleRate};

use super::*;

#[test]
fn cli_binds_contract_specific_sampling_and_baseline_policy() {
    let cli = crate::commands::Cli::try_parse_from([
        "helena",
        COMMAND,
        "--config",
        "experiment.toml",
        "--checkpoint",
        "prior",
        "--recipe-hash",
        &format!("sha256:{}", "a".repeat(64)),
        "--attention-checkpoint",
        "attention",
        "--teacher-checkpoint",
        "teacher",
        "--source-checkpoint",
        "vae",
        "--split",
        "frame-split.json",
        "--training-max-windows",
        "96",
        "--training-target-tokens",
        "32",
        "--audio",
        "000000.flac",
        "000001.flac",
        "000002.flac",
        "--max-windows",
        "9",
        "--sample-seeds",
        "11",
        "22",
        "33",
    ])
    .unwrap();
    let crate::commands::Command::EvaluateHaarMacroPrior(args) = cli.command else {
        panic!("parsed the wrong command");
    };
    assert_eq!(args.training_target_tokens.get(), 32);
    assert_eq!(
        args.evaluation_population,
        HaarMacroPriorEvaluationPopulation::HeldOut
    );
    assert_eq!(
        args.training_learning_contract.prior_config(),
        HaarMacroPriorConfig::gaussian_64_v1()
    );
    assert_eq!(args.sample_seeds, [11, 22, 33]);
    let config = HaarMacroPriorConfig::gaussian_64_v1();
    assert!(validate_direct_baseline_policy(config, &args).is_ok());
    assert!(validate_sampling_policy(config, &args.sample_seeds).is_ok());
    assert!(validate_sampling_policy(config, &[11, 11, 33]).is_err());
    let deterministic = HaarMacroPriorConfig::deterministic_location_64_v1();
    assert!(validate_sampling_policy(deterministic, &[]).is_ok());
    assert!(validate_sampling_policy(deterministic, &[11]).is_err());
    let stochastic_physical = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1();
    let error = validate_sampling_policy(stochastic_physical, &[11, 22, 33]).unwrap_err();
    assert!(error.to_string().contains("exactly 8"));

    let cli = crate::commands::Cli::try_parse_from([
        "helena",
        COMMAND,
        "--config",
        "experiment.toml",
        "--checkpoint",
        "prior",
        "--recipe-hash",
        &format!("sha256:{}", "a".repeat(64)),
        "--direct-baseline-checkpoint",
        "direct",
        "--direct-baseline-recipe-hash",
        &format!("sha256:{}", "b".repeat(64)),
        "--attention-checkpoint",
        "attention",
        "--teacher-checkpoint",
        "teacher",
        "--source-checkpoint",
        "vae",
        "--split",
        "frame-split.json",
        "--training-max-windows",
        "96",
        "--training-target-tokens",
        "32",
        "--training-learning-contract",
        "stochastic-physical-haar-energy-mlp256",
        "--audio",
        "000000.flac",
        "000001.flac",
        "000002.flac",
        "--evaluation-population",
        "training",
        "--max-windows",
        "9",
        "--sample-seeds",
        "11",
        "22",
        "33",
        "44",
        "55",
        "66",
        "77",
        "88",
    ])
    .unwrap();
    let crate::commands::Command::EvaluateHaarMacroPrior(args) = cli.command else {
        panic!("parsed the wrong command");
    };
    assert_eq!(
        args.evaluation_population,
        HaarMacroPriorEvaluationPopulation::Training
    );
    assert_eq!(args.sample_seeds, [11, 22, 33, 44, 55, 66, 77, 88]);
    assert!(validate_sampling_policy(stochastic_physical, &args.sample_seeds).is_ok());
    assert!(validate_direct_baseline_policy(stochastic_physical, &args).is_ok());
    let split = HaarDetailFrameSplit::load(
        &Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../../experiments/synth12-haar-macro-attention/frame-split.json"),
        48_000,
        NonZeroUsize::new(196_608).unwrap(),
        NonZeroUsize::new(98_304).unwrap(),
    )
    .unwrap();
    assert!(
        validate_physical_qualification_request(
            stochastic_physical,
            &split,
            HaarMacroPriorEvaluationPopulation::HeldOut,
            9,
            32
        )
        .is_ok()
    );
    assert!(
        validate_physical_qualification_request(
            stochastic_physical,
            &split,
            HaarMacroPriorEvaluationPopulation::HeldOut,
            8,
            32
        )
        .is_err()
    );
    assert!(
        validate_physical_qualification_request(
            stochastic_physical,
            &split,
            HaarMacroPriorEvaluationPopulation::Training,
            8,
            32
        )
        .is_ok()
    );
    assert!(
        validate_physical_qualification_request(
            stochastic_physical,
            &split,
            HaarMacroPriorEvaluationPopulation::Training,
            9,
            31
        )
        .is_err()
    );
    let cap64 = HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1();
    assert!(validate_sampling_policy(cap64, &args.sample_seeds).is_ok());
    assert!(validate_direct_baseline_policy(cap64, &args).is_ok());
    assert!(
        validate_physical_qualification_request(
            cap64,
            &split,
            HaarMacroPriorEvaluationPopulation::HeldOut,
            9,
            32
        )
        .is_ok()
    );
}

#[test]
fn sampled_suffix_rms_is_path_local() {
    let layout = MacroExcerptLayout {
        samples: 2_048,
        tokens: 2,
        hop_samples: 1_024,
    };
    let mut samples = vec![0.0; layout.samples];
    samples[1_024..].fill(0.25);
    let pcm = Pcm::new(
        SampleRate::new(NonZeroU32::new(48_000).unwrap()),
        ChannelLayout::Mono,
        samples,
    )
    .unwrap();
    let seeded = vec![(7, vec![pcm])];

    let sample_rms = sampled_suffix_rms(
        &seeded,
        layout,
        HaarMacroAttentionLossTokens::new(1).unwrap(),
    )
    .unwrap();

    assert!((sample_rms.maximum_sampled_suffix_rms - 0.25).abs() <= f64::EPSILON);
}
