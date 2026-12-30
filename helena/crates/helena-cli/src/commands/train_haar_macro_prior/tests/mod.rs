use clap::Parser;

use super::*;

#[test]
fn cli_requires_the_complete_source_chain_and_explicit_targets() {
    let cli = crate::commands::Cli::try_parse_from([
        "helena",
        COMMAND,
        "--config",
        "experiment.toml",
        "--source-checkpoint",
        "vae",
        "--source-recipe-hash",
        &format!("sha256:{}", "a".repeat(64)),
        "--teacher-checkpoint",
        "teacher",
        "--teacher-recipe-hash",
        &format!("sha256:{}", "b".repeat(64)),
        "--attention-checkpoint",
        "attention",
        "--attention-recipe-hash",
        &format!("sha256:{}", "c".repeat(64)),
        "--split",
        "frame-split.json",
        "--audio",
        "000000.flac",
        "000001.flac",
        "000002.flac",
        "--out",
        "prior",
        "--max-windows",
        "3",
        "--target-tokens",
        "32",
    ])
    .unwrap();
    let crate::commands::Command::TrainHaarMacroPrior(args) = cli.command else {
        panic!("parsed the wrong command");
    };
    assert_eq!(args.audio.len(), 3);
    assert_eq!(args.target_tokens.get(), 32);
    assert_eq!(
        args.learning_contract.prior_config(),
        HaarMacroPriorConfig::gaussian_64_v1()
    );
    assert_eq!(matched_target_tokens(32).unwrap().get(), 32);
    assert!(matched_target_tokens(33).is_err());

    let cli = crate::commands::Cli::try_parse_from([
        "helena",
        "train-haar-macro-prior",
        "--config",
        "experiment.toml",
        "--source-checkpoint",
        "source",
        "--source-recipe-hash",
        &format!("sha256:{}", "a".repeat(64)),
        "--teacher-checkpoint",
        "teacher",
        "--teacher-recipe-hash",
        &format!("sha256:{}", "b".repeat(64)),
        "--attention-checkpoint",
        "attention",
        "--attention-recipe-hash",
        &format!("sha256:{}", "c".repeat(64)),
        "--split",
        "frame-split.json",
        "--audio",
        "000000.flac",
        "000001.flac",
        "000002.flac",
        "--out",
        "prior",
        "--max-windows",
        "3",
        "--target-tokens",
        "32",
        "--learning-contract",
        "deterministic-location-mlp256",
    ])
    .unwrap();
    let crate::commands::Command::TrainHaarMacroPrior(args) = cli.command else {
        panic!("parsed the wrong command");
    };
    assert_eq!(
        args.learning_contract.prior_config(),
        HaarMacroPriorConfig::deterministic_location_mlp_256_v1()
    );

    let cli = crate::commands::Cli::try_parse_from([
        "helena",
        "train-haar-macro-prior",
        "--config",
        "experiment.toml",
        "--source-checkpoint",
        "source",
        "--source-recipe-hash",
        &format!("sha256:{}", "a".repeat(64)),
        "--teacher-checkpoint",
        "teacher",
        "--teacher-recipe-hash",
        &format!("sha256:{}", "b".repeat(64)),
        "--attention-checkpoint",
        "attention",
        "--attention-recipe-hash",
        &format!("sha256:{}", "c".repeat(64)),
        "--split",
        "frame-split.json",
        "--audio",
        "000000.flac",
        "000001.flac",
        "000002.flac",
        "--out",
        "prior",
        "--max-windows",
        "3",
        "--target-tokens",
        "32",
        "--learning-contract",
        "deterministic-decoded-physical-mlp256",
    ])
    .unwrap();
    let crate::commands::Command::TrainHaarMacroPrior(args) = cli.command else {
        panic!("parsed the wrong command");
    };
    assert_eq!(
        args.learning_contract.prior_config(),
        HaarMacroPriorConfig::deterministic_location_mlp_256_v1()
    );
    assert_eq!(
        args.learning_contract.objective(),
        helena_model::HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1
    );

    let cli = crate::commands::Cli::try_parse_from([
        "helena",
        "train-haar-macro-prior",
        "--config",
        "experiment.toml",
        "--source-checkpoint",
        "source",
        "--source-recipe-hash",
        &format!("sha256:{}", "a".repeat(64)),
        "--teacher-checkpoint",
        "teacher",
        "--teacher-recipe-hash",
        &format!("sha256:{}", "b".repeat(64)),
        "--attention-checkpoint",
        "attention",
        "--attention-recipe-hash",
        &format!("sha256:{}", "c".repeat(64)),
        "--split",
        "frame-split.json",
        "--audio",
        "000000.flac",
        "000001.flac",
        "000002.flac",
        "--out",
        "prior",
        "--max-windows",
        "3",
        "--target-tokens",
        "32",
        "--learning-contract",
        "deterministic-deployed-one-step-physical-mlp256",
    ])
    .unwrap();
    let crate::commands::Command::TrainHaarMacroPrior(args) = cli.command else {
        panic!("parsed the wrong command");
    };
    assert_eq!(
        args.learning_contract.objective(),
        helena_model::HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1
    );
    let direct = <crate::commands::HaarMacroPriorLearningContract as clap::ValueEnum>::from_str(
        "direct-physical-haar-mlp256",
        true,
    )
    .unwrap();
    assert_eq!(
        direct.prior_config(),
        HaarMacroPriorConfig::deterministic_physical_haar_mlp_256_v1()
    );
    assert_eq!(
        direct.objective(),
        helena_model::HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1
    );
    let factorized =
        <crate::commands::HaarMacroPriorLearningContract as clap::ValueEnum>::from_str(
            "factorized-physical-haar-mlp256",
            true,
        )
        .unwrap();
    assert_eq!(
        factorized.prior_config(),
        HaarMacroPriorConfig::deterministic_factorized_physical_haar_mlp_256_v1()
    );
    assert_eq!(
        factorized.objective(),
        helena_model::HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1
    );
    assert_eq!(factorized.gain_head_parameter_delta(), 1_028);
    let stochastic =
        <crate::commands::HaarMacroPriorLearningContract as clap::ValueEnum>::from_str(
            "stochastic-physical-haar-energy-mlp256",
            true,
        )
        .unwrap();
    assert_eq!(
        stochastic.prior_config(),
        HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_v1()
    );
    assert_eq!(
        stochastic.objective(),
        helena_model::HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1
    );
    assert_eq!(stochastic.gain_head_parameter_delta(), 0);
    assert_eq!(
        stochastic.innovation_projection_parameter_delta(),
        helena_model::HAAR_MACRO_STOCHASTIC_INNOVATION_PARAMETER_DELTA
    );
    assert_eq!(
        stochastic.innovation_draw_policy(),
        Some(helena_model::HAAR_MACRO_INNOVATION_DRAW_POLICY)
    );
    let cap64 = <crate::commands::HaarMacroPriorLearningContract as clap::ValueEnum>::from_str(
        "stochastic-physical-haar-energy-mlp256-cap64",
        true,
    )
    .unwrap();
    assert_eq!(
        cap64.prior_config(),
        HaarMacroPriorConfig::stochastic_physical_haar_energy_mlp_256_cap64_v1()
    );
    assert_eq!(cap64.objective(), stochastic.objective());
    assert_eq!(
        cap64.innovation_projection_parameter_delta(),
        stochastic.innovation_projection_parameter_delta()
    );
    assert_eq!(
        cap64.innovation_draw_policy(),
        stochastic.innovation_draw_policy()
    );
    let variogram = <crate::commands::HaarMacroPriorLearningContract as clap::ValueEnum>::from_str(
        "stochastic-physical-haar-energy-variogram-mlp256-cap64",
        true,
    )
    .unwrap();
    assert_eq!(variogram.prior_config(), cap64.prior_config());
    assert_eq!(
        variogram.objective(),
        helena_model::HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1
    );
    assert_eq!(
        variogram.innovation_projection_parameter_delta(),
        cap64.innovation_projection_parameter_delta()
    );
    assert_eq!(
        variogram.innovation_draw_policy(),
        cap64.innovation_draw_policy()
    );
    let local_variogram =
        <crate::commands::HaarMacroPriorLearningContract as clap::ValueEnum>::from_str(
            "stochastic-physical-haar-energy-variogram-local-innovation-mlp256-cap64",
            true,
        )
        .unwrap();
    assert_eq!(
        local_variogram.prior_config(),
        HaarMacroPriorConfig::stochastic_physical_haar_local_innovation_mlp_256_cap64_v1()
    );
    assert_eq!(local_variogram.objective(), variogram.objective());
    assert_eq!(
        local_variogram.innovation_projection_parameter_delta(),
        helena_model::HAAR_MACRO_LOCAL_INNOVATION_PARAMETER_DELTA
    );
    assert_eq!(
        local_variogram.innovation_draw_policy(),
        variogram.innovation_draw_policy()
    );
    let first_difference =
        <crate::commands::HaarMacroPriorLearningContract as clap::ValueEnum>::from_str(
            "stochastic-physical-haar-energy-first-difference-mlp256-cap64",
            true,
        )
        .unwrap();
    assert_eq!(first_difference.prior_config(), cap64.prior_config());
    assert_eq!(
        first_difference.objective(),
        helena_model::HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1
    );
    assert_eq!(
        first_difference.innovation_projection_parameter_delta(),
        cap64.innovation_projection_parameter_delta()
    );
    assert_eq!(
        first_difference.innovation_draw_policy(),
        cap64.innovation_draw_policy()
    );
}
