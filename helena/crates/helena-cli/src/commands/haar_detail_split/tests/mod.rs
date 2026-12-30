use super::*;
use helena_model::{HaarMacroPriorConfig, HaarMacroPriorObjectiveProfile};

use crate::commands::args::HaarMacroPriorLearningContract;

#[test]
fn only_nonlegacy_macro_prior_contract_serializes_an_objective() {
    for contract in [
        HaarMacroPriorLearningContract::DiagonalGaussian,
        HaarMacroPriorLearningContract::DeterministicLocation,
        HaarMacroPriorLearningContract::DeterministicLocationMlp256,
    ] {
        assert_eq!(contract.recipe_objective(), None);
        assert_eq!(
            contract.objective(),
            HaarMacroPriorObjectiveProfile::legacy_for(contract.prior_config())
        );
    }
    assert_eq!(
        HaarMacroPriorLearningContract::DeterministicDecodedPhysicalMlp256.recipe_objective(),
        Some(HaarMacroPriorObjectiveProfile::DecodedPhysicalMseV1)
    );
    assert_eq!(
        HaarMacroPriorLearningContract::DeterministicDeployedOneStepPhysicalMlp256
            .recipe_objective(),
        Some(HaarMacroPriorObjectiveProfile::DeployedOneStepPhysicalMseV1)
    );
    assert_eq!(
        HaarMacroPriorLearningContract::DirectPhysicalHaarMlp256.recipe_objective(),
        Some(HaarMacroPriorObjectiveProfile::DirectPhysicalHaarMseV1)
    );
    assert_eq!(
        HaarMacroPriorLearningContract::FactorizedPhysicalHaarMlp256.recipe_objective(),
        Some(HaarMacroPriorObjectiveProfile::FactorizedPhysicalHaarMseV1)
    );
    assert_eq!(
        HaarMacroPriorLearningContract::StochasticPhysicalHaarEnergyMlp256.recipe_objective(),
        Some(HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1)
    );
    assert_eq!(
        HaarMacroPriorLearningContract::StochasticPhysicalHaarEnergyMlp256.innovation_draw_policy(),
        Some(helena_model::HAAR_MACRO_INNOVATION_DRAW_POLICY)
    );
    assert_eq!(
        HaarMacroPriorLearningContract::StochasticPhysicalHaarEnergyMlp256Cap64.recipe_objective(),
        Some(HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyScoreV1)
    );
    assert_eq!(
        HaarMacroPriorLearningContract::StochasticPhysicalHaarEnergyVariogramMlp256Cap64
            .recipe_objective(),
        Some(HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyVariogramScoreV1)
    );
    assert_eq!(
        HaarMacroPriorLearningContract::StochasticPhysicalHaarEnergyVariogramLocalInnovationMlp256Cap64
            .prior_config(),
        HaarMacroPriorConfig::stochastic_physical_haar_local_innovation_mlp_256_cap64_v1()
    );
    assert_eq!(
        HaarMacroPriorLearningContract::StochasticPhysicalHaarEnergyVariogramLocalInnovationMlp256Cap64
            .innovation_projection_parameter_delta(),
        helena_model::HAAR_MACRO_LOCAL_INNOVATION_PARAMETER_DELTA
    );
    assert_eq!(
        HaarMacroPriorLearningContract::StochasticPhysicalHaarEnergyFirstDifferenceMlp256Cap64
            .recipe_objective(),
        Some(HaarMacroPriorObjectiveProfile::PhysicalHaarEnergyFirstDifferenceScoreV1)
    );
}

fn fingerprint(byte: u8) -> Fingerprint {
    format!("sha256:{}", format!("{byte:02x}").repeat(32))
        .parse()
        .unwrap()
}

fn raw_split() -> RawHaarDetailFrameSplit {
    RawHaarDetailFrameSplit {
        schema_version: SCHEMA_VERSION,
        sample_rate: 48_000,
        embargo_frames: 12_000,
        sources: SOURCE_FILENAMES
            .into_iter()
            .enumerate()
            .map(|(index, filename)| RawHaarDetailSplitSource {
                filename: filename.to_owned(),
                sha256: fingerprint(index as u8 + 1),
                frames: 120_000,
                evaluation: vec![HaarDetailEvaluationRange {
                    start_frame: 48_000,
                    end_frame: 72_000,
                }],
            })
            .collect(),
    }
}

#[test]
fn training_regions_are_the_embargoed_evaluation_complement() {
    let split = HaarDetailFrameSplit::validate(
        raw_split(),
        48_000,
        NonZeroUsize::new(12_000).unwrap(),
        NonZeroUsize::new(6_000).unwrap(),
    )
    .unwrap();
    let regions = split.training_regions().unwrap();

    assert_eq!(regions.item_count(), 3);
    assert_eq!(
        regions.ranges_for_item(0).unwrap(),
        &[
            WaveformFrameRange::new(0, 36_000).unwrap(),
            WaveformFrameRange::new(84_000, 120_000).unwrap(),
        ]
    );
}

#[test]
fn exact_evaluation_cell_coverage_rejects_missing_and_duplicate_cells() {
    let split = HaarDetailFrameSplit::validate(
        raw_split(),
        48_000,
        NonZeroUsize::new(12_000).unwrap(),
        NonZeroUsize::new(6_000).unwrap(),
    )
    .unwrap();
    let coordinates = (0..split.source_count())
        .map(|source_index| split.evaluation_range(source_index, 0).unwrap())
        .collect::<Vec<_>>();

    assert_eq!(split.evaluation_cell_count().unwrap(), 3);
    assert!(
        split
            .validate_exact_evaluation_cell_coverage(&coordinates)
            .is_ok()
    );
    let missing = split
        .validate_exact_evaluation_cell_coverage(&coordinates[..2])
        .unwrap_err();
    assert!(missing.to_string().contains("each of 3 evaluation cells"));
    let duplicate = split
        .validate_exact_evaluation_cell_coverage(&[coordinates[0], coordinates[0], coordinates[2]])
        .unwrap_err();
    assert!(
        duplicate
            .to_string()
            .contains("multiple excerpts for evaluation cell 0:0")
    );
}

#[test]
fn split_rejects_short_embargo_and_duplicate_content() {
    let mut short = raw_split();
    short.embargo_frames = 11_999;
    assert!(
        HaarDetailFrameSplit::validate(
            short,
            48_000,
            NonZeroUsize::new(12_000).unwrap(),
            NonZeroUsize::new(6_000).unwrap(),
        )
        .is_err()
    );

    let mut duplicate = raw_split();
    duplicate.sources[1].sha256 = duplicate.sources[0].sha256;
    assert!(
        HaarDetailFrameSplit::validate(
            duplicate,
            48_000,
            NonZeroUsize::new(12_000).unwrap(),
            NonZeroUsize::new(6_000).unwrap(),
        )
        .is_err()
    );
}

#[test]
fn split_rejects_overlapping_embargoes() {
    let mut raw = raw_split();
    raw.sources[0].evaluation.push(HaarDetailEvaluationRange {
        start_frame: 80_000,
        end_frame: 100_000,
    });
    assert!(
        HaarDetailFrameSplit::validate(
            raw,
            48_000,
            NonZeroUsize::new(12_000).unwrap(),
            NonZeroUsize::new(6_000).unwrap(),
        )
        .is_err()
    );
}

#[test]
fn tracked_split_artifact_satisfies_the_current_schema() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../experiments/synth12-haar-detail-probe/frame-split.json");
    let split = HaarDetailFrameSplit::load(
        &path,
        48_000,
        NonZeroUsize::new(12_000).unwrap(),
        NonZeroUsize::new(6_000).unwrap(),
    )
    .unwrap();

    assert_eq!(split.source_count(), 3);
    assert_eq!(split.training_regions().unwrap().item_count(), 3);
}

#[test]
fn tracked_macro_split_enforces_one_excerpt_embargo() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../experiments/synth12-haar-macro-attention/frame-split.json");
    let split = HaarDetailFrameSplit::load(
        &path,
        48_000,
        NonZeroUsize::new(196_608).unwrap(),
        NonZeroUsize::new(98_304).unwrap(),
    )
    .unwrap();

    assert_eq!(split.embargo_frames, 196_608);
    assert_eq!(split.source_count(), 3);
    assert_eq!(split.evaluation_regions().unwrap().item_count(), 3);
    assert_eq!(split.training_regions().unwrap().item_count(), 3);
}

#[test]
fn authentication_rejects_source_identity_or_length_drift() {
    let split = HaarDetailFrameSplit::validate(
        raw_split(),
        48_000,
        NonZeroUsize::new(12_000).unwrap(),
        NonZeroUsize::new(6_000).unwrap(),
    )
    .unwrap();
    let audio = (0..3)
        .map(|index| {
            AudioInputDigest::new(
                SOURCE_FILENAMES[index].to_owned(),
                fingerprint(index as u8 + 1).to_string(),
            )
        })
        .collect::<Vec<_>>();
    assert!(split.authenticate(&audio, &[120_000; 3]).is_ok());

    let wrong_name = [
        AudioInputDigest::new("wrong.flac".to_owned(), fingerprint(1).to_string()),
        AudioInputDigest::new(SOURCE_FILENAMES[1].to_owned(), fingerprint(2).to_string()),
        AudioInputDigest::new(SOURCE_FILENAMES[2].to_owned(), fingerprint(3).to_string()),
    ];
    assert!(split.authenticate(&wrong_name, &[120_000; 3]).is_err());

    let mut wrong_digest = audio.clone();
    wrong_digest[1] =
        AudioInputDigest::new(SOURCE_FILENAMES[1].to_owned(), fingerprint(9).to_string());
    assert!(split.authenticate(&wrong_digest, &[120_000; 3]).is_err());
    assert!(
        split
            .authenticate(&audio, &[120_000, 119_999, 120_000])
            .is_err()
    );
    assert!(split.authenticate(&audio[..2], &[120_000; 2]).is_err());
}

#[test]
fn split_rejects_a_source_without_an_aligned_training_window() {
    let mut raw = raw_split();
    raw.sources[0].frames = 48_000;
    raw.sources[0].evaluation = vec![HaarDetailEvaluationRange {
        start_frame: 12_000,
        end_frame: 36_000,
    }];
    assert!(
        HaarDetailFrameSplit::validate(
            raw,
            48_000,
            NonZeroUsize::new(12_000).unwrap(),
            NonZeroUsize::new(6_000).unwrap(),
        )
        .is_err()
    );
}
