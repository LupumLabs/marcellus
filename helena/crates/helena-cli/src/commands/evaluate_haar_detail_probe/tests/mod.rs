use clap::Parser;

use super::*;

fn coordinate(source_index: usize, block_index: usize) -> HaarDetailEvaluationCoordinate {
    HaarDetailEvaluationCoordinate {
        source_index,
        block_index,
        start_frame: block_index * 100,
        end_frame: block_index * 100 + 10,
    }
}

fn parse_evaluator(max_windows: &str) -> EvaluateHaarDetailProbeArgs {
    let cli = crate::commands::Cli::try_parse_from([
        "helena",
        COMMAND,
        "--config",
        "experiment.toml",
        "--checkpoint",
        "probe",
        "--recipe-hash",
        &format!("sha256:{}", "a".repeat(64)),
        "--source-checkpoint",
        "source",
        "--split",
        "frame-split.json",
        "--training-max-windows",
        "384",
        "--audio",
        "000000.flac",
        "000001.flac",
        "000002.flac",
        "--max-windows",
        max_windows,
    ])
    .unwrap();

    let crate::commands::Command::EvaluateHaarDetailProbe(args) = cli.command else {
        panic!("parsed the wrong command");
    };
    args
}

#[test]
fn mismatch_is_same_source_cross_block_and_bijective() {
    let coordinates = vec![
        coordinate(0, 0),
        coordinate(1, 0),
        coordinate(0, 1),
        coordinate(1, 1),
        coordinate(0, 2),
        coordinate(1, 2),
    ];
    let mismatch = mismatch_derangement(&coordinates, 2).unwrap();

    let mut sorted = mismatch.clone();
    sorted.sort_unstable();
    assert_eq!(sorted, (0..coordinates.len()).collect::<Vec<_>>());
    for (target, code) in mismatch.into_iter().enumerate() {
        assert_eq!(
            coordinates[target].source_index,
            coordinates[code].source_index
        );
        assert_ne!(
            coordinates[target].block_index,
            coordinates[code].block_index
        );
    }
}

#[test]
fn mismatch_rejects_single_or_dominant_blocks() {
    assert!(mismatch_derangement(&[coordinate(0, 0), coordinate(0, 0)], 1).is_err());
    assert!(
        mismatch_derangement(
            &[
                coordinate(0, 0),
                coordinate(0, 0),
                coordinate(0, 0),
                coordinate(0, 1),
            ],
            1,
        )
        .is_err()
    );
}

#[test]
fn evaluator_cli_requires_split_recipe_and_three_audio_files() {
    let args = parse_evaluator("6");
    assert_eq!(args.audio.len(), 3);
    assert_eq!(args.training_max_windows.get(), 384);
    assert_eq!(args.max_windows.get(), 6);
    assert!(args.preview_out.is_none());
    assert!(args.donor_lag_windows.is_empty());
    assert!(args.donor_array_windows.is_none());
    assert!(args.donor_array_variants.is_none());
    assert!(args.donor_array_source_index.is_none());
    assert!(args.donor_array_block_index.is_none());
    assert!(args.donor_array_mode.is_none());
}

#[test]
fn evaluator_cli_binds_long_form_arrays_to_preview_export() {
    let cli = crate::commands::Cli::try_parse_from([
        "helena",
        COMMAND,
        "--config",
        "experiment.toml",
        "--checkpoint",
        "probe",
        "--recipe-hash",
        &format!("sha256:{}", "a".repeat(64)),
        "--source-checkpoint",
        "source",
        "--split",
        "frame-split.json",
        "--training-max-windows",
        "384",
        "--audio",
        "000000.flac",
        "000001.flac",
        "000002.flac",
        "--max-windows",
        "18",
        "--preview-out",
        "previews",
        "--donor-array-windows",
        "16",
        "--donor-array-variants",
        "6",
        "--donor-array-source-index",
        "2",
        "--donor-array-block-index",
        "1",
        "--donor-array-mode",
        "target-anchored-innovation",
    ])
    .unwrap();
    let crate::commands::Command::EvaluateHaarDetailProbe(args) = cli.command else {
        panic!("parsed the wrong command");
    };

    assert_eq!(args.donor_array_windows.unwrap().get(), 16);
    assert_eq!(args.donor_array_variants.unwrap().get(), 6);
    assert_eq!(args.donor_array_source_index, Some(2));
    assert_eq!(args.donor_array_block_index, Some(1));
    assert_eq!(
        args.donor_array_mode,
        Some(crate::commands::HaarDetailDonorArrayMode::TargetAnchoredInnovation)
    );
}

#[test]
fn evaluator_cli_rejects_a_long_form_array_without_preview_export() {
    let result = crate::commands::Cli::try_parse_from([
        "helena",
        COMMAND,
        "--config",
        "experiment.toml",
        "--checkpoint",
        "probe",
        "--recipe-hash",
        &format!("sha256:{}", "a".repeat(64)),
        "--source-checkpoint",
        "source",
        "--split",
        "frame-split.json",
        "--training-max-windows",
        "384",
        "--audio",
        "000000.flac",
        "000001.flac",
        "000002.flac",
        "--max-windows",
        "18",
        "--donor-array-windows",
        "16",
        "--donor-array-variants",
        "6",
    ]);

    assert!(result.is_err());
}

#[test]
fn evaluator_cli_rejects_a_donor_mode_without_an_array() {
    let result = crate::commands::Cli::try_parse_from([
        "helena",
        COMMAND,
        "--config",
        "experiment.toml",
        "--checkpoint",
        "probe",
        "--recipe-hash",
        &format!("sha256:{}", "a".repeat(64)),
        "--source-checkpoint",
        "source",
        "--split",
        "frame-split.json",
        "--training-max-windows",
        "384",
        "--audio",
        "000000.flac",
        "000001.flac",
        "000002.flac",
        "--max-windows",
        "18",
        "--donor-array-mode",
        "structural-mismatch",
    ]);

    assert!(result.is_err());
}

#[test]
fn evaluator_cli_rejects_a_donor_array_selector_without_an_array() {
    let result = crate::commands::Cli::try_parse_from([
        "helena",
        COMMAND,
        "--config",
        "experiment.toml",
        "--checkpoint",
        "probe",
        "--recipe-hash",
        &format!("sha256:{}", "a".repeat(64)),
        "--source-checkpoint",
        "source",
        "--split",
        "frame-split.json",
        "--training-max-windows",
        "384",
        "--audio",
        "000000.flac",
        "000001.flac",
        "000002.flac",
        "--max-windows",
        "18",
        "--donor-array-source-index",
        "1",
    ]);

    assert!(result.is_err());
}

#[test]
fn evaluator_cli_accepts_a_bounded_comma_delimited_donor_lag_sweep() {
    let cli = crate::commands::Cli::try_parse_from([
        "helena",
        COMMAND,
        "--config",
        "experiment.toml",
        "--checkpoint",
        "probe",
        "--recipe-hash",
        &format!("sha256:{}", "a".repeat(64)),
        "--source-checkpoint",
        "source",
        "--split",
        "frame-split.json",
        "--training-max-windows",
        "384",
        "--audio",
        "000000.flac",
        "000001.flac",
        "000002.flac",
        "--max-windows",
        "18",
        "--donor-lag-windows",
        "1,2,4",
    ])
    .unwrap();
    let crate::commands::Command::EvaluateHaarDetailProbe(args) = cli.command else {
        panic!("parsed the wrong command");
    };

    assert_eq!(
        args.donor_lag_windows
            .iter()
            .map(|lag| lag.get())
            .collect::<Vec<_>>(),
        vec![1, 2, 4]
    );
}

#[test]
fn evaluator_rejects_an_unbounded_window_request_before_io() {
    let error = evaluate_haar_detail_probe(parse_evaluator("97"), &mut Vec::new()).unwrap_err();
    assert!(error.to_string().contains("at most 96 windows"));
}
