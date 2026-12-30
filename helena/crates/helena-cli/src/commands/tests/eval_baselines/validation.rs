use super::*;

#[test]
fn eval_baselines_rejects_random_pairing_for_one_item() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixtures::single_item_baseline_fixture(dir.path());
    let err = run(
        Cli {
            command: Command::EvalBaselines(eval_baselines_args(
                &config,
                dir.path().join("baselines"),
            )),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(matches!(err, helena::Error::Validation(_)));
}

#[test]
fn eval_baselines_rejects_nearest_neighbor_for_one_item() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixtures::single_item_baseline_fixture(dir.path());
    let args = EvalBaselinesArgs {
        system: vec![EvalBaselineSystemArg::NearestNeighborRetrieval],
        ..eval_baselines_args(&config, dir.path().join("baselines"))
    };
    let err = run(
        Cli {
            command: Command::EvalBaselines(args),
        },
        &mut Vec::new(),
    )
    .unwrap_err();
    assert!(matches!(err, helena::Error::Validation(_)));
}
