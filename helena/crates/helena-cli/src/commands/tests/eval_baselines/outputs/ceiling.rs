use super::*;

#[test]
fn eval_baselines_can_emit_only_the_reconstruction_ceiling_for_one_item() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixtures::single_item_baseline_fixture(dir.path());
    let out = dir.path().join("baselines");
    let args = EvalBaselinesArgs {
        system: vec![EvalBaselineSystemArg::ReconstructionCeiling],
        ..eval_baselines_args(&config, out)
    };

    let report = run_eval_baselines(args);
    assert_eq!(
        report["systems"],
        serde_json::json!(["reconstruction-ceiling"])
    );
    assert_eq!(report["outputs"].as_array().unwrap().len(), 1);
    assert_eq!(report["outputs"][0]["item_id"], "a");
    assert_eq!(report["outputs"][0]["target_item_id"], "a");
}
