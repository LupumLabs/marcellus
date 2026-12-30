use super::*;

#[test]
fn eval_baselines_can_emit_only_rule_based_sonification_for_one_item() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixtures::single_item_baseline_fixture(dir.path());
    let out = dir.path().join("baselines");
    let args = EvalBaselinesArgs {
        system: vec![EvalBaselineSystemArg::RuleBasedSonification],
        ..eval_baselines_args(&config, out.clone())
    };

    let report = run_eval_baselines(args);
    assert_eq!(
        report["systems"],
        serde_json::json!(["rule-based-sonification"])
    );
    assert_eq!(report["outputs"].as_array().unwrap().len(), 1);
    assert_eq!(report["outputs"][0]["item_id"], "a");
    assert_eq!(report["outputs"][0]["target_item_id"], "a");
    assert_eq!(report["outputs"][0]["waveform"]["frames"], 4);
    assert!(out.join("rule-based-sonification/000000.wav").is_file());
}

#[test]
fn eval_baselines_rule_only_does_not_require_codec_aligned_target_audio() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixtures::single_item_baseline_fixture(dir.path());
    write_wav(&dir.path().join("audio/a.wav"), &[0.0, 0.1, 0.2]);
    let out = dir.path().join("baselines");
    let args = EvalBaselinesArgs {
        system: vec![EvalBaselineSystemArg::RuleBasedSonification],
        ..eval_baselines_args(&config, out)
    };

    let report = run_eval_baselines(args);
    assert_eq!(report["outputs"][0]["waveform"]["frames"], 3);
}
