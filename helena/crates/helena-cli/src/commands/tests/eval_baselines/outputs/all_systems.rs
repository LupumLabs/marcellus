use super::*;

#[test]
fn eval_baselines_writes_ceiling_and_random_pairing_outputs() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "mlp");
    let out = dir.path().join("baselines");

    let report = run_eval_baselines(eval_baselines_args(&config, out.clone()));

    assert_eq!(report["manifest"]["items"], 2);
    assert_eq!(
        report["systems"],
        serde_json::json!([
            "reconstruction-ceiling",
            "random-pairing",
            "rule-based-sonification",
            "nearest-neighbor-retrieval"
        ])
    );
    assert_eq!(report["random_seed"], 0);
    assert_eq!(report["outputs"].as_array().unwrap().len(), 8);

    let mut saw_ceiling = 0;
    let mut saw_random = 0;
    let mut saw_rule = 0;
    let mut saw_nearest = 0;
    for output in report["outputs"].as_array().unwrap() {
        let wav = output["wav"].as_str().unwrap();
        assert!(Path::new(wav).is_file(), "missing {wav}");
        assert_eq!(output["waveform"]["sample_rate"], 8);
        assert_eq!(output["waveform"]["channels"], 1);
        match output["system"].as_str().unwrap() {
            "reconstruction-ceiling" => {
                saw_ceiling += 1;
                assert_eq!(output["item_id"], output["target_item_id"]);
                assert_eq!(output["item_index"], output["target_item_index"]);
            }
            "random-pairing" => {
                saw_random += 1;
                assert_ne!(output["item_id"], output["target_item_id"]);
                assert_ne!(output["item_index"], output["target_item_index"]);
            }
            "rule-based-sonification" => {
                saw_rule += 1;
                assert_eq!(output["item_id"], output["target_item_id"]);
                assert_eq!(output["item_index"], output["target_item_index"]);
            }
            "nearest-neighbor-retrieval" => {
                saw_nearest += 1;
                assert_ne!(output["item_id"], output["target_item_id"]);
                assert_ne!(output["item_index"], output["target_item_index"]);
            }
            other => panic!("unexpected baseline system {other}"),
        }
    }
    assert_eq!(saw_ceiling, 2);
    assert_eq!(saw_random, 2);
    assert_eq!(saw_rule, 2);
    assert_eq!(saw_nearest, 2);
    assert!(out.join("reconstruction-ceiling/000000.wav").is_file());
    assert!(out.join("random-pairing/000000.wav").is_file());
    assert!(out.join("rule-based-sonification/000000.wav").is_file());
    assert!(out.join("nearest-neighbor-retrieval/000000.wav").is_file());
}
