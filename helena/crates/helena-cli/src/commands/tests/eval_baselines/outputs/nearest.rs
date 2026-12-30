use super::*;

#[test]
fn eval_baselines_nearest_neighbor_uses_source_space_distance() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixtures::nearest_neighbor_fixture(dir.path());
    let out = dir.path().join("baselines");
    let args = EvalBaselinesArgs {
        system: vec![EvalBaselineSystemArg::NearestNeighborRetrieval],
        ..eval_baselines_args(&config, out.clone())
    };

    let report = run_eval_baselines(args);

    assert_eq!(
        report["systems"],
        serde_json::json!(["nearest-neighbor-retrieval"])
    );
    assert_eq!(report["outputs"].as_array().unwrap().len(), 3);
    let targets: Vec<_> = report["outputs"]
        .as_array()
        .unwrap()
        .iter()
        .map(|output| {
            (
                output["item_id"].as_str().unwrap().to_owned(),
                output["target_item_id"].as_str().unwrap().to_owned(),
            )
        })
        .collect();
    assert_eq!(
        targets,
        vec![
            ("a".to_owned(), "c".to_owned()),
            ("b".to_owned(), "c".to_owned()),
            ("c".to_owned(), "a".to_owned()),
        ]
    );
    assert!(out.join("nearest-neighbor-retrieval/000000.wav").is_file());
}
