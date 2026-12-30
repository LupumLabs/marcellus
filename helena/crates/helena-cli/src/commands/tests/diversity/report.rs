use super::*;

#[test]
fn diversity_scores_the_seed_grid_for_each_item() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let report = run_diversity(diversity_args(&config, checkpoint));
    assert_eq!(report["generator_kind"], "diffusion_mlp");
    assert_eq!(report["items"], 2);
    assert_eq!(report["seeds"], serde_json::json!([0, 1, 2, 3]));

    let diagnostics = &report["diagnostics"];
    assert_eq!(diagnostics["condition_count"], 2);
    assert_eq!(diagnostics["sample_count"], 8);
    assert!(diagnostics["within_condition"].as_f64().unwrap() >= 0.0);
    assert!(diagnostics["between_condition"].as_f64().unwrap() >= 0.0);

    let outputs = report["outputs"].as_array().unwrap();
    assert_eq!(outputs.len(), 2);
    for item in outputs {
        assert_eq!(item["samples"], 4);
        assert!(item["dispersion"].as_f64().unwrap() >= 0.0);
    }

    let ci = &report["mean_dispersion"];
    let (lo, point, hi) = (
        ci["lo"].as_f64().unwrap(),
        ci["point"].as_f64().unwrap(),
        ci["hi"].as_f64().unwrap(),
    );
    assert!(lo <= point && point <= hi, "ci {lo} <= {point} <= {hi}");
    let per_item_mean: f64 = outputs
        .iter()
        .map(|o| o["dispersion"].as_f64().unwrap())
        .sum::<f64>()
        / outputs.len() as f64;
    assert!(
        (point - per_item_mean).abs() < 1e-6,
        "point {point} vs per-item mean {per_item_mean}"
    );

    let bootstrap = &report["bootstrap"];
    assert_eq!(bootstrap["resamples"], 1000);
    assert!((bootstrap["confidence"].as_f64().unwrap() - 0.95).abs() < 1e-12);
    assert_eq!(bootstrap["seed"], 0);
}
