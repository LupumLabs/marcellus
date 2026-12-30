use super::*;

#[test]
fn sweep_scores_the_synthetic_response_curve() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let report = run_sweep(sweep_args(&config, checkpoint));
    assert_eq!(report["generator_kind"], "diffusion_mlp");
    assert_eq!(report["control_dim"], 0);
    assert_eq!(report["low"], -1.0);
    assert_eq!(report["high"], 1.0);
    assert_eq!(report["seeds"], serde_json::json!([0, 1, 2, 3]));

    let response = &report["response"];
    assert_eq!(response["step_count"], 3);
    assert!(response["net_response"].as_f64().unwrap() >= 0.0);
    let monotonicity = response["monotonicity"].as_f64().unwrap();
    assert!((0.0..=1.0).contains(&monotonicity), "got {monotonicity}");
}
