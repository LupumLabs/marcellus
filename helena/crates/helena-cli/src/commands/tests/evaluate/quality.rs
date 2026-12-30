use super::*;

#[test]
fn evaluate_mlp_scores_quality_against_reference() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "mlp");
    let checkpoint = train_mlp(dir.path(), &config);

    let report = run_evaluate(&config, checkpoint);
    assert_eq!(report["generator_kind"], "mlp");
    assert_eq!(report["items"], 2);
    assert_eq!(report["seed_policy"]["policy"], "seeded");
    assert_eq!(report["seed_policy"]["seed"], 0);

    let item = &report["outputs"][0];
    assert!(item["generated"]["rms"].is_number());
    assert!(item["generated"]["dc_offset_rms"].is_number());
    assert!(item["generated"]["crest_factor"].is_number());
    assert!(item["generated"]["zero_crossing_rate"].is_number());
    assert!(item["generated"]["normalized_first_difference_rms"].is_number());
    assert!(item["reference"]["rms"].is_number());
    assert!(item["spectral"].is_null());
    assert_eq!(
        item["noise_window_frames"], 4,
        "noise window clamps to clip"
    );

    let aggregate = &report["aggregate"];
    assert!(aggregate["mean_generated_rms"].is_number());
    assert!(aggregate["mean_generated_dc_offset_rms"].is_number());
    assert!(aggregate["generated_crest_factor"]["items_scored"].is_number());
    assert!(aggregate["generated_crest_factor"]["mean"].is_number());
    assert!(aggregate["generated_zero_crossing_rate"]["items_scored"].is_number());
    assert!(aggregate["generated_zero_crossing_rate"]["mean"].is_number());
    assert!(aggregate["generated_normalized_first_difference_rms"]["items_scored"].is_number());
    assert!(aggregate["generated_normalized_first_difference_rms"]["mean"].is_number());
    assert!(aggregate["spectral"].is_null());
    assert!((aggregate["mean_reference_coverage"].as_f64().unwrap() - 0.75).abs() < 1e-6);
    assert!((aggregate["mean_generated_coverage"].as_f64().unwrap() - 1.0).abs() < 1e-6);

    let bootstrap = &report["bootstrap"];
    assert_eq!(bootstrap["resamples"], 1000);
    assert!((bootstrap["confidence"].as_f64().unwrap() - 0.95).abs() < 1e-12);
    assert_eq!(bootstrap["seed"], 0);
}
