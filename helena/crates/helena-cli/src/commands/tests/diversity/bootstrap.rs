use super::*;

#[test]
fn diversity_records_custom_bootstrap_flags() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let mut args = diversity_args(&config, checkpoint);
    args.bootstrap_resamples = Some(NonZeroUsize::new(256).unwrap());
    args.confidence = Some(0.80);
    args.bootstrap_seed = 7;
    let report = run_diversity(args);

    let bootstrap = &report["bootstrap"];
    assert_eq!(bootstrap["resamples"], 256);
    assert!((bootstrap["confidence"].as_f64().unwrap() - 0.80).abs() < 1e-12);
    assert_eq!(bootstrap["seed"], 7);
    let ci = &report["mean_dispersion"];
    assert!(ci["lo"].as_f64().unwrap() <= ci["point"].as_f64().unwrap());
    assert!(ci["point"].as_f64().unwrap() <= ci["hi"].as_f64().unwrap());
}
