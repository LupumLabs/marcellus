use super::fixtures::preserve_fixture;
use super::*;

#[test]
fn preserve_scores_structure_across_items() {
    let dir = tempfile::tempdir().unwrap();
    let config = preserve_fixture(dir.path());
    let checkpoint = train_diffusion(dir.path(), &config);

    let report = run_preserve(preserve_args(&config, checkpoint));
    assert_eq!(report["generator_kind"], "diffusion_mlp");
    assert_eq!(report["items"], 4);
    assert_eq!(report["control_dim"], 0);
    assert_eq!(report["seed"], 0);

    let correlation = &report["correlation"];
    assert_eq!(correlation["count"], 4);
    for field in ["pearson", "spearman"] {
        let v = correlation[field].as_f64().unwrap();
        assert!((-1.0..=1.0).contains(&v), "{field} = {v} out of [-1, 1]");
    }

    let neighborhood = &report["neighborhood"];
    assert_eq!(neighborhood["k"], 1);
    assert_eq!(neighborhood["count"], 4);
    let overlap = neighborhood["overlap"].as_f64().unwrap();
    assert!(
        (0.0..=1.0).contains(&overlap),
        "overlap {overlap} out of [0, 1]"
    );
}
