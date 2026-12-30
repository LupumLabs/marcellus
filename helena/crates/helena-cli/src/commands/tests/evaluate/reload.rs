use super::*;

#[test]
fn evaluate_diffusion_reloads_checkpoint_and_scores() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let report = run_evaluate(&config, checkpoint);
    assert_eq!(report["generator_kind"], "diffusion_mlp");
    assert_eq!(report["items"], 2);
}
