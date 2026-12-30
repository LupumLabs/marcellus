use super::*;

#[test]
fn bakeoff_is_deterministic_for_a_fixed_run() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let first = run_bakeoff_cmd(bakeoff_args(&config, checkpoint.clone()));
    let second = run_bakeoff_cmd(bakeoff_args(&config, checkpoint));
    assert_eq!(first, second);
}
