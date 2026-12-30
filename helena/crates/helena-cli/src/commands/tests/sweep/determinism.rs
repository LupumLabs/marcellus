use super::*;

#[test]
fn sweep_is_deterministic_for_a_fixed_sweep() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let first = run_sweep(sweep_args(&config, checkpoint.clone()));
    let second = run_sweep(sweep_args(&config, checkpoint));
    assert_eq!(first, second, "a fixed sweep must reproduce its scores");
}
