use super::*;

#[test]
fn diversity_is_deterministic_for_a_fixed_grid() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let first = run_diversity(diversity_args(&config, checkpoint.clone()));
    let second = run_diversity(diversity_args(&config, checkpoint));
    assert_eq!(first, second, "a fixed seed grid must reproduce its scores");
}
