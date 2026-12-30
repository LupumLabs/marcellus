use super::fixtures::preserve_fixture;
use super::*;

#[test]
fn preserve_is_deterministic_for_a_fixed_seed() {
    let dir = tempfile::tempdir().unwrap();
    let config = preserve_fixture(dir.path());
    let checkpoint = train_diffusion(dir.path(), &config);

    let first = run_preserve(preserve_args(&config, checkpoint.clone()));
    let second = run_preserve(preserve_args(&config, checkpoint));
    assert_eq!(first, second, "a shared seed must reproduce the scores");
}
