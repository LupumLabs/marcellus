use super::*;

#[test]
fn diversity_rejects_an_out_of_range_confidence() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let mut args = diversity_args(&config, checkpoint);
    args.confidence = Some(1.5);
    let err = expect_diversity_err(args);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn diversity_rejects_a_single_seed() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let mut args = diversity_args(&config, checkpoint);
    args.seed_count = Some(NonZeroUsize::new(1).unwrap());
    let err = expect_diversity_err(args);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn diversity_rejects_a_seed_range_that_overflows() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let mut args = diversity_args(&config, checkpoint);
    args.base_seed = u64::MAX;
    args.seed_count = Some(NonZeroUsize::new(2).unwrap());
    let err = expect_diversity_err(args);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn diversity_rejects_a_missing_checkpoint() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "mlp");

    let err = expect_diversity_err(diversity_args(&config, dir.path().join("absent")));
    assert!(
        matches!(err, helena::Error::Io(_) | helena::Error::Checkpoint(_)),
        "got {err:?}"
    );
}
