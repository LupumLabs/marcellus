use super::*;

#[test]
fn sweep_rejects_an_out_of_range_control_dim() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let mut args = sweep_args(&config, checkpoint);
    args.control_dim = 2;
    let err = run_sweep_err(args);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn sweep_rejects_equal_endpoints() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let mut args = sweep_args(&config, checkpoint);
    args.low = 0.5;
    args.high = 0.5;
    let err = run_sweep_err(args);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn sweep_rejects_fewer_than_two_steps() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let mut args = sweep_args(&config, checkpoint);
    args.sweep_steps = NonZeroUsize::new(1).unwrap();
    let err = run_sweep_err(args);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn sweep_rejects_a_seed_range_that_overflows() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let checkpoint = train_diffusion(dir.path(), &config);

    let mut args = sweep_args(&config, checkpoint);
    args.base_seed = u64::MAX;
    args.seed_count = Some(NonZeroUsize::new(2).unwrap());
    let err = run_sweep_err(args);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn sweep_rejects_a_missing_checkpoint() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "mlp");

    let err = run_sweep_err(sweep_args(&config, dir.path().join("absent")));
    assert!(
        matches!(err, helena::Error::Io(_) | helena::Error::Checkpoint(_)),
        "got {err:?}"
    );
}
