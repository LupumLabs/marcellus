use std::num::NonZeroUsize;

use super::*;

#[test]
fn bakeoff_rejects_the_mlp_baseline() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "mlp");

    let err = expect_bakeoff_err(bakeoff_args(&config, dir.path().join("ckpt")));
    assert!(matches!(err, helena::Error::Unsupported(_)), "got {err:?}");
}

#[test]
fn bakeoff_rejects_a_budget_at_or_above_the_reference() {
    let dir = tempfile::tempdir().unwrap();
    let config = fixture(dir.path(), "diffusion_mlp");
    let mut args = bakeoff_args(&config, dir.path().join("ckpt"));
    args.steps = vec![NonZeroUsize::new(8).unwrap()];
    args.reference_steps = Some(NonZeroUsize::new(8).unwrap());

    let err = expect_bakeoff_err(args);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}
