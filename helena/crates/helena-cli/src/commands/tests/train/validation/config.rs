use super::*;

#[test]
fn train_rejects_conditioning_width_mismatch() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 3);
    write_manifest(dir.path(), "tabular");

    let err = expect_train_err(train_args(
        config,
        dir.path().join("latents"),
        dir.path().join("ckpt"),
    ));
    assert!(
        matches!(
            &err,
            helena::Error::Shape { expected, actual }
                if expected == &[3] && actual == &[2]
        ),
        "got {err:?}"
    );
}

#[test]
fn train_rejects_unsupported_batch_size() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    write_manifest(dir.path(), "tabular");
    let text = fs::read_to_string(&config)
        .unwrap()
        .replace("batch_size = 1", "batch_size = 16");
    fs::write(&config, text).unwrap();

    let err = expect_train_err(train_args(
        config,
        dir.path().join("latents"),
        dir.path().join("ckpt"),
    ));
    assert!(matches!(err, helena::Error::Unsupported(_)), "got {err:?}");
}

#[test]
fn train_rejects_checkpoint_every_zero() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    write_manifest(dir.path(), "tabular");

    let mut args = train_args(config, dir.path().join("latents"), dir.path().join("ckpt"));
    args.checkpoint_every = Some(0);
    let err = expect_train_err(args);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}
