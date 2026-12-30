use super::*;

#[test]
fn train_vae_rejects_manifest_sample_rate_mismatch_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    let manifest = write_manifest(dir.path(), "tabular");
    let text = fs::read_to_string(&manifest)
        .unwrap()
        .replace("\"sample_rate\": 8", "\"sample_rate\": 16");
    fs::write(&manifest, text).unwrap();

    let err = expect_train_vae_manifest_err(train_vae_manifest_args(
        config,
        vae_config,
        dir.path().join("vae-ckpt"),
    ));
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn train_vae_rejects_manifest_source_type_mismatch_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    write_manifest(dir.path(), "embeddings");

    let err = expect_train_vae_manifest_err(train_vae_manifest_args(
        config,
        vae_config,
        dir.path().join("vae-ckpt"),
    ));
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}
