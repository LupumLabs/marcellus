use super::*;

#[test]
fn train_vae_rejects_sample_rate_mismatch_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 16);

    let err = train_vae_pre_audio_error(dir.path(), config, vae_config);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}
