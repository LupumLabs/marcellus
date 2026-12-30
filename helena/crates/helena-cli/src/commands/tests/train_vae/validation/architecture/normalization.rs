use super::*;

#[test]
fn train_vae_rejects_mismatched_weight_normalization_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replace(
            "bias = true\n\n[[vae.encoder.stages]]",
            "bias = true\nweight_normalization = \"per_output_channel\"\n\n[[vae.encoder.stages]]",
        ),
    )
    .unwrap();

    let err = train_vae_pre_audio_error(dir.path(), config, vae_config);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}
