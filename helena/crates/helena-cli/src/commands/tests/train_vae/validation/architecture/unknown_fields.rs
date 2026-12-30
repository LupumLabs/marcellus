use super::*;

#[test]
fn train_vae_rejects_unknown_nested_vae_architecture_fields_before_audio_io() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    fs::write(
        &vae_config,
        fs::read_to_string(&vae_config).unwrap().replacen(
            "kernel_size = 3",
            "kernel_size = 3\nkernal_size = 9",
            1,
        ),
    )
    .unwrap();

    let err = train_vae_pre_audio_error(dir.path(), config, vae_config);
    let helena::Error::Validation(message) = err else {
        panic!("got {err:?}");
    };
    assert!(message.contains("kernal_size"), "got {message}");
}
