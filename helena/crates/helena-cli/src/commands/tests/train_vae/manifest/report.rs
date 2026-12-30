use super::*;

#[test]
fn train_vae_manifest_writes_checkpoint_and_report() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    let vae_config = write_vae_config(dir.path(), 8);
    write_manifest(dir.path(), "tabular");
    write_wav(
        &dir.path().join("audio/a.wav"),
        &[0.0, 0.1, 0.2, 0.3, 0.4, 0.5, 0.6, 0.7],
    );
    write_wav(&dir.path().join("audio/b.wav"), &[0.0, -0.1, -0.2, -0.3]);
    let out_dir = dir.path().join("vae-ckpt");

    let report =
        run_train_vae_manifest(train_vae_manifest_args(config, vae_config, out_dir.clone()));
    assert_eq!(report["audio_files"], 2);
    assert_eq!(report["windows"], 3);
    assert!(out_dir.join(helena_train::VAE_META_FILE).is_file());
}
