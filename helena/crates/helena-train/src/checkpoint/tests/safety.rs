use super::*;

#[cfg(unix)]
#[test]
fn resolve_weights_rejects_symlinked_blob() {
    let outside = tempfile::tempdir().unwrap();
    let target = outside.path().join("secret.helw");
    std::fs::write(&target, b"redirected").unwrap();

    let dir = tempfile::tempdir().unwrap();
    std::os::unix::fs::symlink(&target, dir.path().join("weights.helw")).unwrap();
    let meta = CheckpointMeta::new("r", 0, recipe("a"), "weights.helw").unwrap();
    assert!(matches!(
        meta.resolve_weights(dir.path()),
        Err(Error::Checkpoint(_))
    ));

    let ok_dir = tempfile::tempdir().unwrap();
    std::fs::write(ok_dir.path().join("weights.helw"), b"real").unwrap();
    assert!(meta.resolve_weights(ok_dir.path()).is_ok());
}

#[test]
fn oversized_sidecar_is_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join(META_FILE);
    let f = std::fs::File::create(&path).unwrap();
    f.set_len(MAX_SIDECAR_BYTES + 1).unwrap();
    assert!(matches!(
        CheckpointMeta::load_from_dir(dir.path()),
        Err(Error::Checkpoint(_))
    ));

    let diff_path = dir.path().join(DIFFUSION_META_FILE);
    let g = std::fs::File::create(&diff_path).unwrap();
    g.set_len(MAX_SIDECAR_BYTES + 1).unwrap();
    assert!(matches!(
        DiffusionCheckpointMeta::load_from_dir(dir.path()),
        Err(Error::Checkpoint(_))
    ));
}
