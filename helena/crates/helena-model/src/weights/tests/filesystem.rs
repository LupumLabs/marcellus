use super::*;

#[test]
fn overwrites_existing_checkpoint_cleanly() {
    let device = crate::cpu_device();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("model.hel");
    let x = input(1, 2);

    device.seed(1);
    let first = MlpConfig::new(2, 4, 2).init(&device);
    save_weights(&first, &path).unwrap();

    device.seed(2);
    let second = MlpConfig::new(2, 4, 2).init(&device);
    let expected = second.forward(x.clone()).unwrap().into_data();
    save_weights(&second, &path).unwrap();

    assert_eq!(std::fs::read_dir(dir.path()).unwrap().count(), 1);
    load_weights(skeleton(2, 4, 2), &path)
        .unwrap()
        .forward(x)
        .unwrap()
        .into_data()
        .assert_eq(&expected, true);
}

#[cfg(unix)]
#[test]
fn mode_is_owner_only_and_preserved_on_overwrite() {
    use std::fs::Permissions;
    use std::os::unix::fs::PermissionsExt;

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("model.hel");
    saved(&path);
    assert_eq!(
        std::fs::metadata(&path).unwrap().permissions().mode() & 0o077,
        0,
        "a fresh checkpoint must not be group/world accessible"
    );

    std::fs::set_permissions(&path, Permissions::from_mode(0o644)).unwrap();
    saved(&path);
    assert_eq!(
        std::fs::metadata(&path).unwrap().permissions().mode() & 0o777,
        0o644,
        "overwriting must preserve the destination's existing mode"
    );
}
