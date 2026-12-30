use super::fixtures::{preserve_fixture, single_item_fixture};
use super::*;

#[test]
fn preserve_rejects_out_of_range_control_dim() {
    let dir = tempfile::tempdir().unwrap();
    let config = preserve_fixture(dir.path());

    let mut args = preserve_args(&config, dir.path().join("absent"));
    args.control_dim = 2;
    let err = expect_err(args);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn preserve_rejects_neighbors_at_or_above_item_count() {
    let dir = tempfile::tempdir().unwrap();
    let config = preserve_fixture(dir.path());

    let mut args = preserve_args(&config, dir.path().join("absent"));
    args.neighbors = Some(NonZeroUsize::new(4).unwrap());
    let err = expect_err(args);
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn preserve_rejects_a_single_item_manifest() {
    let dir = tempfile::tempdir().unwrap();
    let config = single_item_fixture(dir.path());

    let err = expect_err(preserve_args(&config, dir.path().join("absent")));
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn preserve_rejects_a_missing_checkpoint() {
    let dir = tempfile::tempdir().unwrap();
    let config = preserve_fixture(dir.path());

    let err = expect_err(preserve_args(&config, dir.path().join("absent")));
    assert!(
        matches!(err, helena::Error::Io(_) | helena::Error::Checkpoint(_)),
        "got {err:?}"
    );
}
