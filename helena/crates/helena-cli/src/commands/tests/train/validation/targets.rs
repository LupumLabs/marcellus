use std::num::NonZeroU32;
use std::path::Path;

use helena::{AnyLatent, Continuous, FrameSeq, Latent, SampleRate, TimeBase};
use helena_infer::write_latent;

use super::*;

#[test]
fn train_without_sidecars_is_rejected() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    write_manifest(dir.path(), "tabular");
    let empty = dir.path().join("empty");
    fs::create_dir_all(&empty).unwrap();

    let err = expect_train_err(train_args(config, empty, dir.path().join("ckpt")));
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

#[test]
fn train_rejects_targets_of_inconsistent_width() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    write_manifest(dir.path(), "tabular");
    let latents = dir.path().join("latents");
    fs::create_dir_all(&latents).unwrap();
    write_continuous_sidecar(&latents, 0, 0, 1, 2);
    write_continuous_sidecar(&latents, 1, 0, 1, 3);

    let err = expect_train_err(train_args(config, latents, dir.path().join("ckpt")));
    assert!(matches!(err, helena::Error::Shape { .. }), "got {err:?}");
}

#[test]
fn train_rejects_zero_frame_targets() {
    let dir = tempfile::tempdir().unwrap();
    let config = write_fixture_config(dir.path(), "tabular", "vector", 2);
    write_manifest(dir.path(), "tabular");
    let latents = dir.path().join("latents");
    fs::create_dir_all(&latents).unwrap();
    write_continuous_sidecar(&latents, 0, 0, 0, 2);

    let err = expect_train_err(train_args(config, latents, dir.path().join("ckpt")));
    assert!(matches!(err, helena::Error::Validation(_)), "got {err:?}");
}

fn write_continuous_sidecar(dir: &Path, item: usize, window: usize, frames: usize, dim: usize) {
    let seq = FrameSeq::new(frames, dim, vec![0.0; frames * dim]).unwrap();
    let latent = AnyLatent::from(Latent::<Continuous>::new(seq, clock()));
    write_latent(
        &latent,
        dir.join(format!("item{item}_win{window}.latent.json")),
    )
    .unwrap();
}

fn clock() -> TimeBase {
    TimeBase::new(
        SampleRate::new(NonZeroU32::new(8).unwrap()),
        NonZeroU32::new(1).unwrap(),
    )
}
