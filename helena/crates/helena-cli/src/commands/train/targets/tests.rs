use std::num::NonZeroU32;

use helena::{Continuous, Error, FrameSeq, Latent, SampleRate, TimeBase};
use helena_train::dataset::TargetWindow;

use super::target_latent_dim;

fn time_base() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(480).unwrap(),
    )
}

fn target(item_index: usize, window_index: usize, frames: usize, dim: usize) -> TargetWindow {
    let seq = FrameSeq::new(frames, dim, vec![0.0; frames * dim]).unwrap();
    let latent = Latent::<Continuous>::new(seq, time_base());
    TargetWindow::new(item_index, window_index, latent)
}

#[test]
fn target_latent_dim_accepts_shared_nonempty_width() {
    let targets = [target(0, 0, 2, 3), target(0, 1, 1, 3)];

    assert_eq!(target_latent_dim(&targets).unwrap(), 3);
}

#[test]
fn target_latent_dim_rejects_empty_target_set() {
    let err = target_latent_dim(&[]).unwrap_err();

    assert!(matches!(err, Error::Validation(_)));
}

#[test]
fn target_latent_dim_rejects_zero_frame_target() {
    let err = target_latent_dim(&[target(7, 11, 0, 3)]).unwrap_err();

    assert!(matches!(err, Error::Validation(_)));
    assert!(err.to_string().contains("target 000007_0011"), "{err}");
}

#[test]
fn target_latent_dim_rejects_width_mismatch() {
    let err = target_latent_dim(&[target(0, 0, 1, 3), target(0, 1, 1, 4)]).unwrap_err();

    assert!(matches!(
        err,
        Error::Shape {
            expected,
            actual
        } if expected == vec![3] && actual == vec![4]
    ));
}
