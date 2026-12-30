use helena::Error;
use helena_infer::LatentControlSurface;

use super::*;
use crate::commands::VaePreviewPath;

fn surface() -> LatentControlSurface {
    LatentControlSurface::new([0.0, 0.0], vec![vec![1.0, 0.0], vec![0.0, 1.0]]).unwrap()
}

#[test]
fn duration_respects_latent_frame_cap() {
    let err = preview_latent_frames(10.0, 8, 2, 8).unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
    assert!(err.to_string().contains("limit is 8"));
}

#[test]
fn loop_path_returns_to_the_start_point() {
    let controls =
        build_preview_controls(PreviewPathPlan::LoopAxis { axis: 0 }, 2.0, 5, 1).unwrap();
    assert_eq!(controls.data(), &[-2.0, 0.0, 2.0, 0.0, -2.0]);
}

#[test]
fn resolved_path_proves_axis_presence() {
    let center = PreviewPathPlan::resolve(VaePreviewPath::Center, None, &surface()).unwrap();
    assert_eq!(center.axis(), None);
    assert_eq!(center.filename(), "center.wav");

    let sweep = PreviewPathPlan::resolve(VaePreviewPath::SweepAxis, Some(1), &surface()).unwrap();
    assert_eq!(sweep.axis(), Some(1));
    assert_eq!(sweep.filename(), "sweep-axis-000001.wav");
}
