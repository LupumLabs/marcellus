use super::*;

#[test]
fn projects_control_path_into_full_latents() {
    let surface = LatentControlSurface::with_axis_gains(
        [1.0, 10.0],
        vec![vec![2.0, 0.0], vec![0.0, -1.0]],
        [1.0, 0.5],
    )
    .unwrap();
    let controls = Tensor::new([2, 2], vec![0.5, 2.0, -1.0, 0.0]).unwrap();

    let seq = surface.project_path(&controls).unwrap();

    assert_eq!((seq.frames(), seq.dim()), (2, 2));
    assert_eq!(seq.values(), vec![2.0, 9.0, -1.0, 10.0]);
}

#[test]
fn active_rank_parts_use_empirical_standard_deviation_gains() {
    let surface =
        LatentControlSurface::from_active_rank_parts(&[10.0, -1.0], &[vec![1.0, 0.0]], &[4.0], 5)
            .unwrap();
    let controls = Tensor::new([1, 1], vec![0.5]).unwrap();

    assert_eq!(surface.axis_gains(), &[2.0]);
    assert_eq!(
        surface.project_path(&controls).unwrap().values(),
        vec![11.0, -1.0]
    );
}

#[test]
fn zero_axis_surface_repeats_the_mean_for_empty_control_frames() {
    let surface = LatentControlSurface::new([1.0, -2.0], Vec::<Vec<f32>>::new()).unwrap();
    let controls = Tensor::new([3, 0], Vec::<f32>::new()).unwrap();

    let seq = surface.project_path(&controls).unwrap();

    assert_eq!(seq.values(), vec![1.0, -2.0, 1.0, -2.0, 1.0, -2.0]);
}

#[test]
fn rejects_invalid_surface_and_control_shapes() {
    assert!(LatentControlSurface::new([], Vec::<Vec<f32>>::new()).is_err());
    assert!(LatentControlSurface::new([0.0], vec![vec![0.0]]).is_err());
    assert!(LatentControlSurface::new([0.0], vec![vec![f32::NAN]]).is_err());
    assert!(LatentControlSurface::with_axis_gains([0.0], vec![vec![1.0]], [0.0]).is_err());
    assert!(LatentControlSurface::from_active_rank_parts(&[0.0], &[vec![1.0]], &[], 2).is_err());
    assert!(LatentControlSurface::from_active_rank_parts(&[f64::INFINITY], &[], &[], 2).is_err());

    let surface = LatentControlSurface::new([0.0], vec![vec![1.0]]).unwrap();
    assert!(
        surface
            .project_path(&Tensor::new([0, 1], Vec::<f32>::new()).unwrap())
            .is_err()
    );
    assert!(
        surface
            .project_path(&Tensor::new([1, 2], vec![0.0, 1.0]).unwrap())
            .is_err()
    );
    assert!(
        surface
            .project_path(&Tensor::new([1, 1], vec![f32::NAN]).unwrap())
            .is_err()
    );
}

#[test]
fn scans_wavetable_cyclically() {
    let table = LatentWavetable::new(Tensor::new([2, 1], vec![0.0, 10.0]).unwrap()).unwrap();

    let controls = table.scan_controls(&[0.0, 0.25, 0.5, 0.75, 1.0]).unwrap();

    assert_eq!(controls.shape(), &[5, 1]);
    assert_eq!(controls.data(), &[0.0, 5.0, 10.0, 5.0, 0.0]);
}

#[test]
fn scans_wavetable_into_projected_latents() {
    let surface = LatentControlSurface::new([1.0, 2.0], vec![vec![0.0, 1.0]]).unwrap();
    let table = LatentWavetable::new(Tensor::new([2, 1], vec![0.0, 4.0]).unwrap()).unwrap();

    let seq = table.scan_latents(&surface, &[0.25, 0.75]).unwrap();

    assert_eq!(seq.values(), vec![1.0, 4.0, 1.0, 4.0]);
}

#[test]
fn wavetable_rejects_bad_inputs() {
    assert!(LatentWavetable::new(Tensor::new([0, 1], Vec::<f32>::new()).unwrap()).is_err());
    assert!(LatentWavetable::new(Tensor::new([1, 1], vec![f32::INFINITY]).unwrap()).is_err());

    let table = LatentWavetable::new(Tensor::new([1, 2], vec![0.0, 0.0]).unwrap()).unwrap();
    assert!(table.scan_controls(&[]).is_err());
    assert!(table.scan_controls(&[f32::NAN]).is_err());

    let surface = LatentControlSurface::new([0.0], vec![vec![1.0]]).unwrap();
    assert!(table.scan_latents(&surface, &[0.0]).is_err());
}
