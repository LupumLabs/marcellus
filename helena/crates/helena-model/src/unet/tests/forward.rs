use super::*;

#[test]
fn forward_emits_velocity_of_xt_shape() {
    let d = denoiser(3, 2, 8);
    let v = d
        .forward(
            ramp([10, 3]),
            level(0.4),
            Conditioning::clip(tensor([10, 2], vec![0.5; 20])),
        )
        .unwrap();
    assert_eq!(v.dims(), [10, 3]);
}

#[test]
fn forward_handles_frame_counts_not_a_multiple_of_the_downsample_factor() {
    let d = denoiser(2, 1, 6);
    for frames in [1usize, 2, 5, 7, 16, 23] {
        let v = d
            .forward(
                ramp([frames, 2]),
                level(0.5),
                Conditioning::clip(tensor([frames, 1], vec![0.25; frames])),
            )
            .unwrap();
        assert_eq!(v.dims(), [frames, 2], "frames = {frames}");
    }
}

#[test]
fn unet_rejects_incompatible_inputs_and_late_parameters_before_forward() {
    let mut d = denoiser(2, 2, 8);
    let x = ramp([8, 2]);
    for (latent, global) in [
        (x.clone().autodiff(), x.clone()),
        (x.clone(), x.clone().cast(burn::tensor::DType::F64)),
    ] {
        assert!(matches!(
            d.forward(latent, level(0.5), Conditioning::clip(global)),
            Err(Error::Validation(_))
        ));
    }
    d.head_conv.weight = d.head_conv.weight.map(Tensor::autodiff);
    assert!(matches!(
        d.forward(x.clone(), level(0.5), Conditioning::clip(x)),
        Err(Error::Validation(message)) if message.contains("parameter")
    ));
}

#[test]
fn forward_is_deterministic() {
    let d = denoiser(2, 2, 6);
    let x = ramp([6, 2]);
    let c = tensor(
        [6, 2],
        vec![1.0, 0.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.0, 1.0, 0.0],
    );
    let a = d
        .forward(x.clone(), level(0.3), Conditioning::clip(c.clone()))
        .unwrap()
        .into_data();
    let b = d
        .forward(x, level(0.3), Conditioning::clip(c))
        .unwrap()
        .into_data();
    a.assert_eq(&b, true);
}

#[test]
fn forward_mixes_latent_frames_across_time() {
    let d = denoiser(2, 1, 6);
    let frames = 12;
    let cond = tensor([frames, 1], vec![0.3; frames]);
    let base = ramp([frames, 2]);
    let baseline = d
        .forward(base.clone(), level(0.5), Conditioning::clip(cond.clone()))
        .unwrap()
        .into_data();

    let mut bumped: Vec<f32> = base.into_data().try_to_vec().unwrap();
    bumped[(frames / 2) * 2] += 1.0;
    let perturbed = d
        .forward(
            tensor([frames, 2], bumped),
            level(0.5),
            Conditioning::clip(cond),
        )
        .unwrap()
        .into_data();

    let a = baseline.as_slice::<f32>().unwrap();
    let b = perturbed.as_slice::<f32>().unwrap();
    let far = 0;
    assert!(
        (a[far * 2] - b[far * 2]).abs() > 1e-6 || (a[far * 2 + 1] - b[far * 2 + 1]).abs() > 1e-6,
        "a single-frame perturbation must propagate to distant frames"
    );
}

#[test]
fn noise_level_changes_output() {
    let d = denoiser(2, 2, 8);
    let x = ramp([8, 2]);
    let c = tensor([8, 2], vec![0.5; 16]);
    let lo = d
        .forward(x.clone(), level(0.1), Conditioning::clip(c.clone()))
        .unwrap()
        .into_data();
    let hi = d
        .forward(x, level(0.9), Conditioning::clip(c))
        .unwrap()
        .into_data();
    assert!(
        lo.as_slice::<f32>()
            .unwrap()
            .iter()
            .zip(hi.as_slice::<f32>().unwrap())
            .any(|(a, b)| (a - b).abs() > 1e-6),
        "different noise levels should change the velocity"
    );
}

#[test]
fn conditioning_changes_output() {
    let d = denoiser(2, 3, 6);
    let x = ramp([8, 2]);
    let a = d
        .forward(
            x.clone(),
            level(0.5),
            Conditioning::clip(tensor([8, 3], vec![1.0; 24])),
        )
        .unwrap()
        .into_data();
    let b = d
        .forward(
            x,
            level(0.5),
            Conditioning::clip(tensor([8, 3], vec![-1.0; 24])),
        )
        .unwrap()
        .into_data();
    assert!(
        a.as_slice::<f32>()
            .unwrap()
            .iter()
            .zip(b.as_slice::<f32>().unwrap())
            .any(|(x, y)| (x - y).abs() > 1e-6),
        "different conditioning should change the velocity"
    );
}

#[test]
fn dims_and_device_report_configured_values() {
    let d = denoiser(5, 3, 8);
    assert_eq!(d.dims(), (5, 3, 8));
    assert_eq!(<UNetDenoiser as Denoiser>::device(&d), crate::cpu_device());
}
