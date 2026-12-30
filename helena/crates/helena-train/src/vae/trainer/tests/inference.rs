use super::*;

#[test]
fn trained_vae_projects_to_inference_backend() {
    let t = trainer(0.1, 1e-3);
    let vae = t.trained_vae();
    let stride = vae.encoder().total_stride();
    assert_eq!(stride, 8);
    assert_eq!(vae.encoder().latent_dim(), 2);
    assert_eq!(vae.decoder().bands(), 4);

    let x = Tensor::<3>::from_data(
        TensorData::new(vec![0.1f32; stride], [1, 1, stride]),
        &helena_model::cpu_device(),
    );
    let output = vae.decode(vae.encode(x).unwrap().mean).unwrap();
    assert_eq!(output.dims(), [1, 1, stride]);
    assert!(!output.is_autodiff());
}

#[test]
fn stereo_trainer_step_is_finite() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let mut t = VaeTrainerConfig::new()
        .with_learning_rate(1e-3)
        .init(
            &tiny_stereo_config(),
            objective(0.1),
            VaeBetaSchedule::Constant,
            None,
            VaeStepDiagnostics::none(),
            &device,
        )
        .unwrap();
    let stride = t.params().encoder().total_stride();
    let frames = 4 * stride;
    let samples: Vec<f32> = (0..frames)
        .flat_map(|i| {
            let left = (i as f32 * 0.3).sin() * 0.5;
            let right = (i as f32 * 0.17).cos() * 0.25;
            [left, right]
        })
        .collect();
    let loss = t
        .train_step(&WaveformBatch::new(2, samples).unwrap())
        .unwrap()
        .loss();
    assert!(loss.is_finite(), "stereo VAE step produced {loss}");
}
