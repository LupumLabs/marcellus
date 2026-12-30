use super::*;

#[test]
fn smoothness_gradient_is_severed_from_the_encoder() {
    let device = helena_model::cpu_device().autodiff();
    let (encoder, decoder, synth) = tiny_config().try_init(&device).unwrap().into_parts();

    let time = 4 * 8;
    let input: Tensor<3> = Tensor::from_data(
        TensorData::new(
            (0..time)
                .map(|i| (i as f32 * 0.3).sin() * 0.5)
                .collect::<Vec<f32>>(),
            [1, 1, time],
        ),
        &device,
    )
    .require_grad();
    let z = encoder.forward(input.clone()).unwrap().mean;

    let z0 = z.detach();
    let [b, c, f] = z0.dims();
    let delta: Tensor<3> =
        Tensor::from_data(TensorData::new(vec![0.1f32; b * c * f], [b, c, f]), &device);
    let decode = |latent: Tensor<3>| {
        decoder
            .forward(latent)
            .unwrap()
            .into_waveform(&synth)
            .unwrap()
    };
    let y0 = decode(z0.clone());
    let y_mid = decode(z0.clone() + delta.clone().mul_scalar(0.25));
    let y_far = decode(z0 + delta.mul_scalar(0.5));

    let penalty = InterpolationConsistency::new(
        MultiResolutionStftLoss::new(&[(16, 4)], &device).unwrap(),
        1.0,
        0.5,
    )
    .unwrap()
    .forward(y0, y_mid, y_far)
    .unwrap();
    assert!(
        penalty.clone().into_scalar::<f32>() > 0.0,
        "the probe must produce a non-trivial penalty for the test to discriminate"
    );

    let grads = penalty.backward();
    assert!(
        input.grad(&grads).is_none(),
        "smoothness must not flow back through the encoder (the anchor is detached)"
    );
}

#[test]
fn smoothness_enabled_trainer_steps_stay_finite() {
    let device = helena_model::cpu_device().autodiff();
    let smoothness = InterpolationConsistency::new(
        MultiResolutionStftLoss::new(&[(16, 4)], &device).unwrap(),
        0.1,
        0.5,
    )
    .unwrap();
    let mut t = VaeTrainerConfig::new()
        .with_learning_rate(1e-3)
        .init(
            &tiny_config(),
            objective(0.1),
            VaeBetaSchedule::Constant,
            Some(smoothness),
            VaeStepDiagnostics::none(),
            &device,
        )
        .unwrap();
    let stride = t.params().encoder().total_stride();
    let clip = WaveformBatch::mono(
        (0..4 * stride)
            .map(|i| (i as f32 * 0.3).sin() * 0.5)
            .collect(),
    )
    .unwrap();
    for _ in 0..4 {
        let loss = t.train_step(&clip).unwrap().loss();
        assert!(
            loss.is_finite(),
            "smoothness step produced a non-finite loss: {loss}"
        );
    }
}
