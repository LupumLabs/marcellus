use super::*;

fn config() -> WaveformMlpConfig {
    WaveformMlpConfig::new(2, 8, 2, 4)
}

#[test]
fn validation_rejects_invalid_resource_shapes() {
    assert!(WaveformMlpConfig::new(0, 8, 1, 4).validate().is_err());
    assert!(
        WaveformMlpConfig::new(MAX_CHANNELS + 1, 8, 1, 4)
            .validate()
            .is_err()
    );
    assert!(WaveformMlpConfig::new(1, 0, 1, 4).validate().is_err());
    assert!(WaveformMlpConfig::new(1, 8, 0, 4).validate().is_err());
    assert!(
        WaveformMlpConfig::new(1, 8, MAX_HIDDEN_LAYERS + 1, 4)
            .validate()
            .is_err()
    );
    assert!(WaveformMlpConfig::new(1, 8, 1, 0).validate().is_err());
    assert!(
        WaveformMlpConfig::new(1, 8, 1, MAX_FOURIER_BANDS + 1)
            .validate()
            .is_err()
    );
    assert!(
        WaveformMlpConfig::new(1, 8, 1, 4)
            .with_global_fourier_bands(MAX_FOURIER_BANDS + 1)
            .validate()
            .is_err()
    );
}

#[test]
fn coordinate_features_are_bounded_and_shaped() {
    let model = config().try_init(&crate::cpu_device()).unwrap();
    let features = model.coordinate_features(5).unwrap();
    assert_eq!(features.len(), 5 * model.input_dim());
    assert_eq!(features[0], -1.0);
    assert_eq!(features[4 * model.input_dim()], 1.0);
    assert!(
        features
            .iter()
            .all(|v| v.is_finite() && (-1.0..=1.0).contains(v))
    );
}

#[test]
fn sampled_coordinate_features_keep_full_timeline_coordinates() {
    let model = config().try_init(&crate::cpu_device()).unwrap();
    let features = model.coordinate_features_for_frames(5, &[0, 2, 4]).unwrap();
    assert_eq!(features.len(), 3 * model.input_dim());
    assert_eq!(features[0], -1.0);
    assert_eq!(features[model.input_dim()], 0.0);
    assert_eq!(features[2 * model.input_dim()], 1.0);
    assert!(
        model
            .coordinate_features_for_frames(5, &[5])
            .unwrap_err()
            .to_string()
            .contains("exceeds target frame count")
    );
}

#[test]
fn local_global_features_append_source_timeline_coordinates() {
    let model = config()
        .with_global_fourier_bands(2)
        .try_init(&crate::cpu_device())
        .unwrap();
    assert_eq!(model.input_dim(), (1 + 2 * 4) + (1 + 2 * 2));
    let local_width = 1 + 2 * model.fourier_bands();
    let features = model
        .coordinate_features_for_coordinates(&[
            WaveformFrameCoordinate::new(0, 5, 0, 9).unwrap(),
            WaveformFrameCoordinate::new(0, 5, 4, 9).unwrap(),
        ])
        .unwrap();

    assert_eq!(features.len(), 2 * model.input_dim());
    assert_eq!(features[0], -1.0);
    assert_eq!(features[local_width], -1.0);
    assert_eq!(features[model.input_dim()], -1.0);
    assert_eq!(features[model.input_dim() + local_width], 0.0);
}

#[test]
fn forward_frames_preserves_frame_and_channel_count() {
    let model = config().try_init(&crate::cpu_device()).unwrap();
    let y = model.forward_frames(17).unwrap();
    assert_eq!(y.dims(), [17, 2]);
}

#[test]
fn forward_frame_indices_preserves_selected_count_and_channels() {
    let model = config().try_init(&crate::cpu_device()).unwrap();
    let y = model.forward_frame_indices(17, &[0, 8, 16]).unwrap();
    assert_eq!(y.dims(), [3, 2]);
}

#[test]
fn waveform_forward_rejects_incompatible_feature_placement() {
    let device = crate::cpu_device();
    let model = config().try_init(&device).unwrap();
    let x = Tensor::<2>::ones([2, model.input_dim()], &device);
    for bad in [
        x.clone().autodiff(),
        x.clone().cast(burn::tensor::DType::F64),
    ] {
        assert!(matches!(model.forward(bad), Err(Error::Validation(_))));
    }
    assert!(model.forward(x.clone().narrow(1, 0, 1)).is_err());
    assert_eq!(model.forward(x).unwrap().dims(), [2, model.channels()]);
}

#[test]
fn coordinate_rendering_rejects_mapped_hidden_projections() {
    let device = crate::cpu_device();
    let model = config().try_init(&device).unwrap();
    let coordinates = [WaveformFrameCoordinate::global(5, 4).unwrap()];
    for weight in [
        model.hidden[1].weight.clone().map(|w| w.autodiff()),
        model.hidden[1]
            .weight
            .clone()
            .map(|w| w.cast(burn::tensor::DType::F64)),
    ] {
        let mut mixed = model.clone();
        mixed.hidden[1].weight = weight;
        assert!(crate::same_execution_device(&mixed.device(), &device));
        for result in [
            mixed.forward(Tensor::ones([5, mixed.input_dim()], &device)),
            mixed.forward_frames(5),
            mixed.forward_frame_indices(5, &[4]),
            mixed.forward_coordinates(&coordinates),
        ] {
            assert!(matches!(result, Err(Error::Validation(_))));
        }
    }
}

#[test]
fn waveform_rejects_invalid_latents_and_oversized_weights_before_initialization() {
    let device = crate::cpu_device();
    let mut model = config().with_latent_dim(1).try_init(&device).unwrap();
    model.hidden[1].weight = burn::module::Param::uninitialized(
        model.hidden[1].weight.id,
        |_, _| panic!("oversized projection initialized"),
        device.clone(),
        true,
        [32_768, 32_768].into(),
    );
    let coordinates = [WaveformFrameCoordinate::global(1, 0).unwrap()];
    let z = Tensor::<2>::ones([1, 1], &device);
    assert!(matches!(
        model.forward_coordinate_latents(&coordinates, z.clone().autodiff()),
        Err(Error::Validation(msg)) if msg.contains("waveform latents")
    ));
    assert!(matches!(
        model.forward_coordinate_latents(&coordinates, z),
        Err(Error::Validation(msg)) if msg.contains("weight capacity")
    ));
    assert!(!model.output.weight.is_initialized());
    assert!(!model.hidden[0].weight.is_initialized());
}

#[test]
fn waveform_latents_require_matching_coordinates_and_projections() {
    let device = crate::cpu_device();
    let mut model = config().with_latent_dim(3).try_init(&device).unwrap();
    let coordinates = [
        WaveformFrameCoordinate::global(5, 0).unwrap(),
        WaveformFrameCoordinate::global(5, 4).unwrap(),
    ];
    let latents = Tensor::<2>::ones([2, 3], &device);
    for bad in [
        latents.clone().autodiff(),
        latents.clone().cast(burn::tensor::DType::F64),
    ] {
        assert!(matches!(
            model.forward_coordinate_latents(&coordinates, bad),
            Err(Error::Validation(_))
        ));
    }
    let output = model
        .forward_coordinate_latents(&coordinates, latents.clone())
        .unwrap();
    assert_eq!(output.dims(), [2, 2]);

    // The output weight still selects the original coordinate device.
    model.hidden[0].weight = model.hidden[0]
        .weight
        .clone()
        .map(|weight| weight.autodiff());
    assert!(matches!(
        model.forward_coordinate_latents(&coordinates, latents),
        Err(Error::Validation(_))
    ));
}

#[test]
fn forward_coordinates_preserves_selected_count_and_channels() {
    let model = config()
        .with_global_fourier_bands(2)
        .try_init(&crate::cpu_device())
        .unwrap();
    let y = model
        .forward_coordinates(&[
            WaveformFrameCoordinate::new(0, 4, 0, 8).unwrap(),
            WaveformFrameCoordinate::new(3, 4, 7, 8).unwrap(),
        ])
        .unwrap();
    assert_eq!(y.dims(), [2, 2]);
}

fn explicit_f64(model: &WaveformMlp, features: Vec<f32>) -> Tensor<2> {
    let width = model.coordinate_dim();
    let rows = features.len() / width;
    Tensor::<2>::from_data(TensorData::new(features, [rows, width]), &model.device())
        .cast(burn::tensor::DType::F64)
}

#[test]
fn mapped_waveform_coordinates_use_projection_precision() {
    use burn::tensor::{DType, FloatDType};
    let device = crate::cpu_device();
    assert_eq!(device.settings().float_dtype, FloatDType::F32);
    let model = config()
        .with_global_fourier_bands(2)
        .try_init(&device)
        .unwrap()
        .map(&mut crate::testutil::WiderWeights);
    let indices = [6, 0, 2, 6];
    let coordinates = [
        WaveformFrameCoordinate::new(0, 4, 3, 8).unwrap(),
        WaveformFrameCoordinate::new(3, 4, 6, 8).unwrap(),
    ];
    for (actual, features) in [
        (model.forward_frames(7), model.coordinate_features(7)),
        (
            model.forward_frame_indices(7, &indices),
            model.coordinate_features_for_frames(7, &indices),
        ),
        (
            model.forward_coordinates(&coordinates),
            model.coordinate_features_for_coordinates(&coordinates),
        ),
    ] {
        let expected = model
            .forward(explicit_f64(&model, features.unwrap()))
            .unwrap();
        let actual = actual.unwrap();
        assert_eq!(actual.dtype(), DType::F64);
        assert_eq!(actual.into_data(), expected.into_data());
    }
}

#[test]
fn mapped_waveform_latents_use_projection_precision() {
    use burn::tensor::DType;
    let device = crate::cpu_device();
    let mut model = config()
        .with_latent_dim(2)
        .try_init(&device)
        .unwrap()
        .map(&mut crate::testutil::WiderWeights);
    let coords = [WaveformFrameCoordinate::global(5, 3).unwrap()];
    let features = model.coordinate_features_for_coordinates(&coords).unwrap();
    let z = Tensor::from_data(
        TensorData::new(vec![0.125_f64, -0.75], [1, 2]),
        (&device, DType::F64),
    );
    let input = Tensor::cat(vec![explicit_f64(&model, features), z.clone()], 1);
    let expected = model.forward(input).unwrap();
    let actual = model
        .forward_coordinate_latents(&coords, z.clone())
        .unwrap();
    assert_eq!(actual.dtype(), DType::F64);
    assert_eq!(actual.into_data(), expected.into_data());

    for bad in [z.clone().cast(DType::F32), z.clone().autodiff()] {
        assert!(matches!(model.forward_coordinate_latents(&coords, bad),
            Err(Error::Validation(e)) if e.contains("waveform latents")));
    }
    let hidden = &mut model.hidden[1].weight;
    *hidden = hidden.clone().map(|w| w.cast(DType::F32));
    assert!(matches!(
        model.forward_coordinate_latents(&coords, z),
        Err(Error::Validation(_))
    ));
}

#[test]
fn coordinate_upload_checks_capacity_before_resolving_projection() {
    let device = crate::cpu_device();
    let mut model = config().try_init(&device).unwrap();
    model.output.weight = burn::module::Param::uninitialized(
        model.output.weight.id,
        |_, _| panic!("output initialized before capacity check"),
        device,
        true,
        [32_768, 32_768].into(),
    );
    let coords = [WaveformFrameCoordinate::global(1, 0).unwrap()];
    for render in [
        model.forward_frames(1),
        model.forward_frame_indices(1, &[0]),
        model.forward_coordinates(&coords),
    ] {
        assert!(matches!(render, Err(Error::Validation(e)) if e.contains("weight capacity")));
    }
    assert!(!model.hidden[0].weight.is_initialized());
}
