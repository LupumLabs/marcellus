use super::*;

#[test]
fn weights_round_trip_preserves_forward() {
    let device = crate::cpu_device();
    device.seed(7);
    let config = MlpConfig::new(3, 5, 2);
    let original = config.init(&device);

    let x = Tensor::<2>::from_data(
        TensorData::new(vec![0.1, -0.2, 0.3, 0.4, 0.5, -0.6], [2, 3]),
        &device,
    );
    let expected = original.forward(x.clone()).unwrap().into_data();

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("weights.mpk");
    original.save_weights(&path).unwrap();
    assert!(path.exists());

    let restored = config.load_weights(&path, &device).unwrap();
    let actual = restored.forward(x).unwrap().into_data();
    actual.assert_eq(&expected, true);
}

#[test]
fn load_weights_rejects_shape_mismatch() {
    let device = crate::cpu_device();
    device.seed(0);
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("weights.mpk");
    MlpConfig::new(3, 5, 2)
        .init(&device)
        .save_weights(&path)
        .unwrap();

    for wrong in [
        MlpConfig::new(4, 5, 2),
        MlpConfig::new(3, 6, 2),
        MlpConfig::new(3, 5, 1),
    ] {
        assert!(
            matches!(
                wrong.load_weights(&path, &device),
                Err(Error::Checkpoint(_))
            ),
            "expected a checkpoint error for config {wrong:?}"
        );
    }
}

#[test]
fn load_weights_missing_file_is_io_error() {
    let device = crate::cpu_device();
    let missing = std::path::Path::new("/nonexistent/helena/weights.mpk");
    assert!(matches!(
        MlpConfig::new(3, 5, 2).load_weights(missing, &device),
        Err(Error::Io(_))
    ));
}

#[test]
fn load_generator_matches_manual_bridge() {
    let device = crate::cpu_device();
    device.seed(3);
    let config = MlpGeneratorConfig::new(2, 8, 4, crate::testutil::time_base_hz(10));

    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("gen.mpk");
    config
        .mlp_config()
        .unwrap()
        .init(&device)
        .save_weights(&path)
        .unwrap();

    let manual = MlpGenerator::from_model(
        config
            .mlp_config()
            .unwrap()
            .load_weights(&path, &device)
            .unwrap(),
        config.time_base,
    )
    .unwrap();
    let convenience = config.load_generator(&path, &device).unwrap();

    let c = conditioning([0.3, -0.4]);
    let p = deterministic(1.0);
    assert_eq!(
        manual.generate(&c, &p).unwrap(),
        convenience.generate(&c, &p).unwrap()
    );
}
