use helena::{ClipDuration, GuidanceScale, Temperature};

use crate::testutil::temporal_conditioning;

use super::*;

#[cfg(not(target_family = "wasm"))]
#[test]
fn generator_rejects_explicit_f32_weights_on_f64_defaults() {
    use burn::module::{Module, ModuleMapper, Param};
    use burn::tensor::{DType, FloatDType};

    struct ExplicitF32;
    impl ModuleMapper for ExplicitF32 {
        fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
            p.map(|t| t.cast(DType::F32))
        }
    }

    crate::testutil::with_fresh_device(|mut device| {
        device.configure(FloatDType::F64).unwrap();
        let model = MlpConfig::new(3, 4, 2).init(&device).map(&mut ExplicitF32);
        crate::validate_module_placement(&model, &device, DType::F32).unwrap();
        assert_eq!(device.settings().float_dtype, FloatDType::F64);
        let result = MlpGenerator::from_model(model, time_base_hz(10));
        assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("F32")));
    });
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn fresh_generator_rejects_f64_defaults() {
    crate::testutil::with_fresh_device(|mut device| {
        device.configure(burn::tensor::FloatDType::F64).unwrap();
        let config = MlpGeneratorConfig::new(2, 4, 2, time_base_hz(10));
        assert!(matches!(config.init(&device), Err(Error::Validation(msg)) if msg.contains("F32")));
        let dir = tempfile::tempdir().unwrap();
        let result = config.load_generator(dir.path().join("missing"), &device);
        assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("F32")));
    });
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn fresh_generator_commits_f32_defaults() {
    crate::testutil::with_fresh_device(|mut device| {
        let config = MlpGeneratorConfig::new(0, 4, 2, time_base_hz(10));
        config.init(&device).unwrap();
        assert!(matches!(
            device.configure(burn::tensor::FloatDType::F64),
            Err(burn::tensor::DeviceError::AlreadyInitialized { .. })
        ));
    });
}

#[test]
fn generator_config_rejects_impossible_widths() {
    let device = crate::cpu_device();
    let clock = time_base_hz(10);
    let overflow = MlpGeneratorConfig::new(usize::MAX, 4, 2, clock);
    assert!(
        matches!(overflow.init(&device), Err(Error::Validation(msg)) if msg.contains("overflows"))
    );
    let dir = tempfile::tempdir().unwrap();
    let result = overflow.load_generator(dir.path().join("missing"), &device);
    assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("overflows")));
    for (hidden, latent) in [(0, 2), (4, 0)] {
        let config = MlpGeneratorConfig::new(2, hidden, latent, clock);
        assert!(matches!(config.init(&device), Err(Error::Validation(_))));
    }
}

#[test]
fn mlp_forward_rejects_incompatible_feature_placement() {
    let device = crate::cpu_device();
    let model = MlpConfig::new(3, 4, 2).init(&device);
    let x = Tensor::<2>::ones([2, 3], &device);
    for bad in [
        x.clone().autodiff(),
        x.clone().cast(burn::tensor::DType::F64),
    ] {
        assert!(matches!(model.forward(bad), Err(Error::Validation(_))));
    }
    assert!(model.forward(x.clone().narrow(1, 0, 2)).is_err());
    assert_eq!(model.forward(x).unwrap().dims(), [2, 2]);
}

#[test]
fn cond_dim_zero_rejects_temporal_only_rather_than_ignoring_it() {
    // The baseline MLP consumes only z_global; a temporal-only input against a
    // zero-width MLP must error (missing z_global), never silently run
    // unconditional while dropping z_temporal.
    let g = generator(0, 2, 10);
    let temporal_only = temporal_conditioning(3, 2);
    assert!(matches!(
        g.generate(&temporal_only, &deterministic(1.0)),
        Err(Error::Validation(_))
    ));
}

#[test]
fn generation_param_newtypes_reject_illegal_values() {
    // The old per-`generate` temperature/guidance/duration rejections are now the
    // domain newtypes' construction gates (validated once, threaded thereafter).
    for bad in [f32::NAN, f32::INFINITY, -1.0, 0.0] {
        assert!(Temperature::new(bad).is_err(), "temperature {bad}");
        assert!(ClipDuration::new(bad).is_err(), "duration {bad}");
    }
    for bad in [f32::NAN, f32::INFINITY, -1.0] {
        assert!(GuidanceScale::new(bad).is_err(), "guidance {bad}");
    }
    // A too-large but finite duration is rejected at generation (too many frames).
    let g = generator(2, 2, 10);
    assert!(
        g.generate(&conditioning([0.0, 0.0]), &deterministic(1e30))
            .is_err()
    );
}

#[test]
fn rejects_guidance_scale_overflow() {
    // `GuidanceScale::new(1e30)` is valid (finite, non-negative); scaling a large
    // conditioning by it overflows to non-finite, which the generator catches after
    // scaling and names.
    let g = generator(2, 2, 10);
    let c = conditioning([3.0e38, -3.0e38]);
    match g.generate(&c, &at_guidance(1.0e30)).unwrap_err() {
        Error::Validation(msg) => {
            assert!(
                msg.contains("guidance"),
                "message should name guidance: {msg}"
            )
        }
        other => panic!("expected a validation error, got {other:?}"),
    }
}

#[test]
fn rejects_multi_item_batch() {
    let g = generator(2, 2, 10);
    // A two-item z_global is a batch; single-item generation is the contract.
    let batched =
        helena::GlobalLatent::new(helena::Tensor::new([2, 2], vec![0.0, 0.0, 1.0, 1.0]).unwrap())
            .unwrap();
    let cond = helena::Conditioning::new().with_global(batched);
    let err = g.generate(&cond, &deterministic(1.0)).unwrap_err();
    assert!(matches!(err, Error::Unsupported(_)));
}

#[test]
fn rejects_missing_and_mismatched_conditioning() {
    let g = generator(4, 2, 10);
    assert!(
        g.generate(&helena::Conditioning::default(), &deterministic(1.0))
            .is_err()
    );
    let err = g
        .generate(&conditioning([1.0, 2.0]), &deterministic(1.0))
        .unwrap_err();
    assert!(matches!(
        err,
        Error::Shape { expected, actual } if expected == vec![1, 4] && actual == vec![1, 2]
    ));
}

#[test]
fn direct_mlp_rejects_zero_hidden_width_before_materialization() {
    let device = crate::cpu_device();
    let model = MlpConfig::new(3, 0, 2).init(&device);
    let result = model.forward(Tensor::ones([1, 3], &device));
    assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("width")));
}

#[test]
fn generator_rejects_zero_hidden_width_before_projection() {
    let model = MlpConfig::new(3, 0, 2).init(&crate::cpu_device());
    let result = MlpGenerator::from_model(model, time_base_hz(10));
    assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("width")));
}

#[test]
fn generic_projection_and_serialization_handle_zero_fan_in() {
    use burn::module::Module;

    let device = crate::cpu_device().autodiff();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("weights.helw");
    for config in [MlpConfig::new(0, 4, 2), MlpConfig::new(3, 0, 2)] {
        let projected = config.init(&device).valid();
        assert!(projected.validate_widths().is_err());
        crate::weights::save_weights(&config.init(&device), &path).unwrap();
        let restored = crate::weights::load_weights(config.init(&device), &path).unwrap();
        assert!(restored.validate_widths().is_err());
    }
}

#[test]
fn mlp_rejects_zero_layer_widths_before_checkpoint_io() {
    let device = crate::cpu_device();
    let dir = tempfile::tempdir().unwrap();
    let path = dir.path().join("invalid.helw");
    for (input, hidden, output) in [(0, 4, 2), (3, 0, 2), (3, 4, 0)] {
        let config = MlpConfig::new(input, hidden, output);
        let save = config.init(&device).save_weights(&path);
        assert!(matches!(save, Err(Error::Validation(_))));
        assert!(!path.exists());
        assert!(matches!(
            config.load_weights(&path, &device),
            Err(Error::Validation(_))
        ));
    }
}

#[test]
fn from_model_rejects_zero_width_model() {
    let device = crate::cpu_device();
    let model = MlpConfig::new(0, 4, 2).init(&device);
    assert!(matches!(
        MlpGenerator::from_model(model, crate::testutil::time_base_hz(10)),
        Err(Error::Validation(_))
    ));
}
