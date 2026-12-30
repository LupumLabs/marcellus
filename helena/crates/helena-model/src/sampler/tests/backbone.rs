use super::*;

struct ZeroDenoiser {
    latent_dim: usize,
    cond_dim: usize,
    time_dim: usize,
    device: Device,
}

impl Denoiser for ZeroDenoiser {
    fn forward(
        &self,
        x_t: Tensor<2>,
        _level: NoiseLevel,
        _cond: DeviceConditioning,
    ) -> helena::Result<Tensor<2>> {
        Ok(Tensor::zeros(x_t.dims(), &self.device))
    }

    fn dims(&self) -> (usize, usize, usize) {
        (self.latent_dim, self.cond_dim, self.time_dim)
    }

    fn validate_parameters(&self, _: &Device) -> helena::Result<()> {
        Ok(())
    }

    fn device(&self) -> Device {
        self.device.clone()
    }
}

struct MisshapenDenoiser {
    device: Device,
}

impl Denoiser for MisshapenDenoiser {
    fn forward(
        &self,
        x_t: Tensor<2>,
        _level: NoiseLevel,
        _cond: DeviceConditioning,
    ) -> helena::Result<Tensor<2>> {
        let [frames, _] = x_t.dims();
        Ok(Tensor::zeros([frames * 2, 1], &self.device))
    }

    fn dims(&self) -> (usize, usize, usize) {
        (2, 2, 8)
    }

    fn validate_parameters(&self, _: &Device) -> helena::Result<()> {
        Ok(())
    }

    fn device(&self) -> Device {
        self.device.clone()
    }
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn parameter_free_sampler_commits_device_defaults() {
    crate::testutil::with_fresh_device(|mut device| {
        let denoiser = ZeroDenoiser {
            latent_dim: 3,
            cond_dim: 2,
            time_dim: 8,
            device: device.clone(),
        };
        DiffusionGenerator::new(
            denoiser,
            identity_norm(3),
            CosineSchedule::default(),
            time_base_hz(10),
            steps(),
        )
        .unwrap();
        assert!(matches!(
            device.configure(burn::tensor::FloatDType::F64),
            Err(burn::tensor::DeviceError::AlreadyInitialized { .. })
        ));
    });
}

#[test]
fn sampler_runs_over_an_arbitrary_backbone() {
    let g = DiffusionGenerator::new(
        ZeroDenoiser {
            latent_dim: 3,
            cond_dim: 2,
            time_dim: 8,
            device: crate::cpu_device(),
        },
        identity_norm(3),
        CosineSchedule::default(),
        time_base_hz(10),
        steps(),
    )
    .unwrap();
    let latent = g
        .generate(&conditioning([0.5, -0.5]), &deterministic(2.0))
        .unwrap();
    assert_eq!((latent.repr().frames(), latent.repr().dim()), (20, 3));
}

#[test]
fn rejects_backbone_velocity_of_wrong_shape() {
    let g = DiffusionGenerator::new(
        MisshapenDenoiser {
            device: crate::cpu_device(),
        },
        identity_norm(2),
        CosineSchedule::default(),
        time_base_hz(10),
        steps(),
    )
    .unwrap();
    let err = g
        .generate(&conditioning([0.5, -0.5]), &deterministic(1.0))
        .unwrap_err();
    assert!(
        matches!(&err, Error::Validation(msg) if msg.contains("velocity")),
        "expected a velocity-shape validation error, got {err:?}"
    );
}

#[test]
fn guidance_rejects_invalid_velocities_before_blending() {
    use std::cell::Cell;

    struct MixedPredictions<'a> {
        calls: &'a Cell<usize>,
        invalid_call: usize,
        invalid: Tensor<2>,
    }

    impl Denoiser for MixedPredictions<'_> {
        fn forward(
            &self,
            x_t: Tensor<2>,
            _: NoiseLevel,
            _: DeviceConditioning,
        ) -> helena::Result<Tensor<2>> {
            self.calls.set(self.calls.get() + 1);
            Ok(if self.calls.get() == self.invalid_call {
                self.invalid.clone()
            } else {
                x_t
            })
        }

        fn dims(&self) -> (usize, usize, usize) {
            (2, 2, 8)
        }

        fn validate_parameters(&self, _: &Device) -> helena::Result<()> {
            Ok(())
        }

        fn device(&self) -> Device {
            crate::cpu_device()
        }
    }

    let device = crate::cpu_device();
    let valid = Tensor::<2>::zeros([10, 2], &device);
    for invalid_call in [1, 2] {
        for (invalid, expected) in [
            (valid.clone().narrow(1, 0, 1), "shape"),
            (valid.clone().cast(burn::tensor::DType::F64), "F32"),
            (valid.clone().autodiff(), "autodiff"),
        ] {
            let calls = Cell::new(0);
            let generator = DiffusionGenerator::new(
                MixedPredictions {
                    calls: &calls,
                    invalid_call,
                    invalid,
                },
                identity_norm(2),
                CosineSchedule::default(),
                time_base_hz(10),
                steps(),
            )
            .unwrap();
            let err = generator
                .generate(
                    &conditioning([0.5, -0.5]),
                    &crate::testutil::seeded_guided(1.0, 11, 1.0, 2.0),
                )
                .unwrap_err();
            assert!(
                matches!(&err, Error::Validation(msg) if msg.contains(expected)),
                "expected {expected} rejection, got {err:?}"
            );
            assert_eq!(calls.get(), invalid_call);
        }
    }
}

#[test]
fn sampler_rejects_mapped_mlp_output_before_sampling() {
    use burn::module::{ModuleMapper, Param};

    struct MoveOutput;
    impl ModuleMapper for MoveOutput {
        fn map_float<const D: usize>(&mut self, param: Param<Tensor<D>>) -> Param<Tensor<D>> {
            // Only the output matrix has a two-wide axis.
            if D == 2 && param.dims().contains(&2) {
                param.map(|weight| weight.autodiff())
            } else {
                param
            }
        }
    }

    let device = crate::cpu_device();
    let denoiser = MlpDenoiserConfig::new(2, 2, 8, 16)
        .init(&device)
        .map(&mut MoveOutput);
    assert!(crate::same_execution_device(&denoiser.device(), &device));
    let result = DiffusionGenerator::new(
        denoiser,
        identity_norm(2),
        CosineSchedule::default(),
        time_base_hz(10),
        steps(),
    );
    assert!(
        matches!(result, Err(Error::Validation(message)) if message.contains("parameter") && message.contains("autodiff"))
    );
}

#[test]
fn sampler_rejects_training_context_before_forward() {
    let result = DiffusionGenerator::new(
        ZeroDenoiser {
            latent_dim: 3,
            cond_dim: 2,
            time_dim: 8,
            device: crate::cpu_device().autodiff(),
        },
        identity_norm(3),
        CosineSchedule::default(),
        time_base_hz(10),
        steps(),
    );
    assert!(matches!(result, Err(Error::Validation(message)) if message.contains("autodiff")));
}
