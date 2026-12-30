use burn::module::{ModuleMapper, Param};
use burn::prelude::{Device, Module, Tensor};
use burn::tensor::DType;
use helena_model::{Conditioning as DeviceConditioning, Denoiser};

use super::*;

#[test]
fn rejects_temporal_against_a_non_attention_backbone() {
    let mut t = trainer(2, 2, identity_norm(2));
    let b = batch_with_temporal(&[1.0, -1.0], &[0.0; 4], 2, 2, &[0.1; 6], 3, 2);
    assert!(matches!(t.train_step(&b), Err(Error::Unsupported(_))));
}

#[test]
fn init_rejects_dim_mismatch() {
    let device = helena_model::cpu_device().autodiff();
    // The normalization/latent-dim mismatch now surfaces as full shapes.
    assert!(matches!(
        DiffusionTrainerConfig::new(2, 2, 8, 16).init(
            identity_norm(3),
            helena::diffusion::CosineSchedule::default(),
            &device,
        ),
        Err(Error::Shape { expected, actual }) if expected == vec![2] && actual == vec![3]
    ));
}

#[test]
fn init_rejects_bad_hyperparameters() {
    let device = helena_model::cpu_device().autodiff();
    for bad_lr in [f64::NAN, 0.0, -1.0, f64::INFINITY] {
        assert!(matches!(
            DiffusionTrainerConfig::new(2, 2, 8, 16)
                .with_learning_rate(bad_lr)
                .init(
                    identity_norm(2),
                    helena::diffusion::CosineSchedule::default(),
                    &device
                ),
            Err(Error::Validation(_))
        ));
    }
    for bad_p in [-0.1, 1.1, f64::NAN] {
        assert!(matches!(
            DiffusionTrainerConfig::new(2, 2, 8, 16)
                .with_cond_dropout_prob(bad_p)
                .init(
                    identity_norm(2),
                    helena::diffusion::CosineSchedule::default(),
                    &device
                ),
            Err(Error::Validation(_))
        ));
    }
    assert!(matches!(
        DiffusionTrainerConfig::new(2, 2, 0, 16).init(
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
            &device
        ),
        Err(Error::Validation(_))
    ));
}

#[test]
fn init_rejects_bad_min_snr_gamma() {
    let device = helena_model::cpu_device().autodiff();
    for bad in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        assert!(matches!(
            DiffusionTrainerConfig::new(2, 2, 8, 16)
                .with_min_snr_gamma(Some(bad))
                .init(
                    identity_norm(2),
                    helena::diffusion::CosineSchedule::default(),
                    &device
                ),
            Err(Error::Validation(_))
        ));
    }
    // None (the default) and a valid clip both construct.
    assert!(
        DiffusionTrainerConfig::new(2, 2, 8, 16)
            .with_min_snr_gamma(Some(5.0))
            .init(
                identity_norm(2),
                helena::diffusion::CosineSchedule::default(),
                &device
            )
            .is_ok()
    );
}

// The old `rejects_token_target_and_stays_usable` test is DELETED as unrepresentable:
// `TrainBatch::target` is a `Latent<Continuous>` now, so a token target cannot be
// constructed — the "diffusion trainer expects a continuous target" runtime rejection is
// gone with the `AudioLatent` enum that hosted it (the kind is a type parameter).

#[test]
fn rejects_empty_target_and_non_finite_is_unrepresentable() {
    let mut t = trainer(2, 2, identity_norm(2));

    // A non-finite target is now unrepresentable: `FrameSeq` rejects NaN at
    // construction, so it can never reach `train_step`.
    assert!(FrameSeq::new(1, 2, vec![f32::NAN, 0.0]).is_err());

    // A zero-frame (empty) target *is* representable (emptiness is structural on
    // `FrameSeq`), and the trainer rejects it at step time.
    let empty = TrainBatch {
        conditioning: conditioning(&[0.0, 0.0]),
        target: Latent::<Continuous>::new(FrameSeq::new(0, 2, vec![]).unwrap(), time_base()),
    };
    assert!(matches!(t.train_step(&empty), Err(Error::Validation(_))));
}

#[test]
fn rejects_oversized_step() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let cond_dim = 1000;
    let mut t = DiffusionTrainerConfig::new(2, cond_dim, 8, 16)
        .init(
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
            &device,
        )
        .unwrap();
    let frames = 70_000;
    let batch = TrainBatch {
        conditioning: conditioning(&vec![0.1; cond_dim]),
        target: Latent::<Continuous>::new(
            FrameSeq::new(frames, 2, vec![0.0; frames * 2]).unwrap(),
            time_base(),
        ),
    };
    assert!(matches!(t.train_step(&batch), Err(Error::Validation(_))));
}

#[test]
fn validates_conditioning_regardless_of_dropout() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let mut t = DiffusionTrainerConfig::new(2, 2, 8, 16)
        .with_cond_dropout_prob(1.0)
        .init(
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
            &device,
        )
        .unwrap();
    let no_cond = TrainBatch {
        conditioning: Conditioning::default(),
        target: Latent::<Continuous>::new(
            FrameSeq::new(2, 2, vec![0.1, -0.2, 0.3, -0.4]).unwrap(),
            time_base(),
        ),
    };
    assert!(matches!(t.train_step(&no_cond), Err(Error::Validation(_))));

    let wrong_width = TrainBatch {
        conditioning: conditioning(&[1.0, 2.0, 3.0]),
        target: Latent::<Continuous>::new(
            FrameSeq::new(2, 2, vec![0.1, -0.2, 0.3, -0.4]).unwrap(),
            time_base(),
        ),
    };
    assert!(matches!(
        t.train_step(&wrong_width),
        Err(Error::Shape { .. })
    ));
}

#[derive(Clone, Copy, Debug)]
enum InvalidVelocity {
    Broadcast,
    Constant,
    TrackedConstant,
}

fn rejected_velocity(output: InvalidVelocity) -> Error {
    #[derive(Module, Debug)]
    struct InvalidDenoiser {
        inner: MlpDenoiser,
        #[module(skip)]
        output: InvalidVelocity,
    }

    impl Denoiser for InvalidDenoiser {
        fn forward(
            &self,
            x_t: Tensor<2>,
            level: helena::diffusion::NoiseLevel,
            cond: DeviceConditioning,
        ) -> helena::Result<Tensor<2>> {
            match self.output {
                InvalidVelocity::Broadcast => {
                    Ok(self.inner.forward(x_t, level, cond)?.narrow(1, 0, 1))
                }
                InvalidVelocity::Constant => Ok(x_t.zeros_like()),
                InvalidVelocity::TrackedConstant => Ok(x_t.zeros_like().require_grad()),
            }
        }

        fn dims(&self) -> (usize, usize, usize) {
            self.inner.dims()
        }

        fn validate_parameters(&self, device: &Device) -> helena::Result<()> {
            self.inner.validate_parameters(device)
        }

        fn device(&self) -> Device {
            self.inner.device()
        }
    }

    let device = helena_model::cpu_device().autodiff();
    let mut trainer = DiffusionTrainerConfig::new(2, 2, 8, 16)
        .from_denoiser(
            InvalidDenoiser {
                output,
                inner: MlpDenoiserConfig::new(2, 2, 8, 16).init(&device),
            },
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
        )
        .unwrap();
    let before = trainer.rng.clone();
    let adam = trainer.optimizer.into_bytes().unwrap();
    let error = trainer
        .train_step(&batch(&[1.0, -1.0], &[0.2; 4], 2, 2))
        .unwrap_err();
    assert_eq!(trainer.rng, before);
    assert_eq!(trainer.optimizer.into_bytes().unwrap(), adam);
    error
}

#[test]
fn training_rejects_broadcastable_velocity_without_consuming_draws() {
    let error = rejected_velocity(InvalidVelocity::Broadcast);
    assert!(matches!(error, Error::Validation(message) if message.contains("velocity")));
}

#[test]
fn training_rejects_constant_velocity_without_consuming_draws() {
    let error = rejected_velocity(InvalidVelocity::Constant);
    assert!(matches!(error, Error::Validation(message) if message.contains("not tracked")));
}

#[test]
fn disconnected_velocity_preserves_rng_and_adam() {
    let error = rejected_velocity(InvalidVelocity::TrackedConstant);
    assert!(matches!(error, Error::Validation(msg) if msg.contains("no denoiser gradients")));
}

#[test]
fn connected_zero_gradients_still_complete_a_step() {
    let mut denoiser = scaled_denoiser();
    denoiser.gain = denoiser.gain.zeros_like();
    let mut trainer = scaled_trainer(denoiser).unwrap();
    let before = trainer.rng.clone();
    trainer
        .train_step(&batch(&[1.0, -1.0], &[0.2; 4], 2, 2))
        .unwrap();
    assert_ne!(trainer.rng, before);
}

#[derive(Module, Debug)]
struct BackwardGain {
    bias: Param<Tensor<2>>,
}

impl Denoiser for BackwardGain {
    fn forward(
        &self,
        _: Tensor<2>,
        _: helena::diffusion::NoiseLevel,
        cond: DeviceConditioning,
    ) -> helena::Result<Tensor<2>> {
        let bias = self.bias.val();
        // The residual stays zero after warmup. Backward multiplies twice by the gain.
        let zero = bias.clone() - bias.clone().detach();
        Ok(bias + zero * cond.global.clone() * cond.global)
    }

    fn dims(&self) -> (usize, usize, usize) {
        (2, 2, 8)
    }

    fn device(&self) -> Device {
        self.bias.lazy_device()
    }

    fn validate_parameters(&self, device: &Device) -> helena::Result<()> {
        helena_model::validate_module_placement(self, device, DType::F32)
    }
}

fn assert_gradient_rejection_is_transactional(gain: f32) {
    let device = helena_model::cpu_device().autodiff();
    let model = BackwardGain {
        bias: Param::from_tensor(Tensor::zeros([1, 2], &device)),
    };
    // Clone the same parameter identity so Adam's keyed moments compare exactly.
    let build = || {
        DiffusionTrainerConfig::new(2, 2, 8, 4)
            .with_cond_dropout_prob(0.0)
            .from_denoiser(model.clone(), identity_norm(2), Default::default())
            .unwrap()
    };
    let state = |t: &DiffusionTrainer<BackwardGain>| {
        (
            t.denoiser().bias.val().into_data(),
            t.optimizer.into_bytes().unwrap(),
            t.rng.clone(),
        )
    };
    let (mut trainer, mut control) = (build(), build());
    let input = |scale| batch(&[0.0, scale], &[0.25, -0.5], 1, 2);
    let initial = state(&trainer);
    trainer.train_step(&input(1.0)).unwrap();
    control.train_step(&input(1.0)).unwrap();
    let warm = state(&trainer);
    assert_ne!(warm.0, initial.0);
    assert_ne!(warm.1, initial.1);
    assert_eq!(warm, state(&control));

    let result = trainer.train_step(&input(gain));
    assert!(
        matches!(result, Err(Error::Validation(msg)) if msg.contains("diffusion parameter gradient"))
    );
    assert_eq!(state(&trainer), warm);
    assert_eq!(
        trainer.train_step(&input(2.0)).unwrap(),
        control.train_step(&input(2.0)).unwrap()
    );
    assert_eq!(state(&trainer), state(&control));
}

#[test]
fn diffusion_rejects_nonfinite_backward_without_advancing_state() {
    assert_gradient_rejection_is_transactional(1e30);
}

#[test]
fn diffusion_rejects_finite_gradients_with_overflowing_squares() {
    assert_gradient_rejection_is_transactional(1e12);
}

#[derive(Module, Debug)]
struct ScaledDenoiser {
    inner: MlpDenoiser,
    #[module(skip)]
    gain: Tensor<2>,
    #[module(skip)]
    project_gain: bool,
}

impl Denoiser for ScaledDenoiser {
    fn forward(
        &self,
        x_t: Tensor<2>,
        level: helena::diffusion::NoiseLevel,
        cond: DeviceConditioning,
    ) -> helena::Result<Tensor<2>> {
        Ok(self.inner.forward(x_t, level, cond)? * self.gain.clone())
    }

    fn dims(&self) -> (usize, usize, usize) {
        self.inner.dims()
    }

    fn device(&self) -> Device {
        self.inner.device()
    }

    fn project_unvisited_tensors(&mut self, _: &Device) -> helena::Result<()> {
        if self.project_gain {
            self.gain = self.gain.clone().without_autodiff();
        }
        Ok(())
    }

    fn validate_parameters(&self, device: &Device) -> helena::Result<()> {
        self.inner.validate_parameters(device)?;
        helena_model::validate_tensor_placement(&self.gain, device, DType::F32, "frozen gain")
    }
}

fn scaled_denoiser() -> ScaledDenoiser {
    let device = helena_model::cpu_device().autodiff();
    ScaledDenoiser {
        inner: MlpDenoiserConfig::new(2, 2, 8, 16).init(&device),
        gain: Tensor::from_floats([[0.5, 1.5]], &device),
        project_gain: true,
    }
}

fn reload_fixed_skeleton(
    skeleton: ScaledDenoiser,
    device: &Device,
) -> helena::Result<ScaledDenoiser> {
    use crate::checkpoint::{DiffusionCheckpointMeta, load_diffusion_prior};

    // A custom config can ignore its requested runtime device.
    struct Fixed(ScaledDenoiser);

    impl helena_model::DenoiserConfig for Fixed {
        type Denoiser = ScaledDenoiser;

        fn dims(&self) -> (usize, usize, usize) {
            self.0.dims()
        }

        fn build_denoiser(&self, _: &Device) -> Self::Denoiser {
            self.0.clone()
        }
    }

    let dir = tempfile::tempdir().unwrap();
    let fingerprint = recipe("scaled");
    DiffusionCheckpointMeta::save_denoiser(
        dir.path(),
        &scaled_denoiser(),
        &identity_norm(2),
        helena::diffusion::CosineSchedule::default(),
        "scaled",
        1,
        fingerprint,
    )
    .unwrap();
    let (_, prior) = load_diffusion_prior(
        dir.path(),
        &Fixed(skeleton),
        &fingerprint,
        time_base(),
        device,
    )?;
    Ok(prior.denoiser)
}

#[test]
fn prior_reload_rejects_a_skeleton_on_another_autodiff_context() {
    let plain = helena_model::cpu_device();
    let training = plain.clone().autodiff();
    let mut inference = scaled_denoiser().valid();
    inference.project_unvisited_tensors(&plain).unwrap();
    for (skeleton, requested) in [
        (inference, training.clone()),
        (scaled_denoiser(), plain),
        (scaled_denoiser(), training.clone().gradient_checkpointing()),
    ] {
        assert!(matches!(
            reload_fixed_skeleton(skeleton, &requested),
            Err(Error::Validation(message)) if message.contains("requested device")
        ));
    }
    let restored = reload_fixed_skeleton(scaled_denoiser(), &training).unwrap();
    assert!(helena_model::same_execution_device(
        &restored.device(),
        &training
    ));
    restored.validate_parameters(&training).unwrap();
}

#[test]
fn prior_reload_validates_frozen_state_outside_module_visitation() {
    let training = helena_model::cpu_device().autodiff();
    let source = scaled_denoiser();
    for gain in [
        source.gain.clone().without_autodiff(),
        source.gain.cast(DType::F64),
    ] {
        let skeleton = ScaledDenoiser {
            gain,
            ..scaled_denoiser()
        };
        assert!(matches!(
            reload_fixed_skeleton(skeleton, &training),
            Err(Error::Validation(message)) if message.contains("frozen gain")
        ));
    }
}

fn scaled_trainer(denoiser: ScaledDenoiser) -> helena::Result<DiffusionTrainer<ScaledDenoiser>> {
    DiffusionTrainerConfig::new(2, 2, 8, 16).from_denoiser(
        denoiser,
        identity_norm(2),
        helena::diffusion::CosineSchedule::default(),
    )
}

#[test]
fn from_denoiser_rejects_misplaced_frozen_gain_outside_module_visitation() {
    let mut denoiser = scaled_denoiser();
    denoiser.gain = denoiser.gain.without_autodiff();
    helena_model::validate_module_placement(&denoiser, &denoiser.device(), DType::F32).unwrap();
    assert!(matches!(
        scaled_trainer(denoiser),
        Err(Error::Validation(message)) if message.contains("frozen gain")
    ));
}

#[test]
fn trained_denoiser_projects_frozen_gain_for_the_sampler() {
    let mut trainer = scaled_trainer(scaled_denoiser()).unwrap();
    trainer
        .train_step(&batch(&[1.0, -1.0], &[0.2; 4], 2, 2))
        .unwrap();
    let projected = trainer.trained_denoiser().unwrap();
    assert!(!projected.gain.device().is_autodiff());
    projected
        .gain
        .clone()
        .into_data()
        .assert_eq(&trainer.denoiser().gain.clone().into_data(), true);
    helena_model::DiffusionGenerator::new(
        projected,
        trainer.normalization().clone(),
        trainer.schedule(),
        time_base(),
        std::num::NonZeroUsize::new(1).unwrap(),
    )
    .unwrap();
    trainer
        .denoiser()
        .validate_parameters(&trainer.device)
        .unwrap();
}

#[test]
fn incomplete_frozen_gain_projection_rejects_checkpoint_and_preserves_training() {
    use crate::trainer::SaveCheckpoint;

    let mut denoiser = scaled_denoiser();
    denoiser.project_gain = false;
    let mut trainer = scaled_trainer(denoiser).unwrap();
    let rng = trainer.rng.clone();
    assert!(matches!(
        trainer.trained_denoiser(),
        Err(Error::Validation(message)) if message.contains("frozen gain")
    ));
    let dir = tempfile::tempdir().unwrap();
    let output = dir.path().join("incomplete");
    assert!(matches!(
        trainer.save_checkpoint(&output, "gain", 1, &recipe("gain")),
        Err(Error::Validation(message)) if message.contains("frozen gain")
    ));
    assert!(!output.exists());
    assert_eq!(trainer.rng, rng);
    trainer
        .denoiser()
        .validate_parameters(&trainer.device)
        .unwrap();
    trainer
        .train_step(&batch(&[1.0, -1.0], &[0.2; 4], 2, 2))
        .unwrap();
}

// Only metadata changes. No initializer, even for the tiny stem, may run.
struct LazyWidth {
    from: usize,
    to: usize,
}

impl ModuleMapper for LazyWidth {
    fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
        let mut shape = p.lazy_shape();
        for width in shape.iter_mut() {
            if *width == self.from {
                *width = self.to;
            }
        }
        Param::uninitialized(
            p.id,
            |_, _| panic!("invalid denoiser initialized a lazy weight"),
            p.lazy_device(),
            true,
            shape,
        )
    }
}

fn reject_oversized_denoiser(denoiser: impl Denoiser + Module) {
    assert!(matches!(
        DiffusionTrainerConfig::new(2, 2, 8, 16).from_denoiser(
            denoiser,
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
        ),
        Err(Error::Validation(message)) if message.contains("weight capacity")
    ));
}

#[test]
fn oversized_unet_channel_product_rejects_before_any_lazy_initializer() {
    let wide = helena_model::UNetDenoiserConfig::new(2, 2, 8)
        .with_base_channels(32)
        .with_channel_mults(vec![1, 4096]);
    wide.validate().unwrap();
    let bottleneck = wide.base_channels * wide.channel_mults[1];
    let small = wide.with_channel_mults(vec![1, 2]);
    let device = helena_model::cpu_device().autodiff();
    let denoiser = small.init(&device).map(&mut LazyWidth {
        from: small.base_channels * small.channel_mults[1],
        to: bottleneck,
    });
    reject_oversized_denoiser(denoiser);
}

#[test]
fn aggregate_mlp_weights_reject_before_any_lazy_initializer() {
    // A 14H budget fits each of [12, H], [H], [H, 2], [2] but not their sum.
    let max_bytes = helena_model::MAX_WEIGHTS_BYTES.min(isize::MAX as u64);
    let hidden = usize::try_from(max_bytes / 4 / 14).unwrap();
    let device = helena_model::cpu_device().autodiff();
    let denoiser = MlpDenoiserConfig::new(2, 2, 8, 16)
        .init(&device)
        .map(&mut LazyWidth {
            from: 16,
            to: hidden,
        });
    reject_oversized_denoiser(denoiser);
}

#[test]
fn default_mlp_rejects_overflowing_input_width_before_construction() {
    assert!(matches!(
        DiffusionTrainerConfig::new(2, usize::MAX, 8, 16).init(
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
            &helena_model::cpu_device().autodiff(),
        ),
        Err(Error::Validation(message)) if message.contains("input width")
    ));
}

#[test]
fn default_mlp_rejects_zero_hidden_width() {
    let device = helena_model::cpu_device().autodiff();
    assert!(matches!(
        DiffusionTrainerConfig::new(2, 2, 8, 0).init(identity_norm(2), Default::default(), &device),
        Err(Error::Validation(msg)) if msg.contains("MLP") && msg.contains("width")
    ));
}

#[test]
fn supplied_mlp_rejects_zero_hidden_width_before_initialization() {
    let device = helena_model::cpu_device().autodiff();
    let denoiser = MlpDenoiserConfig::new(2, 2, 8, 16)
        .init(&device)
        .map(&mut LazyWidth { from: 16, to: 0 });
    assert!(matches!(
        DiffusionTrainerConfig::new(2, 2, 8, 16).from_denoiser(
            denoiser,
            identity_norm(2),
            Default::default(),
        ),
        Err(Error::Validation(msg)) if msg.contains("MLP") && msg.contains("width")
    ));
}

#[test]
fn from_denoiser_rejects_an_inference_model() {
    let device = helena_model::cpu_device();
    let denoiser = MlpDenoiserConfig::new(2, 2, 8, 16).init(&device);
    assert!(matches!(
        DiffusionTrainerConfig::new(2, 2, 8, 16).from_denoiser(
            denoiser,
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
        ),
        Err(Error::Validation(message)) if message.contains("autodiff")
    ));
}

#[test]
fn from_denoiser_rejects_width_mismatch() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let denoiser = MlpDenoiserConfig::new(2, 2, 8, 16).init(&device);
    assert!(matches!(
        DiffusionTrainerConfig::new(2, 3, 8, 16).from_denoiser(
            denoiser,
            identity_norm(2),
            helena::diffusion::CosineSchedule::default(),
        ),
        Err(Error::Validation(_))
    ));
}
