use helena::Error;

use crate::testutil::{conditioning, deterministic, temporal_conditioning};

use super::*;

#[test]
fn new_rejects_normalization_width_mismatch() {
    let device = crate::cpu_device();
    device.seed(0);
    let denoiser = MlpDenoiserConfig::new(2, 2, 8, 16).init(&device);
    // `Error::Shape` now carries shapes, not scalar counts. `DiffusionGenerator`
    // is not `Debug`, so match on the `Result` rather than `unwrap_err`.
    assert!(matches!(
        DiffusionGenerator::new(
            denoiser,
            identity_norm(3),
            CosineSchedule::default(),
            time_base_hz(8),
            steps(),
        ),
        Err(Error::Shape { expected, actual }) if expected == vec![2] && actual == vec![3]
    ));
}

#[test]
fn new_rejects_oversized_lazy_denoisers_before_initialization() {
    use burn::module::{ModuleMapper, Param};

    enum Oversized {
        Hidden(usize),
        Bias,
    }

    impl ModuleMapper for Oversized {
        fn map_float<const D: usize>(&mut self, p: Param<Tensor<D>>) -> Param<Tensor<D>> {
            // Preserve the MLP hidden width across both projections and the bias.
            let mut shape = p.lazy_shape();
            for dim in shape.iter_mut() {
                match self {
                    Self::Hidden(width) if dim == width => *dim = 1 << 30,
                    Self::Bias if D == 1 => *dim = 1 << 30,
                    _ => {}
                }
            }
            Param::uninitialized(
                p.id,
                |_, _| panic!("denoiser initialized before weight capacity check"),
                p.lazy_device(),
                false,
                shape,
            )
        }
    }

    fn check(denoiser: impl Denoiser + Module, mut oversized: Oversized) {
        let result = DiffusionGenerator::new(
            denoiser.map(&mut oversized),
            identity_norm(2),
            CosineSchedule::default(),
            time_base_hz(8),
            steps(),
        );
        assert!(matches!(result, Err(Error::Validation(msg)) if msg.contains("weight capacity")));
    }

    let device = crate::cpu_device();
    let mlp = MlpDenoiserConfig::new(2, 2, 8, 16);
    check(mlp.init(&device), Oversized::Hidden(mlp.hidden_dim));
    let unet = crate::UNetDenoiserConfig::new(2, 2, 8);
    check(unet.init(&device), Oversized::Bias);
}

#[test]
fn new_rejects_excessive_steps() {
    let device = crate::cpu_device();
    let build = |steps: NonZeroUsize| {
        device.seed(0);
        DiffusionGenerator::new(
            MlpDenoiserConfig::new(2, 2, 8, 16).init(&device),
            identity_norm(2),
            CosineSchedule::default(),
            time_base_hz(8),
            steps,
        )
    };
    assert!(build(NonZeroUsize::new(MAX_STEPS).unwrap()).is_ok());
    assert!(matches!(
        build(NonZeroUsize::new(MAX_STEPS + 1).unwrap()),
        Err(Error::Validation(_))
    ));
}

#[test]
fn rejects_missing_and_mismatched_conditioning() {
    let g = generator(2, 4, 10);
    assert!(
        g.generate(&Conditioning::default(), &deterministic(1.0))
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
fn rejects_temporal_against_a_non_attention_backbone() {
    let g = generator(2, 2, 10);
    // A conditioning bundle with a temporal slot the channel-mixing backbone has no
    // cross-attention to consume: rejected, never silently ignored.
    let cond = temporal_conditioning(3, 2).with_global(
        helena::GlobalLatent::new(helena::Tensor::new([1, 2], vec![0.5, -0.5]).unwrap()).unwrap(),
    );
    assert!(matches!(
        g.generate(&cond, &deterministic(1.0)),
        Err(Error::Unsupported(_))
    ));
}
