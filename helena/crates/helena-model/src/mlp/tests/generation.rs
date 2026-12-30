use helena::{Continuous, Error, Latent};

use crate::testutil::{entropy, seeded};

use super::*;

fn shape(latent: &Latent<Continuous>) -> (usize, usize) {
    (latent.repr().frames(), latent.repr().dim())
}

#[test]
fn emits_continuous_latent_of_expected_shape() {
    let g = generator(4, 6, 10);
    let latent = g
        .generate(&conditioning([0.1, 0.2, 0.3, 0.4]), &deterministic(2.0))
        .unwrap();
    assert_eq!(shape(&latent), (20, 6));
}

#[test]
fn seeded_generation_is_reproducible() {
    let g = generator(3, 4, 8);
    let c = conditioning([1.0, -1.0, 0.5]);
    let p = seeded(1.0, 42, 1.0);
    assert_eq!(g.generate(&c, &p).unwrap(), g.generate(&c, &p).unwrap());
}

#[test]
fn unseeded_generation_varies() {
    let g = generator(3, 4, 8);
    let c = conditioning([1.0, -1.0, 0.5]);
    let p = entropy(1.0, 1.0);
    assert_ne!(g.generate(&c, &p).unwrap(), g.generate(&c, &p).unwrap());
}

#[test]
fn different_seeds_differ() {
    let g = generator(3, 4, 8);
    let c = conditioning([1.0, -1.0, 0.5]);
    assert_ne!(
        g.generate(&c, &seeded(1.0, 1, 1.0)).unwrap(),
        g.generate(&c, &seeded(1.0, 2, 1.0)).unwrap()
    );
}

#[test]
fn deterministic_policy_is_reproducible() {
    // `SeedPolicy::Deterministic` draws no noise: the old "temperature 0 regardless
    // of seed" state is now exactly this variant, reproducing bit-identically.
    let g = generator(3, 4, 8);
    let c = conditioning([1.0, -1.0, 0.5]);
    let a = g.generate(&c, &deterministic(1.0)).unwrap();
    let b = g.generate(&c, &deterministic(1.0)).unwrap();
    assert_eq!(a, b);
}

#[test]
fn large_temperature_never_emits_non_finite_latent() {
    let g = generator(2, 2, 10);
    let c = conditioning([0.5, -0.5]);
    // `Temperature::new(f32::MAX)` is a valid (finite, positive) temperature; the
    // perturbation may overflow to non-finite, which the generator catches at the
    // `FrameSeq` gate and returns as a validation error.
    let p = seeded(1.0, 1, f32::MAX);
    match g.generate(&c, &p) {
        Ok(latent) => assert!(
            latent.repr().values().iter().all(|x| x.is_finite()),
            "Ok output must be finite"
        ),
        Err(Error::Validation(_)) => {}
        Err(e) => panic!("unexpected error: {e:?}"),
    }
}

#[test]
fn different_conditioning_changes_output() {
    let g = generator(3, 4, 8);
    let a = g
        .generate(&conditioning([1.0, 0.0, 0.0]), &deterministic(1.0))
        .unwrap();
    let b = g
        .generate(&conditioning([0.0, 1.0, 0.0]), &deterministic(1.0))
        .unwrap();
    assert_ne!(a, b);
}

#[test]
fn guidance_scale_changes_output() {
    let g = generator(3, 4, 8);
    let c = conditioning([1.0, -1.0, 0.5]);
    assert_ne!(
        g.generate(&c, &at_guidance(1.0)).unwrap(),
        g.generate(&c, &at_guidance(2.0)).unwrap()
    );
}

#[test]
fn zero_guidance_removes_conditioning() {
    let g = generator(3, 4, 8);
    let a = g
        .generate(&conditioning([1.0, -1.0, 0.5]), &at_guidance(0.0))
        .unwrap();
    let b = g
        .generate(&conditioning([0.2, 0.3, 0.9]), &at_guidance(0.0))
        .unwrap();
    assert_eq!(a, b);
}

#[test]
fn tiny_duration_still_yields_one_frame() {
    let g = generator(2, 2, 10);
    let latent = g
        .generate(&conditioning([0.0, 0.0]), &deterministic(0.01))
        .unwrap();
    assert_eq!(shape(&latent), (1, 2));
}

#[test]
fn from_model_derives_dims_and_generates() {
    let device = crate::cpu_device();
    device.seed(0);
    let model = MlpConfig::new(3, 8, 5).init(&device);
    let g = MlpGenerator::from_model(model, crate::testutil::time_base_hz(10)).unwrap();
    let latent = g
        .generate(&conditioning([0.1, 0.2]), &deterministic(2.0))
        .unwrap();
    assert_eq!(shape(&latent), (20, 5));
}

#[test]
fn generator_drops_training_context() {
    let device = crate::cpu_device().autodiff();
    let cfg = MlpGeneratorConfig::new(2, 8, 5, time_base_hz(10));
    assert!(!cfg.init(&device).unwrap().model().device().is_autodiff());
    let model = MlpConfig::new(3, 8, 5).init(&device);
    let generator = MlpGenerator::from_model(model, time_base_hz(10)).unwrap();
    assert!(!generator.model().device().is_autodiff());
}
