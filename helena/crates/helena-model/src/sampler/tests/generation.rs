use helena::{Continuous, Latent};

use crate::testutil::{deterministic, entropy, seeded, seeded_guided};

use super::*;

/// The `[frames, dim]` shape of a generated continuous latent.
fn shape(latent: &Latent<Continuous>) -> (usize, usize) {
    (latent.repr().frames(), latent.repr().dim())
}

#[test]
fn emits_continuous_latent_of_expected_shape() {
    let g = generator(3, 2, 10);
    let latent = g
        .generate(&conditioning([0.5, -0.5]), &deterministic(2.0))
        .unwrap();
    assert_eq!(shape(&latent), (20, 3));
}

#[test]
fn seeded_generation_is_reproducible() {
    let g = generator(2, 2, 8);
    let c = conditioning([1.0, -1.0]);
    let p = seeded(1.0, 42, 1.0);
    assert_eq!(g.generate(&c, &p).unwrap(), g.generate(&c, &p).unwrap());
}

#[test]
fn unseeded_generation_varies() {
    let g = generator(2, 2, 8);
    let c = conditioning([1.0, -1.0]);
    let p = entropy(1.0, 1.0);
    assert_ne!(g.generate(&c, &p).unwrap(), g.generate(&c, &p).unwrap());
}

#[test]
fn different_seeds_differ() {
    let g = generator(2, 2, 8);
    let c = conditioning([1.0, -1.0]);
    assert_ne!(
        g.generate(&c, &seeded(1.0, 1, 1.0)).unwrap(),
        g.generate(&c, &seeded(1.0, 2, 1.0)).unwrap()
    );
}

#[test]
fn deterministic_policy_is_reproducible() {
    // `SeedPolicy::Deterministic` is a zero-noise canvas with no RNG draw: the old
    // "temperature 0 regardless of seed" state is now exactly this variant, so it
    // reproduces bit-identically.
    let g = generator(2, 2, 8);
    let c = conditioning([1.0, -1.0]);
    let p = deterministic(1.0);
    assert_eq!(g.generate(&c, &p).unwrap(), g.generate(&c, &p).unwrap());
}

#[test]
fn guidance_scale_changes_output() {
    let g = generator(2, 2, 8);
    let c = conditioning([1.0, -1.0]);
    assert_ne!(
        g.generate(&c, &seeded_guided(1.0, 3, 1.0, 1.0)).unwrap(),
        g.generate(&c, &seeded_guided(1.0, 3, 1.0, 2.0)).unwrap()
    );
}

#[test]
fn guidance_one_skips_unconditional_pass() {
    let g = generator(2, 2, 8);
    let c = conditioning([0.3, 0.7]);
    // Neutral guidance (1.0) takes no unconditional pass; the output is finite and
    // reproducible for a fixed seed.
    let p = seeded_guided(1.0, 5, 1.0, 1.0);
    let latent = g.generate(&c, &p).unwrap();
    assert!(latent.repr().values().iter().all(|v| v.is_finite()));
    assert_eq!(g.generate(&c, &p).unwrap(), latent);
}

#[test]
fn unstandardize_is_applied_before_output() {
    let device = crate::cpu_device();
    device.seed(0);
    let denoiser = MlpDenoiserConfig::new(2, 2, 8, 16).init(&device);
    let model = denoiser.into_model();
    let rebuild = |norm| {
        DiffusionGenerator::new(
            MlpDenoiser::from_model(model.clone(), 2, 8).unwrap(),
            norm,
            CosineSchedule::default(),
            time_base_hz(8),
            steps(),
        )
        .unwrap()
    };
    let id = rebuild(identity_norm(2));
    let shifted = rebuild(
        LatentNorm::new(vec![10.0, -10.0], vec![1.0, 1.0], LatentNorm::DEFAULT_EPS).unwrap(),
    );
    let c = conditioning([0.5, 0.5]);
    let p = deterministic(1.0);
    assert_ne!(
        id.generate(&c, &p).unwrap(),
        shifted.generate(&c, &p).unwrap()
    );
}
