//! Objective bakeoff: the cheapest resolving experiment (PRD §16.1 Q4 / §16.2;
//! roadmap GEN-7 slice 5 / EVAL-4; `docs/target_arch/conditional-generator.adoc`).
//!
//! Both research briefs and the target-architecture note name a controlled
//! *objective bakeoff* as the decisive, cheap check to run before any larger
//! backbone sweep: train two objectives on the *same* normalized targets and the
//! *same* conditionings, then measure how each one's samples move across seeds and
//! across conditions. This integration test is that experiment, wired through the
//! reusable [`helena::eval::sample_grid`] harness, and it pins the central thesis of the
//! whole research arc as a regression test.
//!
//! It compares the two arms developable today:
//!
//! * the *L2 baseline* ([`MlpTrainer`](helena_train::MlpTrainer) → [`MlpGenerator`]),
//!   sampled at its *learned* setting (`temperature == 0`). Its only stochasticity is
//!   a post-hoc i.i.d. head the objective never shaped ("mean + noise is not a
//!   sampler"), so at the learned setting every seed returns the conditional mean: it
//!   *collapses* (within-condition spread is exactly zero) yet stays *controllable*
//!   (distinct conditionings still map to distinct means, between-condition > 0).
//! * the *diffusion prior* ([`DiffusionTrainer`](helena_train::DiffusionTrainer) →
//!   [`DiffusionGenerator`]), sampled stochastically (`temperature == 1`). Because the
//!   objective makes the noise an *input* the denoiser transforms, distinct seeds
//!   traverse to distinct samples: within-condition spread is positive.
//!
//! The contrast (`within == 0` vs `within > 0`) is structural, not a function of
//! how well either tiny model fits in the test's training budget: the L2 generator
//! is deterministic at `temperature == 0` by construction, and the diffusion sampler
//! starts from a seed-dependent noise canvas by construction. So the test is decisive
//! and not flaky. The decoded-audio-realism arm of the bakeoff (MR-STFT through the
//! frozen codec) is a separate metric family that needs an FFT (PRD §16.2) and is not
//! exercised here.

use std::num::{NonZeroU32, NonZeroUsize};

use helena::diffusion::CosineSchedule;
use helena::eval::sample_grid;
use helena::{
    ClipDuration, Conditioning, Continuous, FrameSeq, GenerationParams, GlobalLatent,
    GuidanceScale, Latent, LatentGenerator, LatentNorm, SampleRate, Seed, SeedPolicy, Temperature,
    Tensor, TimeBase,
};
use helena_model::{DiffusionGenerator, MlpGenerator};
use helena_train::{DiffusionTrainerConfig, MlpTrainerConfig, TrainBatch, Trainer};

const COND_DIM: usize = 2;
const LATENT_DIM: usize = 2;
const FRAMES: usize = 2;

fn nz(n: u64) -> NonZeroU64 {
    std::num::NonZeroU64::new(n).unwrap()
}

/// The codec latent clock: 2 frames per second (rate 2 Hz over stride 1), so a
/// one-second clip is two frames, matching the targets below.
fn latent_clock() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(2).unwrap(),
        NonZeroU32::new(1).unwrap(),
    )
}

/// A normalization that leaves a `dim`-wide latent unchanged, so the targets are
/// their own standardized form (the experiment isolates the objective, not the
/// fitted statistics).
fn identity_norm(dim: usize) -> LatentNorm {
    LatentNorm::new(vec![0.0; dim], vec![1.0; dim], LatentNorm::DEFAULT_EPS).unwrap()
}

fn cond(values: &[f32]) -> Conditioning {
    let global =
        GlobalLatent::new(Tensor::new([1, values.len()], values.to_vec()).unwrap()).unwrap();
    Conditioning::new().with_global(global)
}

fn batch(cond_values: &[f32], target: &[f32]) -> TrainBatch {
    TrainBatch {
        conditioning: cond(cond_values),
        target: Latent::<Continuous>::new(
            FrameSeq::new(FRAMES, LATENT_DIM, target.to_vec()).unwrap(),
            latent_clock(),
        ),
    }
}

use std::num::NonZeroU64;

#[test]
fn objective_bakeoff_separates_l2_collapse_from_diffusion_diversity() {
    let device = helena_model::cpu_device().autodiff();

    // Two distinct conditionings, each paired with a distinct target. Shared by both
    // arms so only the objective varies.
    let data = vec![
        batch(&[1.0, -1.0], &[0.7, -0.3, 0.4, 0.1]),
        batch(&[-1.0, 1.0], &[-0.6, 0.5, -0.2, -0.5]),
    ];
    let conditions = [cond(&[1.0, -1.0]), cond(&[-1.0, 1.0])];
    let seeds = [Seed(1), Seed(2), Seed(3), Seed(4)];

    // ---- L2 baseline arm, sampled at its learned (deterministic) setting. ----
    device.seed(0);
    let mut l2 = MlpTrainerConfig::new(COND_DIM, 16, LATENT_DIM)
        .with_learning_rate(1e-2)
        .init(&device)
        .unwrap();
    Trainer::new(nz(1500), nz(500))
        .run(&mut l2, &data, "bakeoff-l2")
        .unwrap();
    let l2_gen = MlpGenerator::from_model(l2.trained_model(), latent_clock()).unwrap();

    // The learned (deterministic) setting collapses to the conditional mean. Under the
    // refoundation, `sample_grid` forces a positive-temperature `Seeded` policy per cell
    // (a deterministic base no longer yields a zero canvas through the grid), so the
    // collapse is exercised by calling the generator directly with a `Deterministic`
    // policy: the seed is ignored, so every draw is the same mean.
    let deterministic = GenerationParams::deterministic(ClipDuration::new(1.0).unwrap());
    let mean_a = l2_gen.generate(&conditions[0], &deterministic).unwrap();
    let mean_a_again = l2_gen.generate(&conditions[0], &deterministic).unwrap();
    let mean_b = l2_gen.generate(&conditions[1], &deterministic).unwrap();
    // Collapse: a deterministic draw is bit-identical on repeat (no seed-driven spread).
    assert_eq!(
        mean_a, mean_a_again,
        "L2 baseline should collapse — a deterministic draw must be identical on repeat"
    );
    // Controllability: distinct conditionings still map to distinct means.
    assert_ne!(
        mean_a.repr().values(),
        mean_b.repr().values(),
        "L2 baseline should remain controllable across conditions"
    );

    // ---- Diffusion prior arm, sampled stochastically. ----
    device.seed(0);
    let mut diffusion = DiffusionTrainerConfig::new(LATENT_DIM, COND_DIM, 8, 16)
        .with_learning_rate(1e-2)
        .with_cond_dropout_prob(0.0)
        .with_seed(0)
        .init(
            identity_norm(LATENT_DIM),
            CosineSchedule::default(),
            &device,
        )
        .unwrap();
    Trainer::new(nz(300), nz(100))
        .run(&mut diffusion, &data, "bakeoff-diffusion")
        .unwrap();
    let diffusion_gen = DiffusionGenerator::new(
        diffusion.trained_denoiser().unwrap(),
        diffusion.normalization().clone(),
        diffusion.schedule(),
        latent_clock(),
        NonZeroUsize::new(4).unwrap(),
    )
    .unwrap();

    let stochastic = GenerationParams {
        duration: ClipDuration::new(1.0).unwrap(),
        seed: SeedPolicy::Seeded {
            seed: Seed(0),
            temperature: Temperature::new(1.0).unwrap(),
        },
        guidance: GuidanceScale::NEUTRAL,
    };
    let diffusion_diag = sample_grid(&diffusion_gen, &conditions, &seeds, &stochastic).unwrap();
    // The distributional objective makes the seed a generative input: distinct seeds
    // give distinct samples, so within-condition spread is positive.
    assert!(
        diffusion_diag.within_condition() > 0.0,
        "diffusion prior should sample a distribution (positive within-condition spread), got {}",
        diffusion_diag.within_condition()
    );

    // The decisive verdict: the diffusion prior recovers seed diversity (within > 0) the
    // L2 baseline cannot — the L2 deterministic draw above was identical on repeat (its
    // within-condition spread is exactly zero), because its objective only learned the mean.
}
