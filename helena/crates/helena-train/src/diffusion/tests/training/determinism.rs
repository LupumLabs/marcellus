use super::*;

use crate::trainer::Trainer;
use helena::diffusion::LogitNormalDensity;

#[test]
fn frozen_denoiser_rejection_preserves_rng_weights_and_adam() {
    let dir = tempfile::tempdir().unwrap();
    let base = persisted_base(dir.path());
    let build = |denoiser| {
        DiffusionTrainerConfig::new(2, 2, 8, 16)
            .from_denoiser(
                denoiser,
                identity_norm(2),
                helena::diffusion::CosineSchedule::default(),
            )
            .unwrap()
    };
    let weights = |trainer: &DiffusionTrainer<MlpDenoiser>| {
        let path = dir.path().join("step.helw");
        trainer.denoiser().model().save_weights(&path).unwrap();
        std::fs::read(path).unwrap()
    };
    let mut trainer = build(reload(&base).freeze());
    let mut control = build(reload(&base));
    let batch = batch(&[0.5, 0.5], &[0.1, -0.2, 0.3, -0.4], 2, 2);

    // Reject once with fresh Adam and again with populated moments.
    for _ in 0..2 {
        let adam = trainer.optimizer.into_bytes().unwrap();
        assert!(matches!(
            trainer.train_step(&batch),
            Err(helena::Error::Validation(message)) if message.contains("not tracked")
        ));
        assert_eq!(trainer.rng, control.rng);
        assert_eq!(weights(&trainer), weights(&control));
        assert_eq!(trainer.optimizer.into_bytes().unwrap(), adam);

        trainer.denoiser.step(Module::unfreeze);
        assert_eq!(
            trainer.train_step(&batch).unwrap(),
            control.train_step(&batch).unwrap()
        );
        assert_eq!(weights(&trainer), weights(&control));
        trainer.denoiser.step(Module::freeze);
    }
}

#[test]
fn run_is_reproducible_under_seed() {
    let data = vec![batch(&[0.5, 0.5], &[0.1, -0.2, 0.3, -0.4], 2, 2)];
    let dir = tempfile::tempdir().unwrap();
    let base = persisted_base(dir.path());
    let run = || {
        let mut t = DiffusionTrainerConfig::new(2, 2, 8, 16)
            .with_learning_rate(5e-3)
            .with_seed(99)
            .from_denoiser(
                reload(&base),
                identity_norm(2),
                helena::diffusion::CosineSchedule::default(),
            )
            .unwrap();
        Trainer::new(nz(50), nz(1))
            .run(&mut t, &data, "replay")
            .unwrap()
            .loss_curve
    };
    assert_eq!(run(), run());
}

#[test]
fn min_snr_weighting_changes_the_loss_and_stays_reproducible() {
    let data = vec![batch(&[0.5, 0.5], &[0.1, -0.2, 0.3, -0.4], 2, 2)];
    let dir = tempfile::tempdir().unwrap();
    let base = persisted_base(dir.path());
    let run = |min_snr: Option<f64>| {
        let mut t = DiffusionTrainerConfig::new(2, 2, 8, 16)
            .with_learning_rate(5e-3)
            .with_seed(99)
            .with_min_snr_gamma(min_snr)
            .from_denoiser(
                reload(&base),
                identity_norm(2),
                helena::diffusion::CosineSchedule::default(),
            )
            .unwrap();
        Trainer::new(nz(50), nz(1))
            .run(&mut t, &data, "min-snr")
            .unwrap()
            .loss_curve
    };
    // Same seed and data: the reweighting alone changes the optimized objective.
    assert_ne!(run(None), run(Some(5.0)));
    // And it remains deterministic under the seed (NFR-012).
    assert_eq!(run(Some(5.0)), run(Some(5.0)));
}

#[test]
fn timestep_density_changes_the_draw_and_stays_reproducible() {
    let data = vec![batch(&[0.5, 0.5], &[0.1, -0.2, 0.3, -0.4], 2, 2)];
    let dir = tempfile::tempdir().unwrap();
    let base = persisted_base(dir.path());
    let run = |density: Option<LogitNormalDensity>| {
        let mut t = DiffusionTrainerConfig::new(2, 2, 8, 16)
            .with_learning_rate(5e-3)
            .with_seed(99)
            .with_timestep_density(density)
            .from_denoiser(
                reload(&base),
                identity_norm(2),
                helena::diffusion::CosineSchedule::default(),
            )
            .unwrap();
        Trainer::new(nz(50), nz(1))
            .run(&mut t, &data, "timestep-density")
            .unwrap()
            .loss_curve
    };
    let density = LogitNormalDensity::new(0.0, 0.6).unwrap();
    // Same seed and data: concentrating the schedule-time draw changes which noise
    // levels the optimizer sees, so the loss curve differs from the uniform draw.
    assert_ne!(run(None), run(Some(density)));
    // And the density path stays deterministic under the seed (NFR-012).
    assert_eq!(run(Some(density)), run(Some(density)));
}

#[test]
fn different_seeds_diverge() {
    let data = vec![batch(&[0.5, 0.5], &[0.1, -0.2, 0.3, -0.4], 2, 2)];
    let dir = tempfile::tempdir().unwrap();
    let base = persisted_base(dir.path());
    let run = |seed| {
        let mut t = DiffusionTrainerConfig::new(2, 2, 8, 16)
            .with_seed(seed)
            .from_denoiser(
                reload(&base),
                identity_norm(2),
                helena::diffusion::CosineSchedule::default(),
            )
            .unwrap();
        Trainer::new(nz(30), nz(1))
            .run(&mut t, &data, "seeded")
            .unwrap()
            .loss_curve
    };
    assert_ne!(run(1), run(2));
}
