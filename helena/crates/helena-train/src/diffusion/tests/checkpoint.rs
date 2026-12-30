use std::num::{NonZeroU32, NonZeroUsize};

use crate::checkpoint::load_diffusion_generator;
use crate::trainer::CheckpointSchedule;
use helena::diffusion::GuidanceSchedule;
use helena::{ClipDuration, GenerationParams, LatentGenerator, SampleRate, SeedPolicy};
use helena_model::DiffusionGenerator;

use super::*;

/// A latent clock ticking at `4` frames per second (rate 4 Hz over stride 1), so a
/// one-second clip is four latent frames — the old `latent_hz = 4.0`.
fn latent_clock() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(4).unwrap(),
        NonZeroU32::new(1).unwrap(),
    )
}

#[test]
fn checkpoint_round_trip_reloads_into_diffusion_generator() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let (latent_dim, cond_dim, time_dim, hidden_dim) = REPRO_DIMS;
    let steps = NonZeroUsize::new(8).unwrap();
    let clock = latent_clock();

    let mut trainer = DiffusionTrainerConfig::new(latent_dim, cond_dim, time_dim, hidden_dim)
        .with_learning_rate(1e-2)
        .with_seed(7)
        .init(
            identity_norm(latent_dim),
            helena::diffusion::CosineSchedule::default(),
            &device,
        )
        .unwrap();

    let data = vec![batch(&[1.0, -1.0], &[0.5, -0.5, 0.25, 0.75], 2, latent_dim)];
    let dir = tempfile::tempdir().unwrap();
    let schedule =
        CheckpointSchedule::new(dir.path(), NonZeroU64::new(50).unwrap(), recipe("c")).unwrap();
    Trainer::new(nz(120), nz(40))
        .run_with_checkpoints(&mut trainer, &data, "run-diff", &schedule)
        .unwrap();

    let in_memory = DiffusionGenerator::new(
        trainer.trained_denoiser().unwrap(),
        trainer.normalization().clone(),
        trainer.schedule(),
        clock,
        steps,
    )
    .unwrap();

    let config = MlpDenoiserConfig::new(latent_dim, cond_dim, time_dim, hidden_dim);
    let device = device.inner();
    let (meta, restored) = load_diffusion_generator(
        dir.path(),
        &config,
        &recipe("c"),
        clock,
        steps,
        GuidanceSchedule::Constant,
        &device,
    )
    .unwrap();
    assert_eq!(meta.provenance.step, 120);

    let c = conditioning(&[0.3, -0.4]);
    let p = GenerationParams::deterministic(ClipDuration::new(1.0).unwrap());
    // Both the in-memory and reloaded generators emit `Latent<Continuous>` (the kind is a
    // type parameter now), so a bit-exact equality is a direct comparison.
    let _ = SeedPolicy::Deterministic; // documents the deterministic replay contract
    assert_eq!(
        in_memory.generate(&c, &p).unwrap(),
        restored.generate(&c, &p).unwrap()
    );
}
