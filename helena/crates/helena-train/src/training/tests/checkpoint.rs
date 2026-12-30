use helena::{ClipDuration, GenerationParams, LatentGenerator};
use helena_model::{MlpGenerator, MlpGeneratorConfig};

use crate::checkpoint;
use crate::trainer::CheckpointSchedule;

use super::*;

#[test]
fn checkpoint_round_trip_reloads_into_generator() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);

    let (cond_dim, hidden_dim, latent_dim) = (2usize, 16usize, 2usize);
    let clock = latent_clock(4);
    let mut trainer = MlpTrainerConfig::new(cond_dim, hidden_dim, latent_dim)
        .with_learning_rate(1e-2)
        .init(&device)
        .unwrap();

    let target = [0.5f32, -0.5, 0.25, 0.75, -0.25, 0.1, 0.4, -0.4];
    let data = vec![batch(&[1.0, -1.0], &target, 4, latent_dim)];
    let dir = tempfile::tempdir().unwrap();
    let schedule = CheckpointSchedule::new(dir.path(), nz(128), recipe("a")).unwrap();
    Trainer::new(nz(300), nz(100))
        .run_with_checkpoints(&mut trainer, &data, "run-checkpoint", &schedule)
        .unwrap();

    let in_memory = MlpGenerator::from_model(trainer.trained_model(), clock).unwrap();

    let meta = checkpoint::CheckpointMeta::load_from_dir(dir.path()).unwrap();
    assert_eq!(meta.step, 300);
    meta.verify_recipe(&recipe("a")).unwrap();

    let config = MlpGeneratorConfig::new(cond_dim, hidden_dim, latent_dim, clock);
    let device = device.inner();
    let (_meta, restored) =
        checkpoint::load_generator(dir.path(), &config, &recipe("a"), &device).unwrap();

    let params = GenerationParams::deterministic(ClipDuration::new(1.0).unwrap());
    let c = conditioning(&[1.0, -1.0]);
    assert_eq!(
        in_memory.generate(&c, &params).unwrap(),
        restored.generate(&c, &params).unwrap()
    );
}
