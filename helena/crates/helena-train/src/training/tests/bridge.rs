use helena::{ClipDuration, GenerationParams, LatentGenerator};
use helena_model::MlpGenerator;

use super::*;

#[test]
fn trained_model_bridges_into_generator() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);

    let (cond_dim, latent_dim, frames) = (2usize, 2usize, 4usize);
    let clock = latent_clock(4);

    let mut trainer = MlpTrainerConfig::new(cond_dim, 16, latent_dim)
        .with_learning_rate(1e-2)
        .init(&device)
        .unwrap();

    let cond = [1.0f32, -1.0];
    let target = [0.5f32, -0.5, 0.25, 0.75, -0.25, 0.1, 0.4, -0.4];
    let data = vec![batch(&cond, &target, frames, latent_dim)];

    let untrained_loss = trainer.train_step(&data[0]).unwrap().loss();
    Trainer::new(nz(1000), nz(500))
        .run(&mut trainer, &data, "bridge")
        .unwrap();

    let generator = MlpGenerator::from_model(trainer.trained_model(), clock).unwrap();

    let params = GenerationParams::deterministic(ClipDuration::new(1.0).unwrap());
    // The generator emits a `Latent<Continuous>` (the kind is a type parameter now).
    let out = generator.generate(&conditioning(&cond), &params).unwrap();
    let seq = out.repr();
    assert_eq!((seq.frames(), seq.dim()), (frames, latent_dim));

    let mse = seq
        .values()
        .iter()
        .zip(target.iter())
        .map(|(p, t)| (p - t).powi(2))
        .sum::<f32>()
        / target.len() as f32;
    assert!(
        mse < untrained_loss,
        "bridged generation MSE {mse} not below untrained loss {untrained_loss}"
    );
}
