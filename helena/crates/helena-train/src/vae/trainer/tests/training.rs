use super::*;

use crate::Trainer;
use helena_model::{load_weights, save_weights};
use std::num::NonZeroU64;

#[test]
fn training_run_updates_weights() {
    let mut t = trainer(0.0, 1e-3);
    let stride = t.params().encoder().total_stride();
    let time = 4 * stride;
    let samples: Vec<f32> = (0..time).map(|i| (i as f32 * 0.3).sin() * 0.5).collect();
    let data = vec![WaveformBatch::mono(samples).unwrap()];
    let before = params_blob(&t);

    let metrics = Trainer::new(NonZeroU64::new(64).unwrap(), NonZeroU64::new(1).unwrap())
        .run(&mut t, &data, "vae-fit")
        .unwrap();

    let after = params_blob(&t);
    assert_eq!(metrics.steps, 64);
    assert_eq!(metrics.loss_curve.len(), 64);
    assert!(
        metrics.loss_curve.iter().all(|(_, loss)| loss.is_finite()),
        "VAE trainer logged a non-finite loss: {:?}",
        metrics.loss_curve
    );
    assert_ne!(before, after, "optimizer must update VAE parameters");
}

#[test]
fn vae_run_is_reproducible_under_seed() {
    let device = helena_model::cpu_device().autodiff();
    let config = tiny_config();
    device.seed(7);
    let (encoder, decoder, _) = config.try_init(&device).unwrap().into_parts();
    let initial = VaeParams::from_parts(encoder, decoder);
    let blob_dir = tempfile::tempdir().unwrap();
    let blob = blob_dir.path().join("initial.helw");
    save_weights(&initial, &blob).unwrap();

    let stride = initial.encoder().total_stride();
    let samples: Vec<f32> = (0..4 * stride)
        .map(|i| (i as f32 * 0.3).sin() * 0.5)
        .collect();
    let data = vec![WaveformBatch::mono(samples).unwrap()];

    let run = || {
        let (encoder, decoder, synth) = config.try_init(&device).unwrap().into_parts();
        let params = load_weights(VaeParams::from_parts(encoder, decoder), &blob).unwrap();
        let mut t = VaeTrainerConfig::new()
            .with_learning_rate(1e-3)
            .with_seed(123)
            .init_with_parts(VaeTrainerInit {
                config: &config,
                params,
                synth,
                objective: objective(0.5),
                beta_schedule: VaeBetaSchedule::Constant,
                smoothness: None,
                diagnostics: VaeStepDiagnostics::none(),
                device: &device,
                steps_completed: 0,
            })
            .unwrap();
        Trainer::new(NonZeroU64::new(16).unwrap(), NonZeroU64::new(1).unwrap())
            .run(&mut t, &data, "vae-repro")
            .unwrap()
            .loss_curve
    };

    let first = run();
    device.seed(999);
    let _ = Tensor::<2>::from_data(TensorData::new(vec![0.0f32; 64], [1, 64]), &device)
        .random_like(burn::tensor::Distribution::Normal(0.0, 1.0));
    let second = run();

    assert_eq!(
        first, second,
        "same-seeded VAE runs must produce bit-identical loss curves (owned host RNG)"
    );
}

#[test]
fn mean_latent_step_reduces_reconstruction_loss() {
    let mut t = trainer(0.0, 1e-3);
    let stride = t.params().encoder().total_stride();
    let time = 4 * stride;
    let samples: Vec<f32> = (0..time).map(|i| (i as f32 * 0.3).sin() * 0.5).collect();
    let batch = WaveformBatch::mono(samples).unwrap();
    let head = mean_latent_loss(&t, &batch);

    for _ in 0..64 {
        mean_latent_step(&mut t, &batch);
    }

    let tail = mean_latent_loss(&t, &batch);
    assert!(head.is_finite() && tail.is_finite());
    assert!(
        tail < head,
        "mean-latent reconstruction loss did not fall: {head} -> {tail}"
    );
}
