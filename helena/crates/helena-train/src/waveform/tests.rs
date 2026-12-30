use std::num::{NonZeroU64, NonZeroUsize};

use super::*;
use crate::{TrainStep, Trainer, WaveformBatch};

fn target(frames: usize) -> WaveformBatch {
    let denom = frames.saturating_sub(1).max(1) as f32;
    let mut samples = Vec::with_capacity(frames);
    for frame in 0..frames {
        let t = -1.0 + 2.0 * frame as f32 / denom;
        let phase = core::f32::consts::PI * t;
        samples.push(0.45 * phase.sin() + 0.30 * (3.0 * phase).cos() + 0.15 * (5.0 * phase).sin());
    }
    WaveformBatch::mono(samples).unwrap()
}

fn mse(trainer: &WaveformMlpTrainer, target: &WaveformMlpTarget) -> f32 {
    let pred = trainer.model().forward_frames(target.frames()).unwrap();
    let target = target.full_tensor(trainer.device());
    let diff = pred - target;
    diff.clone().mul(diff).mean().into_scalar::<f32>()
}

#[test]
fn config_rejects_invalid_learning_rate() {
    let config = WaveformMlpTrainerConfig::new(1, 16, 1, 4).with_learning_rate(0.0);
    assert!(config.init(&helena_model::cpu_device().autodiff()).is_err());
}

#[test]
fn training_rejects_channel_mismatch() {
    let device = helena_model::cpu_device().autodiff();
    let mut trainer = WaveformMlpTrainerConfig::new(2, 16, 1, 4)
        .init(&device)
        .unwrap();
    let target = WaveformMlpTarget::new(&target(16), 1).unwrap();
    let err = trainer.train_step(&target).unwrap_err();
    assert!(err.to_string().contains("expects 2"));
}

#[test]
fn coordinate_mlp_overfits_named_waveform_probe() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(7);
    let mut trainer = WaveformMlpTrainerConfig::new(1, 64, 2, 8)
        .with_learning_rate(1e-2)
        .init(&device)
        .unwrap();
    let batch = WaveformMlpTarget::new(&target(64), 1).unwrap();
    let before = mse(&trainer, &batch);

    Trainer::new(NonZeroU64::new(500).unwrap(), NonZeroU64::new(500).unwrap())
        .run(
            &mut trainer,
            std::slice::from_ref(&batch),
            "waveform-mlp-overfit",
        )
        .unwrap();

    let after = mse(&trainer, &batch);
    assert!(
        after < before * 0.05,
        "direct waveform MLP should overfit the probe: before={before}, after={after}"
    );
    assert!(
        after < 1e-3,
        "direct waveform MLP should reach low sample MSE, got {after}"
    );
}

#[test]
fn sampled_coordinate_mlp_reduces_full_target_loss() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(7);
    let policy = WaveformMlpTrainingPolicy::new(
        WaveformMlpSampling::frames_per_step(NonZeroUsize::new(16).unwrap()),
        7,
    );
    let mut trainer = WaveformMlpTrainerConfig::new(1, 64, 2, 8)
        .with_learning_rate(1e-2)
        .init_with_policy(&device, policy)
        .unwrap();
    let batch = WaveformMlpTarget::new(&target(64), 1).unwrap();
    let before = mse(&trainer, &batch);

    Trainer::new(NonZeroU64::new(600).unwrap(), NonZeroU64::new(600).unwrap())
        .run(
            &mut trainer,
            std::slice::from_ref(&batch),
            "waveform-mlp-sampled-overfit",
        )
        .unwrap();

    let after = mse(&trainer, &batch);
    assert!(
        after < before * 0.10,
        "sampled coordinate training should reduce full-target MSE: before={before}, after={after}"
    );
}

#[test]
fn sampled_policy_rejects_more_frames_than_target() {
    let device = helena_model::cpu_device().autodiff();
    let policy = WaveformMlpTrainingPolicy::new(
        WaveformMlpSampling::frames_per_step(NonZeroUsize::new(65).unwrap()),
        7,
    );
    let mut trainer = WaveformMlpTrainerConfig::new(1, 16, 1, 4)
        .init_with_policy(&device, policy)
        .unwrap();
    let batch = WaveformMlpTarget::new(&target(64), 1).unwrap();

    assert!(
        trainer
            .train_step(&batch)
            .unwrap_err()
            .to_string()
            .contains("exceeds target frame count")
    );
}

#[cfg(not(target_family = "wasm"))]
#[test]
fn latent_table_rejects_concurrent_f64_configuration() {
    crate::runtime::with_fresh_device(|device| {
        let device = device.autodiff();
        crate::runtime::require_training_device(&device).unwrap();
        // Force configure to win after the trainer's initial snapshot.
        std::thread::spawn(|| {
            helena_model::cpu_device()
                .configure(burn::tensor::FloatDType::F64)
                .unwrap();
        })
        .join()
        .unwrap();
        assert!(matches!(
            WaveformLatentTable::new(1, 2, 0.1, 0, &device),
            Err(helena::Error::Validation(msg)) if msg.contains("F32")
        ));
    });
}
