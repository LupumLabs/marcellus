use super::*;

#[test]
fn mlp_trainer_checks_lazy_weight_capacity() {
    let device = helena_model::cpu_device().autodiff();
    // Construction stores only lazy initializers. Never project the model here.
    let oversized = MlpTrainerConfig::new(1, 1 << 30, 1).init(&device);
    assert!(matches!(oversized, Err(Error::Validation(msg)) if msg.contains("weight capacity")));
    let overflow = MlpTrainerConfig::new(usize::MAX, 1, 1).init(&device);
    assert!(matches!(overflow, Err(Error::Validation(_))));
}

// The old `rejects_token_target` test is DELETED as unrepresentable: `TrainBatch::target`
// is a `Latent<Continuous>` now, so a token target cannot be constructed — the MlpTrainer's
// "expects a continuous target" runtime rejection is gone with the `AudioLatent` enum.

#[test]
fn rejects_empty_target_and_stays_usable() {
    let device = helena_model::cpu_device().autodiff();
    device.seed(0);
    let mut trainer = MlpTrainerConfig::new(2, 4, 2).init(&device).unwrap();

    // A zero-frame target is representable (emptiness is structural on `FrameSeq`); the
    // trainer's frame count is zero, so `time_conditioned_input` rejects it at step time.
    let empty = TrainBatch {
        conditioning: conditioning(&[0.0, 0.0]),
        target: Latent::<Continuous>::new(FrameSeq::new(0, 2, vec![]).unwrap(), time_base()),
    };
    assert!(trainer.train_step(&empty).is_err());

    let good = batch(&[1.0, -1.0], &[0.5, -0.5, 0.25, 0.75], 2, 2);
    assert!(trainer.train_step(&good).is_ok());
}

#[test]
fn rejects_invalid_learning_rate_at_construction() {
    // The finite-positive learning-rate invariant is now validated once at construction
    // (the single `LearningRate` definition), not re-checked per step — so an invalid rate
    // fails `init`, not the first `train_step`.
    let device = helena_model::cpu_device().autodiff();
    for bad in [f64::NAN, 0.0, -1.0, f64::INFINITY] {
        assert!(
            matches!(
                MlpTrainerConfig::new(2, 4, 2)
                    .with_learning_rate(bad)
                    .init(&device),
                Err(Error::Validation(_))
            ),
            "expected error for learning_rate {bad}"
        );
    }
}

#[test]
fn non_finite_target_is_unrepresentable() {
    // A non-finite target can never reach `train_step`: `FrameSeq` rejects NaN at
    // construction, so the runtime scan the MlpTrainer once performed is gone.
    assert!(FrameSeq::new(1, 2, vec![f32::NAN, 0.0]).is_err());
}
