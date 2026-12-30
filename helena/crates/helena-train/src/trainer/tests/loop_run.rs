use super::*;
use crate::metrics::RunMetrics;

#[test]
fn runs_loop_and_logs() {
    let mut model = DecayModel { loss: 1.0 };
    let data = vec![batch()];
    let trainer = Trainer::new(nz(10), nz(5));
    let metrics = trainer.run(&mut model, &data, "run_0").unwrap();
    assert_eq!(metrics.loss_curve.len(), 3);
    assert_eq!(
        metrics
            .loss_samples
            .iter()
            .map(|sample| sample.completed_steps)
            .collect::<Vec<_>>(),
        vec![1, 5, 10]
    );
    assert_eq!(metrics.steps, 10);
}

#[test]
fn rejects_empty_dataset() {
    let mut model = DecayModel { loss: 1.0 };
    assert!(
        Trainer::new(nz(1), nz(100))
            .run(&mut model, &[], "r")
            .is_err()
    );
}

#[test]
fn drives_a_non_trainbatch_batch_and_pools_nothing() {
    // The generic path the associated `Batch` type unlocks: a batch whose default
    // `PoolMetrics` pools nothing still drives the loop, leaving the conditioning/target
    // latent statistics absent rather than fabricated.
    let mut model = BareModel { loss: 1.0 };
    let data = vec![BareBatch, BareBatch];
    let metrics = Trainer::new(nz(4), nz(100))
        .run(&mut model, &data, "bare")
        .unwrap();
    assert_eq!(metrics.steps, 4);
    assert!(!metrics.loss_curve.is_empty());
    assert!(
        metrics.input_latents.is_none() && metrics.output_latents.is_none(),
        "the default PoolMetrics records no latent statistics"
    );
}

#[test]
fn forced_step_samples_are_recorded_off_cadence() {
    let mut model = ForcedSampleModel {
        loss: 1.0,
        completed_steps: 0,
    };
    let data = vec![batch()];
    let metrics = Trainer::new(nz(5), nz(100))
        .run(&mut model, &data, "forced")
        .unwrap();

    assert_eq!(
        metrics
            .loss_samples
            .iter()
            .map(|sample| sample.completed_steps)
            .collect::<Vec<_>>(),
        vec![1, 2, 4, 5]
    );
}

#[test]
fn step_timing_synchronizes_async_work_at_interval_boundaries() {
    let mut model = AsyncModel {
        pending_steps: Cell::new(0),
        synchronizations: Cell::new(0),
    };
    let metrics = Trainer::new(nz(4), nz(100))
        .with_step_timing(nz(2))
        .unwrap()
        .run(&mut model, &[BareBatch], "timed")
        .unwrap();

    assert_eq!(model.synchronizations.get(), 8);
    assert_eq!(model.pending_steps.get(), 0);
    let timing = metrics.step_timing.unwrap();
    assert_eq!(timing.warmup_steps(), 2);
    assert_eq!(timing.steady_steps(), 2);
    assert!(timing.steady_seconds_per_step() > 0.0);

    let json = metrics.to_json_string().unwrap();
    let decoded: RunMetrics = serde_json::from_str(&json).unwrap();
    let decoded = decoded.step_timing.unwrap();
    assert_eq!(decoded.warmup_steps(), timing.warmup_steps());
    assert_eq!(decoded.steady_steps(), timing.steady_steps());
    assert_eq!(decoded.training_seconds(), timing.training_seconds());
}

#[test]
fn step_timing_excludes_checkpoint_and_progress_callbacks() {
    struct DelayedProgress;

    impl TrainProgress for DelayedProgress {
        fn step_completed(&self, _event: TrainStepEvent, _metrics: &TrainStepMetrics) {
            std::thread::sleep(Duration::from_millis(50));
        }
    }

    let mut model = CheckpointingModel {
        loss: 1.0,
        saved: RefCell::new(Vec::new()),
        save_delay: Duration::from_millis(50),
    };
    let schedule = CheckpointSchedule::new("checkpoints", nz(1), cfg_recipe()).unwrap();
    let started = std::time::Instant::now();
    let metrics = Trainer::new(nz(4), nz(100))
        .with_step_timing(nz(2))
        .unwrap()
        .run_with_checkpoints_and_progress(
            &mut model,
            &[batch()],
            "run_ckpt",
            &schedule,
            &DelayedProgress,
        )
        .unwrap();
    let wall = started.elapsed().as_secs_f64();
    let measured = metrics.step_timing.unwrap().training_seconds();

    assert_eq!(model.saved_steps(), [1, 2, 3, 4]);
    assert!(wall - measured >= 0.35, "wall={wall}, measured={measured}");
}

#[test]
fn step_timing_requires_a_nonempty_steady_interval() {
    assert!(
        Trainer::new(nz(2), nz(100))
            .with_step_timing(nz(2))
            .is_err()
    );
}
