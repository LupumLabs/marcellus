use super::*;

#[test]
fn checkpoint_schedule_requires_provenance() {
    let every = NonZeroU64::new(10).unwrap();
    assert!(CheckpointSchedule::new("checkpoints", every, cfg_recipe()).is_ok());
    // The recipe is a typed `RecipeFingerprint` now, so the old "blank hash string" case
    // is unrepresentable; only the empty *directory* remains a runtime rejection.
    assert!(matches!(
        CheckpointSchedule::new("", every, cfg_recipe()),
        Err(Error::Validation(_))
    ));
}

#[test]
fn checkpoint_selection_deserialization_enforces_invariants() {
    let score = serde_json::json!({
        "name": CHECKPOINT_SCORE_EPOCH_MEAN_LOSS,
        "value": 1.25,
        "samples": 2,
    });
    let decoded: CheckpointScore = serde_json::from_value(score.clone()).unwrap();
    assert_eq!(decoded.name(), CHECKPOINT_SCORE_EPOCH_MEAN_LOSS);
    assert_eq!(decoded.samples().get(), 2);
    assert!(
        serde_json::from_value::<CheckpointScore>(serde_json::json!({
            "name": CHECKPOINT_SCORE_EPOCH_MEAN_LOSS,
            "value": 1.25,
            "samples": 0,
        }))
        .is_err()
    );
    assert!(
        serde_json::from_value::<RunCheckpointSelection>(serde_json::json!({
            "kind": "best_epoch_mean_loss",
            "checkpoint_dir": "",
            "completed_steps": 1,
            "epoch": 1,
            "score": score,
        }))
        .is_err()
    );
}

#[test]
fn run_with_checkpoints_saves_on_cadence_and_final_step() {
    let mut model = CheckpointingModel {
        loss: 1.0,
        saved: RefCell::new(Vec::new()),
        save_delay: Duration::ZERO,
    };
    let data = vec![batch()];
    let schedule =
        CheckpointSchedule::new("checkpoints", NonZeroU64::new(2).unwrap(), cfg_recipe()).unwrap();

    let metrics = Trainer::new(nz(5), nz(10))
        .run_with_checkpoints(&mut model, &data, "run_ckpt", &schedule)
        .unwrap();

    assert_eq!(metrics.steps, 5);
    assert_eq!(model.saved_steps(), [2, 4, 5]);
}

#[test]
fn run_with_checkpoints_reports_progress_after_effects() {
    let mut model = CheckpointingModel {
        loss: 1.0,
        saved: RefCell::new(Vec::new()),
        save_delay: Duration::ZERO,
    };
    let data = vec![batch()];
    let progress = RecordingProgress::default();
    let schedule =
        CheckpointSchedule::new("checkpoints", NonZeroU64::new(2).unwrap(), cfg_recipe()).unwrap();

    let metrics = Trainer::new(nz(3), nz(10))
        .run_with_checkpoints_and_progress(&mut model, &data, "run_ckpt", &schedule, &progress)
        .unwrap();

    assert_eq!(metrics.steps, 3);
    assert_eq!(model.saved_steps(), [2, 3]);
    assert_eq!(
        progress.events(),
        vec![
            ProgressEvent::Started(3, 1),
            ProgressEvent::StepCompleted(1, 3),
            ProgressEvent::CheckpointSaved(CheckpointSaveEvent::latest(2, false)),
            ProgressEvent::StepCompleted(2, 3),
            ProgressEvent::CheckpointSaved(CheckpointSaveEvent::latest(3, true)),
            ProgressEvent::StepCompleted(3, 3),
            ProgressEvent::Finished(3),
        ]
    );
}

#[test]
fn run_with_checkpoints_saves_best_full_epoch_loss_checkpoint() {
    let dir = tempfile::tempdir().unwrap();
    let best_dir = dir.path().join("best");
    let mut model = CheckpointingModel {
        loss: 1.0,
        saved: RefCell::new(Vec::new()),
        save_delay: Duration::ZERO,
    };
    let data = vec![batch(), batch()];
    let progress = RecordingProgress::default();
    let schedule = CheckpointSchedule::new(dir.path(), NonZeroU64::new(10).unwrap(), cfg_recipe())
        .unwrap()
        .with_best_epoch_mean_loss();

    let metrics = Trainer::new(nz(5), nz(10))
        .run_with_checkpoints_and_progress(&mut model, &data, "run_ckpt", &schedule, &progress)
        .unwrap();

    assert_eq!(model.saved_in(dir.path()), [5]);
    assert_eq!(model.saved_in(&best_dir), [2, 4]);
    let best = metrics.best_checkpoint.unwrap();
    assert_eq!(best.kind(), CheckpointKind::BestEpochMeanLoss);
    assert_eq!(best.checkpoint_dir(), best_dir.as_path());
    assert_eq!(best.completed_steps(), 4);
    assert_eq!(best.epoch(), 2);
    assert_eq!(best.score().name(), CHECKPOINT_SCORE_EPOCH_MEAN_LOSS);
    assert_eq!(best.score().samples().get(), 2);
    assert!((best.score().value() - 0.69255).abs() < 0.00001);
    let events = progress.events();
    assert_eq!(events.len(), 10);
    assert_eq!(events[0], ProgressEvent::Started(5, 2));
    assert_eq!(events[1], ProgressEvent::StepCompleted(1, 5));
    assert_eq!(events[3], ProgressEvent::StepCompleted(2, 5));
    assert_eq!(events[4], ProgressEvent::StepCompleted(3, 5));
    assert_eq!(events[6], ProgressEvent::StepCompleted(4, 5));
    assert_eq!(
        events[7],
        ProgressEvent::CheckpointSaved(CheckpointSaveEvent::latest(5, true))
    );
    assert_eq!(events[8], ProgressEvent::StepCompleted(5, 5));
    assert_eq!(events[9], ProgressEvent::Finished(5));

    match &events[2] {
        ProgressEvent::CheckpointSaved(event) => {
            assert_eq!(event.kind(), CheckpointKind::BestEpochMeanLoss);
            assert_eq!(event.completed_steps(), 2);
            let score = event.score().unwrap();
            assert_eq!(score.samples().get(), 2);
            assert!((score.value() - 0.855).abs() < 0.00001);
        }
        other => panic!("expected best checkpoint event, got {other:?}"),
    }
    match &events[5] {
        ProgressEvent::CheckpointSaved(event) => {
            assert_eq!(event.kind(), CheckpointKind::BestEpochMeanLoss);
            assert_eq!(event.completed_steps(), 4);
            let score = event.score().unwrap();
            assert_eq!(score.samples().get(), 2);
            assert!((score.value() - 0.69255).abs() < 0.00001);
        }
        other => panic!("expected best checkpoint event, got {other:?}"),
    }
}
