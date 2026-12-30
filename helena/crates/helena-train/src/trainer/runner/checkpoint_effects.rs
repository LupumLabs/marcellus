use std::num::NonZeroUsize;

use helena::{Error, RecipeFingerprint, Result};

use crate::metrics::RunMetrics;

use super::super::contract::{
    CHECKPOINT_SCORE_EPOCH_MEAN_LOSS, CheckpointKind, CheckpointSaveEvent, CheckpointScore,
    RunCheckpointSelection, SaveCheckpoint, TrainProgress, TrainStepEvent, TrainStepMetrics,
};
use super::super::schedule::CheckpointSchedule;

pub(super) struct CheckpointEffects<'a> {
    schedule: &'a CheckpointSchedule,
    progress: &'a dyn TrainProgress,
    best_epoch: BestEpochCheckpointState,
}

impl<'a> CheckpointEffects<'a> {
    pub(super) fn new(schedule: &'a CheckpointSchedule, progress: &'a dyn TrainProgress) -> Self {
        Self {
            schedule,
            progress,
            best_epoch: BestEpochCheckpointState::new(schedule),
        }
    }

    pub(super) fn after_step<M: SaveCheckpoint>(
        &mut self,
        model: &M,
        run_id: &str,
        event: TrainStepEvent,
        step_metrics: &TrainStepMetrics,
        metrics: &mut RunMetrics,
    ) -> Result<()> {
        let is_final = event.completed_steps() == event.total_steps();
        if self.schedule.should_save(event.completed_steps(), is_final) {
            let meta = model.save_checkpoint(
                self.schedule.dir(),
                run_id,
                event.completed_steps(),
                self.schedule.recipe(),
            )?;
            tracing::info!(
                run_id = %meta.run_id,
                step = meta.step,
                weights_file = %meta.weights_file.display(),
                "saved training checkpoint"
            );
            self.progress.checkpoint_saved(CheckpointSaveEvent::latest(
                event.completed_steps(),
                is_final,
            ));
        }
        self.best_epoch.maybe_save(
            model,
            run_id,
            event,
            step_metrics.loss(),
            metrics,
            self.progress,
        )
    }
}

#[derive(Clone, Debug)]
struct BestEpochCheckpointState {
    dir: Option<std::path::PathBuf>,
    recipe: RecipeFingerprint,
    current: EpochLoss,
    best_score: Option<f64>,
}

impl BestEpochCheckpointState {
    fn new(schedule: &CheckpointSchedule) -> Self {
        Self {
            dir: schedule.best_epoch_mean_loss_dir(),
            recipe: *schedule.recipe(),
            current: EpochLoss::default(),
            best_score: None,
        }
    }

    fn maybe_save<M>(
        &mut self,
        model: &M,
        run_id: &str,
        event: TrainStepEvent,
        loss: f32,
        metrics: &mut RunMetrics,
        progress: &dyn TrainProgress,
    ) -> Result<()>
    where
        M: SaveCheckpoint,
    {
        let Some(dir) = self.dir.clone() else {
            return Ok(());
        };
        let Some(summary) = self.current.observe(event, loss)? else {
            return Ok(());
        };
        if self
            .best_score
            .is_some_and(|best| summary.mean_loss >= best)
        {
            return Ok(());
        }

        let score = CheckpointScore::new(
            CHECKPOINT_SCORE_EPOCH_MEAN_LOSS,
            summary.mean_loss,
            summary.samples,
        )?;
        let meta = model.save_checkpoint(&dir, run_id, summary.completed_steps, &self.recipe)?;
        tracing::info!(
            run_id = %meta.run_id,
            step = meta.step,
            weights_file = %meta.weights_file.display(),
            score_name = score.name(),
            score_value = score.value(),
            "saved best training checkpoint"
        );
        self.best_score = Some(score.value());
        metrics.set_best_checkpoint(RunCheckpointSelection::new(
            CheckpointKind::BestEpochMeanLoss,
            dir,
            summary.completed_steps,
            summary.epoch,
            score.clone(),
        )?);
        progress.checkpoint_saved(CheckpointSaveEvent::best_epoch_mean_loss(
            summary.completed_steps,
            score,
        ));
        Ok(())
    }
}

#[derive(Clone, Debug, Default)]
struct EpochLoss {
    epoch: Option<u64>,
    sum: f64,
    samples: usize,
}

impl EpochLoss {
    fn observe(&mut self, event: TrainStepEvent, loss: f32) -> Result<Option<EpochLossSummary>> {
        let epoch = event.epoch();
        if self.epoch != Some(epoch) {
            self.epoch = Some(epoch);
            self.sum = 0.0;
            self.samples = 0;
        }
        self.sum += f64::from(loss);
        self.samples += 1;
        if event.epoch_step() != event.batches() {
            return Ok(None);
        }
        let samples = NonZeroUsize::new(self.samples).ok_or_else(|| {
            Error::validation("cannot score a best checkpoint over an empty epoch")
        })?;
        let summary = EpochLossSummary {
            epoch,
            completed_steps: event.completed_steps(),
            mean_loss: self.sum / samples.get() as f64,
            samples,
        };
        self.epoch = None;
        self.sum = 0.0;
        self.samples = 0;
        Ok(Some(summary))
    }
}

#[derive(Clone, Copy, Debug)]
struct EpochLossSummary {
    epoch: u64,
    completed_steps: u64,
    mean_loss: f64,
    samples: NonZeroUsize,
}
