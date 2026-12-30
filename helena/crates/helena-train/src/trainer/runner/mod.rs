use std::num::NonZeroU64;

use helena::{Error, Result};

use crate::metrics::RunMetrics;

use super::contract::{
    NoTrainProgress, PoolMetrics, SaveCheckpoint, SynchronizedTrainStep, TrainProgress, TrainStep,
    TrainStepEvent, TrainStepMetrics,
};
use super::schedule::CheckpointSchedule;

mod checkpoint_effects;
mod timing;

use checkpoint_effects::CheckpointEffects;
use timing::{StepRunner, StepTimer, UntimedSteps};

/// Drives a [`TrainStep`] model for a fixed number of steps.
///
/// Both counts are [`NonZeroU64`] at construction: a zero step budget and a zero
/// logging cadence are unrepresentable, so the old runtime "requires at least one
/// step" rejection and the `log_every.max(1)` repair are both gone. The type
/// carries the invariant. The empty-*dataset* rejection stays runtime: data is
/// supplied to [`run`](Self::run), not the constructor.
#[derive(Clone, Copy, Debug)]
pub struct Trainer {
    /// Total optimization steps to run.
    max_steps: NonZeroU64,
    /// Record a loss sample every `log_every` steps.
    log_every: NonZeroU64,
}

/// A [`Trainer`] whose step latency is measured after an explicit warmup.
#[derive(Clone, Copy, Debug)]
pub struct TimedTrainer {
    trainer: Trainer,
    warmup_steps: NonZeroU64,
}

impl Trainer {
    /// A trainer that runs `max_steps` steps, logging every `log_every`.
    pub fn new(max_steps: NonZeroU64, log_every: NonZeroU64) -> Self {
        Self {
            max_steps,
            log_every,
        }
    }

    /// Measure synchronized training-step latency after an explicit warmup interval.
    pub fn with_step_timing(self, warmup_steps: NonZeroU64) -> Result<TimedTrainer> {
        if warmup_steps >= self.max_steps {
            return Err(Error::validation(format!(
                "step timing warmup {warmup_steps} must be less than max steps {}",
                self.max_steps
            )));
        }
        Ok(TimedTrainer {
            trainer: self,
            warmup_steps,
        })
    }

    /// Total optimization steps this trainer runs.
    pub fn max_steps(&self) -> NonZeroU64 {
        self.max_steps
    }

    /// Loss-sample logging cadence.
    pub fn log_every(&self) -> NonZeroU64 {
        self.log_every
    }

    /// Run the training loop, cycling through `data`.
    pub fn run<M: TrainStep>(
        &self,
        model: &mut M,
        data: &[M::Batch],
        run_id: impl Into<String>,
    ) -> Result<RunMetrics> {
        self.run_with_progress(model, data, run_id, &NoTrainProgress)
    }

    /// Run the training loop with progress callbacks.
    pub fn run_with_progress<M: TrainStep>(
        &self,
        model: &mut M,
        data: &[M::Batch],
        run_id: impl Into<String>,
        progress: &dyn TrainProgress,
    ) -> Result<RunMetrics> {
        self.run_core(
            model,
            data,
            run_id,
            progress,
            |_, _, _, _, _| Ok(()),
            UntimedSteps,
        )
    }

    /// Run the training loop and publish checkpoints according to `schedule`.
    pub fn run_with_checkpoints<M: TrainStep + SaveCheckpoint>(
        &self,
        model: &mut M,
        data: &[M::Batch],
        run_id: impl Into<String>,
        schedule: &CheckpointSchedule,
    ) -> Result<RunMetrics> {
        self.run_with_checkpoints_and_progress(model, data, run_id, schedule, &NoTrainProgress)
    }

    /// Run the training loop with checkpoints and progress callbacks.
    pub fn run_with_checkpoints_and_progress<M: TrainStep + SaveCheckpoint>(
        &self,
        model: &mut M,
        data: &[M::Batch],
        run_id: impl Into<String>,
        schedule: &CheckpointSchedule,
        progress: &dyn TrainProgress,
    ) -> Result<RunMetrics> {
        let mut checkpoints = CheckpointEffects::new(schedule, progress);
        self.run_core(
            model,
            data,
            run_id,
            progress,
            |model, run_id, event, step_metrics, metrics| {
                checkpoints.after_step(model, run_id, event, step_metrics, metrics)
            },
            UntimedSteps,
        )
    }

    fn run_core<M, F, S>(
        &self,
        model: &mut M,
        data: &[M::Batch],
        run_id: impl Into<String>,
        progress: &dyn TrainProgress,
        mut after_step: F,
        mut step_runner: S,
    ) -> Result<RunMetrics>
    where
        M: TrainStep,
        F: FnMut(&M, &str, TrainStepEvent, &TrainStepMetrics, &mut RunMetrics) -> Result<()>,
        S: StepRunner<M>,
    {
        if data.is_empty() {
            return Err(Error::validation("cannot train on an empty dataset"));
        }
        let max_steps = self.max_steps.get();
        let log_every = self.log_every.get();
        let mut metrics = RunMetrics::new(run_id);
        let run_id = metrics.run_id.clone();
        // The batch type decides what it can summarize; best-effort, never fatal.
        M::Batch::pool(data, &mut metrics);
        tracing::info!(
            run_id = %metrics.run_id,
            max_steps,
            batches = data.len(),
            "starting training run"
        );
        progress.started(max_steps, data.len());
        let mut batch_index = 0usize;
        for step in 0..max_steps {
            let batch = &data[batch_index];
            let completed_steps = step + 1;
            let step_metrics = step_runner.train_step(model, batch, completed_steps, max_steps)?;
            let loss = step_metrics.loss();
            let event = TrainStepEvent::new(
                completed_steps,
                max_steps,
                batch_index,
                data.len(),
                batch.batch_source(),
            );
            if step_metrics.should_record_sample()
                || completed_steps == 1
                || completed_steps.is_multiple_of(log_every)
                || completed_steps == max_steps
            {
                tracing::debug!(step, loss, "train step");
                metrics.record_step_metrics(event, &step_metrics);
            }
            after_step(model, &run_id, event, &step_metrics, &mut metrics)?;
            progress.step_completed(event, &step_metrics);
            batch_index += 1;
            if batch_index == data.len() {
                batch_index = 0;
            }
        }
        metrics.step_timing = step_runner.finish()?;
        tracing::info!(run_id = %metrics.run_id, steps = metrics.steps, "training run complete");
        progress.finished(metrics.steps);
        Ok(metrics)
    }
}

impl TimedTrainer {
    /// Run the measured training loop, cycling through `data`.
    pub fn run<M: SynchronizedTrainStep>(
        &self,
        model: &mut M,
        data: &[M::Batch],
        run_id: impl Into<String>,
    ) -> Result<RunMetrics> {
        self.run_with_progress(model, data, run_id, &NoTrainProgress)
    }

    /// Run the measured training loop with progress callbacks.
    pub fn run_with_progress<M: SynchronizedTrainStep>(
        &self,
        model: &mut M,
        data: &[M::Batch],
        run_id: impl Into<String>,
        progress: &dyn TrainProgress,
    ) -> Result<RunMetrics> {
        self.trainer.run_core(
            model,
            data,
            run_id,
            progress,
            |_, _, _, _, _| Ok(()),
            StepTimer::new(self.warmup_steps),
        )
    }

    /// Run the measured training loop with checkpoint publication.
    pub fn run_with_checkpoints<M: SynchronizedTrainStep + SaveCheckpoint>(
        &self,
        model: &mut M,
        data: &[M::Batch],
        run_id: impl Into<String>,
        schedule: &CheckpointSchedule,
    ) -> Result<RunMetrics> {
        self.run_with_checkpoints_and_progress(model, data, run_id, schedule, &NoTrainProgress)
    }

    /// Run the measured training loop with checkpoints and progress callbacks.
    pub fn run_with_checkpoints_and_progress<M: SynchronizedTrainStep + SaveCheckpoint>(
        &self,
        model: &mut M,
        data: &[M::Batch],
        run_id: impl Into<String>,
        schedule: &CheckpointSchedule,
        progress: &dyn TrainProgress,
    ) -> Result<RunMetrics> {
        let mut checkpoints = CheckpointEffects::new(schedule, progress);
        self.trainer.run_core(
            model,
            data,
            run_id,
            progress,
            |model, run_id, event, step_metrics, metrics| {
                checkpoints.after_step(model, run_id, event, step_metrics, metrics)
            },
            StepTimer::new(self.warmup_steps),
        )
    }
}
