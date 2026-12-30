use std::num::NonZeroU64;
use std::time::{Duration, Instant};

use helena::{Error, Result};

use crate::metrics::RunStepTiming;

use super::super::contract::{SynchronizedTrainStep, TrainStep, TrainStepMetrics};

pub(super) trait StepRunner<M: TrainStep> {
    fn train_step(
        &mut self,
        model: &mut M,
        batch: &M::Batch,
        completed_steps: u64,
        total_steps: u64,
    ) -> Result<TrainStepMetrics>;

    fn finish(self) -> Result<Option<RunStepTiming>>;
}

pub(super) struct UntimedSteps;

impl<M: TrainStep> StepRunner<M> for UntimedSteps {
    fn train_step(
        &mut self,
        model: &mut M,
        batch: &M::Batch,
        _completed_steps: u64,
        _total_steps: u64,
    ) -> Result<TrainStepMetrics> {
        model.train_step(batch)
    }

    fn finish(self) -> Result<Option<RunStepTiming>> {
        Ok(None)
    }
}

pub(super) struct StepTimer {
    warmup_steps: NonZeroU64,
    cold_step: Option<Duration>,
    warmup: Duration,
    steady: Duration,
    steady_steps: u64,
}

impl StepTimer {
    pub(super) fn new(warmup_steps: NonZeroU64) -> Self {
        Self {
            warmup_steps,
            cold_step: None,
            warmup: Duration::ZERO,
            steady: Duration::ZERO,
            steady_steps: 0,
        }
    }
}

impl<M: SynchronizedTrainStep> StepRunner<M> for StepTimer {
    fn train_step(
        &mut self,
        model: &mut M,
        batch: &M::Batch,
        completed_steps: u64,
        _total_steps: u64,
    ) -> Result<TrainStepMetrics> {
        // Flush work initiated by callbacks before opening the measured interval.
        model.synchronize()?;
        let started = Instant::now();
        let metrics = model.train_step(batch)?;
        model.synchronize()?;
        let elapsed = started.elapsed();
        if completed_steps == 1 {
            self.cold_step = Some(elapsed);
        }
        if completed_steps <= self.warmup_steps.get() {
            self.warmup = self.warmup.saturating_add(elapsed);
        } else {
            self.steady = self.steady.saturating_add(elapsed);
            self.steady_steps += 1;
        }
        Ok(metrics)
    }

    fn finish(self) -> Result<Option<RunStepTiming>> {
        let cold_step = self
            .cold_step
            .ok_or_else(|| Error::validation("step timing has no cold-step sample"))?;
        if self.steady_steps == 0 {
            return Err(Error::validation("step timing has no steady-step samples"));
        }
        Ok(Some(RunStepTiming::new(
            self.warmup_steps.get(),
            self.steady_steps,
            cold_step.as_secs_f64(),
            self.warmup.as_secs_f64(),
            self.steady.as_secs_f64(),
        )?))
    }
}
