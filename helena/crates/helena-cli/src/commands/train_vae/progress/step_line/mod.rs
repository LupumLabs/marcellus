use std::fmt;
use std::time::Duration;

use helena_train::{TrainStepEvent, TrainStepMetrics, TrainingBatchSource};

use super::scalars::VaeStepScalars;

#[cfg(test)]
mod tests;

pub(super) struct TrainVaeStepLine<'a> {
    step: TrainVaeStepSnapshot,
    metrics: &'a TrainStepMetrics,
    anomaly: bool,
    elapsed: Duration,
}

impl<'a> TrainVaeStepLine<'a> {
    pub(super) fn new(
        event: TrainStepEvent,
        metrics: &'a TrainStepMetrics,
        anomaly: bool,
        elapsed: Duration,
    ) -> Self {
        Self {
            step: event.into(),
            metrics,
            anomaly,
            elapsed,
        }
    }
}

impl fmt::Display for TrainVaeStepLine<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let step = self.step;
        let marker = if self.anomaly { " loss-spike" } else { "" };
        let source = SourceSuffix(step.source);
        let scalars = VaeStepScalars::from_metrics(self.metrics);
        let input = scalars.input();
        let components = scalars.components_suffix();
        let posterior = scalars.posterior_suffix();
        let gradient = scalars.gradient_suffix();
        write!(
            f,
            "train-vae:{marker} step {}/{} ({:.0}%), epoch {} window {}/{}{}, \
             loss {:.6}{components}, input min {:.6} max {:.6} rms {:.6}{}{gradient}, \
             elapsed {:.1}s",
            step.completed_steps,
            step.total_steps,
            step.percent_complete(),
            step.epoch,
            step.epoch_step,
            step.batches,
            source,
            self.metrics.loss(),
            input.min,
            input.max,
            input.rms,
            posterior,
            self.elapsed.as_secs_f64()
        )
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct TrainVaeStepSnapshot {
    completed_steps: u64,
    total_steps: u64,
    batches: usize,
    epoch: u64,
    epoch_step: usize,
    source: Option<TrainingBatchSource>,
}

impl TrainVaeStepSnapshot {
    fn percent_complete(self) -> f64 {
        self.completed_steps as f64 * 100.0 / self.total_steps.max(1) as f64
    }
}

impl From<TrainStepEvent> for TrainVaeStepSnapshot {
    fn from(event: TrainStepEvent) -> Self {
        Self {
            completed_steps: event.completed_steps(),
            total_steps: event.total_steps(),
            batches: event.batches(),
            epoch: event.epoch(),
            epoch_step: event.epoch_step(),
            source: event.source(),
        }
    }
}

struct SourceSuffix(Option<TrainingBatchSource>);

impl fmt::Display for SourceSuffix {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let Some(source) = self.0 else {
            return Ok(());
        };
        write!(
            f,
            ", source item {:06} window {:04} start_frame {}",
            source.item_index, source.window_index, source.start_frame
        )
    }
}
