use super::{CheckpointSaveEvent, TrainStepEvent, TrainStepMetrics};

/// Progress sink for long training runs.
///
/// The core loop reports completed effects only: a step callback fires after the
/// optimizer step and any checkpoint side effect both succeed. Implementations should
/// keep callbacks cheap and side-effect failures out of the training result.
pub trait TrainProgress {
    /// Training is about to start.
    fn started(&self, total_steps: u64, batches: usize) {
        let _ = (total_steps, batches);
    }

    /// A checkpoint was persisted after `completed_steps`.
    fn checkpoint_saved(&self, event: CheckpointSaveEvent) {
        let _ = event;
    }

    /// One optimization step completed successfully.
    fn step_completed(&self, event: TrainStepEvent, metrics: &TrainStepMetrics) {
        let _ = (event, metrics);
    }

    /// The loop completed all requested steps.
    fn finished(&self, total_steps: u64) {
        let _ = total_steps;
    }
}

/// Progress sink that records nothing.
#[derive(Clone, Copy, Debug, Default)]
pub struct NoTrainProgress;

impl TrainProgress for NoTrainProgress {}
