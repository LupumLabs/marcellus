//! Generic training-loop contracts and orchestration.

mod contract;
mod gradients;
mod runner;
mod schedule;
mod steppable;

pub(crate) use contract::synchronize_backend;
pub use contract::{
    CHECKPOINT_SCORE_EPOCH_MEAN_LOSS, CheckpointKind, CheckpointSaveEvent, CheckpointScore,
    NoTrainProgress, PoolMetrics, RunCheckpointSelection, SaveCheckpoint, SynchronizedTrainStep,
    TrainBatch, TrainProgress, TrainStep, TrainStepEvent, TrainStepMetrics, TrainingBatchSource,
};
pub(crate) use gradients::ensure_gradients_finite;
pub use runner::{TimedTrainer, Trainer};
pub use schedule::CheckpointSchedule;
pub use steppable::{LearningRate, SteppableModule};

#[cfg(test)]
mod tests;
