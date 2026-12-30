//! Public contracts shared by trainer implementations and the generic loop.

pub use batch::{PoolMetrics, TrainBatch, TrainingBatchSource};
pub use checkpoint::{
    CHECKPOINT_SCORE_EPOCH_MEAN_LOSS, CheckpointKind, CheckpointSaveEvent, CheckpointScore,
    RunCheckpointSelection, SaveCheckpoint,
};
pub use progress::{NoTrainProgress, TrainProgress};
pub(crate) use step::synchronize_backend;
pub use step::{SynchronizedTrainStep, TrainStep, TrainStepEvent, TrainStepMetrics};

mod batch;
mod checkpoint;
mod progress;
mod step;
