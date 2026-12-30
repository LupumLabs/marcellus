use std::collections::BTreeMap;

use burn::tensor::Device;
use helena::{Error, Result};

use super::{PoolMetrics, TrainingBatchSource};

/// A model that can take one optimization step over its batch type.
///
/// The associated [`Batch`](Self::Batch) is the shape this objective consumes; its
/// [`PoolMetrics`] bound lets the generic loop summarize any batch it drives without
/// knowing the batch's internals. A new objective is a new `TrainStep` with its own
/// `Batch`, not a new loop.
pub trait TrainStep {
    /// The batch shape this objective consumes.
    type Batch: PoolMetrics;
    fn train_step(&mut self, batch: &Self::Batch) -> Result<TrainStepMetrics>;
}

/// A training step whose backend can expose completion of queued work.
pub trait SynchronizedTrainStep: TrainStep {
    /// Wait for queued optimization work to complete.
    fn synchronize(&self) -> Result<()>;
}

pub(crate) fn synchronize_backend(device: &Device) -> Result<()> {
    device
        .sync()
        .map_err(|error| Error::validation(format!("training backend sync failed: {error}")))
}

/// Coordinates of a completed optimization step.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TrainStepEvent {
    completed_steps: u64,
    total_steps: u64,
    batch_index: usize,
    batches: usize,
    epoch: u64,
    epoch_step: usize,
    source: Option<TrainingBatchSource>,
}

impl TrainStepEvent {
    pub(crate) fn new(
        completed_steps: u64,
        total_steps: u64,
        batch_index: usize,
        batches: usize,
        source: Option<TrainingBatchSource>,
    ) -> Self {
        let safe_batches = batches.max(1);
        let zero_based_step = completed_steps.saturating_sub(1);
        Self {
            completed_steps,
            total_steps,
            batch_index,
            batches,
            epoch: zero_based_step / safe_batches as u64 + 1,
            epoch_step: batch_index + 1,
            source,
        }
    }

    /// Completed steps, 1-based.
    pub fn completed_steps(&self) -> u64 {
        self.completed_steps
    }

    /// Requested total steps.
    pub fn total_steps(&self) -> u64 {
        self.total_steps
    }

    /// Zero-based index into the loop's batch slice for this step.
    pub fn batch_index(&self) -> usize {
        self.batch_index
    }

    /// Number of batches in the loop.
    pub fn batches(&self) -> usize {
        self.batches
    }

    /// One-based deterministic pass over `batches`.
    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    /// One-based position within the current epoch.
    pub fn epoch_step(&self) -> usize {
        self.epoch_step
    }

    /// Optional source identity for the batch.
    pub fn source(&self) -> Option<TrainingBatchSource> {
        self.source
    }
}

/// Finite scalar metrics produced by one successful optimizer step.
#[derive(Clone, Debug, PartialEq)]
pub struct TrainStepMetrics {
    loss: f32,
    scalars: BTreeMap<String, f64>,
    record_sample: bool,
}

impl TrainStepMetrics {
    /// A step with only the primary training loss.
    pub fn new(loss: f32) -> Result<Self> {
        if !loss.is_finite() {
            return Err(Error::validation(format!(
                "training loss is non-finite ({loss}); optimizer step skipped"
            )));
        }
        Ok(Self {
            loss,
            scalars: BTreeMap::new(),
            record_sample: false,
        })
    }

    /// Attach an auxiliary finite scalar.
    pub fn with_scalar(mut self, name: impl Into<String>, value: impl Into<f64>) -> Result<Self> {
        self.insert_scalar(name, value)?;
        Ok(self)
    }

    /// Insert an auxiliary finite scalar.
    pub fn insert_scalar(&mut self, name: impl Into<String>, value: impl Into<f64>) -> Result<()> {
        let name = name.into();
        if name.is_empty() {
            return Err(Error::validation("training metric names must be non-empty"));
        }
        let value = value.into();
        if !value.is_finite() {
            return Err(Error::validation(format!(
                "training metric {name} is non-finite ({value}); optimizer step skipped"
            )));
        }
        self.scalars.insert(name, value);
        Ok(())
    }

    /// Force this step into the run's structured loss samples.
    pub fn force_record_sample(&mut self) {
        self.record_sample = true;
    }

    /// This step requested persistence even if it is off the normal logging cadence.
    pub fn should_record_sample(&self) -> bool {
        self.record_sample
    }

    /// The primary optimization loss.
    pub fn loss(&self) -> f32 {
        self.loss
    }

    /// Auxiliary scalar metrics.
    pub fn scalars(&self) -> &BTreeMap<String, f64> {
        &self.scalars
    }
}
