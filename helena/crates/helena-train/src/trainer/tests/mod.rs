use std::{
    cell::{Cell, RefCell},
    num::{NonZeroU32, NonZeroU64},
    path::{Path, PathBuf},
    time::Duration,
};

use helena::{
    Conditioning, Continuous, Error, FrameSeq, GlobalLatent, Latent, RecipeFingerprint, Result,
    SampleRate, Tensor, TimeBase,
};

use crate::checkpoint::CheckpointMeta;

use super::*;

/// A test recipe fingerprint, minted through serde (the transparent `sha256:` form)
/// so a test needs no full experiment spec to build one.
pub(super) fn recipe(tag: &str) -> RecipeFingerprint {
    serde_json::from_value(serde_json::json!(helena::provenance::sha256_hex(
        tag.as_bytes()
    )))
    .expect("valid sha256 fingerprint")
}

/// The `"cfg-hash"` stand-in the checkpoint fixtures assert against.
pub(super) fn cfg_recipe() -> RecipeFingerprint {
    recipe("a")
}

fn time_base() -> TimeBase {
    TimeBase::new(
        SampleRate::try_from(48_000).unwrap(),
        NonZeroU32::new(480).unwrap(),
    )
}

/// Nonzero `u64` helper for the smart [`Trainer::new`] step/cadence arguments.
pub(super) fn nz(n: u64) -> NonZeroU64 {
    NonZeroU64::new(n).expect("test step count is nonzero")
}

struct DecayModel {
    loss: f32,
}

impl TrainStep for DecayModel {
    type Batch = TrainBatch;

    fn train_step(&mut self, _batch: &TrainBatch) -> Result<TrainStepMetrics> {
        self.loss *= 0.9;
        TrainStepMetrics::new(self.loss)
    }
}

/// A batch with no poolable latents: exercises the generic loop over a non-`TrainBatch`
/// batch driven by the default no-op [`PoolMetrics`].
struct BareBatch;

impl PoolMetrics for BareBatch {}

struct BareModel {
    loss: f32,
}

impl TrainStep for BareModel {
    type Batch = BareBatch;

    fn train_step(&mut self, _batch: &BareBatch) -> Result<TrainStepMetrics> {
        self.loss *= 0.9;
        TrainStepMetrics::new(self.loss)
    }
}

struct ForcedSampleModel {
    loss: f32,
    completed_steps: u64,
}

struct AsyncModel {
    pending_steps: Cell<u64>,
    synchronizations: Cell<u64>,
}

impl TrainStep for AsyncModel {
    type Batch = BareBatch;

    fn train_step(&mut self, _batch: &BareBatch) -> Result<TrainStepMetrics> {
        self.pending_steps
            .set(self.pending_steps.get().saturating_add(1));
        std::thread::sleep(Duration::from_millis(1));
        TrainStepMetrics::new(1.0)
    }
}

impl SynchronizedTrainStep for AsyncModel {
    fn synchronize(&self) -> Result<()> {
        self.synchronizations
            .set(self.synchronizations.get().saturating_add(1));
        self.pending_steps.set(0);
        Ok(())
    }
}

impl TrainStep for ForcedSampleModel {
    type Batch = TrainBatch;

    fn train_step(&mut self, _batch: &TrainBatch) -> Result<TrainStepMetrics> {
        self.completed_steps += 1;
        self.loss *= 0.9;
        let mut metrics = TrainStepMetrics::new(self.loss)?;
        if self.completed_steps.is_multiple_of(2) {
            metrics.force_record_sample();
        }
        Ok(metrics)
    }
}

struct CheckpointingModel {
    loss: f32,
    saved: RefCell<Vec<(PathBuf, u64)>>,
    save_delay: Duration,
}

impl CheckpointingModel {
    fn saved_steps(&self) -> Vec<u64> {
        self.saved.borrow().iter().map(|(_, step)| *step).collect()
    }

    fn saved_in(&self, dir: &Path) -> Vec<u64> {
        self.saved
            .borrow()
            .iter()
            .filter_map(|(saved_dir, step)| (saved_dir == dir).then_some(*step))
            .collect()
    }
}

impl TrainStep for CheckpointingModel {
    type Batch = TrainBatch;

    fn train_step(&mut self, _batch: &TrainBatch) -> Result<TrainStepMetrics> {
        self.loss *= 0.9;
        TrainStepMetrics::new(self.loss)
    }
}

impl SynchronizedTrainStep for CheckpointingModel {
    fn synchronize(&self) -> Result<()> {
        Ok(())
    }
}

impl SaveCheckpoint for CheckpointingModel {
    fn save_checkpoint(
        &self,
        dir: &Path,
        run_id: &str,
        step: u64,
        recipe: &RecipeFingerprint,
    ) -> Result<CheckpointMeta> {
        assert_eq!(run_id, "run_ckpt");
        assert_eq!(recipe, &cfg_recipe());
        std::thread::sleep(self.save_delay);
        self.saved.borrow_mut().push((dir.to_path_buf(), step));
        CheckpointMeta::new(run_id, step, *recipe, format!("weights-{step}.helw"))
    }
}

#[derive(Clone, Debug, PartialEq)]
enum ProgressEvent {
    Started(u64, usize),
    CheckpointSaved(CheckpointSaveEvent),
    StepCompleted(u64, u64),
    Finished(u64),
}

#[derive(Default)]
struct RecordingProgress {
    events: RefCell<Vec<ProgressEvent>>,
}

impl RecordingProgress {
    fn events(&self) -> Vec<ProgressEvent> {
        self.events.borrow().clone()
    }

    fn push(&self, event: ProgressEvent) {
        self.events.borrow_mut().push(event);
    }
}

impl TrainProgress for RecordingProgress {
    fn started(&self, total_steps: u64, batches: usize) {
        self.push(ProgressEvent::Started(total_steps, batches));
    }

    fn checkpoint_saved(&self, event: CheckpointSaveEvent) {
        self.push(ProgressEvent::CheckpointSaved(event));
    }

    fn step_completed(&self, event: TrainStepEvent, _metrics: &TrainStepMetrics) {
        self.push(ProgressEvent::StepCompleted(
            event.completed_steps(),
            event.total_steps(),
        ));
    }

    fn finished(&self, total_steps: u64) {
        self.push(ProgressEvent::Finished(total_steps));
    }
}

fn batch() -> TrainBatch {
    let global = GlobalLatent::new(Tensor::new([1, 2], vec![1.0, 0.0]).unwrap()).unwrap();
    // The target is continuous by type now; the loop is objective-blind, so the exact
    // values do not matter — only that a batch is present to cycle over.
    let target = Latent::<Continuous>::new(FrameSeq::new(3, 2, vec![0.0; 6]).unwrap(), time_base());
    TrainBatch {
        conditioning: Conditioning::new().with_global(global),
        target,
    }
}

mod checkpoint;
mod loop_run;
mod report;
