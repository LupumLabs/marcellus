use std::num::NonZeroUsize;
use std::path::{Path, PathBuf};

use helena::{Error, RecipeFingerprint, Result};
use serde::{Deserialize, Serialize};

use crate::checkpoint::CheckpointMeta;

pub const CHECKPOINT_SCORE_EPOCH_MEAN_LOSS: &str = "epoch_mean_loss";

/// Which checkpoint role was published after a completed training step.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CheckpointKind {
    /// Cadence or final checkpoint in the schedule root.
    Latest,
    /// Best full-epoch training-loss checkpoint under the schedule's best directory.
    BestEpochMeanLoss,
}

/// Finite score used to select a checkpoint.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "CheckpointScoreRepr")]
pub struct CheckpointScore {
    name: String,
    value: f64,
    samples: NonZeroUsize,
}

impl CheckpointScore {
    pub fn new(name: impl Into<String>, value: f64, samples: NonZeroUsize) -> Result<Self> {
        let name = name.into();
        if name.trim().is_empty() {
            return Err(Error::validation("checkpoint score name cannot be empty"));
        }
        if !value.is_finite() {
            return Err(Error::validation(format!(
                "checkpoint score {name} is non-finite ({value})"
            )));
        }
        Ok(Self {
            name,
            value,
            samples,
        })
    }

    pub fn name(&self) -> &str {
        &self.name
    }

    pub fn value(&self) -> f64 {
        self.value
    }

    pub fn samples(&self) -> NonZeroUsize {
        self.samples
    }
}

#[derive(Clone, Debug, Deserialize)]
struct CheckpointScoreRepr {
    name: String,
    value: f64,
    samples: usize,
}

impl TryFrom<CheckpointScoreRepr> for CheckpointScore {
    type Error = Error;

    fn try_from(repr: CheckpointScoreRepr) -> Result<Self> {
        let samples = NonZeroUsize::new(repr.samples)
            .ok_or_else(|| Error::validation("checkpoint score must cover at least one sample"))?;
        Self::new(repr.name, repr.value, samples)
    }
}

/// One checkpoint write that completed successfully.
#[derive(Clone, Debug, PartialEq, Serialize)]
pub struct CheckpointSaveEvent {
    kind: CheckpointKind,
    completed_steps: u64,
    final_step: bool,
    score: Option<CheckpointScore>,
}

impl CheckpointSaveEvent {
    pub fn latest(completed_steps: u64, final_step: bool) -> Self {
        Self {
            kind: CheckpointKind::Latest,
            completed_steps,
            final_step,
            score: None,
        }
    }

    pub fn best_epoch_mean_loss(completed_steps: u64, score: CheckpointScore) -> Self {
        Self {
            kind: CheckpointKind::BestEpochMeanLoss,
            completed_steps,
            final_step: false,
            score: Some(score),
        }
    }

    pub fn kind(&self) -> CheckpointKind {
        self.kind
    }

    pub fn completed_steps(&self) -> u64 {
        self.completed_steps
    }

    pub fn final_step(&self) -> bool {
        self.final_step
    }

    pub fn score(&self) -> Option<&CheckpointScore> {
        self.score.as_ref()
    }
}

/// The checkpoint selected as best for a run.
#[derive(Clone, Debug, PartialEq, Serialize, Deserialize)]
#[serde(try_from = "RunCheckpointSelectionRepr")]
pub struct RunCheckpointSelection {
    kind: CheckpointKind,
    checkpoint_dir: PathBuf,
    completed_steps: u64,
    epoch: u64,
    score: CheckpointScore,
}

impl RunCheckpointSelection {
    pub fn new(
        kind: CheckpointKind,
        checkpoint_dir: impl Into<PathBuf>,
        completed_steps: u64,
        epoch: u64,
        score: CheckpointScore,
    ) -> Result<Self> {
        let checkpoint_dir = checkpoint_dir.into();
        if checkpoint_dir.as_os_str().is_empty() {
            return Err(Error::validation(
                "best checkpoint directory cannot be empty",
            ));
        }
        Ok(Self {
            kind,
            checkpoint_dir,
            completed_steps,
            epoch,
            score,
        })
    }

    pub fn kind(&self) -> CheckpointKind {
        self.kind
    }

    pub fn checkpoint_dir(&self) -> &Path {
        &self.checkpoint_dir
    }

    pub fn completed_steps(&self) -> u64 {
        self.completed_steps
    }

    pub fn epoch(&self) -> u64 {
        self.epoch
    }

    pub fn score(&self) -> &CheckpointScore {
        &self.score
    }
}

#[derive(Clone, Debug, Deserialize)]
struct RunCheckpointSelectionRepr {
    kind: CheckpointKind,
    checkpoint_dir: PathBuf,
    completed_steps: u64,
    epoch: u64,
    score: CheckpointScore,
}

impl TryFrom<RunCheckpointSelectionRepr> for RunCheckpointSelection {
    type Error = Error;

    fn try_from(repr: RunCheckpointSelectionRepr) -> Result<Self> {
        Self::new(
            repr.kind,
            repr.checkpoint_dir,
            repr.completed_steps,
            repr.epoch,
            repr.score,
        )
    }
}

/// A model that can publish a recoverable checkpoint after a completed step.
///
/// The reload gate is a typed [`RecipeFingerprint`] (A6), not a bare hash string:
/// the checkpoint records it, and reload verifies it before any weight loads.
pub trait SaveCheckpoint {
    fn save_checkpoint(
        &self,
        dir: &Path,
        run_id: &str,
        step: u64,
        recipe: &RecipeFingerprint,
    ) -> Result<CheckpointMeta>;
}
