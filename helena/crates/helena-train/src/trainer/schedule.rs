use std::num::NonZeroU64;
use std::path::{Path, PathBuf};

use helena::{Error, RecipeFingerprint, Result};

pub const BEST_CHECKPOINT_DIR: &str = "best";

/// Checkpoint cadence for a training run.
///
/// The reload gate carried here is a typed [`RecipeFingerprint`] (A6), not a bare
/// hash string: every checkpoint the schedule triggers stamps this fingerprint, and
/// reload verifies it before any weights load.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct CheckpointSchedule {
    dir: PathBuf,
    every_steps: NonZeroU64,
    recipe: RecipeFingerprint,
    best_epoch_mean_loss: bool,
}

impl CheckpointSchedule {
    /// Build a schedule rooted at `dir`.
    pub fn new(
        dir: impl AsRef<Path>,
        every_steps: NonZeroU64,
        recipe: RecipeFingerprint,
    ) -> Result<Self> {
        let dir = dir.as_ref();
        if dir.as_os_str().is_empty() {
            return Err(Error::validation("checkpoint directory cannot be empty"));
        }
        Ok(Self {
            dir: dir.to_path_buf(),
            every_steps,
            recipe,
            best_epoch_mean_loss: false,
        })
    }

    /// Also publish the best full-epoch mean-loss checkpoint under `dir/best`.
    pub fn with_best_epoch_mean_loss(mut self) -> Self {
        self.best_epoch_mean_loss = true;
        self
    }

    pub fn dir(&self) -> &Path {
        &self.dir
    }

    pub fn every_steps(&self) -> NonZeroU64 {
        self.every_steps
    }

    /// The recipe fingerprint every triggered checkpoint reloads against.
    pub fn recipe(&self) -> &RecipeFingerprint {
        &self.recipe
    }

    pub fn best_epoch_mean_loss_dir(&self) -> Option<PathBuf> {
        self.best_epoch_mean_loss
            .then(|| self.dir.join(BEST_CHECKPOINT_DIR))
    }

    pub(super) fn should_save(&self, completed_steps: u64, is_final: bool) -> bool {
        completed_steps > 0 && (completed_steps.is_multiple_of(self.every_steps.get()) || is_final)
    }
}
