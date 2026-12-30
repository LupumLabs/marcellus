use std::num::NonZeroUsize;

use helena::{Error, Result};

use crate::commands::DiversityArgs;

/// Default diffusion sampler steps, matching `generate`/`evaluate`.
const DEFAULT_STEPS: usize = 16;

/// Default seed-grid size (draws per condition).
const DEFAULT_SEED_COUNT: usize = 4;

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct DiversityControls {
    steps: NonZeroUsize,
    seed_count: NonZeroUsize,
}

impl DiversityControls {
    pub(super) fn resolve(args: &DiversityArgs) -> Result<Self> {
        let seed_count = args.seed_count.unwrap_or_else(|| {
            NonZeroUsize::new(DEFAULT_SEED_COUNT).expect("DEFAULT_SEED_COUNT > 0")
        });
        if seed_count.get() < 2 {
            return Err(Error::validation(
                "diversity needs at least 2 seeds per condition (--seed-count >= 2)",
            ));
        }
        let steps = args.steps.unwrap_or_else(|| {
            NonZeroUsize::new(DEFAULT_STEPS).expect("DEFAULT_STEPS is non-zero")
        });
        Ok(Self { steps, seed_count })
    }

    pub(super) fn steps(self) -> NonZeroUsize {
        self.steps
    }

    pub(super) fn seed_count(self) -> NonZeroUsize {
        self.seed_count
    }
}

#[cfg(test)]
mod tests;
