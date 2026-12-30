use std::num::NonZeroUsize;

use helena::{Result, SeedPolicy, Temperature};

use crate::commands::EvaluateArgs;
use crate::commands::generate::resolve_seed_policy;

/// Default diffusion sampler steps, matching `generate` (the briefs' 4-16 sweet
/// spot, quality-leaning end).
const DEFAULT_STEPS: usize = 16;

/// Default noise-floor analysis window in frames.
const DEFAULT_NOISE_WINDOW: usize = 1024;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct EvaluateControls {
    steps: NonZeroUsize,
    noise_window: NonZeroUsize,
    seed_policy: SeedPolicy,
}

impl EvaluateControls {
    pub(super) fn resolve(
        args: &EvaluateArgs,
        default_temperature: Option<Temperature>,
    ) -> Result<Self> {
        let steps = args.steps.unwrap_or_else(|| {
            NonZeroUsize::new(DEFAULT_STEPS).expect("DEFAULT_STEPS is non-zero")
        });
        let noise_window = args.noise_window.unwrap_or_else(|| {
            NonZeroUsize::new(DEFAULT_NOISE_WINDOW).expect("DEFAULT_NOISE_WINDOW is non-zero")
        });
        let seed_policy = resolve_seed_policy(args.seed, None, default_temperature)?;
        Ok(Self {
            steps,
            noise_window,
            seed_policy,
        })
    }

    pub(super) fn steps(self) -> NonZeroUsize {
        self.steps
    }

    pub(super) fn noise_window(self) -> NonZeroUsize {
        self.noise_window
    }

    pub(super) fn seed_policy(self) -> SeedPolicy {
        self.seed_policy
    }
}

#[cfg(test)]
mod tests;
