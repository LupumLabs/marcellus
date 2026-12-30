use std::num::NonZeroUsize;

use helena::Result;

use crate::commands::SweepArgs;

mod axis;
mod range;
mod steps;

pub(super) use axis::SweepAxis;
pub(super) use range::SweepRange;
pub(super) use steps::SweepStepCount;

/// Default diffusion sampler steps, matching `generate`/`evaluate`/`diversity`.
const DEFAULT_STEPS: usize = 16;

/// Default seeds averaged per sweep step.
const DEFAULT_SEED_COUNT: usize = 4;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct SweepControls {
    sampler_steps: NonZeroUsize,
    seed_count: NonZeroUsize,
    axis: SweepAxis,
    range: SweepRange,
    sweep_steps: SweepStepCount,
}

impl SweepControls {
    pub(super) fn resolve(args: &SweepArgs, cond_dim: usize) -> Result<Self> {
        let axis = SweepAxis::new(args.control_dim, cond_dim)?;
        let range = SweepRange::new(args.low, args.high)?;
        let sweep_steps = SweepStepCount::new(args.sweep_steps)?;
        let sampler_steps = args.steps.unwrap_or_else(|| {
            NonZeroUsize::new(DEFAULT_STEPS).expect("DEFAULT_STEPS is non-zero")
        });
        let seed_count = args.seed_count.unwrap_or_else(|| {
            NonZeroUsize::new(DEFAULT_SEED_COUNT).expect("DEFAULT_SEED_COUNT > 0")
        });

        Ok(Self {
            sampler_steps,
            seed_count,
            axis,
            range,
            sweep_steps,
        })
    }

    pub(super) fn sampler_steps(self) -> NonZeroUsize {
        self.sampler_steps
    }

    pub(super) fn seed_count(self) -> NonZeroUsize {
        self.seed_count
    }

    pub(super) fn axis(self) -> SweepAxis {
        self.axis
    }

    pub(super) fn range(self) -> SweepRange {
        self.range
    }

    pub(super) fn sweep_steps(self) -> SweepStepCount {
        self.sweep_steps
    }
}

#[cfg(test)]
mod tests;
