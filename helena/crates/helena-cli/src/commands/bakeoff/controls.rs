use std::num::NonZeroUsize;

use helena::{Error, Result};

use crate::commands::BakeoffArgs;
use crate::commands::shared::SeedGrid;

/// Default equal-width signal-variance bins of the per-SNR loss curve.
const DEFAULT_BINS: usize = 8;
/// Default signal-variance sweep points spanning `[0, 1]` for the per-SNR arm.
const DEFAULT_GAMMA_STEPS: usize = 16;
/// Default few-step seeds drawn per condition.
const DEFAULT_SEED_COUNT: usize = 4;
/// Default candidate few-step budgets (the briefs' 4-16 sweet spot).
const DEFAULT_STEP_BUDGETS: [usize; 3] = [4, 8, 16];
/// Default converged many-step reference budget the gaps are measured against.
const DEFAULT_REFERENCE_STEPS: usize = 64;

pub(super) struct BakeoffControls {
    pub(super) bins: NonZeroUsize,
    pub(super) gammas: Vec<f32>,
    pub(super) seeds: SeedGrid,
    pub(super) step_budgets: Vec<NonZeroUsize>,
    pub(super) reference_steps: NonZeroUsize,
}

impl BakeoffControls {
    pub(super) fn resolve(args: &BakeoffArgs) -> Result<Self> {
        let bins = args
            .bins
            .unwrap_or_else(|| NonZeroUsize::new(DEFAULT_BINS).expect("DEFAULT_BINS is non-zero"));
        let gamma_steps = args
            .gamma_steps
            .unwrap_or_else(|| {
                NonZeroUsize::new(DEFAULT_GAMMA_STEPS).expect("DEFAULT_GAMMA_STEPS > 0")
            })
            .get();
        if gamma_steps < 2 {
            return Err(Error::validation(
                "--gamma-steps must be >= 2 to span the [0, 1] signal-variance range",
            ));
        }
        let seed_count = args.seed_count.unwrap_or_else(|| {
            NonZeroUsize::new(DEFAULT_SEED_COUNT).expect("DEFAULT_SEED_COUNT > 0")
        });
        let reference_steps = args.reference_steps.unwrap_or_else(|| {
            NonZeroUsize::new(DEFAULT_REFERENCE_STEPS).expect("DEFAULT_REFERENCE_STEPS > 0")
        });
        let step_budgets: Vec<NonZeroUsize> = if args.steps.is_empty() {
            DEFAULT_STEP_BUDGETS
                .iter()
                .map(|&s| NonZeroUsize::new(s).expect("DEFAULT_STEP_BUDGETS entries are non-zero"))
                .collect()
        } else {
            args.steps.clone()
        };
        if let Some(&bad) = step_budgets.iter().find(|&&s| s >= reference_steps) {
            return Err(Error::validation(format!(
                "--steps {bad} must be strictly less than --reference-steps {reference_steps}"
            )));
        }

        let gammas: Vec<f32> = (0..gamma_steps)
            .map(|i| i as f32 / (gamma_steps - 1) as f32)
            .collect();

        let seeds = SeedGrid::new(args.base_seed, seed_count)?;

        Ok(Self {
            bins,
            gammas,
            seeds,
            step_budgets,
            reference_steps,
        })
    }
}
