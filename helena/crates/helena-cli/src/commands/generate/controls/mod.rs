use std::num::NonZeroUsize;

use helena::diffusion::GuidanceSchedule;
use helena::{Error, GuidanceScale, Result, SeedPolicy, Temperature};

use crate::commands::GenerateArgs;

use guidance::resolve_guidance_scale;

mod guidance;
mod seed_policy;

pub(super) use guidance::guidance_label;
pub(in crate::commands) use seed_policy::resolve_seed_policy;

/// Quality-leaning default before sampler distillation.
const DEFAULT_STEPS: usize = 16;

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct GenerateControls {
    steps: NonZeroUsize,
    guidance_schedule: GuidanceSchedule,
    guidance_scale: GuidanceScale,
    seed_policy: SeedPolicy,
}

impl GenerateControls {
    pub(super) fn resolve(
        args: &GenerateArgs,
        default_guidance: GuidanceScale,
        default_temperature: Option<Temperature>,
        generator_kind: &str,
    ) -> Result<Self> {
        let steps = args.steps.unwrap_or_else(|| {
            NonZeroUsize::new(DEFAULT_STEPS).expect("DEFAULT_STEPS is non-zero")
        });
        let guidance_schedule = args.guidance_schedule.unwrap_or_default();
        if guidance_schedule != GuidanceSchedule::Constant && generator_kind == "mlp" {
            return Err(Error::validation(
                "the mlp baseline does not support a guidance schedule (a diffusion-sampler knob); \
                 omit --guidance-schedule or train a diffusion generator",
            ));
        }
        let guidance_scale = resolve_guidance_scale(args.guidance_scale, default_guidance)?;
        let seed_policy = resolve_seed_policy(args.seed, args.temperature, default_temperature)?;

        Ok(Self {
            steps,
            guidance_schedule,
            guidance_scale,
            seed_policy,
        })
    }

    pub(super) fn steps(self) -> NonZeroUsize {
        self.steps
    }

    pub(super) fn guidance_schedule(self) -> GuidanceSchedule {
        self.guidance_schedule
    }

    pub(super) fn guidance_scale(self) -> GuidanceScale {
        self.guidance_scale
    }

    pub(super) fn seed_policy(self) -> SeedPolicy {
        self.seed_policy
    }
}

#[cfg(test)]
mod tests;
