use std::num::NonZeroUsize;

use helena::{ClipDuration, ExperimentSpec, GenerationParams, Result, Seed};

use crate::commands::PreserveArgs;
use crate::commands::shared::seeded_or_deterministic;

/// Default diffusion sampler steps, matching `generate`/`evaluate`/`diversity`.
const DEFAULT_STEPS: usize = 16;

pub(super) fn preserve_steps(args: &PreserveArgs) -> NonZeroUsize {
    args.steps
        .unwrap_or_else(|| NonZeroUsize::new(DEFAULT_STEPS).expect("DEFAULT_STEPS is non-zero"))
}

pub(super) fn preserve_generation_params(
    args: &PreserveArgs,
    spec: &ExperimentSpec,
) -> Result<GenerationParams> {
    let duration = ClipDuration::new(args.duration.unwrap_or(spec.clip_duration_seconds()))?;
    Ok(GenerationParams {
        duration,
        seed: seeded_or_deterministic(Seed(args.seed), spec.generation().temperature()),
        guidance: spec.generation().guidance(),
    })
}

#[cfg(test)]
mod tests {
    use std::path::PathBuf;

    use helena::{Seed, SeedPolicy, Temperature};

    use super::preserve_steps;
    use crate::commands::PreserveArgs;
    use crate::commands::shared::seeded_or_deterministic;

    fn args_with_steps(steps: Option<std::num::NonZeroUsize>) -> PreserveArgs {
        PreserveArgs {
            config: PathBuf::new(),
            manifest: None,
            root: None,
            checkpoint: PathBuf::new(),
            control_dim: 0,
            neighbors: None,
            steps,
            seed: 0,
            duration: None,
        }
    }

    #[test]
    fn preserve_steps_default_to_shared_sampler_default() {
        assert_eq!(preserve_steps(&args_with_steps(None)).get(), 16);
        assert_eq!(
            preserve_steps(&args_with_steps(std::num::NonZeroUsize::new(9))).get(),
            9
        );
    }

    #[test]
    fn seeded_or_deterministic_preserves_configured_randomness_mode() {
        assert_eq!(
            seeded_or_deterministic(Seed(7), None),
            SeedPolicy::Deterministic
        );

        let temperature = Temperature::new(0.7).unwrap();
        assert_eq!(
            seeded_or_deterministic(Seed(7), Some(temperature)),
            SeedPolicy::Seeded {
                seed: Seed(7),
                temperature
            }
        );
    }
}
