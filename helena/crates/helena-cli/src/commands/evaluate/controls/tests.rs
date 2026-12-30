use std::num::NonZeroUsize;
use std::path::PathBuf;

use helena::{Seed, SeedPolicy, Temperature};

use super::EvaluateControls;
use crate::commands::EvaluateArgs;

fn nonzero(value: usize) -> NonZeroUsize {
    NonZeroUsize::new(value).unwrap()
}

fn args(steps: Option<NonZeroUsize>, noise_window: Option<NonZeroUsize>) -> EvaluateArgs {
    EvaluateArgs {
        config: PathBuf::new(),
        manifest: None,
        root: None,
        checkpoint: PathBuf::new(),
        steps,
        seed: None,
        duration: None,
        noise_window,
        bootstrap_resamples: None,
        confidence: None,
        bootstrap_seed: 0,
    }
}

#[test]
fn evaluate_controls_apply_defaults() {
    let controls =
        EvaluateControls::resolve(&args(None, None), Some(Temperature::new(0.5).unwrap())).unwrap();

    assert_eq!(controls.steps().get(), 16);
    assert_eq!(controls.noise_window().get(), 1024);
    assert_eq!(
        controls.seed_policy(),
        SeedPolicy::Entropy {
            temperature: Temperature::new(0.5).unwrap()
        }
    );
}

#[test]
fn evaluate_controls_preserve_overrides() {
    let mut args = args(Some(nonzero(9)), Some(nonzero(64)));
    args.seed = Some(7);
    let temperature = Temperature::new(0.75).unwrap();
    let controls = EvaluateControls::resolve(&args, Some(temperature)).unwrap();

    assert_eq!(controls.steps().get(), 9);
    assert_eq!(controls.noise_window().get(), 64);
    assert_eq!(
        controls.seed_policy(),
        SeedPolicy::Seeded {
            seed: Seed(7),
            temperature
        }
    );
}

#[test]
fn evaluate_controls_are_deterministic_without_temperature() {
    let mut args = args(None, None);
    args.seed = Some(7);
    let controls = EvaluateControls::resolve(&args, None).unwrap();

    assert_eq!(controls.seed_policy(), SeedPolicy::Deterministic);
}
