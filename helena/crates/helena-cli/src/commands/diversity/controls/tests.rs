use std::num::NonZeroUsize;
use std::path::PathBuf;

use super::DiversityControls;
use crate::commands::DiversityArgs;

fn nonzero(value: usize) -> NonZeroUsize {
    NonZeroUsize::new(value).unwrap()
}

fn args(steps: Option<NonZeroUsize>, seed_count: Option<NonZeroUsize>) -> DiversityArgs {
    DiversityArgs {
        config: PathBuf::new(),
        manifest: None,
        root: None,
        checkpoint: PathBuf::new(),
        steps,
        seed_count,
        base_seed: 0,
        duration: None,
        bootstrap_resamples: None,
        confidence: None,
        bootstrap_seed: 0,
    }
}

#[test]
fn diversity_controls_apply_defaults() {
    let controls = DiversityControls::resolve(&args(None, None)).unwrap();

    assert_eq!(controls.steps().get(), 16);
    assert_eq!(controls.seed_count().get(), 4);
}

#[test]
fn diversity_controls_preserve_overrides() {
    let controls = DiversityControls::resolve(&args(Some(nonzero(9)), Some(nonzero(3)))).unwrap();

    assert_eq!(controls.steps().get(), 9);
    assert_eq!(controls.seed_count().get(), 3);
}

#[test]
fn diversity_controls_reject_single_seed_grid() {
    let error = DiversityControls::resolve(&args(None, Some(nonzero(1)))).unwrap_err();

    assert!(error.to_string().contains("at least 2 seeds"));
}
