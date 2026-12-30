use std::num::{NonZeroU64, NonZeroUsize};
use std::path::PathBuf;

use helena::Error;
use helena_train::VaeTrainingBackend;

use super::TrainVaeControls;
use crate::commands::{TrainVaeArgs, TrainVaeBackend};

fn nonzero_u64(value: u64) -> NonZeroU64 {
    NonZeroU64::new(value).unwrap()
}

fn nonzero_usize(value: usize) -> NonZeroUsize {
    NonZeroUsize::new(value).unwrap()
}

fn args() -> TrainVaeArgs {
    TrainVaeArgs {
        config: PathBuf::new(),
        vae_config: PathBuf::new(),
        manifest: None,
        root: None,
        audio: Vec::new(),
        out: PathBuf::new(),
        checkpoint_every: None,
        backend: TrainVaeBackend::Cpu,
        max_windows: None,
        timing_warmup_steps: None,
        resume_from: None,
        resume_recipe_hash: None,
    }
}

#[test]
fn train_vae_controls_apply_defaults() {
    let controls = TrainVaeControls::resolve(&args(), nonzero_u64(20), nonzero_usize(1)).unwrap();

    assert_eq!(controls.checkpoint_every(), nonzero_u64(20));
    assert_eq!(controls.backend(), VaeTrainingBackend::Cpu);
    assert_eq!(controls.max_windows(), None);
}

#[test]
fn train_vae_controls_preserve_overrides() {
    let mut args = args();
    args.checkpoint_every = Some(5);
    args.max_windows = Some(nonzero_usize(3));
    args.timing_warmup_steps = Some(nonzero_u64(4));

    let controls = TrainVaeControls::resolve(&args, nonzero_u64(20), nonzero_usize(1)).unwrap();

    assert_eq!(controls.checkpoint_every(), nonzero_u64(5));
    assert_eq!(controls.max_windows(), Some(nonzero_usize(3)));
    assert_eq!(controls.timing_warmup_steps(), Some(nonzero_u64(4)));
}

#[test]
fn train_vae_controls_reject_zero_checkpoint_cadence() {
    let mut args = args();
    args.checkpoint_every = Some(0);

    let error = TrainVaeControls::resolve(&args, nonzero_u64(20), nonzero_usize(1)).unwrap_err();

    assert!(error.to_string().contains("--checkpoint-every"));
}

#[test]
fn train_vae_controls_reject_unsupported_batch_size() {
    let error = TrainVaeControls::resolve(&args(), nonzero_u64(20), nonzero_usize(2)).unwrap_err();

    assert!(matches!(error, Error::Unsupported(_)));
    assert!(error.to_string().contains("batch_size"));
}

#[test]
fn train_vae_controls_reject_timing_without_steady_steps() {
    let mut args = args();
    args.timing_warmup_steps = Some(nonzero_u64(20));

    let error = TrainVaeControls::resolve(&args, nonzero_u64(20), nonzero_usize(1)).unwrap_err();

    assert!(error.to_string().contains("--timing-warmup-steps"));
}
