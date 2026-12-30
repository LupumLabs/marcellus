use std::num::NonZeroUsize;
use std::path::PathBuf;

use super::{SweepControls, SweepRange};
use crate::commands::SweepArgs;

fn nonzero(value: usize) -> NonZeroUsize {
    NonZeroUsize::new(value).unwrap()
}

fn args(
    steps: Option<NonZeroUsize>,
    seed_count: Option<NonZeroUsize>,
    sweep_steps: NonZeroUsize,
) -> SweepArgs {
    SweepArgs {
        config: PathBuf::new(),
        checkpoint: PathBuf::new(),
        control_dim: 0,
        low: -1.0,
        high: 1.0,
        sweep_steps,
        steps,
        seed_count,
        base_seed: 0,
        duration: None,
    }
}

#[test]
fn sweep_controls_apply_defaults() {
    let controls = SweepControls::resolve(&args(None, None, nonzero(3)), 2).unwrap();

    assert_eq!(controls.sampler_steps().get(), 16);
    assert_eq!(controls.seed_count().get(), 4);
    assert_eq!(controls.sweep_steps().get(), 3);
}

#[test]
fn sweep_controls_preserve_overrides() {
    let controls =
        SweepControls::resolve(&args(Some(nonzero(9)), Some(nonzero(6)), nonzero(5)), 2).unwrap();

    assert_eq!(controls.sampler_steps().get(), 9);
    assert_eq!(controls.seed_count().get(), 6);
    assert_eq!(controls.sweep_steps().get(), 5);
}

#[test]
fn sweep_controls_reject_out_of_range_axis() {
    let mut args = args(None, None, nonzero(3));
    args.control_dim = 2;

    let error = SweepControls::resolve(&args, 2).unwrap_err();

    assert!(error.to_string().contains("out of range"));
}

#[test]
fn sweep_controls_reject_degenerate_range() {
    let mut args = args(None, None, nonzero(3));
    args.low = 0.5;
    args.high = 0.5;

    let error = SweepControls::resolve(&args, 2).unwrap_err();

    assert!(error.to_string().contains("must differ"));
}

#[test]
fn sweep_controls_reject_non_finite_range() {
    let mut args = args(None, None, nonzero(3));
    args.low = f32::NAN;

    let error = SweepControls::resolve(&args, 2).unwrap_err();

    assert!(error.to_string().contains("must be finite"));
}

#[test]
fn sweep_controls_reject_single_step_range() {
    let error = SweepControls::resolve(&args(None, None, nonzero(1)), 2).unwrap_err();

    assert!(error.to_string().contains("at least two sweep steps"));
}

#[test]
fn sweep_range_pins_endpoints() {
    let controls = SweepControls::resolve(&args(None, None, nonzero(4)), 2).unwrap();
    let range = controls.range();
    let steps = controls.sweep_steps();

    assert_eq!(range.value_at(0, steps), -1.0);
    assert_eq!(range.value_at(3, steps), 1.0);
    assert!((range.value_at(1, steps) - (-1.0 / 3.0)).abs() < f32::EPSILON);
    assert!((range.value_at(2, steps) - (1.0 / 3.0)).abs() < f32::EPSILON);
}

#[test]
fn sweep_range_keeps_raw_endpoints() {
    let mut args = args(None, None, nonzero(2));
    args.low = 0.1;
    args.high = 0.3;
    let controls = SweepControls::resolve(&args, 2).unwrap();

    assert_eq!(SweepRange::new(0.1, 0.3).unwrap(), controls.range());
    assert_eq!(controls.range().value_at(0, controls.sweep_steps()), 0.1);
    assert_eq!(controls.range().value_at(1, controls.sweep_steps()), 0.3);
}
