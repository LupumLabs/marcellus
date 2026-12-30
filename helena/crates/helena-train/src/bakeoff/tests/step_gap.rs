use std::num::NonZeroUsize;

use helena::Error;

use super::*;

fn one_condition() -> CoreConditioning {
    cond(&[1.0, -1.0])
}

#[test]
fn few_step_gap_rejects_empty_budgets() {
    let err = few_step_gap_curve(
        &prior(),
        &[one_condition()],
        &[Seed(1)],
        &stochastic_params(),
        &[],
        NonZeroUsize::new(8).unwrap(),
        &bootstrap(),
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}

#[test]
fn few_step_gap_rejects_empty_conditions() {
    let err = few_step_gap_curve(
        &prior(),
        &[],
        &[Seed(1)],
        &stochastic_params(),
        &[NonZeroUsize::new(4).unwrap()],
        NonZeroUsize::new(8).unwrap(),
        &bootstrap(),
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}

#[test]
fn few_step_gap_rejects_empty_seeds() {
    let err = few_step_gap_curve(
        &prior(),
        &[one_condition()],
        &[],
        &stochastic_params(),
        &[NonZeroUsize::new(4).unwrap()],
        NonZeroUsize::new(8).unwrap(),
        &bootstrap(),
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}

#[test]
fn few_step_gap_rejects_budget_at_or_above_reference() {
    let params = stochastic_params();
    for steps in [8usize, 16] {
        let err = few_step_gap_curve(
            &prior(),
            &[one_condition()],
            &[Seed(1), Seed(2)],
            &params,
            &[NonZeroUsize::new(steps).unwrap()],
            NonZeroUsize::new(8).unwrap(),
            &bootstrap(),
        )
        .unwrap_err();
        assert!(
            matches!(err, Error::Validation(_)),
            "steps={steps}, got {err:?}"
        );
    }
}

#[test]
fn few_step_gap_rejects_deterministic_policy() {
    let params = GenerationParams::deterministic(helena::ClipDuration::new(1.0).unwrap());
    let err = few_step_gap_curve(
        &prior(),
        &[one_condition()],
        &[Seed(1), Seed(2)],
        &params,
        &[NonZeroUsize::new(4).unwrap()],
        NonZeroUsize::new(8).unwrap(),
        &bootstrap(),
    )
    .unwrap_err();
    assert!(matches!(err, Error::Validation(_)), "got {err:?}");
}
