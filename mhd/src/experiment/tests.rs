use std::{convert::Infallible, sync::Arc};

use super::*;
use crate::{
    Error, OwnedMhdState, StepBudget, Stokes3Error,
    case::{Case, EddyRing, grid},
};
use proptest::prelude::*;

fn accepted(dt: f64) -> Result<f64, Infallible> {
    Ok(dt)
}

#[test]
fn rounded_gap_can_miss_the_requested_clock_in_either_direction() {
    for (mut t, end) in [(0.001, 0.009), (0.003, 0.013)] {
        assert_ne!(t + (end - t), end);
        let mut run = Run::new(1.0, 2).unwrap();
        while let Some(dt) = run.step(t, end, accepted).unwrap() {
            t += dt;
            assert!(t <= end);
        }
        assert_eq!(t, end);
        assert_eq!(run.remaining(), 0);
    }
}

#[test]
fn rounded_midpoint_cannot_spend_a_fourth_step_to_reach_three_caps() {
    let mut run = Run::new(1.3, 3).unwrap();
    let mut time = 0.0;
    while let Some(dt) = run.step(time, 3.9, accepted).unwrap() {
        assert!(dt <= 1.3);
        time += dt;
    }
    assert_eq!(time, 3.9);
    assert_eq!(run.remaining(), 0);
}

#[test]
fn refusal_does_not_skip_or_bill_a_target() {
    let mut run = Run::new(0.025, 2).unwrap();
    let case = Case::uniform(grid([3; 3], [1.0; 3]).unwrap(), 1.0, 0.25, 1.0, [0.0; 3]).unwrap();
    let mut state = case.uniform_state([1.0; 3], 0.0).unwrap();
    let one = run
        .step(state.time(), 0.05, |dt| {
            state.advance(dt, case.limits(), &mut case.budget()?)
        })
        .unwrap()
        .unwrap();
    let error = run
        .step(state.time(), 0.05, |dt| {
            state.advance(dt, case.limits(), &mut StepBudget::new(1))
        })
        .unwrap_err();
    assert!(matches!(
        error,
        RunError::Step(Error::Fluid(Stokes3Error::Work))
    ));
    assert_eq!(
        (state.step(), state.time(), run.remaining()),
        (1, one.endpoint_time(), 1)
    );
    let two = run
        .step(state.time(), 0.05, |dt| {
            state.advance(dt, case.limits(), &mut case.budget()?)
        })
        .unwrap()
        .unwrap();
    assert_eq!(
        (two.source_time(), state.time()),
        (one.endpoint_time(), 0.05)
    );
    assert_eq!(run.step(state.time(), 0.05, accepted).unwrap(), None);
    assert!(matches!(
        run.step(state.time(), 0.1, accepted),
        Err(RunError::Clock(ClockError::Exhausted))
    ));
}

#[test]
fn invalid_clocks_and_rounding_stalls_never_invoke_the_stepper() {
    for cap in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        assert!(matches!(Run::new(cap, 1), Err(ClockError::StepSize)));
    }
    let mut run = Run::new(0.5, 1).unwrap();
    let never = |_| -> Result<(), Infallible> { panic!("solver called on refused clock") };
    for (t, end) in [
        (-1.0, 0.0),
        (1.0, 0.0),
        (f64::NAN, 1.0),
        (1.0, f64::INFINITY),
    ] {
        assert!(matches!(
            run.step(t, end, never),
            Err(RunError::Clock(ClockError::Time))
        ));
    }
    let t = (1_u64 << 53) as f64;
    assert!(matches!(
        run.step(t, t.next_up(), never),
        Err(RunError::Clock(ClockError::Resolution))
    ));
    assert_eq!(run.remaining(), 1);
    assert!(run.step(t, t, never).unwrap().is_none());
}

#[test]
fn borrowed_and_owned_rows_agree_through_a_restart_between_targets() {
    let case = Case::uniform(
        grid([3; 3], [3.0; 3]).unwrap(),
        2.0,
        0.125,
        3.0,
        [0.0, 1.0, 0.0],
    )
    .unwrap();
    let limits = case.limits();
    let model = Arc::new(case.into_model());
    let velocity = model
        .grid()
        .faces()
        .map(|f| f64::from(f.axis() == crate::Axis3::X))
        .collect::<Vec<_>>();
    let mut borrowed = model.state(velocity.clone(), 0.0, 0.0).unwrap();
    let mut owned = OwnedMhdState::new(model.clone(), velocity, 0.0, 0.0).unwrap();
    let mut run = Run::new(0.03125, 8).unwrap();
    let work = model.step_work_credits(limits.coupling_iterations).unwrap();
    let mut budget = StepBudget::new(work * 16);
    for end in [0.1, 0.2] {
        while let Some(receipt) = run
            .step(borrowed.time(), end, |dt| {
                borrowed.advance(dt, limits, &mut budget)
            })
            .unwrap()
        {
            let other = owned
                .advance(receipt.duration(), limits, &mut budget)
                .unwrap();
            assert_eq!(PeriodicSample::from(&receipt), PeriodicSample::from(&other));
            assert_eq!(owned.velocity(), borrowed.velocity());
            if receipt.step() == 2 {
                let checkpoint = owned.checkpoint().unwrap();
                owned.restore_checkpoint(&checkpoint).unwrap();
            }
        }
        assert_eq!(owned.time(), end);
    }
}

fn ring() -> crate::eddy::EddyModel {
    EddyRing {
        length: 1.0,
        speed: 1.0,
        magnetic_reynolds: 1.0,
        permeability: 1.0,
        area: 1.0,
        inductance: 1.0,
    }
    .build(2)
    .unwrap()
}

#[test]
fn rejected_winding_drive_preserves_the_capped_step_for_retry() {
    let model = ring();
    let mut state = model.state(&[1.0]).unwrap();
    let mut run = Run::new(0.25, 3).unwrap();
    let drive = [Drive::default(); 2];
    let first = run.eddy(&mut state, 0.75, &drive).unwrap().unwrap();
    assert_eq!(first.time().ratio(), &Q::from_float(0.25).unwrap());
    assert!(matches!(
        run.eddy(&mut state, 0.75, &drive[..1]),
        Err(RunError::Step(EddyError::Shape { .. }))
    ));
    assert_eq!(run.remaining(), 2);
    assert_eq!(state.time(), first.time());
    assert!(state.currents().eq(first.currents()));
    for t in [0.5, 0.75] {
        let next = run.eddy(&mut state, 0.75, &drive).unwrap().unwrap();
        assert_eq!(next.time().ratio(), &Q::from_float(t).unwrap());
    }
    assert_eq!(run.remaining(), 0);
    assert!(run.eddy(&mut state, 0.75, &drive).unwrap().is_none());
}

#[test]
fn dyadic_winding_time_never_rounds_past_the_target() {
    let model = ring();
    let mut state = model.state(&[0.0]).unwrap();
    let mut run = Run::new(1.0, 24).unwrap();
    let drive = [Drive::default(); 2];
    let mut time = Q::default();
    for t in [f64::from_bits(1), 1.0] {
        let expected = Q::from_float(t).unwrap();
        while let Some(step) = run.eddy(&mut state, t, &drive).unwrap() {
            assert!(&time < step.time().ratio() && step.time().ratio() <= &expected);
            time = step.time().ratio().clone();
        }
        assert_eq!(time, expected);
    }
    assert!(matches!(
        run.eddy(&mut state, 0.5, &drive),
        Err(RunError::Clock(ClockError::Time))
    ));
}

proptest! {
    #[test]
    fn two_full_steps_suffice_for_their_own_rounded_endpoint(
        start in 0.0..1.0e6, cap in 1.0e-4..1.0e6,
    ) {
        let target = (start + cap) + cap;
        let mut time = start;
        let mut run = Run::new(cap, 2).unwrap();
        while let Some(dt) = run.step(time, target, accepted).unwrap() {
            prop_assert!(dt <= cap);
            time += dt;
        }
        prop_assert_eq!(time, target);
    }

    #[test]
    fn all_finite_gaps_are_reachable_with_an_unrestrictive_ceiling(
        a in 0_u64..=f64::MAX.to_bits(),
        b in 0_u64..=f64::MAX.to_bits(),
    ) {
        let mut t = f64::from_bits(a.min(b));
        let target = f64::from_bits(a.max(b));
        let mut run = Run::new(f64::MAX, 3).unwrap();
        while let Some(dt) = run.step(t, target, accepted).unwrap() {
            prop_assert!(dt.is_finite() && dt > 0.0);
            prop_assert!(t + dt > t && t + dt <= target);
            t += dt;
        }
        prop_assert_eq!(t, target);
    }

    #[test]
    fn ceiling_and_accepted_step_count_hold_across_output_times(
        start in 0.0..1.0e6, gap in 1.0e-5..1.0, n in 1u32..20,
    ) {
        let end = start + gap;
        let cap = gap/f64::from(n);
        let mut run = Run::new(cap, n+2).unwrap();
        let mut t = start;
        let mut count = 0;
        while let Some(dt) = run.step(t, end, accepted).unwrap() {
            prop_assert!(dt > 0.0 && dt <= cap);
            prop_assert!(t + dt > t && t + dt <= end);
            count += 1;
            t += dt;
        }
        prop_assert_eq!(t, end);
        prop_assert_eq!(run.remaining()+count, n+2);
    }
}
