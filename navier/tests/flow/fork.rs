use super::*;
use navier::flow::{SampleTimes, Wall};
use proptest::prelude::*;
use std::array::from_fn;

fn warm<const D: usize>(cells: [usize; D]) -> Flow<D> {
    let x = |speed| from_fn(|a| if a == 0 { speed } else { 0.0 });
    let mut flow = Flow::new(
        Domain::half_channel([1.0; D]).unwrap(),
        cells,
        viscosity(0.01),
        |a, p| 0.02 * p[(a + 1) % D],
    )
    .unwrap()
    .with_force(x(0.125))
    .unwrap()
    .with_scalar(
        0.02,
        |_, wall| match wall {
            Wall::Lower => Side::Held(1.0),
            Wall::Upper => Side::Flux(-0.005),
        },
        |p| p[0] * p[1],
    )
    .unwrap()
    .with_buoyancy(from_fn(|a| if a == 1 { 0.25 } else { 0.0 }))
    .unwrap()
    .with_scalar_source(|p| p[0] - 0.5)
    .unwrap()
    .with_drag(|_, _| 0.5, |_, p| -p[1])
    .unwrap()
    .with_drag(|_, p| if p[0] < 0.5 { 0.25 } else { 0.0 }, |_, _| 0.25)
    .unwrap()
    .with_body_force(|a, p| p[a] - 0.25)
    .unwrap();
    flow.set_threads(3.try_into().unwrap()).unwrap();
    flow.advance_to(0.075, TimeStep::Cfl(0.5)).unwrap();
    flow.set_wall_velocity(1, Wall::Lower, x(0.25)).unwrap();
    flow
}

fn compare<const D: usize>(cells: [usize; D]) {
    for size in [TimeStep::Cfl(0.65), TimeStep::Fixed(0.002)] {
        let mut parent = warm(cells);
        let mut branch = parent.try_fork().unwrap();
        assert_eq!(branch.threads().get(), 1);
        assert_eq!(parent.threads().get(), 3);
        assert_eq!(parent.drags(), branch.drags());
        assert_eq!(parent.layout(), branch.layout());
        assert_eq!(parent.step_limit(), branch.step_limit());
        assert_eq!(
            parent.pressure().unwrap().values(),
            branch.pressure().unwrap().values()
        );
        let grid = SampleTimes::new(0.0, 0.05, 6).unwrap();
        let mut control = grid.clone().run(&mut parent, size).unwrap();
        let mut treatment = grid.clone().run(&mut branch, size).unwrap();
        while let Some(a) = control.next_sample().unwrap() {
            let b = treatment.next_sample().unwrap().unwrap();
            assert_eq!(bits(a), bits(b));
            assert_eq!(a.kinetic_energy().to_bits(), b.kinetic_energy().to_bits());
        }
        assert!(treatment.next_sample().unwrap().is_none());
    }
}

#[test]
fn a_fork_follows_the_parent_across_mixed_walls_and_overlapping_drags() {
    compare([17, 9]);
    compare([7, 6, 5]);
}

#[cfg(feature = "io")]
#[test]
fn a_fork_has_the_same_checkpoint_before_and_after_each_observation() {
    use std::fs;
    let dir = Directory::new("fork");
    let path = dir.0.join("state.bin");
    let checkpoint = |flow: &Flow<3>| {
        flow.save(&path).unwrap();
        fs::read(&path).unwrap()
    };
    let mut parent = warm([7, 5, 4]);
    let mut branch = parent.try_fork().unwrap();
    for t in SampleTimes::new(parent.time(), 0.05, 6).unwrap() {
        assert_eq!(checkpoint(&parent), checkpoint(&branch));
        for state in [&mut parent, &mut branch] {
            state.advance_to(t, TimeStep::Cfl(0.5)).unwrap();
        }
    }
    let saved = checkpoint(&parent);
    assert_eq!(saved, checkpoint(&branch));
    branch
        .set_wall_velocity(1, Wall::Lower, [-0.5, 0.0, 0.0])
        .unwrap();
    branch
        .set_scalar_side(1, Wall::Upper, Side::Held(0.5))
        .unwrap();
    branch.clear_body_force();
    branch.clear_scalar_source();
    branch.step(TimeStep::Cfl(0.5)).unwrap();
    assert_ne!(saved, checkpoint(&branch));
    assert_eq!(saved, checkpoint(&parent));
}

#[test]
fn a_fork_preserves_the_remaining_drag_budget() {
    let parent = warm([8, 5]);
    let most = parent.held_face_count();
    let parent = parent.with_held_limit(most);
    let branch = parent.try_fork().unwrap();
    assert!(matches!(
        branch.with_drag(|_, _| 0.1, |_, _| 0.0),
        Err(FlowError::Held { most: n }) if most == n
    ));
}

proptest! {
    #[test]
    fn a_fork_can_outlive_a_run_with_or_without_sampled_zero_fields(
        nx in 3usize..14, ny in 3usize..12, scalar: bool, force: bool, source: bool,
    ) {
        let mut flow = Flow::at_rest(Domain::periodic([1.0; 2]).unwrap(), [nx, ny], viscosity(0.01))
            .unwrap().with_force([0.25, -0.125]).unwrap();
        if scalar {
            flow = flow.with_scalar(0.02, |_, _| Side::Insulated, |[x, _]| x).unwrap();
            if source { flow.set_scalar_source(|_| -0.0).unwrap(); }
        }
        if force { flow.set_body_force(|_, _| -0.0).unwrap(); }
        let step = TimeStep::Cfl(0.65);
        flow.step(step).unwrap();
        let mut fork = flow.try_fork().unwrap();
        prop_assert_eq!(fork.scalar().is_some(), scalar);
        prop_assert_eq!(fork.body_force().is_some(), force);
        prop_assert_eq!(fork.scalar_source().is_some(), scalar && source);
        let report = flow.step(step).unwrap();
        let expected = bits(&flow);
        drop(flow);
        prop_assert_eq!(fork.step(step).unwrap(), report);
        prop_assert_eq!(bits(&fork), expected);
    }
}
