use navier::flow::{SampleTimes, SamplingError};
use proptest::prelude::*;

use super::*;

fn driven() -> Flow<2> {
    Flow::at_rest(Domain::channel([1.0; 2]).unwrap(), [6, 4], viscosity(0.05))
        .unwrap()
        .with_force([0.35, 0.0])
        .unwrap()
        .with_scalar(0.002, |_, _| Side::Insulated, |[x, _]| x)
        .unwrap()
}

#[test]
fn invalid_schedules_and_steps_never_advance_the_clock() {
    for bad in [
        -f64::from_bits(1),
        f64::NEG_INFINITY,
        f64::NAN,
        f64::INFINITY,
    ] {
        assert!(matches!(
            SampleTimes::new(bad, 1.0, 1),
            Err(SamplingError::Time(_))
        ));
        assert!(matches!(
            SampleTimes::new(0.0, bad, 1),
            Err(SamplingError::Interval(_))
        ));
        assert!(SampleTimes::new(0.0, 1.0, 1).unwrap().after(bad).is_err());
    }
    assert!(matches!(
        SampleTimes::new(0.0, -0.0, 1),
        Err(SamplingError::Interval(_))
    ));
    assert!(matches!(
        SampleTimes::new(0.0, 1.0, 0),
        Err(SamplingError::Empty)
    ));
    assert!(matches!(
        SampleTimes::new(0.0, f64::MAX, 2),
        Err(SamplingError::Range { .. })
    ));
    let mut flow = driven();
    let before = bits(&flow);
    assert!(flow.sample_every(1.0, 4, TimeStep::Cfl(0.0)).is_err());
    assert!(
        flow.sample_every(f64::MAX, 2, TimeStep::Fixed(0.01))
            .is_err()
    );
    assert_eq!(bits(&flow), before);
}

#[test]
fn rounding_ties_across_a_binade_do_not_merge_sample_times() {
    // Targets 2 and 3 would both round to the same even word above 2.
    let h = 2.0 * f64::EPSILON;
    assert!(matches!(
        SampleTimes::new(2.0f64.next_down(), h, 3),
        Err(SamplingError::Resolution { .. })
    ));
    assert_eq!(
        SampleTimes::new(2.0, h, 2).unwrap().collect::<Vec<_>>(),
        [2.0 + h, 2.0 + 2.0 * h]
    );
    let tiny = f64::from_bits(1);
    let times = SampleTimes::new(0.0, tiny, u32::MAX).unwrap();
    assert_eq!(times.len(), u32::MAX as usize);
    let end = f64::from_bits(u64::from(u32::MAX));
    let mut last = times.after(end.next_down()).unwrap();
    assert_eq!(last.len(), 1);
    assert_eq!(last.next(), Some(end));
    assert_eq!(last.next(), None);
    assert_eq!(last.next(), None);
    assert_eq!(
        SampleTimes::new(0.0, f64::MAX, 1).unwrap().next(),
        Some(f64::MAX)
    );
}

proptest! {
    #[test]
    fn schedules_are_strict_and_seek_only_within_the_remaining_suffix(
        start in 0..=f64::MAX.to_bits(), gap in 1..=f64::MAX.to_bits(),
        count in 1u32..70, split in 0usize..70,
    ) {
        let origin = f64::from_bits(start);
        let interval = f64::from_bits(gap);
        match SampleTimes::new(origin, interval, count) {
            Err(SamplingError::Range { .. }) => prop_assert!(f64::from(count).mul_add(interval, origin).is_infinite()),
            Err(SamplingError::Resolution { .. }) => prop_assert!(origin > 0.0),
            Err(why) => prop_assert!(false, "{why}"),
            Ok(mut times) => {
                let all: Vec<_> = times.clone().collect();
                prop_assert_eq!(all.len(), count as usize);
                prop_assert!(all[0] > origin && all.last().unwrap().is_finite());
                prop_assert!(all.windows(2).all(|t| t[0] < t[1]));
                let i = split % all.len();
                for cut in [all[i].next_down(), all[i], all[i].next_up().min(f64::MAX)] {
                    let expected: Vec<_> = times.clone().filter(|&t| t > cut).collect();
                    let later = times.clone().after(cut).unwrap();
                    prop_assert_eq!(later.len(), expected.len());
                    prop_assert_eq!(later.collect::<Vec<_>>(), expected);
                }
                prop_assert_eq!(times.nth(i), Some(all[i]));
                prop_assert_eq!(&times.after(origin).unwrap().collect::<Vec<_>>(), &all[i+1..]);
            }
        }
    }
}

#[test]
fn indexed_times_match_the_steps_and_bits_of_independent_runs() {
    for size in [TimeStep::Cfl(0.65), TimeStep::Fixed(0.03125)] {
        let mut flow = driven();
        let origin = 0.17;
        flow.advance_to(origin, size).unwrap();
        let mut reference = flow.clone();
        let mut samples = flow.sample_every(0.1, 30, size).unwrap();
        for i in 1..=30 {
            let time = f64::from(i).mul_add(0.1, origin);
            let mut expected = vec![];
            reference
                .run_until(time, size, |_, r| expected.push(*r))
                .unwrap();
            let mut actual = vec![];
            let state = samples
                .next_sample_with(|_, r| actual.push(*r))
                .unwrap()
                .unwrap();
            assert_eq!(bits(&reference), bits(state));
            assert_eq!(expected, actual);
            assert_eq!(samples.remaining(), 30 - i as usize);
        }
        assert!(samples.next_sample().unwrap().is_none());
        assert_eq!(flow.time(), reference.time());
    }
}

#[test]
fn a_failed_step_leaves_the_target_pending() {
    let mut flow = driven();
    let before = bits(&flow);
    let mut run = flow.sample_every(1.0, 3, TimeStep::Fixed(100.0)).unwrap();
    assert!(matches!(run.next_sample(), Err(StepError::Unstable { .. })));
    assert_eq!(run.remaining(), 3);
    assert_eq!(bits(&flow), before);
}

#[cfg(feature = "io")]
#[test]
fn restarting_on_or_between_targets_keeps_the_absolute_time_grid() {
    use navier::flow::io::Limits;

    let dir = Directory::new("cadence");
    let path = dir.0.join("layer.bin");
    let schedule = SampleTimes::new(0.17, 0.1, 15).unwrap();
    let size = TimeStep::Fixed(0.03125);
    for between in [false, true] {
        let mut flow = driven();
        let mut run = schedule.clone().run(&mut flow, size).unwrap();
        for _ in 0..5 {
            assert!(run.next_sample().unwrap().is_some());
        }
        let sixth = schedule.clone().nth(5).unwrap();
        if between {
            flow.step_until(sixth, size).unwrap().unwrap();
            assert!(flow.time() < sixth);
        }
        flow.save(&path).unwrap();
        let mut copy = Flow::<2>::load(&path, Limits::for_flow(&flow, 1e-9).unwrap()).unwrap();
        let mut resumed = schedule.clone().run(&mut copy, size).unwrap();
        assert_eq!(resumed.remaining(), 10);
        for t in schedule.clone().skip(5) {
            flow.advance_to(t, size).unwrap();
            let state = resumed.next_sample().unwrap().unwrap();
            assert_eq!(state.time(), t);
            assert_eq!(bits(state), bits(&flow));
        }
        assert!(resumed.next_sample().unwrap().is_none());
    }
}

proptest! {
    #[test]
    fn targets_round_the_exact_elapsed_time_once_and_cuts_compose(
        origin_bits in 0..=f64::MAX.to_bits(),
        gap_bits in 1..=f64::MAX.to_bits(),
        count in 1u32..=8,
        first in 0usize..8,
        second in 0usize..8,
    ) {
        let origin = f64::from_bits(origin_bits);
        let gap = f64::from_bits(gap_bits);
        if let Ok(grid) = SampleTimes::new(origin, gap, count) {
            let all: Vec<_> = grid.clone().collect();
            let mut exact = rational(origin);
            for &t in &all {
                exact += rational(gap);
                prop_assert!(rounds_to(exact.clone(), t));
            }
            let a = all[first % all.len()];
            let b = all[second % all.len()].next_down();
            let suffix = grid.after(a).unwrap().after(b).unwrap();
            let expected: Vec<_> = all.into_iter().filter(|&t| t > a && t > b).collect();
            prop_assert_eq!(suffix.collect::<Vec<_>>(), expected);
        }
    }
}

#[cfg(feature = "io")]
#[test]
fn repeated_restarts_at_solver_step_boundaries_match_an_uninterrupted_run() {
    use navier::flow::io::Limits;
    use std::fs;

    let dir = Directory::new("split-schedule");
    let cut = dir.0.join("cut.bin");
    let whole = dir.0.join("whole.bin");
    let schedule = SampleTimes::new(0.17, 0.23, 9).unwrap();
    for size in [TimeStep::Fixed(0.03125), TimeStep::Cfl(0.2)] {
        let mut continuous = driven();
        let mut segmented = continuous.clone();
        let mut reference = schedule.clone().run(&mut continuous, size).unwrap();
        for (i, target) in schedule.clone().enumerate() {
            // Stop on a step the uninterrupted solver would take anyway.
            // Forcing a new landing time can change all subsequent steps.
            if i % 2 == 0 {
                segmented.step_until(target, size).unwrap().unwrap();
                assert!(segmented.time() < target);
            }
            segmented.save(&cut).unwrap();
            let limits = Limits::for_flow(&segmented, 1e-9).unwrap();
            segmented = Flow::<2>::load(&cut, limits).unwrap();
            segmented.set_threads(3.try_into().unwrap()).unwrap();
            assert!(segmented.threads().get() > 1);
            let mut run = schedule.clone().run(&mut segmented, size).unwrap();
            assert_eq!(run.remaining(), schedule.len() - i);
            let sample = run.next_sample().unwrap().unwrap();
            let expected = reference.next_sample().unwrap().unwrap();
            assert_eq!(sample.time(), target);
            assert_eq!(bits(sample), bits(expected));
            sample.save(&cut).unwrap();
            expected.save(&whole).unwrap();
            assert_eq!(fs::read(&cut).unwrap(), fs::read(&whole).unwrap());
        }
        assert!(reference.next_sample().unwrap().is_none());
        assert_eq!(
            schedule
                .clone()
                .run(&mut segmented, size)
                .unwrap()
                .remaining(),
            0
        );
    }
}
