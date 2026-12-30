//! Physical-time sampling across grids, restarts and the extremes of binary64.

use max::experiment::{Schedule, ScheduleError};

#[test]
fn time_grid_refuses_oversampling_and_unrepresentable_times() {
    for bad in [0.0, -0.0, -1.0, f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(matches!(
            Schedule::new(bad, 1.0, 0),
            Err(ScheduleError::TimeStep(_))
        ));
        assert!(matches!(
            Schedule::new(1.0, bad, 0),
            Err(ScheduleError::Period { .. })
        ));
    }
    assert!(matches!(
        Schedule::new(1.0, 1.0_f64.next_down(), 1),
        Err(ScheduleError::Period { .. })
    ));
    assert_eq!(
        Schedule::new(1.0, 1.0, u64::MAX),
        Err(ScheduleError::Steps(u64::MAX))
    );
    assert_eq!(
        Schedule::new(f64::MAX, f64::MAX, 2),
        Err(ScheduleError::Time)
    );
    // The last selected target is just over the range, even though
    // the actual end time (1.875 * 2^1023) is finite.
    let unit = f64::from_bits(2046 << 52);
    assert_eq!(
        Schedule::new(0.625 * unit, unit, 3),
        Err(ScheduleError::Time)
    );
    let initial = Schedule::new(1.0, 1.0, 0).unwrap();
    assert_eq!(initial.samples(), 1);
    assert_eq!(initial.at(0).unwrap().time(), 0.0);
    assert_eq!(initial.at(1), None);
}

#[test]
fn half_steps_choose_the_earlier_state_and_keep_the_phase_after_a_restart() {
    for (period, steps) in [
        (2.5_f64.next_down(), [0, 2, 5, 7, 10]),
        (2.5, [0, 2, 5, 7, 10]),
        (2.5_f64.next_up(), [0, 3, 5, 8, 10]),
    ] {
        let grid = Schedule::new(1.0, period, 10).unwrap();
        assert_eq!(grid.samples(), 5);
        let prefix = (0..=6).filter_map(|n| grid.at(n));
        let resumed = Schedule::new(grid.dt(), grid.period(), grid.steps()).unwrap();
        let suffix = (7..=10).filter_map(|n| resumed.at(n));
        let seen: Vec<_> = prefix.chain(suffix).collect();
        assert_eq!(seen.len(), steps.len());
        for (index, (sample, step)) in seen.iter().zip(steps).enumerate() {
            assert_eq!(sample.index(), index as u64);
            assert_eq!(sample.step(), step);
            assert_eq!(sample.time(), step as f64);
            assert_eq!(sample.target(), index as f64 * period);
        }
        assert_eq!(grid.at(u64::MAX), None);
    }
}

#[test]
fn subnormal_seconds_and_last_step_need_no_float_quotient() {
    let last = 1 << 53;
    for dt in [f64::from_bits(1), f64::MIN_POSITIVE, 1.0] {
        let every = Schedule::new(dt, dt, last).unwrap();
        assert_eq!(every.samples(), last + 1);
        assert_eq!(every.at(last).unwrap().index(), last);
        let sparse = Schedule::new(dt, f64::MAX, last).unwrap();
        assert_eq!(sparse.samples(), 1);
        assert_eq!(sparse.at(last), None);
    }
    let grid = Schedule::new(f64::from_bits(2), f64::from_bits(5), 7).unwrap();
    let selected: Vec<_> = (0..=7).filter(|&step| grid.at(step).is_some()).collect();
    assert_eq!(selected, [0, 2, 5, 7]);
}

#[test]
fn selected_states_agree_with_rounding_each_target_in_integer_ticks() {
    for width in 1..=32_u64 {
        for period in width..=64 {
            let grid = Schedule::new(width as f64, period as f64, 250).unwrap();
            let mut next = 0;
            for step in 0..=grid.steps() {
                let nearest = (2 * next * period + width - 1) / (2 * width);
                let expected = (nearest == step).then_some(next);
                assert_eq!(grid.at(step).map(|s| s.index()), expected);
                next += u64::from(expected.is_some());
            }
            assert_eq!(grid.samples(), next);
        }
    }
}
