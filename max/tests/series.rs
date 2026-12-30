//! Midpoint RLC trajectories, including signed sources and refused intervals.

use max::experiment::{SeriesRlc, SeriesState, TransientError};

fn tank() -> SeriesRlc {
    SeriesRlc::new(1.0, 0.5, 0.5).unwrap()
}

#[test]
fn source_work_charges_both_stores_and_heats_the_resistor_once() {
    for sign in [1.0, -1.0] {
        let mut run = tank().start(1.0, SeriesState::default()).unwrap();
        let row = run.step(sign * 6.0).unwrap();
        assert_eq!(row.step(), 1);
        assert_eq!(row.time(), run.dt());
        assert_eq!(
            row.midpoint(),
            SeriesState {
                current: sign * 2.0,
                voltage: sign * 2.0
            }
        );
        assert_eq!(
            row.end(),
            SeriesState {
                current: sign * 4.0,
                voltage: sign * 4.0
            }
        );
        assert_eq!(run.state(), row.end());
        assert_eq!(row.energy().work(), 12.0);
        assert_eq!(row.energy().heat(), 4.0);
        assert_eq!(row.energy().after(), 8.0);
        assert_eq!(row.energy().residual(), 0.0);
        let coast = run.step(0.0).unwrap();
        assert_eq!(coast.energy().after(), 8.0);
        let returned = run.step(2.0 * sign).unwrap();
        assert_eq!(returned.energy().before(), 8.0);
        assert_eq!(returned.energy().work(), -4.0);
        assert_eq!(returned.energy().heat(), 4.0);
        assert_eq!(returned.energy().after(), 0.0);
        assert_eq!(returned.energy().residual(), 0.0);
    }
}

#[test]
fn an_ideal_tank_returns_every_four_steps_at_its_discrete_quarter_period() {
    let circuit = SeriesRlc::new(0.0, 1.0, 1.0).unwrap();
    let start = SeriesState {
        current: 0.0,
        voltage: 1.0,
    };
    let mut run = circuit.start(2.0, start).unwrap();
    for _ in 0..64 {
        for (current, voltage) in [(-1.0, 0.0), (0.0, -1.0), (1.0, 0.0), (0.0, 1.0)] {
            let row = run.step(0.0).unwrap();
            assert_eq!(row.end(), SeriesState { current, voltage });
            assert_eq!(row.energy().after(), 0.5);
            assert_eq!(row.energy().heat(), 0.0);
            assert_eq!(row.energy().residual(), 0.0);
        }
    }
}

#[test]
fn a_refused_interval_can_be_retried_from_the_identical_state() {
    let mut run = tank().start(1.0, SeriesState::default()).unwrap();
    run.step(6.0).unwrap();
    let mut reference = run.clone();
    for input in [f64::INFINITY, f64::NAN, f64::MAX] {
        assert!(run.step(input).is_err());
        assert_eq!(run.steps(), reference.steps());
        assert_eq!(run.energy(), reference.energy());
        assert_eq!(run.state(), reference.state());
    }
    assert_eq!(run.step(-1.0), reference.step(-1.0));
    let slow = SeriesRlc::new(1.0, f64::MAX, f64::MAX).unwrap();
    let mut run = slow.start(f64::MAX, SeriesState::default()).unwrap();
    assert_eq!(run.step(0.0).unwrap().time(), f64::MAX);
    assert_eq!(run.step(0.0), Err(TransientError::Clock));
    assert_eq!(run.steps(), 1);
}

#[test]
fn invalid_or_unresolved_tanks_are_refused_before_a_run() {
    let rest = SeriesState::default();
    for bad in [-1.0, f64::INFINITY, f64::NAN] {
        assert!(tank().start(bad, rest).is_err());
        assert!(matches!(
            SeriesRlc::new(bad, 0.5, 0.5),
            Err(TransientError::Resistance(_))
        ));
        assert!(matches!(
            SeriesRlc::new(1.0, bad, 0.5),
            Err(TransientError::Inductance(_))
        ));
        assert!(matches!(
            SeriesRlc::new(1.0, 0.5, bad),
            Err(TransientError::Capacitance(_))
        ));
    }
    assert_eq!(
        SeriesRlc::new(1.0, 0.0, 0.5),
        Err(TransientError::Inductance(0.0))
    );
    assert_eq!(
        SeriesRlc::new(1.0, 0.5, 0.0),
        Err(TransientError::Capacitance(0.0))
    );
    assert_eq!(
        tank().start(f64::from_bits(1), rest).unwrap_err(),
        TransientError::Coefficients
    );
    assert_eq!(
        tank()
            .start(
                1.0,
                SeriesState {
                    current: f64::MAX,
                    ..rest
                }
            )
            .unwrap_err(),
        TransientError::Energy
    );
}

#[test]
fn an_unresolved_midpoint_cannot_charge_an_unpowered_tank() {
    let l = 2.0_f64.powi(1022);
    let tank = SeriesRlc::new(0.0, l, 1.0).unwrap();
    // The first quotient rounds to one minimum subnormal, the second to zero.
    // Scaling the former back up would multiply the stored energy by 25/9.
    for units in [3.0, 1.0, -3.0, -1.0] {
        let voltage = units * 2.0_f64.powi(-54);
        let initial = SeriesState {
            current: 0.0,
            voltage,
        };
        let mut run = tank.start(2.0 * l, initial).unwrap();
        let before = run.energy();
        assert_eq!(run.step(0.0), Err(TransientError::Resolution));
        assert_eq!(run.steps(), 0);
        assert_eq!(run.state(), initial);
        assert_eq!(run.energy(), before);
        // Equal applied and stored voltages really do give zero current.
        let held = run.step(voltage).unwrap();
        assert_eq!(held.end(), initial);
        assert_eq!(held.energy().residual(), 0.0);
    }
}

#[test]
fn both_sides_of_the_midpoint_solve_require_resolved_products() {
    let initial = SeriesState {
        current: 3.0 * f64::MIN_POSITIVE,
        voltage: 0.0,
    };
    let mut history = SeriesRlc::new(1.0, 2.0_f64.powi(1020), 1.0)
        .unwrap()
        .start(2.0_f64.powi(1023), initial)
        .unwrap();
    assert_eq!(history.step(6.0), Err(TransientError::Resolution));
    assert_eq!(history.state(), initial);

    // Normal midpoint current, subnormal half-step capacitor voltage.
    let circuit = SeriesRlc::new(1.0, 0.5, 1.0).unwrap();
    let mut rise = circuit.start(1.0, SeriesState::default()).unwrap();
    assert_eq!(
        rise.step(2.5 * f64::MIN_POSITIVE),
        Err(TransientError::Resolution)
    );
    assert_eq!(rise.steps(), 0);
    assert!(rise.step(5.0).is_ok());
}

#[test]
fn equal_work_and_heat_cannot_both_vanish_behind_a_zero_residual() {
    let dt = 2.0_f64.powi(-1000);
    let r = 2.0_f64.powi(-600);
    let u = 2.0_f64.powi(-100);
    let initial = SeriesState {
        current: 0.0,
        voltage: -2.0_f64.powi(501),
    };
    // At 2^500 A each active meter should read 2^-600 J.
    for (resistance, source) in [(r, u), (0.0, u), (r, 0.0)] {
        let tank = SeriesRlc::new(resistance, dt / 2.0, dt / 2.0).unwrap();
        let mut run = tank.start(dt, initial).unwrap();
        let before = run.energy();
        assert_eq!(run.step(source), Err(TransientError::Resolution));
        assert_eq!(run.steps(), 0);
        assert_eq!(run.state(), initial);
        assert_eq!(run.energy(), before);
    }
}

#[test]
fn a_rounded_cancellation_cannot_hide_a_nonzero_midpoint() {
    let e = 2.0_f64.powi(-27);
    // Product, difference and coefficient rounding can each hide a residual.
    for (l, dt, current, voltage, source) in [
        ((1.0 + e) / 2.0, 1.0, 1.0 - e, 0.0, -1.0),
        (0.5, 1.0, 2.0_f64.powi(54), 1.0, -2.0_f64.powi(54)),
        (0.5, 3.0, 1.0, 0.0, -1.0 / 3.0),
    ] {
        let tank = SeriesRlc::new(0.0, l, 2.0_f64.powi(-1001)).unwrap();
        let initial = SeriesState { current, voltage };
        let mut run = tank.start(dt, initial).unwrap();
        let before = run.energy();
        assert_eq!(run.step(source), Err(TransientError::Resolution));
        assert_eq!(run.steps(), 0);
        assert_eq!(run.state(), initial);
        assert_eq!(run.energy(), before);
    }
}

#[test]
fn exact_cancellation_can_reverse_the_current_without_work() {
    for (current, voltage, source) in [(1.0, 3.0, 2.0), (-2.0, -1.0, 1.0), (1.0, 0.0, -1.0)] {
        let mut run = tank().start(1.0, SeriesState { current, voltage }).unwrap();
        let row = run.step(source).unwrap();
        assert_eq!(row.midpoint().current, 0.0);
        assert_eq!(row.end().current, -current);
        assert_eq!(row.energy().work(), 0.0);
        assert_eq!(row.energy().residual(), 0.0);
    }
}

#[test]
fn rounding_cannot_create_work_at_an_exact_current_reversal() {
    let unit = 2.0_f64.powi(53);
    let initial = SeriesState {
        current: 49.0 * unit,
        voltage: 0.0,
    };
    // (1/49) * (49 * unit) rounds to unit - 1. An apparent one-volt
    // imbalance would create about 8.82e15 J of source work.
    let mut run = tank().start(49.0, initial).unwrap();
    let before = run.energy();
    for source in [-unit, -unit.next_up()] {
        assert_eq!(run.step(source), Err(TransientError::Resolution));
        assert_eq!(run.steps(), 0);
        assert_eq!(run.state(), initial);
        assert_eq!(run.energy(), before);
    }
    assert!(run.step(0.0).is_ok());
}

#[test]
fn work_and_heat_scale_with_duration_and_resistance() {
    let circuit = SeriesRlc::new(2.0, 1.0, 1.0).unwrap();
    let mut run = circuit.start(2.0, SeriesState::default()).unwrap();
    let row = run.step(8.0).unwrap();
    assert_eq!(row.midpoint().current, 2.0);
    assert_eq!(row.energy().work(), 32.0);
    assert_eq!(row.energy().heat(), 16.0);
    assert_eq!(row.energy().after(), 16.0);
    assert_eq!(row.energy().residual(), 0.0);
}

#[test]
fn a_normal_magnetic_energy_cannot_hide_a_subnormal_half_product() {
    let unit = f64::MIN_POSITIVE;
    let tank = SeriesRlc::new(1.0, unit / 2.0, 0.5).unwrap();
    let initial = |current| SeriesState {
        current,
        voltage: 0.0,
    };
    // At 3 A the energy is 2.25 units but L I / 2 is only 0.75 units.
    assert_eq!(
        tank.start(1.0, initial(3.0)).unwrap_err(),
        TransientError::Resolution
    );
    assert_eq!(tank.start(1.0, initial(4.0)).unwrap().energy(), 4.0 * unit);
}
