//! Physical signs, energy exchange and atomicity for coupled loops.

use max::experiment::{CoupledLoops, LoopDrive, TransientError};

fn pair() -> CoupledLoops {
    CoupledLoops::new([1.0, 2.0], [1.0, 2.0], 1.0).unwrap()
}

#[test]
fn reversing_the_secondary_reverses_its_voltage_and_current_only() {
    for sign in [-1.0, 1.0] {
        let mut run = CoupledLoops::new([1.0, 2.0], [1.0, 2.0], sign)
            .unwrap()
            .start(2.0, [0.0; 2])
            .unwrap();
        let step = run
            .step(LoopDrive {
                source: [7.0, 0.0],
                ..LoopDrive::default()
            })
            .unwrap();
        assert_eq!(step.midpoint(), [4.0, -sign]);
        assert_eq!(step.end(), [8.0, -2.0 * sign]);
        assert_eq!(step.induced(), [-3.0, -2.0 * sign]);
        assert_eq!(step.heat(), [32.0, 4.0]);
        assert_eq!(step.source_work(), 56.0);
        assert_eq!(step.mechanical_work(), 0.0);
        assert_eq!(step.energy().after(), 20.0);
        assert_eq!(step.energy().residual(), 0.0);
        let coast = run.step(LoopDrive::default()).unwrap();
        assert!(coast.energy().after() < 20.0);
        assert!(coast.energy().residual().abs() < 1e-13);
    }
}

#[test]
fn asymmetric_windings_can_use_different_midpoint_laws_in_one_interval() {
    let pair = CoupledLoops::new([3.0, 1.0], [1.0, 4.0], 1.0).unwrap();
    // The half step is longer than L/R only for the first winding.
    // Prescribe rates [-1, 2] A/s. Faraday gives [-1, -7] V, so the
    // midpoint [2, -1] A requires the applied voltages [7, 6] V.
    let mut run = pair.start(2.0, [3.0, -3.0]).unwrap();
    let row = run
        .step(LoopDrive {
            source: [9.0, 5.0],
            motion: [-2.0, 1.0],
        })
        .unwrap();
    assert_eq!(row.midpoint(), [2.0, -1.0]);
    assert_eq!(row.end(), [1.0, 1.0]);
    assert_eq!(row.induced(), [-1.0, -7.0]);
    assert_eq!(row.source_work(), 26.0);
    assert_eq!(row.mechanical_work(), 10.0);
    assert_eq!(row.heat(), [24.0, 2.0]);
    assert_eq!(row.energy().before(), 13.5);
    assert_eq!(row.energy().after(), 3.5);
    assert_eq!(row.energy().work(), 16.0);
    assert_eq!(row.energy().heat(), 26.0);
    assert_eq!(row.energy().residual(), 0.0);
}

#[test]
fn uncoupled_primary_matches_the_signed_periodic_eddy_fixture() {
    let loops = CoupledLoops::new([1.5, 2.0], [0.25, 1.0], 0.0).unwrap();
    for sign in [-1.0, 1.0] {
        let mut run = loops.start(0.25, [sign * 1.5, 0.0]).unwrap();
        let step = run
            .step(LoopDrive {
                source: [sign * 5.0, 0.0],
                motion: [-sign, 0.0],
            })
            .unwrap();
        assert_eq!(step.midpoint(), [sign * 2.0, 0.0]);
        assert_eq!(step.end(), [sign * 2.5, 0.0]);
        assert_eq!(step.induced(), [-sign, 0.0]);
        assert_eq!(step.source_work(), 2.5);
        assert_eq!(step.mechanical_work(), 0.5);
        assert_eq!(step.heat(), [1.5, 0.0]);
        assert_eq!(step.energy().after() - step.energy().before(), 0.5);
        assert_eq!(step.energy().residual(), 0.0);
    }
}

#[test]
fn invalid_or_unresolved_matrices_are_refused() {
    for mutual in [-2.0, 2.0, 3.0, f64::NAN, f64::INFINITY] {
        assert!(matches!(
            CoupledLoops::new([1.0, 2.0], [1.0, 4.0], mutual),
            Err(TransientError::Mutual(_))
        ));
    }
    let unresolved = [1.0_f64.next_up(), 1.0_f64.next_down()];
    assert!(matches!(
        CoupledLoops::new([1.0, 2.0], unresolved, 1.0),
        Err(TransientError::Mutual(_))
    ));
    for bad in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        assert!(pair().start(bad, [0.0; 2]).is_err());
        assert!(matches!(
            CoupledLoops::new([1.0, bad], [1.0, 2.0], 1.0),
            Err(TransientError::WindingResistance(_))
        ));
        assert!(matches!(
            CoupledLoops::new([1.0, 2.0], [bad, 2.0], 1.0),
            Err(TransientError::Inductance(_))
        ));
    }
    assert!(pair().start(f64::from_bits(1), [0.0; 2]).is_err());
    assert!(pair().start(1.0, [0.0, f64::MAX]).is_err());
}

#[test]
fn refused_secondary_input_or_overflow_changes_neither_winding() {
    let mut run = pair().start(2.0, [1.0, -0.5]).unwrap();
    let steady = LoopDrive {
        source: [1.0, -1.0],
        ..LoopDrive::default()
    };
    assert_eq!(run.step(steady).unwrap().induced(), [0.0; 2]);
    let mut baseline = run.clone();
    for bad in [f64::NAN, f64::INFINITY, f64::MAX] {
        assert!(
            run.step(LoopDrive {
                source: [-2.0, 0.0],
                motion: [0.0, bad]
            })
            .is_err()
        );
        assert_eq!(run.steps(), baseline.steps());
        assert_eq!(run.currents(), baseline.currents());
        assert_eq!(run.energy(), baseline.energy());
    }
    assert_eq!(
        run.step(LoopDrive::default()),
        baseline.step(LoopDrive::default())
    );
}

#[test]
fn a_long_step_cannot_amplify_unresolved_rates_into_stored_energy() {
    let dt = 2.0_f64.powi(1023);
    for mutual in [0.0, 1.0, -1.0] {
        let loops = CoupledLoops::new([1.0; 2], [2.0; 2], mutual).unwrap();
        for units in [3.0, 1.0, -3.0, -1.0] {
            let small = units * 2.0_f64.powi(-54);
            for current in [[small, 0.0], [0.0, small]] {
                let mut run = loops.start(dt, current).unwrap();
                let before = run.energy();
                assert_eq!(
                    run.step(LoopDrive::default()),
                    Err(TransientError::Resolution)
                );
                assert_eq!(run.currents(), current);
                assert_eq!(run.energy(), before);
                assert_eq!(run.steps(), 0);
                let steady = LoopDrive {
                    source: current,
                    ..LoopDrive::default()
                };
                assert_eq!(run.step(steady).unwrap().end(), current);
            }
        }
    }
}

#[test]
fn a_steady_winding_cannot_lose_a_scaled_meter_term() {
    // Short dt loses the first heat product. Long dt loses the drive power.
    for (exp, power, initial) in [(-1000, -600, 500), (1000, -100, -500)] {
        let dt = 2.0_f64.powi(exp);
        let r = 2.0_f64.powi(power);
        let i = 2.0_f64.powi(initial);
        let pair = CoupledLoops::new([r, 1.0], [(dt / 2.0).min(1.0), 1.0], 0.0).unwrap();
        let mut run = pair.start(dt, [i, 0.0]).unwrap();
        let before = run.energy();
        for (source, motion) in [(r * i, 0.0), (0.0, r * i)] {
            let hold = LoopDrive {
                source: [source, 0.0],
                motion: [motion, 0.0],
            };
            assert_eq!(run.step(hold), Err(TransientError::Resolution));
            assert_eq!(run.currents(), [i, 0.0]);
            assert_eq!(run.energy(), before);
            assert_eq!(run.steps(), 0);
        }
    }
}

#[test]
fn a_long_passive_step_cannot_turn_subtraction_error_into_joule_heat() {
    let h = 1.0e70;
    let r = 1.5;
    let tank = CoupledLoops::new([r; 2], [1.0; 2], 0.0).unwrap();
    // Subtracting h times the decay rate from 1 A leaves a rounding
    // error near 1e-16 A. Squared and integrated, it would give 1e38 J.
    for sign in [-1.0, 1.0] {
        let mut run = tank.start(2.0 * h, [sign, -sign]).unwrap();
        let row = run.step(LoopDrive::default()).unwrap();
        let mid = sign / (1.0 + h * r);
        let heat = 2.0 * h * r * mid * mid;
        for (actual, expected) in row.midpoint().into_iter().zip([mid, -mid]) {
            assert!((actual / expected - 1.0).abs() < 1e-14);
        }
        for joules in row.heat() {
            assert!((joules / heat - 1.0).abs() < 1e-14);
        }
        assert!(row.energy().residual().abs() < 1e-14);
    }
}

#[test]
fn a_rounded_away_decay_time_cannot_turn_a_short_into_a_lossless_reversal() {
    // In the opposing mode L - M is the time constant. At twice this
    // interval all initial energy must become heat. When 1 + h rounds
    // to 1, the solve can instead reverse both currents and report zero heat.
    let currents = [1.0, -1.0];
    assert_eq!(
        CoupledLoops::new([1.0; 2], [1.0; 2], 1.0_f64.next_down()).unwrap_err(),
        TransientError::Coefficients
    );

    let pair = CoupledLoops::new([1.0; 2], [1.0; 2], 1.0 - 2.0_f64.powi(-20)).unwrap();
    let mut run = pair.start(2.0 * (1.0 - pair.mutual()), currents).unwrap();
    let step = run.step(LoopDrive::default()).unwrap();
    assert!(step.end().iter().all(|i| i.abs() < 1e-9));
    assert!((step.energy().heat() / step.energy().before() - 1.0).abs() < 1e-9);
}

#[test]
fn each_magnetic_energy_quotient_must_be_resolved() {
    let unit = f64::MIN_POSITIVE;
    let pair = CoupledLoops::new([1.0, 2.0], [unit, 1.0], 0.0).unwrap();
    assert_eq!(
        pair.start(1.0, [1.5, 0.0]).unwrap_err(),
        TransientError::Resolution
    );
    assert_eq!(pair.start(1.0, [2.0, 0.0]).unwrap().energy(), 2.0 * unit);
}

fn refused_cancellation(pair: CoupledLoops, old: [f64; 2], drive: LoopDrive) {
    let mut run = pair.start(2.0, old).unwrap();
    let mut reference = run.clone();
    assert_eq!(run.step(drive), Err(TransientError::Resolution));
    assert_eq!(run.steps(), 0);
    assert_eq!(run.currents(), old);
    assert_eq!(run.energy(), reference.energy());
    let retry = LoopDrive {
        source: [1.0, 2.0],
        ..LoopDrive::default()
    };
    assert_eq!(run.step(retry).unwrap(), reference.step(retry).unwrap());
}

#[test]
fn an_unresolved_drive_cannot_hide_secondary_excitation() {
    let pair = CoupledLoops::new([1.0; 2], [1.0; 2], 0.5).unwrap();
    let large = 2.0_f64.powi(53);
    // The ohmic drop leaves 1 V in the primary and hence -4/15 A in the secondary.
    let drive = LoopDrive {
        source: [large, 0.0],
        motion: [1.0, 0.0],
    };
    refused_cancellation(pair, [large, 0.0], drive);
}

#[test]
fn a_reversal_cannot_create_equal_fictitious_work_readings() {
    let pair = CoupledLoops::new([2.0; 2], [1.0; 2], 0.5).unwrap();
    // Rates [-5, 10] give zero primary midpoint and zero work on both meters.
    let large = 2.0_f64.powi(60);
    let drive = LoopDrive {
        source: [large, 0.0],
        motion: [-large, 0.0],
    };
    refused_cancellation(pair, [5.0, -13.75], drive);
}

#[test]
fn opposing_winding_powers_cannot_erase_both_work_readings() {
    let pair = CoupledLoops::new([3.0; 2], [2.0; 2], 1.0).unwrap();
    // Both midpoint currents should be 1/6 A. Source and mechanical
    // work are 1/3 J and -1/3 J respectively, even at this scale.
    let s = 2.0_f64.powi(53) - 1.0;
    let drive = LoopDrive {
        source: [s, 1.0 - s],
        motion: [1.0 - s, s],
    };
    refused_cancellation(pair, [0.0; 2], drive);
}

#[test]
fn exact_cancellation_still_allows_reversals_and_opposing_work() {
    let pair = CoupledLoops::new([1.0; 2], [1.0; 2], 0.0).unwrap();
    let v = 2.0_f64.powi(60);
    let mut run = pair.start(2.0, [256.0, 0.0]).unwrap();
    let row = run
        .step(LoopDrive {
            source: [v, 0.0],
            motion: [-v - 256.0, 0.0],
        })
        .unwrap();
    assert_eq!(row.midpoint(), [0.0; 2]);
    assert_eq!(row.end(), [-256.0, 0.0]);
    assert_eq!(row.source_work(), 0.0);
    assert_eq!(row.mechanical_work(), 0.0);
    assert_eq!(row.energy().residual(), 0.0);

    let v = 2.0_f64.powi(52);
    let mut run = CoupledLoops::new([1.0; 2], [1.0; 2], 0.5)
        .unwrap()
        .start(2.0, [1.0; 2])
        .unwrap();
    let held = run
        .step(LoopDrive {
            source: [v, -v],
            motion: [1.0 - v, 1.0 + v],
        })
        .unwrap();
    assert_eq!(held.end(), [1.0; 2]);
    assert_eq!(held.source_work(), 0.0);
    assert_eq!(held.mechanical_work(), -4.0);
    assert_eq!(held.energy().heat(), 4.0);
    assert_eq!(held.energy().residual(), 0.0);
}

#[test]
fn one_joule_of_net_input_cannot_vanish_between_large_work_readings() {
    let pair = CoupledLoops::new([1.0; 2], [1.0; 2], 2.0_f64.powi(-16)).unwrap();
    // At the midpoint [32768, 1] the two meters read 2^61 + 1 and
    // 2^61 J. The larger stored energy can mask the entire difference.
    let v = 2.0_f64.powi(45);
    let drive = LoopDrive {
        source: [v, 0.5],
        motion: [-v, 0.0],
    };
    refused_cancellation(pair, [65536.0, 1.0], drive);

    let mut run = pair.start(2.0, [65536.0, 1.0]).unwrap();
    let resolved = run
        .step(LoopDrive {
            source: [1.0, 0.5],
            motion: [-1.0, 0.0],
        })
        .unwrap();
    assert_eq!(resolved.midpoint(), [32768.0, 1.0]);
    assert_eq!(resolved.source_work(), 65537.0);
    assert_eq!(resolved.mechanical_work(), 65536.0);
    assert_eq!(resolved.energy().work(), 1.0);
    assert_eq!(resolved.energy().residual(), 0.0);
}

#[test]
fn a_rounded_up_half_step_cannot_turn_a_small_current_into_a_reversal() {
    let dt = 2.0 * f64::MIN_POSITIVE;
    let r = f64::MIN_POSITIVE.recip();
    let pair = CoupledLoops::new([r; 2], [1.0; 2], 0.0).unwrap();
    // The smaller step would retain 1/(2^54 - 1) A at the midpoint.
    let old = [1.0, 0.0];
    assert_eq!(
        pair.start(dt.next_down(), old).unwrap_err(),
        TransientError::Coefficients
    );
    let mut run = pair.start(dt, old).unwrap();
    let row = run
        .step(LoopDrive {
            source: [-r, 0.0],
            ..LoopDrive::default()
        })
        .unwrap();
    assert_eq!(row.midpoint(), [0.0; 2]);
    assert_eq!(row.end(), [-1.0, 0.0]);
    assert_eq!(row.energy().work(), 0.0);
    assert_eq!(row.heat(), [0.0; 2]);
}

#[test]
fn a_subnormal_work_tolerance_cannot_round_up_to_admit_an_uncertain_reading() {
    let pair = CoupledLoops::new([1.0; 2], [1.0; 2], 0.0).unwrap();
    let v = 2.0 * f64::MIN_POSITIVE;
    let drive = |bits| LoopDrive {
        source: [v, 0.0],
        motion: [-v + f64::from_bits(bits), 0.0],
    };
    let old = [2.0, 0.0];
    // Uncertainty is 19 least subnormal units. The tolerance is
    // 2 * bits / 2^26 in the same units. Equality is sufficient.
    let cutoff = 19_u64 << 25;
    refused_cancellation(pair, old, drive(629_145_600)); // 18.75 units
    refused_cancellation(pair, old, drive(cutoff - 2));
    let mut run = pair.start(2.0, old).unwrap();
    let row = run.step(drive(cutoff)).unwrap();
    assert_eq!(row.energy().work(), f64::from_bits(2 * cutoff));
}
