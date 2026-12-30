//! Regulation at signed limits, quantization and passive decay.

use max::governor::{Action, BoundedGovernor, CoupledGovernor, Governor, Impulse};

#[test]
fn reversals_at_both_limits_keep_their_sign_and_history() {
    let mut state = CoupledGovernor::default();
    let governor: &mut dyn Governor = &mut state;
    let inputs = [i16::MAX, i16::MIN, i16::MAX, i16::MIN, 0, 0];
    let response = inputs.map(|error| governor.step(Impulse(error)).0);
    assert_eq!(response, [12287, -5120, 9471, -6720, -3760, -2180]);
}

#[test]
fn a_zero_action_need_not_mean_rest() {
    for sign in [-1, 1] {
        let mut governor = CoupledGovernor::default();
        assert_eq!(governor.step(Impulse(sign)), Action(0));
        assert_eq!(governor, CoupledGovernor::default());
        assert_eq!(governor.step(Impulse(3 * sign)), Action(0));
        assert_eq!(governor.step(Impulse(3 * sign)), Action(sign));
    }
}

#[test]
fn zero_input_reaches_rest_after_sustained_extreme_drive() {
    for rail in [i16::MIN, i16::MAX] {
        let mut governor = CoupledGovernor::default();
        let mut last = 0;
        for _ in 0..64 {
            let Action(action) = governor.step(Impulse(rail));
            assert_eq!(action.signum(), rail.signum());
            assert!(action.unsigned_abs() >= last);
            last = action.unsigned_abs();
        }
        for _ in 0..37 {
            let Action(action) = governor.step(Impulse(0));
            assert!(action.unsigned_abs() <= last);
            last = action.unsigned_abs();
        }
        assert_eq!(governor, CoupledGovernor::default());
        assert_eq!(governor.step(Impulse(0)), Action(0));
    }
}

#[cfg(feature = "std")]
#[test]
fn integral_modes_reproduce_the_driven_winding_of_the_circuit() {
    use max::experiment::{CoupledLoops, LoopDrive};

    let mut governor = CoupledGovernor::default();
    let mut loops = CoupledLoops::new([1.0; 2], [5.0; 2], 2.0)
        .unwrap()
        .start(2.0, [0.0; 2])
        .unwrap();

    // These five intervals need no rounding of the modes or their mean.
    for error in [16384, -4096, 8192, 0, 0] {
        let Action(action) = governor.step(Impulse(error));
        let row = loops
            .step(LoopDrive {
                source: [f64::from(error), 0.0],
                ..LoopDrive::default()
            })
            .unwrap();
        assert!((row.end()[0] - f64::from(action)).abs() < 1e-10);
    }
}

#[test]
fn bounded_parameters_allow_both_directions_and_reject_inert_controls() {
    let max = i16::MAX;
    for bad in [i16::MIN, -1, 0] {
        assert!(BoundedGovernor::new(bad, 0, 1, 1).is_none());
        assert!(BoundedGovernor::new(max, 0, bad, 1).is_none());
        assert!(BoundedGovernor::new(max, 0, 1, bad).is_none());
    }
    for bad in [i16::MIN, -1, max] {
        assert!(BoundedGovernor::new(1, bad, 1, 1).is_none());
    }
    const REST: Option<BoundedGovernor> = BoundedGovernor::new(1, i16::MAX - 1, 1, 1);
    for (error, sign) in [(max, 1), (i16::MIN, -1)] {
        let mut state = REST.unwrap();
        assert_eq!(state.bias(), 0);
        assert_eq!(state.step(Impulse(error)), Action(sign));
    }
}

#[test]
fn saturation_discards_excess_and_reversal_never_drives_against_demand() {
    let mut state = BoundedGovernor::new(8, 2, 1, 4).unwrap();
    for _ in 0..1024 {
        state.step(Impulse(i16::MAX));
    }
    let mut tick = |e| (state.step(Impulse(e)), state.bias());
    assert_eq!(tick(-3), (Action(0), 7));
    assert_eq!(tick(i16::MIN), (Action(0), 3));
    assert_eq!(tick(-7), (Action(-1), -1));
    assert_eq!(tick(-20), (Action(-5), -5));
    assert_eq!(tick(-20), (Action(-8), -8));
    assert_eq!(tick(2), (Action(0), -4));
    assert_eq!(tick(-2), (Action(0), -2));
    assert_eq!(tick(3), (Action(0), -1));
    assert_eq!(tick(3), (Action(0), 0));
    assert_eq!(tick(3), (Action(1), 1));
}

#[test]
fn the_quiet_and_reversal_bounds_are_tight_in_both_directions() {
    let max = i16::MAX;
    for sign in [-1, 1] {
        let mut state = BoundedGovernor::new(max, 0, max, max).unwrap();
        assert_eq!(state.step(Impulse(sign * max)), Action(sign * max));
        let mut quiet = state.clone();
        for count in 1..=15 {
            assert_eq!(quiet.step(Impulse(0)), Action(0));
            assert_eq!(quiet.bias(), sign * (max >> count));
        }
        for _ in 0..max {
            assert_eq!(state.step(Impulse(-sign)), Action(0));
        }
        assert_eq!(state.bias(), 0);
        for n in 1..=max {
            assert_eq!(state.step(Impulse(-sign)), Action(-sign * n));
        }
    }
}

#[test]
fn every_sample_matches_wide_arithmetic_from_both_rails_and_interior() {
    for (limit, band, rise, fall) in [(31, 5, 7, 13), (32767, 0, 32767, 32767), (1, 32766, 1, 1)] {
        let mut positive = BoundedGovernor::new(limit, band, rise, fall).unwrap();
        let mut negative = positive.clone();
        let rest = positive.clone();
        for _ in 0..5 {
            positive.step(Impulse(i16::MAX));
            negative.step(Impulse(i16::MIN));
        }
        assert_eq!((negative.bias(), positive.bias()), (-limit, limit));
        let mut low = negative.clone();
        let mut high = positive.clone();
        low.step(Impulse(0));
        high.step(Impulse(0));
        let [limit, band, rise, fall] = [limit, band, rise, fall].map(i64::from);
        for state in [negative, low, rest, high, positive] {
            let history = i64::from(state.bias());
            for e in i16::MIN..=i16::MAX {
                let error = i64::from(e);
                let excess = (error.abs() - band).max(0) * error.signum();
                let bias = if excess == 0 {
                    history / 2
                } else {
                    (history + excess.clamp(-fall, rise)).clamp(-limit, limit)
                };
                let expected = if excess * bias > 0 { bias } else { 0 };
                let mut next = state.clone();
                let Action(action) = next.step(Impulse(e));
                assert_eq!(
                    (i64::from(action), i64::from(next.bias())),
                    (expected, bias)
                );
            }
        }
    }
}
