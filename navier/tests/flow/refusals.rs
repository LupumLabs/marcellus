use navier::flow::{Ends, LayoutError, StepReport};

use super::*;

/// Asserts that `size` is refused, that nothing changed, and that a good step
/// then does exactly what it does to a flow that never saw the refusal.
fn refuses<const D: usize>(flow: &Flow<D>, size: TimeStep, good: TimeStep) -> StepError {
    let (mut tried, mut untouched) = (flow.clone(), flow.clone());
    let refused = tried.step(size).unwrap_err();
    assert_eq!(bits(&tried), bits(&untouched));
    let reports: [StepReport; 2] = [&mut tried, &mut untouched].map(|f| f.step(good).unwrap());
    assert_eq!(reports[0], reports[1]);
    assert_eq!(bits(&tried), bits(&untouched));
    refused
}

fn shear() -> Flow<2> {
    let domain = Domain::couette([1.0, 1.0], speed(1.0)).unwrap();
    Flow::new(domain, [8, 8], viscosity(0.01), noise(1)).unwrap()
}

#[test]
fn a_bad_step_size_changes_nothing() {
    let flow = shear();
    let good = TimeStep::Cfl(0.5);
    let limit = flow.step_limit();
    let dt = limit.next_up();
    assert_eq!(
        refuses(&flow, TimeStep::Fixed(dt), good),
        StepError::Unstable { dt, limit }
    );
    // As text, since NaN equals nothing.
    let refused = |size| format!("{:?}", refuses(&flow, size, good));
    for bad in [0.0, -0.1, f64::INFINITY, f64::NAN] {
        assert_eq!(refused(TimeStep::Fixed(bad)), format!("Fixed({bad:?})"));
        assert_eq!(refused(TimeStep::Cfl(bad)), format!("Cfl({bad:?})"));
    }
    let above = 1.0_f64.next_up();
    assert_eq!(
        refuses(&flow, TimeStep::Cfl(above), good),
        StepError::Cfl(above)
    );
    // The limit itself is admissible, both ways.
    let [mut fixed, mut cfl] = [flow.clone(), flow];
    fixed.step(TimeStep::Fixed(limit)).unwrap();
    cfl.step(TimeStep::Cfl(1.0)).unwrap();
    assert_eq!(bits(&fixed), bits(&cfl));
}

/// The limit admits the step and its first stage is finite, but in the second
/// the momentum flux, `(2 u)²` before scaling, is not.
#[test]
fn an_overflow_inside_a_step_changes_nothing() {
    let domain = Domain::periodic([64.0; 2]).unwrap();
    let start = Flow::new(domain, [8; 2], viscosity(0.01), noise(1)).unwrap();
    let force = 5e307;
    let mut tried = start.clone().with_force([force, 0.0]).unwrap();
    let (time, dt) = (0.0, tried.step_limit());
    let speed = force * dt;
    assert!(speed.is_finite() && (2.0 * speed).powi(2).is_infinite());
    assert_eq!(
        tried.step(TimeStep::Cfl(1.0)),
        Err(StepError::Nonfinite { time, dt })
    );
    assert_eq!(bits(&tried), bits(&start));
    // No step near the limit survives this force. Without it, nothing of the failure is left.
    let tried = tried.with_force([0.0; 2]).unwrap();
    let mut flows = [tried, start];
    let reports = flows
        .each_mut()
        .map(|f| f.step(TimeStep::Cfl(0.5)).unwrap());
    assert_eq!(reports[0], reports[1]);
    assert_eq!(bits(&flows[0]), bits(&flows[1]));
}

/// Every velocity and flux is finite here, and the energy is not.
#[test]
fn an_energy_that_overflows_changes_nothing() {
    let domain = Domain::periodic([3e80; 2]).unwrap();
    let flow = Flow::at_rest(domain, [3; 2], Viscosity::ZERO).unwrap();
    let force = 6e69;
    let flow = flow.with_force([force, 0.0]).unwrap();
    let (time, dt) = (0.0, flow.step_limit());
    assert!((2.0 * force * dt).powi(2).is_finite());
    assert_eq!(
        refuses(&flow, TimeStep::Cfl(1.0), TimeStep::Cfl(1e-3)),
        StepError::Nonfinite { time, dt }
    );
}

#[test]
fn a_fluid_that_nothing_can_move_has_no_limit_to_take_a_fraction_of() {
    let domain = Domain::<2>::periodic([1.0; 2]).unwrap();
    let flow = Flow::at_rest(domain, [4; 2], Viscosity::ZERO).unwrap();
    assert_eq!(flow.step_limit(), f64::INFINITY);
    let good = TimeStep::Fixed(10.0);
    assert_eq!(
        refuses(&flow, TimeStep::Cfl(0.5), good),
        StepError::Unlimited
    );
    // A run has an end to shorten its step to.
    let mut flow = flow;
    flow.run_until(3.0, TimeStep::Cfl(0.5), |_, _| {}).unwrap();
    assert_eq!((flow.time(), flow.steps()), (3.0, 1));
}

/// Nothing moves, so no step is too long for it.
fn at_rest() -> Flow<2> {
    let domain = Domain::periodic([1.0; 2]).unwrap();
    Flow::at_rest(domain, [3; 2], Viscosity::ZERO).unwrap()
}

#[test]
fn a_step_too_short_or_too_long_for_the_clock_is_refused() {
    let largest = f64::MAX;
    for (time, dt, good) in [
        (2.0_f64.powi(53), 1.0, 2.0),
        // The clock would advance by 2.
        (2.0_f64.powi(53), 1.25, 2.0),
        (0.5 * largest, largest, 0.25 * largest),
        // By 500,000 of the smallest numbers, or by two more.
        (2.0_f64.powi(-1021), f64::from_bits(500_001), 1e-300),
    ] {
        let mut flow = at_rest();
        flow.step(TimeStep::Fixed(time)).unwrap();
        assert_eq!(
            refuses(&flow, TimeStep::Fixed(dt), TimeStep::Fixed(good)),
            StepError::Unresolved { time, dt }
        );
    }
}

#[test]
fn rounding_of_the_clock_moves_no_end_and_leaves_no_sliver() {
    for (start, dt, end, steps) in [
        // 0.001 + (0.009 - 0.001) is not 0.009.
        (0.001, 0.1, 0.009, 1),
        // The clock cannot tell this step, but it can tell the end.
        (1e6, 1e-5, 1e6 + 1e-6, 1),
        // A slack of two parts in 10^6 is too much for the smallest numbers too.
        (0.0, f64::from_bits(500_001), f64::from_bits(500_002), 2),
        // The sum falls short of 12 by 1.2e-9 of a step.
        (0.0, 0.001, 12.0, 12_000),
    ] {
        let mut flow = at_rest();
        flow.run_until(start, TimeStep::Fixed(1e6), |_, _| {})
            .unwrap();
        let before = flow.steps();
        flow.run_until(end, TimeStep::Fixed(dt), |_, _| {}).unwrap();
        assert_eq!((flow.time(), flow.steps() - before), (end, steps));
    }
}

#[test]
fn a_run_lands_on_its_end_without_a_sliver() {
    let lengths = |end: f64| {
        let mut flow = shear();
        let mut lengths = Vec::new();
        flow.run_until(end, TimeStep::Fixed(0.01), |flow, report| {
            assert_eq!((flow.time(), flow.steps()), (report.time, report.step));
            lengths.push(report.dt);
        })
        .unwrap();
        assert_eq!(flow.time(), end);
        lengths
    };
    let near = |dt: f64, wanted: f64| assert!((dt / wanted - 1.0).abs() < 1e-14, "{dt} {wanted}");
    // Ten steps of 0.01 do not add up to 0.1 exactly.
    assert_eq!(lengths(0.1).len(), 10);
    // The remainder is shortened to fit.
    let short = lengths(0.025);
    assert_eq!(short[..2], [0.01; 2]);
    assert_eq!(short.len(), 3);
    near(short[2], 0.005);
    // Half a part in 10^6 more stretches the last step; two parts need another.
    let stretched = lengths(0.03 + 5e-9);
    assert_eq!(stretched.len(), 3);
    assert!(stretched[2] > 0.01);
    assert_eq!(lengths(0.03 + 2e-8).len(), 4);
}

#[test]
fn a_step_that_vanishes_is_refused() {
    let still = |nu| {
        let domain = Domain::periodic([1.0; 2]).unwrap();
        Flow::at_rest(domain, [4; 2], viscosity(nu)).unwrap()
    };
    // The fraction underflows in the first, and the viscous rate overflows in the
    // second.
    for (flow, c) in [(still(1.0), f64::from_bits(1)), (still(1e308), 0.5)] {
        let mut run = flow.clone();
        let refused = run.run_until(1.0, TimeStep::Cfl(c), |_, _| panic!("a step of zero"));
        let nothing = StepError::Unresolved { time: 0.0, dt: 0.0 };
        assert_eq!(refused, Err(nothing));
        assert_eq!(bits(&run), bits(&flow));
    }
}

#[test]
fn a_run_to_a_bad_end_or_with_a_bad_step_does_nothing() {
    let mut flow = shear();
    flow.run_until(0.02, TimeStep::Fixed(0.01), |_, _| {})
        .unwrap();
    let before = bits(&flow);
    let mut run = |end, size| {
        let result = flow.run_until(end, size, |_, _| panic!("no step is due"));
        assert_eq!(bits(&flow), before);
        result
    };
    let good = TimeStep::Fixed(0.01);
    assert_eq!(run(0.02, good), Ok(()));
    let time = 0.02;
    for end in [0.01, f64::INFINITY] {
        assert_eq!(run(end, good), Err(StepError::End { time, end }));
    }
    assert!(matches!(run(f64::NAN, good), Err(StepError::End { .. })));
    assert_eq!(run(0.02, TimeStep::Cfl(7.0)), Err(StepError::Cfl(7.0)));
    // Short as the run is, the requested step counts.
    assert!(matches!(
        run(0.020_001, TimeStep::Fixed(1.0)),
        Err(StepError::Unstable { dt: 1.0, .. })
    ));
}

#[test]
fn bad_parameters_are_refused() {
    for value in [-1.0, f64::INFINITY] {
        assert_eq!(Viscosity::new(value), Err(FlowError::Viscosity(value)));
    }
    assert!(Viscosity::new(f64::NAN).is_err());
    assert!(WallSpeed::new(f64::NAN).is_err());
    assert_eq!(
        WallSpeed::new(f64::INFINITY),
        Err(FlowError::WallSpeed(f64::INFINITY))
    );
    // An endless channel would sample as a fluid at rest.
    for value in [0.0, -1.0, f64::INFINITY] {
        assert_eq!(Length::new(value), Err(FlowError::Length(value)));
    }
    assert!(Length::new(f64::NAN).is_err());

    let layout = |error: LayoutError| Some(FlowError::Layout(error));
    let length = Domain::periodic([1.0, 0.0]).err();
    assert_eq!(length, layout(LayoutError::Length { axis: 1 }));
    // A wall that moves along its own axis would push fluid out of the domain.
    let leaking = Ends::Walls {
        lower: [0.0, 1.0],
        upper: [0.0; 2],
    };
    let wall = Domain::new([1.0; 2], [Ends::Periodic, leaking]).err();
    assert_eq!(wall, layout(LayoutError::Wall { axis: 1 }));

    // Three cells are too coarse for these boxes, and eight are not for the second.
    assert!(Domain::periodic([3e103; 3]).is_ok());
    let wide = Domain::periodic([3e154; 2]).unwrap();
    let on = |cells| Flow::at_rest(wide, [cells; 2], Viscosity::ZERO).err();
    assert_eq!(on(3), layout(LayoutError::Spacing { axis: 0 }));
    assert_eq!(on(8), None);

    let (domain, nu) = (Domain::periodic([1.0; 2]).unwrap(), viscosity(0.1));
    let coarse = Flow::at_rest(domain, [2, 8], nu).err();
    assert_eq!(coarse, layout(LayoutError::Cells { axis: 0, cells: 2 }));
    // The layout can count these cells, but no memory can hold them.
    #[cfg(target_pointer_width = "64")]
    {
        let cube = Domain::periodic([1.0; 3]).unwrap();
        let endless = Flow::at_rest(cube, [1 << 19; 3], nu).err();
        assert!(matches!(endless, Some(FlowError::Memory(_))));
    }
    let (value, mut asked) = (f64::NEG_INFINITY, 0);
    let infinite = Flow::new(domain, [4; 2], nu, |axis, _| {
        asked += 1;
        if axis == 1 { value } else { 0.0 }
    });
    assert_eq!(infinite.err(), Some(FlowError::Initial { axis: 1, value }));
    // Not again after the first bad value.
    assert_eq!(asked, 17);
    let huge = Flow::new(domain, [4; 2], nu, |_, _| 1e200);
    assert_eq!(huge.err(), Some(FlowError::Energy));
    let force = Flow::at_rest(domain, [4; 2], nu)
        .unwrap()
        .with_force([0.0, value]);
    assert_eq!(force.err(), Some(FlowError::Force { axis: 1, value }));
    let tiny = Domain::periodic([4.5e-154; 2]).unwrap();
    assert_eq!(
        Flow::at_rest(tiny, [3; 2], nu).err(),
        Some(FlowError::Spacing)
    );
}

#[test]
fn pooled_nonfinite_rollbacks_recover_bit_identically_across_thread_counts() {
    use std::num::NonZeroUsize;

    // 16 layers along axis 0 give 8 layer pairs so 2, 4, and 7 threads all run unclamped.
    let domain = Domain::periodic([64.0; 2]).unwrap();
    let start = Flow::new(domain, [16, 8], viscosity(0.01), noise(1)).unwrap();
    let mut serial = start.clone();
    let want_report = serial.step(TimeStep::Cfl(0.5)).unwrap();
    let want_bits = bits(&serial);

    let force = 5e307;
    for threads in [2, 4, 7] {
        let mut tried = start.clone().with_force([force, 0.0]).unwrap();
        tried
            .set_threads(NonZeroUsize::new(threads).unwrap())
            .unwrap();
        assert_eq!(tried.threads().get(), threads);
        let dt = tried.step_limit();
        assert_eq!(
            tried.step(TimeStep::Cfl(1.0)),
            Err(StepError::Nonfinite { time: 0.0, dt })
        );
        assert_eq!(bits(&tried), bits(&start));

        let mut recovered = tried.with_force([0.0; 2]).unwrap();
        assert_eq!(recovered.threads().get(), threads);
        let got_report = recovered.step(TimeStep::Cfl(0.5)).unwrap();
        assert_eq!(got_report, want_report);
        assert_eq!(bits(&recovered), want_bits);
    }

    // Energy overflow on a pooled flow also rolls back and recovers bit-identically.
    let huge_domain = Domain::periodic([3e80; 2]).unwrap();
    let huge = Flow::at_rest(huge_domain, [16, 4], Viscosity::ZERO)
        .unwrap()
        .with_force([6e69, 0.0])
        .unwrap();
    let mut serial_huge = huge.clone();
    let want_huge_report = serial_huge.step(TimeStep::Cfl(1e-3)).unwrap();
    let want_huge_bits = bits(&serial_huge);

    for threads in [2, 4, 7] {
        let mut tried = huge.clone();
        tried
            .set_threads(NonZeroUsize::new(threads).unwrap())
            .unwrap();
        assert_eq!(tried.threads().get(), threads);
        let dt = tried.step_limit();
        assert_eq!(
            tried.step(TimeStep::Cfl(1.0)),
            Err(StepError::Nonfinite { time: 0.0, dt })
        );
        assert_eq!(bits(&tried), bits(&huge));

        let got_report = tried.step(TimeStep::Cfl(1e-3)).unwrap();
        assert_eq!(got_report, want_huge_report);
        assert_eq!(bits(&tried), want_huge_bits);
    }
}

#[test]
fn pooled_abrupt_refusal_and_cfl_halving_match_serial_across_thread_counts() {
    use std::{f64::consts::TAU, num::NonZeroUsize};

    // 16 layers along axis 0 (hx = 128, hy = 1) keeps the 128:1 aspect ratio so the drag
    // stirs axis 1 past the abrupt-change threshold while 2, 4, and 7 threads all run.
    let domain = Domain::periodic([2048.0, 256.0]).unwrap();
    let start = |axis: usize, _: [f64; 2]| [1.0, 0.0][axis];
    let rate = |axis: usize, [x, y]: [f64; 2]| {
        [0.02 * (1.0 + (TAU * (x / 2048.0 + y / 256.0)).cos()), 0.0][axis]
    };
    let base = Flow::new(domain, [16, 256], Viscosity::ZERO, start)
        .unwrap()
        .with_drag(rate, |_, _| 0.0)
        .unwrap();
    let dt = base.step_limit();
    let mut serial_cut = base.clone();
    let want_report = serial_cut.step(TimeStep::Cfl(1.0)).unwrap();
    assert!(want_report.dt < dt);
    let want_bits = bits(&serial_cut);

    for threads in [2, 4, 7] {
        let mut refused = base.clone();
        refused
            .set_threads(NonZeroUsize::new(threads).unwrap())
            .unwrap();
        assert_eq!(refused.threads().get(), threads);
        assert_eq!(
            refused.step(TimeStep::Fixed(dt)),
            Err(StepError::Abrupt { time: 0.0, dt })
        );
        assert_eq!(bits(&refused), bits(&base));

        let mut cut = base.clone();
        cut.set_threads(NonZeroUsize::new(threads).unwrap())
            .unwrap();
        let cut_report = cut.step(TimeStep::Cfl(1.0)).unwrap();
        assert_eq!(cut_report, want_report);
        assert_eq!(bits(&cut), want_bits);

        let retry_report = refused.step(TimeStep::Fixed(want_report.dt)).unwrap();
        assert_eq!(retry_report, want_report);
        assert_eq!(bits(&refused), want_bits);
    }
}
