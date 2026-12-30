use navier::flow::diagnostics::{Oscillation, Trace, TraceError};
use num_rational::BigRational;
use proptest::{collection::vec, prelude::*};

use super::*;

#[test]
fn a_trace_refuses_bad_data_or_a_full_buffer_without_losing_readings() {
    assert!(matches!(Trace::new(0), Err(TraceError::Empty)));
    assert!(matches!(Trace::new(usize::MAX), Err(TraceError::Memory(_))));
    let mut signal = Trace::new(2).unwrap();
    signal.record(-1.0, 1.0).unwrap();
    for bad in [f64::NAN, f64::NEG_INFINITY, f64::INFINITY] {
        assert!(matches!(signal.record(bad, 2.0), Err(TraceError::Time(_))));
        assert!(matches!(signal.record(0.0, bad), Err(TraceError::Value(_))));
    }
    for time in [-1.0, -1.5] {
        assert!(matches!(
            signal.record(time, 0.0),
            Err(TraceError::Order { .. })
        ));
    }
    assert_eq!(signal.samples(), &[(-1.0, 1.0)]);
    signal.record(0.0, -3.0).unwrap();
    assert!(matches!(signal.record(1.0, 1.0), Err(TraceError::Full(2))));
    assert_eq!(signal.samples(), &[(-1.0, 1.0), (0.0, -3.0)]);
    signal.reset();
    assert!(signal.samples().is_empty());
    assert_eq!(signal.capacity(), 2);
    signal.record(-2.0, 0.0).unwrap();
}

#[test]
fn the_window_is_checked_before_it_fills_and_tracks_only_its_suffix() {
    let mut signal = Trace::new(4).unwrap();
    for last in [0, 1, 5, usize::MAX] {
        assert!(matches!(
            signal.is_steady(last, 0.0, 0.0),
            Err(TraceError::Window { .. })
        ));
    }
    for bad in [f64::NAN, f64::INFINITY, -f64::from_bits(1)] {
        assert!(matches!(
            signal.is_steady(2, bad, 1.0),
            Err(TraceError::Tolerance { .. })
        ));
        assert!(matches!(
            signal.is_steady(2, 1.0, bad),
            Err(TraceError::Tolerance { .. })
        ));
    }
    assert_eq!(signal.is_steady(2, 0.0, 0.0).unwrap(), None);
    signal.record(0.0, 17.0).unwrap();
    signal.record(0.1, -4.0).unwrap();
    signal.record(0.11, -3.0).unwrap();
    assert_eq!(signal.is_steady(3, 0.0, 0.25).unwrap(), Some(false));
    assert_eq!(signal.is_steady(2, 0.0, 0.25).unwrap(), Some(true));
    assert_eq!(signal.is_steady(2, 0.5, 0.125).unwrap(), Some(true));
    assert_eq!(
        signal.is_steady(2, 0.5, 0.125_f64.next_down()).unwrap(),
        Some(false)
    );
    assert_eq!(signal.is_steady(4, 0.0, 0.0).unwrap(), None);
}

#[test]
fn comparisons_keep_overflowed_ranges_and_below_subnormal_products() {
    let tiny = f64::from_bits(1);
    for (low, high, absolute, relative, steady) in [
        (-f64::MAX, f64::MAX, 0.0, 1.75, false),
        (-f64::MAX, f64::MAX, f64::MAX, 1.0, true),
        (-tiny, f64::MAX, f64::MAX, 0.0, false),
        (0.0, tiny, 0.0, 0.75, false),
        (-tiny, tiny, tiny, 1.0, true),
        (-0.0, 0.0, -0.0, 0.0, true),
    ] {
        let mut t = Trace::new(2).unwrap();
        t.record(0.0, high).unwrap();
        t.record(tiny, low).unwrap();
        assert_eq!(t.is_steady(2, absolute, relative).unwrap(), Some(steady));
    }
}

#[test]
fn a_lift_trace_reuses_the_period_measurement() {
    let mut lift = Trace::new(501).unwrap();
    assert!(lift.oscillation().is_none());
    for i in 0..=500 {
        let t = f64::from(i) / 100.0;
        lift.record(t, (std::f64::consts::TAU * 2.0 * t).sin())
            .unwrap();
    }
    let wave = lift.oscillation().unwrap();
    assert_eq!(Some(wave), Oscillation::of(lift.samples()));
    assert!((wave.frequency - 2.0).abs() < 1e-12);
    assert_eq!(lift.is_steady(100, 1e-6, 1e-4).unwrap(), Some(false));
}

#[test]
fn a_driven_channel_settles_after_the_startup_transient() {
    let domain = Domain::channel([2.0, 1.0]).unwrap();
    let mut flow = Flow::at_rest(domain, [16, 8], viscosity(0.1))
        .unwrap()
        .with_force([0.8, 0.0])
        .unwrap();
    let mut energy = Trace::new(40).unwrap();
    let mut run = flow.sample_every(0.5, 40, TimeStep::Cfl(0.8)).unwrap();
    while let Some(state) = run.next_sample().unwrap() {
        energy.record(state.time(), state.kinetic_energy()).unwrap();
        if energy.samples().len() == 6 {
            assert_eq!(energy.is_steady(6, 1e-10, 1e-5).unwrap(), Some(false));
        }
    }
    assert_eq!(energy.is_steady(6, 1e-10, 1e-5).unwrap(), Some(true));
    assert_eq!(energy.is_steady(40, 1e-10, 1e-5).unwrap(), Some(false));
}

#[test]
fn time_queries_integrate_only_the_requested_intervals() {
    let mut speed = Trace::new(4).unwrap();
    for query in [Trace::time_mean, Trace::time_integral] {
        for last in [0, 1, 5, usize::MAX] {
            assert!(matches!(
                query(&speed, last),
                Err(TraceError::Window { .. })
            ));
        }
        assert_eq!(query(&speed, 4).unwrap(), None);
    }
    for (t, u) in [(-1., -77.), (0., 0.), (1., 2.), (4., 8.)] {
        speed.record(t, u).unwrap();
    }
    assert_eq!(speed.time_mean(3).unwrap(), Some(4.0));
    assert_eq!(speed.time_integral(3).unwrap(), Some(16.0));
    assert_eq!(speed.time_mean(2).unwrap(), Some(5.0));
    assert_eq!(speed.time_integral(2).unwrap(), Some(15.0));
    speed.reset();
    assert_eq!(speed.time_integral(2).unwrap(), None);
}

#[test]
fn an_unrepresentable_integral_or_span_still_has_a_finite_time_mean() {
    let m = f64::MAX;
    let t = f64::from_bits(1);
    for (end, x, y, area, mean) in [
        (m, 0.25, 0.25, m / 2.0, 0.25),
        (m, m, m, f64::INFINITY, m),
        (m, m, -m, 0., 0.),
        (t, -t, -t, -0., -t),
        (t, 0., -t, -0., -0.),
        (t, t, 2. * t, 0., 2. * t),
    ] {
        let mut signal = Trace::new(2).unwrap();
        signal.record(-end, x).unwrap();
        signal.record(end, y).unwrap();
        assert_eq!(
            signal.time_mean(2).unwrap().unwrap().to_bits(),
            mean.to_bits()
        );
        assert_eq!(
            signal.time_integral(2).unwrap().unwrap().to_bits(),
            area.to_bits()
        );
    }
    // The positive and negative lobes can both overflow before cancellation.
    let mut signal = Trace::new(5).unwrap();
    for (t, x) in [(-m, m), (-1., 0.), (0., 1.), (1., 0.), (m, -m)] {
        signal.record(t, x).unwrap();
    }
    assert_eq!(signal.time_integral(5).unwrap(), Some(1.0));
    assert!(rounds_to(
        rational(0.5) / rational(m),
        signal.time_mean(5).unwrap().unwrap()
    ));
}

#[test]
fn time_weighting_removes_adaptive_step_bias_for_uniform_acceleration() {
    let domain = Domain::periodic([1.; 2]).unwrap();
    let mut flow = Flow::at_rest(domain, [8; 2], Viscosity::ZERO)
        .unwrap()
        .with_force([1., 0.])
        .unwrap();
    let probe = flow.probe([0.5; 2]).unwrap();
    let mut speed = Trace::new(512).unwrap();
    speed
        .record(flow.time(), probe.sample_flow(&flow).unwrap().velocity[0])
        .unwrap();
    while flow.step_until(2., TimeStep::Cfl(0.6)).unwrap().is_some() {
        speed
            .record(flow.time(), probe.sample_flow(&flow).unwrap().velocity[0])
            .unwrap();
    }
    let n = speed.samples().len();
    let unweighted = speed.samples().iter().map(|x| x.1).sum::<f64>() / n as f64;
    let mean = speed.time_mean(n).unwrap().unwrap();
    let distance = speed.time_integral(n).unwrap().unwrap();
    assert!(unweighted > 1.1, "{n} samples averaged {unweighted}");
    assert!((mean - 1.).abs() < 1e-12 && (distance - 2.).abs() < 1e-12);
}

proptest! {
    #[test]
    fn irregular_time_queries_match_exact_trapezoids(
        mut pairs in vec((finite_word(), finite_word()), 2..9),
        skip in 0usize..8,
    ) {
        pairs.sort_by(|a,b| a.0.total_cmp(&b.0));
        pairs.dedup_by(|a,b| a.0==b.0);
        prop_assume!(pairs.len()>=2);
        let mut trace = Trace::new(pairs.len()).unwrap();
        for &(t,x) in &pairs {
            trace.record(t,x).unwrap();
        }
        let window=&pairs[skip%(pairs.len()-1)..];
        let n=window.len();
        let area=window.windows(2).map(|chunk| {
            let (start,x)=chunk[0];
            let (end,y)=chunk[1];
            (rational(end)-rational(start))*(rational(x)+rational(y))
        }).sum::<BigRational>() / rational(2.0);
        let span=rational(window[n-1].0)-rational(window[0].0);
        let mean=trace.time_mean(n).unwrap().unwrap();
        prop_assert!(rounds_to(&area/span,mean));
        prop_assert!(rounds_to(area,trace.time_integral(n).unwrap().unwrap()));
        prop_assert!(window.iter().any(|a| a.1 >= mean) && window.iter().any(|a| a.1 <= mean));
    }

    #[test]
    fn the_range_test_matches_exact_rationals(
        values in vec(finite_word(), 2..25), start in 0usize..24,
        absolute in finite_word(), relative in finite_word(),
    ) {
        let mut trace = Trace::new(values.len()).unwrap();
        for (i, &value) in values.iter().enumerate() {
            trace.record(i as f64, value).unwrap();
        }
        let slice = &values[start % (values.len() - 1)..];
        let min = slice.iter().copied().reduce(f64::min).unwrap();
        let max = slice.iter().copied().reduce(f64::max).unwrap();
        let peak = slice.iter().map(|v| v.abs()).reduce(f64::max).unwrap();
        let q = |x| BigRational::from_float(x).unwrap();
        let within = q(max) - q(min) <= q(absolute.abs()) + q(relative.abs()) * q(peak);
        prop_assert_eq!(trace.is_steady(slice.len(), absolute.abs(), relative.abs()).unwrap(), Some(within));
    }

    #[test]
    fn only_valid_observations_change_the_trace(
        limit in 1usize..15, inputs in vec((-6i8..8, any::<u64>(), any::<bool>()), 0..100),
    ) {
        let mut trace = Trace::new(limit).unwrap();
        let mut expected: Vec<(f64, f64)> = Vec::new();
        for (tick, bits, reset) in inputs {
            if reset && tick == 0 {
                trace.reset();
                expected.clear();
            }
            let time = f64::from(tick);
            let value = f64::from_bits(bits);
            let allowed = expected.len() < limit && value.is_finite()
                && expected.last().is_none_or(|&(last, _)| last < time);
            if allowed {
                expected.push((time, value));
            }
            prop_assert_eq!(trace.record(time, value).is_ok(), allowed);
            prop_assert_eq!(trace.samples(), expected.as_slice());
        }
    }
}
