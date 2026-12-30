//! The swing of signals whose mean, size and frequency are known.
use std::f64::consts::TAU;

use navier::flow::diagnostics::Oscillation;
use proptest::{collection::vec, prelude::*};

/// `signal` at uneven times up to `end`, about `per` of them per unit.
fn samples(signal: impl Fn(f64) -> f64, end: f64, per: f64) -> Vec<(f64, f64)> {
    let place = |i: u32| (f64::from(i) + 0.3 * f64::from(i).sin()) / per;
    let times = (0..).map(place).take_while(|&time| time < end);
    times.map(|time| (time, signal(time))).collect()
}

proptest! {
    #[test]
    fn a_wave_has_its_mean_size_and_frequency(
        mean in -5.0_f64..5.0,
        size in 0.1_f64..10.0,
        frequency in 0.5_f64..2.0,
        phase in 0.0_f64..TAU,
        periods in 3.1_f64..12.0,
    ) {
        let wave = |time: f64| mean + size * (TAU * frequency * time + phase).sin();
        let found = Oscillation::of(&samples(wave, periods / frequency, 200.0)).unwrap();
        // A rise counts only with the low before it and the high after it.
        prop_assert!((periods - 2.2..=periods).contains(&(found.periods as f64)));
        prop_assert!((found.mean - mean).abs() < 2e-3 * size, "{found:?}");
        prop_assert!((found.deviation / size - 0.5_f64.sqrt()).abs() < 2e-3, "{found:?}");
        prop_assert!((found.frequency / frequency - 1.0).abs() < 1e-3, "{found:?}");
    }
}

/// Straight between its corners, so nothing is lost between the samples. The end
/// that is no whole period shifts the middle, but not the result.
#[test]
fn a_triangle_is_measured_exactly() {
    let corners = [1.0, 3.0, 1.0, -1.0].into_iter().cycle();
    let signal: Vec<_> = (0..42).map(f64::from).zip(corners).collect();
    let found = Oscillation::of(&signal).unwrap();
    assert_eq!(found.periods, 9);
    assert!((found.frequency - 0.25).abs() < 1e-15);
    assert!((found.mean - 1.0).abs() < 1e-14, "{found:?}");
    assert!(
        (found.deviation - 2.0 / 3.0_f64.sqrt()).abs() < 1e-14,
        "{found:?}"
    );

    for scale in [2.0_f64.powi(-330), 2.0_f64.powi(330)] {
        let scaled: Vec<_> = signal.iter().map(|&(t, x)| (t, scale * x)).collect();
        let far = Oscillation::of(&scaled).unwrap();
        let same = (far.periods, far.frequency, far.mean / scale);
        assert_eq!(same, (found.periods, found.frequency, found.mean));
        assert!((far.deviation / scale / found.deviation - 1.0).abs() < 1e-14);
    }
}

/// The first rise passes the middle twice, at 10/11 and at 2 + 1/11, before it is high.
#[test]
fn the_last_passage_of_a_rise_begins_the_period() {
    let signal: Vec<_> = (0..6)
        .map(f64::from)
        .zip([-1.0, 0.1, -0.1, 1.0, -1.0, 1.0])
        .collect();
    let found = Oscillation::of(&signal).unwrap();
    assert_eq!(found.periods, 1);
    // To the middle of the last piece, at 4.5.
    assert!((found.frequency - 22.0 / 53.0).abs() < 1e-15, "{found:?}");
}

/// A long gap or a brief jump counts for as little as the time or the area that it takes.
#[test]
fn a_short_swing_is_found_beside_long_gaps_and_high_jumps() {
    let swing = [(1.0, -1.0), (2.0, 1.0), (3.0, -1.0), (4.0, 1.0), (5.0, 0.0)];
    let after = |start: &[(f64, f64)]| {
        let signal = [start, &swing].concat();
        Oscillation::of(&signal).unwrap()
    };
    let expected = after(&[]);
    assert_eq!((expected.periods, expected.frequency), (1, 0.5));
    for start in [
        vec![(-1e16, 0.0), (0.0, 0.0)],
        vec![(-1e100, 0.0), (0.0, 0.0)],
        vec![(0.0, -1e17), (1e-40, 0.0)],
        vec![(0.0, 1e17), (1e-40, 0.0)],
        vec![(0.0, -1e40), (1e-99, 0.0)],
        vec![(0.0, 1e40), (1e-99, 0.0)],
    ] {
        let found = after(&start);
        assert_eq!((found.periods, found.frequency), (1, 0.5), "{start:?}");
        assert!(found.mean.abs() < 0.2, "{start:?} {found:?}");
        let swing = found.deviation / expected.deviation;
        assert!((swing - 1.0).abs() < 0.05, "{start:?} {found:?}");
    }
}

/// The gaps end where the first period starts and the last one ends.
#[test]
fn a_period_between_long_gaps_keeps_its_length_or_is_not_measured() {
    let middle = [(-12.0, 0.0), (-11.0, 1.0), (11.0, -1.0), (12.0, 0.0)];
    let between = |gaps: &[f64]| {
        let before = gaps.iter().rev().map(|&gap| (-gap, -1.0));
        let after = gaps.iter().map(|&gap| (gap, 1.0));
        let signal = before.chain(middle).chain(after);
        Oscillation::of(&signal.collect::<Vec<_>>())
    };
    for gaps in [&[1e3][..], &[1e9], &[2e8, 5e8]] {
        let found = between(gaps).unwrap();
        assert_eq!((found.periods, found.mean), (1, 0.0));
        assert!((found.frequency * 24.0 - 1.0).abs() < 1e-14, "{found:?}");
        let deviation = 1.0 / 3.0_f64.sqrt();
        assert!((found.deviation / deviation - 1.0).abs() < 1e-14);
    }
    // The last digit of a value moves the rise by a good part of a period.
    for gaps in [&[1e17][..], &[2e17, 5e17], &[3e16, 1e20]] {
        assert_eq!(between(gaps), None);
    }
}

/// Which end of a rest at the middle starts the period hangs on the last digit of the mean.
#[test]
fn a_rest_is_measured_beside_the_middle_and_not_at_it() {
    let measured = |rest: f64| {
        let steps = [-1.0, -1.0, rest, rest, 1.0, 1.0, 0.0, 0.0];
        let times = (0..).map(f64::from);
        let signal: Vec<_> = times.zip(steps.into_iter().cycle()).take(41).collect();
        Oscillation::of(&signal)
    };
    assert_eq!(measured(0.0), None);
    for rest in [-0.1, 0.1] {
        let found = measured(rest).unwrap();
        assert_eq!(found.periods, 4);
        assert!((found.frequency - 0.125).abs() < 1e-15, "{found:?}");
    }

    // Two rests with the middle between them, which is no whole number of digits away.
    let values = [-1.0, 0.0, 0.0, 1.0, -1.0, 1e-18, 1e-18, 1.0];
    let signal: Vec<_> = (0..).map(f64::from).zip(values).collect();
    assert_eq!(Oscillation::of(&signal), None);
}

/// The first period begins at either end of the rest, which is measured only if it is too
/// short to matter.
#[test]
fn a_rest_where_the_first_period_begins_counts_by_its_length() {
    let found = |rest: f64| {
        let end = [(2.0, 1.0), (3.0, -1.0), (4.0, 1.0)].map(|(time, value)| (time + rest, value));
        Oscillation::of(&[&[(0.0, -1.0), (1.0, 0.0), (1.0 + rest, 0.0)][..], &end].concat())
    };
    let short = found(2.0_f64.powi(-22)).unwrap();
    assert_eq!(short.periods, 1);
    assert!((short.frequency * 2.5 - 1.0).abs() < 1e-6, "{short:?}");
    assert_eq!(found(2.0_f64.powi(-12)), None);
}

/// The second period begins at either end of the long rest, and both together last as long.
#[test]
fn a_rest_at_the_middle_between_two_periods_changes_nothing() {
    let start = [(0.0, -1.0), (1.0, 1.0), (2.0, -1.0), (3.0, 0.0)];
    let end = [(1003.0, 0.0), (1004.0, 1.0), (1005.0, -1.0), (1006.0, 1.0)];
    let found = Oscillation::of(&[start, end].concat()).unwrap();
    assert_eq!((found.periods, found.mean), (2, 0.0));
    assert!(
        (found.frequency * 1005.0 / 2.0 - 1.0).abs() < 1e-15,
        "{found:?}"
    );
    // Four pieces of a third each, and two halves of one.
    let square = found.deviation * found.deviation * 1005.0;
    assert!((square * 3.0 / 5.0 - 1.0).abs() < 1e-14, "{found:?}");
}

/// The first rise passes the middle before its short excursion or after it. That is little
/// time, but most of what the long period holds.
#[test]
fn a_passage_that_decides_what_a_period_holds_is_not_measured() {
    let start = [
        (-1e30, -1.0),
        (-10002.0, -1.0),
        (-10001.0, 0.4),
        (-2.0, -1e-20),
    ];
    let rises = [
        (-1.0, 1.0),
        (0.0, 0.0),
        (1e12, 0.0),
        (1e12 + 1.0, -1.0),
        (1e12 + 2.0, 1.0),
    ];
    for end in [&[(1e30, 1.0)][..], &[(3.7e29, 1.0), (1e30, 1.0)]] {
        assert_eq!(Oscillation::of(&[&start[..], &rises, end].concat()), None);
    }
}

/// A late sample costs the sum of the times some digits, and the last swing is within
/// these of half the deviation.
#[test]
fn a_split_rest_gives_the_same_count_or_none() {
    let (high, small) = (2.0_f64.powi(27), 1.0 - 8e-14);
    let measured = |rests: &[u32], small: f64| {
        let mut signal = vec![(-(2.0_f64.powi(54)), 0.0), (0.0, 0.0)];
        let swings = [-high, high, 0.0].repeat(4);
        signal.extend((1..).map(f64::from).zip(swings));
        signal.extend(rests.iter().map(|&i| (12.0 + f64::from(i), 0.0)));
        let end = (6013..).map(f64::from);
        signal.extend(end.zip([-small, small, 0.0]));
        Oscillation::of(&signal)
    };
    let every: Vec<_> = (1..=6000).collect();
    for (small, periods, split) in [(small, 4, None), (0.9, 3, Some(3)), (1.1, 4, Some(4))] {
        let count = |rests| measured(rests, small).map(|found| found.periods);
        assert_eq!([count(&[6000]), count(&every)], [Some(periods), split]);
    }
}

/// The middle is at the plateau, so the last digit of the mean would decide which end of
/// that counts. A sum of raised values loses more than the swing.
#[test]
fn a_plateau_at_the_middle_is_not_measured_however_far_it_is_raised() {
    let start = [0.0, -1.0, 0.0, 0.0, 1.0, -1.0, 1.0];
    let values = start.into_iter().chain([0.0; 57]);
    for raise in [0.0, 1e9, -1e9, 2.0_f64.powi(52), -2.0_f64.powi(52)] {
        let raised = (0..).map(f64::from).zip(values.clone().map(|x| raise + x));
        assert_eq!(
            Oscillation::of(&raised.collect::<Vec<_>>()),
            None,
            "{raise}"
        );
    }
}

proptest! {
    /// Raised by so much, small whole numbers are still as far apart.
    #[test]
    fn a_raised_signal_never_swings_otherwise(
        values in vec(-2_i8..=2, 3..200),
        raise in prop_oneof![Just(2.0_f64.powi(52)), Just(-2.0_f64.powi(52)), -1e15..1e15_f64],
    ) {
        let raise = raise.round();
        let of = |raise: f64| {
            let values = values.iter().map(|&x| raise + f64::from(x));
            Oscillation::of(&(0..).map(f64::from).zip(values).collect::<Vec<_>>())
        };
        if let (Some(low), Some(high)) = (of(0.0), of(raise)) {
            prop_assert_eq!(low.periods, high.periods);
            prop_assert!((low.frequency / high.frequency - 1.0).abs() < 1e-6);
            prop_assert!((low.deviation / high.deviation - 1.0).abs() < 1e-6);
        }
    }
}

/// A whole number is a time or a value of its own up to 2^53.
#[test]
fn a_late_or_a_raised_signal_swings_as_before() {
    let values = [-1.0, 1.0, 0.0, -1.0, 1.0, 0.0, -1.0];
    let signal = |time: f64, raise: f64| {
        let times = (0..).map(|i| time + f64::from(i));
        Oscillation::of(&times.zip(values.map(|x| raise + x)).collect::<Vec<_>>())
    };
    let found = signal(0.0, 0.0).unwrap();
    assert_eq!(found.periods, 1);
    assert!((found.frequency - 1.0 / 3.0).abs() < 1e-15);
    let far = 2.0_f64.powi(52);
    assert_eq!(signal(far, 0.0), Some(found));
    assert_eq!(signal(-far, 0.0), Some(found));
    let mut translated = found;
    translated.mean += far;
    assert_eq!(signal(0.0, far), Some(translated));

    // The mean lies halfway between two numbers.
    let halfway = [far, far + 1.0, far, far + 1.0];
    let halfway: Vec<_> = (0..).map(f64::from).zip(halfway).collect();
    let found = Oscillation::of(&halfway).unwrap();
    assert!(found.mean == far || found.mean == far + 1.0, "{found:?}");
    assert!((found.deviation * 12.0_f64.sqrt() - 1.0).abs() < 1e-14);
    assert_eq!((found.frequency, found.periods), (0.5, 1));

    // Ten thousand samples, whose sum has fewer digits than their swing needs.
    let small = |i: i32| 1e9 + 0.1 + if i % 2 == 0 { -1e-4 } else { 1e-4 };
    let signal: Vec<_> = (0..10_001).map(|i| (f64::from(i), small(i))).collect();
    let found = Oscillation::of(&signal).unwrap();
    assert_eq!(found.periods, 4999);
    assert!((found.frequency - 0.5).abs() < 1e-12, "{found:?}");
    assert!((found.mean - (1e9 + 0.1)).abs() < 1e-6, "{found:?}");
    assert!(
        (found.deviation * 3.0_f64.sqrt() - 1e-4).abs() < 1e-6,
        "{found:?}"
    );
}

#[test]
fn a_signal_is_measured_up_to_the_bounds_and_not_beyond() {
    let zigzag = |unit: f64, size: f64| {
        let values = [-size, size].into_iter().cycle();
        let signal = (0..8).map(|i| f64::from(i) * unit).zip(values);
        Oscillation::of(&signal.collect::<Vec<_>>())
    };
    let deviation = 1.0 / 3.0_f64.sqrt();
    for (unit, size) in [
        (1.0, 1.0),
        (1.0, 1e100),
        (1.0, 1e-100),
        (1.1e-100, 1e100),
        (1.1e-100, 1e-100),
        (1e99, 1e100),
        (1e99, 1e-100),
    ] {
        let found = zigzag(unit, size).unwrap();
        assert_eq!(found.periods, 3);
        assert!((found.frequency * unit - 0.5).abs() < 1e-14, "{found:?}");
        assert!((found.mean / size).abs() < 1e-14, "{found:?}");
        assert!((found.deviation / size - deviation).abs() < 1e-14);
    }
    for (unit, size) in [(1.0, 1.1e100), (1.0, 4e-101), (9e-101, 1.0), (2e99, 1.0)] {
        assert_eq!(zigzag(unit, size), None, "{unit} {size}");
    }
}

/// Noise crosses the middle many times beside each rise, and a second wave three
/// times a period.
#[test]
fn small_crossings_count_no_period() {
    let hum = |time: f64| (TAU * time).sin() + 0.1 * (TAU * 37.3 * time).sin();
    let folded = |time: f64| (TAU * time).sin() - 0.6 * (3.0 * TAU * time).sin();
    for signal in [&hum as &dyn Fn(f64) -> f64, &folded] {
        let signal = samples(signal, 8.4, 500.0);
        let found = Oscillation::of(&signal).unwrap();
        let crossings = signal.windows(2).filter(|s| s[0].1 < 0.0 && s[1].1 >= 0.0);
        assert!(crossings.count() > 10);
        assert!((7..=8).contains(&found.periods), "{found:?}");
        assert!((found.frequency - 1.0).abs() < 1e-2, "{found:?}");
    }
}

#[test]
fn a_signal_without_a_period_or_with_bad_numbers_has_none() {
    let wave = samples(|time| (TAU * time).sin(), 5.0, 50.0);
    assert!(Oscillation::of(&wave).is_some());
    let bend = |time: f64| (time - 2.0).powi(2);
    let short = samples(|time| (TAU * time).sin(), 0.9, 50.0);
    let still = samples(|_| 0.1, 5.0, 50.0);
    for signal in [
        vec![],
        vec![(0.0, 1.0)],
        still,
        samples(bend, 5.0, 50.0),
        short,
    ] {
        assert_eq!(Oscillation::of(&signal), None);
    }
    for bad in [
        (wave[7].0, 0.0),
        (f64::NAN, 0.0),
        (wave[8].0, f64::NAN),
        (wave[8].0, f64::INFINITY),
        (wave[8].0, f64::MAX),
    ] {
        let mut wave = wave.clone();
        wave[8] = bad;
        wave[9].1 = bad.1;
        assert_eq!(Oscillation::of(&wave), None, "{bad:?}");
    }
}
