use super::super::{
    exact_velocity,
    tests::{approximate, verify_split_kick},
};
use super::*;
use crate::{DURATION, Options, WORK, boundary_time, parse, run};
use navier::free_surface::response::{
    Budget, Coefficients, Limits, Loads, MAX_VERTICAL, MODES, Method, ModeCoefficients, Operator,
    Parameters, State, Traction,
};
use std::{f64::consts::SQRT_2, ffi::OsString};

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn commit<'o>(
    state: &mut State<'o>,
    method: Method,
    duration: f64,
    start: Loads,
    end: Loads,
) -> Receipt<'o> {
    let cell = state
        .operator()
        .traction_cell(state.time(), duration, start, end)
        .unwrap();
    state
        .prepare(&cell, method, Limits::default(), &mut Budget::new(WORK))
        .unwrap()
        .commit()
}

fn fixture_load(scale: f64) -> Loads {
    from_fn(|mode| {
        let s = scale * (mode as f64 + 1.0);
        Traction {
            normal: [s / 4.0, -s / 8.0],
            shear: [[s / 2.0, s / 8.0], [-s / 4.0, 3.0 * s / 8.0]],
        }
    })
}

fn close(actual: f64, expected: f64) {
    let tolerance = 4.0e-12 * expected.abs().max(1.0);
    assert!(
        (actual - expected).abs() < tolerance,
        "{actual} != {expected}"
    );
}

fn check_native_stage(velocity: &Velocity, height: &[[Q; 2]; MODES], expected: &Coefficients) {
    for ((velocity, height), expected) in velocity.iter().zip(height).zip(expected) {
        let active = velocity
            .poloidal
            .iter()
            .flatten()
            .zip(expected.poloidal.iter().flatten())
            .chain(
                velocity
                    .transverse
                    .iter()
                    .flatten()
                    .zip(expected.transverse.iter().flatten()),
            )
            .chain(height.iter().zip(&expected.height));
        for (actual, expected) in active {
            close(approximate(actual), *expected);
        }
    }
}

#[test]
fn original_affine_following_cell_and_second_kick_match_independent_physical_checks() {
    let parameters = Parameters::new([1.75, 1.5, 0.1875, 1.125, 0.125, 1.375]).unwrap();
    let order = VerticalOrder::new(4, 3).unwrap();
    let operator = Operator::new(parameters, order).unwrap();
    let values = from_fn(|mode| {
        let n = (mode + 1) as f64 / 64.0;
        let mut values = ModeCoefficients::ZERO;
        for (i, phases) in values.poloidal[..order.poloidal()].iter_mut().enumerate() {
            *phases = [n * (i + 2) as f64, -n * (i + 1) as f64];
        }
        for (i, phases) in values.transverse[..order.transverse()]
            .iter_mut()
            .enumerate()
        {
            *phases = [-n * (i + 3) as f64, n * (i + 1) as f64];
        }
        values.height = [4.0 * n, 2.0 * n];
        values
    });
    // Large timestamps round the endpoint clock without affecting the stored dt.
    let start = 2.0_f64.powi(42);
    let duration = 257.0 / 4096.0;
    let [first_load, join_load, end_load] = [1.0, -0.75, 0.625].map(fixture_load);
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut state = operator.state(values, start).unwrap();
        let first = commit(&mut state, method, 0.046875, first_load, join_load);
        let next = commit(&mut state, method, duration, join_load, end_load);
        validate_join(&first, &next).unwrap();
        let split = SplitEndpoint::from_receipt(&first).unwrap();
        assert_ne!(
            next.duration().to_bits(),
            (state.time() - next.start()).to_bits()
        );

        let stages = forced_stages(&split.galerkin, &split.velocity, &next).unwrap();
        assert_eq!(stages.len(), method.stages());

        // A separate binary64 proposal of the homogeneous response checks the
        // radical P, T and graph channels at every exact stage.
        let mut homogeneous = [ModeCoefficients::ZERO; MODES];
        for (native, exact) in homogeneous.iter_mut().zip(&split.velocity.inverse_root_two) {
            for (out, values) in native.poloidal.iter_mut().zip(&exact.poloidal) {
                *out = values.each_ref().map(approximate);
            }
            for (out, values) in native.transverse.iter_mut().zip(&exact.transverse) {
                *out = values.each_ref().map(approximate);
            }
        }
        let mut homogeneous = operator.state(homogeneous, next.start()).unwrap();
        let zero_load = [Traction::ZERO; MODES];
        let proposal = commit(&mut homogeneous, method, duration, zero_load, zero_load);
        for ((exact, rational), radical) in stages.iter().zip(next.stages()).zip(proposal.stages())
        {
            check_native_stage(&exact.velocity.rational, &exact.height, rational);
            check_native_stage(
                &exact.velocity.inverse_root_two,
                &exact.height_inverse_root_two,
                radical,
            );
        }

        let before = stages.last().unwrap();
        let [carried, reset] = second_kick(
            &split.galerkin,
            before.clone(),
            &word_ratio(duration.to_bits()),
        )
        .unwrap();
        assert_eq!(carried.height, before.height);
        assert_eq!(
            carried.height_inverse_root_two,
            before.height_inverse_root_two
        );
        assert_eq!(reset.height, before.height);
        assert!(
            reset
                .height_inverse_root_two
                .iter()
                .flatten()
                .all(|h| h == &Q::ZERO)
        );
        assert_ne!(carried.velocity.rational, before.velocity.rational);
        assert_ne!(
            carried.velocity.inverse_root_two,
            reset.velocity.inverse_root_two
        );
        assert_ne!(
            carried.height_inverse_root_two,
            reset.height_inverse_root_two
        );

        let reset_before = SplitVelocity {
            rational: before.velocity.rational.clone(),
            inverse_root_two: exact_velocity(&[ModeCoefficients::ZERO; MODES], order),
        };
        for (u, v) in [
            (&before.velocity, &carried.velocity),
            (&reset_before, &reset.velocity),
        ] {
            let oracle = verify_split_kick(parameters, order, duration, u, v);
            let [a, b] = enstrophy(&split.galerkin, v);
            close(approximate(&a) + approximate(&b) / SQRT_2, oracle);
        }
    }
}

#[test]
fn equal_carried_poloidal_kicks_move_the_graph_equally_at_two_transverse_orders() {
    let parameters = Parameters::new([1.0; 6]).unwrap();
    let mut values = [ModeCoefficients::ZERO; MODES];
    values[0].transverse[0][0] = 1.0;
    values[1].transverse[0][0] = 1.0;
    values[2].poloidal[0][0] = 1.0;
    values[2].poloidal[1][0] = 2.0;
    values[2].height = [0.25, -0.125];
    let duration = q(1, 64);
    for (method, expected) in [
        (
            Method::BackwardEuler,
            [
                q(4_205_377, 18_671_132_200),
                q(861_457, 4_734_773_960),
                q(1_091, 3_622_325),
            ],
        ),
        (
            Method::RadauIIA,
            [
                q(1_938_084_094_622_689, 8_319_512_684_559_228_460),
                q(93_891_730_089_973, 467_381_442_606_382_220),
                q(454_320_221_186, 1_319_150_995_531_913),
            ],
        ),
    ] {
        let [coarse, fine] = [1, 2].map(|transverse| {
            let order = VerticalOrder::new(2, transverse).unwrap();
            let operator = Operator::new(parameters, order).unwrap();
            let galerkin = Galerkin::new(parameters, order);
            // Prescribe the first kick's input exactly for this manufactured control.
            let split =
                SplitVelocity::advance(&galerkin, exact_velocity(&values, order), &duration)
                    .unwrap();
            let mut state = operator.state(values, 0.125).unwrap();
            let following = commit(
                &mut state,
                method,
                1.0 / 64.0,
                fixture_load(0.25),
                fixture_load(0.75),
            );
            let stages = forced_stages(&galerkin, &split, &following).unwrap();
            let [carried, reset] =
                second_kick(&galerkin, stages.into_iter().last().unwrap(), &duration).unwrap();
            let [a, b, c] = expected.clone();
            assert_eq!(
                carried.height_inverse_root_two,
                [[Q::ZERO, a], [Q::ZERO, b], [c, Q::ZERO]]
            );
            assert_eq!(carried.height, reset.height);
            assert!(
                reset
                    .height_inverse_root_two
                    .iter()
                    .flatten()
                    .all(|h| h == &Q::ZERO)
            );
            let [carry_a, carry_b] = enstrophy(&galerkin, &carried.velocity);
            let [reset_a, reset_b] = enstrophy(&galerkin, &reset.velocity);
            EnstrophyChange {
                rational: carry_a - reset_a,
                inverse_root_two: carry_b - reset_b,
            }
        });
        assert_ne!(coarse, fine);
    }
}

#[test]
fn one_forced_wave_at_maximum_order_has_no_carried_effect() {
    let parameters = Parameters::new([1.0; 6]).unwrap();
    let order = VerticalOrder::new(MAX_VERTICAL, MAX_VERTICAL).unwrap();
    let operator = Operator::new(parameters, order).unwrap();
    let single_wave = |scale| {
        let mut load = [Traction::ZERO; MODES];
        load[2] = fixture_load(scale)[2];
        load
    };
    let [start, join, end] = [0.0, 0.5, 1.0].map(single_wave);
    let mut state = operator.rest(0.0).unwrap();
    let first = commit(&mut state, Method::BackwardEuler, DURATION, start, join);
    let following = commit(&mut state, Method::RadauIIA, DURATION, join, end);
    let result = EndpointDifference::measure(&first, &following).unwrap();
    assert_eq!(result.height_mean_square, Q::ZERO);
    assert_eq!(result.enstrophy_delta.rational, Q::ZERO);
    assert_eq!(result.enstrophy_delta.inverse_root_two, Q::ZERO);
    assert!(validate_join(&following, &first).is_err());

    let mut unmatched = operator
        .state(*first.endpoint(), following.start())
        .unwrap();
    let unmatched = commit(&mut unmatched, Method::RadauIIA, DURATION, end, end);
    assert!(validate_join(&first, &unmatched).is_err());
}

#[test]
fn exact_signs_bracket_the_displayed_outward_words_even_with_cancellation() {
    for (a, b) in [(0, 0), (7071, -10000), (-7071, 10000), (7072, -10000)] {
        let value = EnstrophyChange {
            rational: q(a, 1),
            inverse_root_two: q(b, 1),
        };
        let [lower, upper] = enstrophy_interval(&value).outward_words(FRACTIONAL_BITS);
        let residual_sign = |word: BigInt| {
            EnstrophyChange {
                rational: &value.rational - Q::new(word, BigInt::from(1) << FRACTIONAL_BITS),
                inverse_root_two: value.inverse_root_two.clone(),
            }
            .sign()
        };
        assert_ne!(residual_sign(lower), Sign::Minus);
        assert_ne!(residual_sign(upper), Sign::Plus);
    }
}

#[test]
fn continuation_only_observes_scheduled_following_cells_and_matches_the_hold() {
    let Options {
        convection_continuation,
        ..
    } = parse([OsString::from("--convection-continuation")])
        .unwrap()
        .unwrap();
    assert!(convection_continuation);
    let options = Options {
        vertical: crate::Vertical::Hold,
        projected_convection: true,
        ..Options::default()
    };
    let mut prior = Vec::new();
    run(options).unwrap().write(&mut prior).unwrap();
    let report = run(Options {
        convection_continuation,
        ..options
    })
    .unwrap();
    let continuation = report.convection_continuation.as_ref().unwrap();
    assert_eq!(continuation.rows.len(), CELLS - 2);
    for (index, row) in continuation.rows.iter().enumerate() {
        assert_eq!(row.boundary, index + 1);
        let [candidate, hold] = &row.arms;
        assert_eq!(candidate, hold);
        assert_eq!(hold.first_start, boundary_time(index + 1).to_bits());
        assert_eq!(hold.join, boundary_time(index + 2).to_bits());
        assert_eq!(hold.end, boundary_time(index + 3).to_bits());
        assert_eq!(hold.first_duration, DURATION.to_bits());
        assert_eq!(hold.following_duration, DURATION.to_bits());
        assert!(hold.height_mean_square > Q::ZERO);
        assert_ne!(hold.enstrophy_delta.sign(), Sign::NoSign);
    }
    let mut combined = Vec::new();
    report.write(&mut combined).unwrap();
    assert!(combined.starts_with(&prior));
    let continuation_text = std::str::from_utf8(&combined[prior.len()..]).unwrap();
    assert!(continuation_text.contains("initial_height_mean_square_m2"));
    assert_eq!(
        continuation_text
            .lines()
            .filter(|line| line.contains(",candidate,") || line.contains(",control,"))
            .count(),
        2 * (CELLS - 2)
    );
}
