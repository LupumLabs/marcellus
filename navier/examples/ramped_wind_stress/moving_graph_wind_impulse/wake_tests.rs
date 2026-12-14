use super::super::{SplitVelocity, TimeRule, WindImpulseCell, degrees, rows};
use super::{WakeError, WindImpulseWake};
use crate::moving_graph_kinematics::spectrum::ExactMean;
use crate::moving_graph_kinetic_energy::{quadrature::word_value, tests::DEFAULT};
use crate::projected_convection::ReceiptJoinError;
use crate::projected_convection::galerkin::{
    Galerkin,
    forced::{ExactStage, homogeneous_endpoint},
};
use crate::{CELLS, DURATION, JOIN_CELL, WORK, parse, run, traction_at};
use navier::free_surface::response::{
    Budget, Coefficients, Limits, Loads, MODES, Method, ModeCoefficients, Operator, Parameters,
    Receipt, State, Traction, VerticalOrder,
};
use num_bigint::BigInt;
use num_rational::BigRational as Q;
use std::{array::from_fn, f64::consts::SQRT_2, ffi::OsString};

const ZERO_FIELD: Coefficients = [ModeCoefficients::ZERO; MODES];
const ZERO_LOAD: Loads = [Traction::ZERO; MODES];

fn ratio(numerator: i64, denominator: i64) -> Q {
    Q::new(numerator.into(), denominator.into())
}

fn advance<'o>(
    state: &mut State<'o>,
    duration: f64,
    method: Method,
    [left, right]: [Loads; 2],
) -> Receipt<'o> {
    let load = state
        .operator()
        .traction_cell(state.time(), duration, left, right)
        .unwrap();
    state
        .prepare(&load, method, Limits::default(), &mut Budget::new(WORK))
        .unwrap()
        .commit()
}

fn ramp_cell<'o>(state: &mut State<'o>, index: usize) -> Receipt<'o> {
    advance(
        state,
        DURATION,
        Method::RadauIIA,
        [traction_at(index), traction_at(index + 1)],
    )
}

fn time_rule(receipt: &Receipt<'_>) -> TimeRule {
    let (_, degree) = degrees(receipt.operator().order(), receipt.method().stages());
    TimeRule::new(degree)
}

#[test]
fn both_charts_carry_exact_height_into_the_restoring_rows() {
    let order = VerticalOrder::STARTING;
    let parameters = Parameters::new(DEFAULT).unwrap();
    let op = Operator::new(parameters, order).unwrap();
    let galerkin = Galerkin::new(parameters, order);

    // For wave (1,0), integrate beta = [r², r³ − r²] at unit depth.
    // M = [[23/15, 2/15], [2/15, 1/7]], V = [[163/120, 33/80], [33/80, 449/840]].
    // The first two rows of A are −M⁻¹[V | (9/8, 0)ᵀ], and eta' = p₀.
    let rate = |[p, q, eta]: &[Q; 3]| {
        [
            ratio(-219, 317) * p + ratio(311, 5072) * q - ratio(2025, 2536) * eta,
            ratio(-11375, 5072) * p - ratio(4817, 1268) * q + ratio(945, 1268) * eta,
            p.clone(),
        ]
    };

    // Construct an exact known solution through BE followed by Radau IIA.
    // Their endpoint maps are (I − dA)⁻¹ and (I + dA/3)(I − 2dA/3 + d²A²/6)⁻¹.
    let middle = [Q::ZERO, Q::ZERO, Q::ONE];
    let tangent = rate(&middle);
    let curvature = rate(&tangent);
    let join: [Q; 3] =
        from_fn(|i| &middle[i] - ratio(1, 6) * &tangent[i] + ratio(1, 96) * &curvature[i]);
    let join_rate = rate(&join);
    let start: [Q; 3] = from_fn(|i| &join[i] - ratio(1, 8) * &join_rate[i]);
    let end: [Q; 3] = from_fn(|i| &middle[i] + ratio(1, 12) * &tangent[i]);
    let stage = |values: &[Q; 3]| {
        let zero = || rows(order, |_, _, _, _| Q::ZERO);
        let mut state = ExactStage {
            velocity: SplitVelocity {
                rational: zero(),
                inverse_root_two: zero(),
            },
            height: Default::default(),
            height_inverse_root_two: Default::default(),
        };
        for (row, value) in values[..2].iter().enumerate() {
            state.velocity.rational[0].poloidal[row][0] = value.clone();
            state.velocity.inverse_root_two[0].poloidal[row][1] = -value;
        }
        state.height[0][0] = values[2].clone();
        state.height_inverse_root_two[0][1] = -&values[2];
        state
    };

    let mut reset = op.rest(0.0).unwrap();
    let be = advance(&mut reset, 0.125, Method::BackwardEuler, [ZERO_LOAD; 2]);
    let radau = advance(&mut reset, 0.25, Method::RadauIIA, [ZERO_LOAD; 2]);
    let carried = homogeneous_endpoint(&galerkin, &stage(&start), &be).unwrap();
    assert_eq!(carried, stage(&join));
    assert_eq!(
        homogeneous_endpoint(&galerkin, &carried, &radau).unwrap(),
        stage(&end)
    );
    assert_ne!(join[2], Q::ZERO);
    let mut erased = carried;
    erased.height = Default::default();
    erased.height_inverse_root_two = Default::default();
    let erased = homogeneous_endpoint(&galerkin, &erased, &radau).unwrap();
    assert_ne!(erased.velocity, stage(&end).velocity);
}

#[test]
fn a_transverse_impulse_can_have_energy_with_zero_elevation() {
    let op = Operator::new(Parameters::new(DEFAULT).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut wind = ZERO_LOAD;
    wind[0].shear[1][0] = 0.125;
    let mut stronger = wind;
    stronger[0].shear[1][0] = 0.1875;
    // For chi = r on this wave, V/M = (1/8)(4/3)/(1/3) = 1/2.
    let d = ratio(1, 16);
    let be = (Q::ONE + &d * ratio(1, 2)).recip();
    let radau = (Q::ONE - &d * ratio(1, 6)) / (Q::ONE + &d * ratio(1, 3) + d.pow(2) * ratio(1, 24));
    for initial_height in [0.0, 0.125] {
        let mut initial = ZERO_FIELD;
        initial[0].transverse[0][0] = 0.25;
        initial[0].height[0] = initial_height;
        let mut reset = op.state(initial, 0.0).unwrap();
        let first = advance(&mut reset, DURATION, Method::RadauIIA, [ZERO_LOAD, wind]);
        let following = [
            Box::new(advance(
                &mut reset,
                DURATION,
                Method::BackwardEuler,
                [wind, stronger],
            )),
            Box::new(advance(
                &mut reset,
                DURATION,
                Method::RadauIIA,
                [stronger, wind],
            )),
        ];
        let rule = time_rule(&first);
        let (_, kick) = WindImpulseCell::measure(&first, &rule, false).unwrap();
        let start_energy = kick.self_energy.clone();
        let wake = WindImpulseWake::measure(kick, &following).unwrap();
        assert!(
            wake.endpoints
                .iter()
                .all(|point| point.origin_elevation == ExactMean::default())
        );
        assert_eq!(
            start_energy.outward_words()[0] > BigInt::ZERO,
            initial_height != 0.0
        );
        assert_eq!(wake.endpoints[0].mechanical_energy, start_energy);
        assert_eq!(
            wake.endpoints[1].mechanical_energy,
            start_energy.clone().scaled(&be.pow(2))
        );
        assert_eq!(
            wake.endpoints[2].mechanical_energy,
            start_energy.scaled(&(be.clone() * &radau).pow(2))
        );

        let (_, kick) = WindImpulseCell::measure(&first, &rule, false).unwrap();
        let terminal = WindImpulseWake::measure(kick, &[]).unwrap();
        assert_eq!(terminal.endpoints.len(), 1);
        assert_eq!(terminal.endpoints[0].time, DURATION.to_bits());
        assert_eq!(
            terminal.endpoints[0].mechanical_energy,
            wake.endpoints[0].mechanical_energy
        );
    }
}

#[test]
fn the_second_join_checks_operator_clock_state_and_wind() {
    let parameters = Parameters::new(DEFAULT).unwrap();
    let op = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let other = Operator::new(parameters, op.order()).unwrap();
    let mut nominal = op.rest(0.0).unwrap();
    let first = ramp_cell(&mut nominal, 0);
    let rule = time_rule(&first);

    for cause in [
        ReceiptJoinError::Operator,
        ReceiptJoinError::Time,
        ReceiptJoinError::Source,
        ReceiptJoinError::Wind,
    ] {
        let mut control = op.state(*first.endpoint(), DURATION).unwrap();
        let second = ramp_cell(&mut control, 1);
        let mut operator = &op;
        let mut source = *second.endpoint();
        let mut start = control.time();
        let mut wind = *second.end_load();
        match cause {
            ReceiptJoinError::Operator => operator = &other,
            ReceiptJoinError::Time => start += DURATION,
            ReceiptJoinError::Source => source[0].height[0] += 1.0 / 64.0,
            ReceiptJoinError::Wind => wind[0].shear[0][0] += 1.0 / 64.0,
        }
        let mut state = operator.state(source, start).unwrap();
        let third = advance(
            &mut state,
            DURATION,
            Method::RadauIIA,
            [wind, traction_at(3)],
        );
        let (_, kick) = WindImpulseCell::measure(&first, &rule, false).unwrap();
        assert!(matches!(
            WindImpulseWake::measure(kick, &[Box::new(second), Box::new(third)]),
            Err(WakeError::Join { elapsed_cells: 2, cause: actual }) if actual == cause
        ));
    }
}

fn value(exact: &ExactMean) -> f64 {
    word_value(&exact.outward_words()[0])
}

fn velocity_increment(increment: &SplitVelocity) -> Coefficients {
    let mut field = ZERO_FIELD;
    for (mode, target) in field.iter_mut().enumerate() {
        let rational = &increment.rational[mode];
        let radical = &increment.inverse_root_two[mode];
        for (target, a, b) in [
            (&mut target.poloidal, &rational.poloidal, &radical.poloidal),
            (
                &mut target.transverse,
                &rational.transverse,
                &radical.transverse,
            ),
        ] {
            for ((slot, a), b) in target
                .iter_mut()
                .flatten()
                .zip(a.iter().flatten())
                .zip(b.iter().flatten())
            {
                *slot = value(&ExactMean::from_parts([a.clone(), b * ratio(1, 2)]));
            }
        }
    }
    field
}

fn add_field(target: &mut Coefficients, source: &Coefficients, factor: f64) {
    for (target, source) in target.iter_mut().zip(source) {
        for (a, b) in target
            .poloidal
            .iter_mut()
            .chain(&mut target.transverse)
            .chain([&mut target.height])
            .flatten()
            .zip(
                source
                    .poloidal
                    .iter()
                    .chain(&source.transverse)
                    .chain([&source.height])
                    .flatten(),
            )
        {
            *a += factor * b;
        }
    }
}

fn origin(field: &Coefficients) -> f64 {
    SQRT_2 * field.iter().map(|mode| mode.height[0]).sum::<f64>()
}

#[test]
fn quarter_second_arms_match_forced_replays_through_the_full_ramp() {
    let parameters = Parameters::new(DEFAULT).unwrap();
    let fine = Operator::new(parameters, VerticalOrder::new(4, 3).unwrap()).unwrap();
    let coarse = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    for (target, sign) in [(&coarse, -1.0), (&fine, 1.0)] {
        let mut before = fine.rest(0.0).unwrap();
        let previous = (0..JOIN_CELL)
            .map(|index| ramp_cell(&mut before, index))
            .last()
            .unwrap();
        let (mut reset, _) = before.transfer(target, &previous).unwrap();
        let first = ramp_cell(&mut reset, JOIN_CELL);
        let following: Vec<_> = (JOIN_CELL + 1..CELLS)
            .map(|index| Box::new(ramp_cell(&mut reset, index)))
            .collect();
        let (_, kick) = WindImpulseCell::measure(&first, &time_rule(&first), false).unwrap();
        let mut perturbed_source = *first.endpoint();
        add_field(
            &mut perturbed_source,
            &velocity_increment(&kick.increment),
            1.0,
        );
        let wake = WindImpulseWake::measure(kick, &following).unwrap();
        assert_eq!(wake.endpoints.len(), 4);
        assert_eq!(wake.endpoints[0].time, 0.3125_f64.to_bits());
        assert_eq!(wake.endpoints[0].origin_elevation, ExactMean::default());
        assert!(sign * value(&wake.endpoints[1].origin_elevation) > 1e-9);
        let terminal = wake.endpoints.last().unwrap();
        assert_eq!(terminal.time, 0.5_f64.to_bits());
        assert!(value(&terminal.origin_elevation) > 1e-9);

        // Use the public forced numerical solver and its separate physical energy
        // integration to compare both states on the same affine wind schedule.
        let mut carried = target.state(perturbed_source, 0.3125).unwrap();
        let mut erased = perturbed_source;
        for (elapsed, (control, pair)) in
            following.iter().zip(wake.endpoints.windows(2)).enumerate()
        {
            let [previous, reported] = [&pair[0], &pair[1]];
            assert_eq!(reported.time, control.stage_times()[1].to_bits());
            let index = JOIN_CELL + 1 + elapsed;
            let evolved = ramp_cell(&mut carried, index);
            let mut difference = *evolved.endpoint();
            add_field(&mut difference, control.endpoint(), -1.0);
            let height = origin(&difference);
            assert!((height - value(&reported.origin_elevation)).abs() < 2e-16);
            let energy = target.energy(&difference).unwrap().total();
            assert!((energy - value(&reported.mechanical_energy)).abs() < energy * 2e-8);
            assert!(
                previous.mechanical_energy.outward_words()[0]
                    > reported.mechanical_energy.outward_words()[1]
            );

            // Erase only the carried perturbation height before each step.
            for (carried, nominal) in erased.iter_mut().zip(control.source()) {
                carried.height = nominal.height;
            }
            let mut erased_state = target.state(erased, control.start()).unwrap();
            erased = *ramp_cell(&mut erased_state, index).endpoint();
            if elapsed >= 1 {
                assert!((origin(&erased) - origin(evolved.endpoint())).abs() > 1e-9);
            }
        }
    }
}

#[test]
fn the_opt_in_report_contains_every_remaining_endpoint() {
    let output = |args: &[&str]| {
        let options = parse(args.iter().copied().map(OsString::from))
            .unwrap()
            .unwrap();
        let mut bytes = Vec::new();
        run(options).unwrap().write(&mut bytes).unwrap();
        String::from_utf8(bytes).unwrap()
    };
    let base = output(&["--vertical", "hold"]);
    let full = output(&["--vertical", "hold", "--moving-graph-wind-impulse-wake"]);
    let suffix = full.strip_prefix(&base).unwrap();
    assert!(suffix.starts_with("\nMoving-graph wind impulse wake\n"));
    let mut rows = suffix
        .lines()
        .filter(|line| line.as_bytes().first().is_some_and(u8::is_ascii_digit));
    for boundary in 1..CELLS {
        let source = (boundary + 1) as f64 * DURATION;
        for arm in ["candidate", "control"] {
            for elapsed in 0..CELLS - boundary {
                let line = rows.next().unwrap();
                let columns: Vec<_> = line.split(',').collect();
                assert_eq!(columns[0].parse::<usize>().unwrap(), boundary);
                assert_eq!(columns[1], arm);
                assert_eq!(columns[2].parse::<f64>().unwrap(), source);
                assert_eq!(columns[3].parse::<usize>().unwrap(), elapsed);
                assert_eq!(
                    columns[4].parse::<f64>().unwrap(),
                    source + elapsed as f64 * DURATION
                );
                assert_eq!(columns[5..8], ["radau-iia", "2", "1"]);
            }
        }
    }
    assert_eq!(rows.next(), None);
}
