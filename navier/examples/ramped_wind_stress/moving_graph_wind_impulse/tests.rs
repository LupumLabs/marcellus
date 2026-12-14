use super::*;
use crate::handoff_scan::MatchedTrials;
use crate::moving_graph_kinematics::{clearance, graph_depth_powers, height_phases};
use crate::moving_graph_kinetic_energy::quadrature::{nonunit_receipt, point, word_value};
use crate::moving_graph_kinetic_energy::tests::{DEFAULT, SCALED};
use crate::moving_graph_mechanical_energy::AreaPotential;
use crate::moving_graph_stress::dot;
use crate::projected_convection::exact_velocity;
use crate::{JOIN_CELL, Options, Vertical, WORK, parse, run};
use navier::free_surface::response::{
    Budget, Coefficients, Limits, Loads, ModeCoefficients, Operator, Parameters, Traction, WAVES,
};
use std::f64::consts::{SQRT_2, TAU};
use std::ffi::OsString;

const ZERO_FIELD: Coefficients = [ModeCoefficients::ZERO; MODES];
const ZERO_LOAD: Loads = [Traction::ZERO; MODES];

fn measure(receipt: &Receipt<'_>) -> WindImpulseCell {
    let (_, degree) = degrees(receipt.operator().order(), receipt.method().stages());
    WindImpulseCell::measure(receipt, &TimeRule::new(degree), false)
        .unwrap()
        .0
}

fn commit(
    op: &Operator,
    source: Coefficients,
    start: f64,
    duration: f64,
    method: Method,
    loads: [Loads; 2],
) -> Receipt<'_> {
    let mut state = op.state(source, start).unwrap();
    let cell = op
        .traction_cell(start, duration, loads[0], loads[1])
        .unwrap();
    let receipt = state
        .prepare(&cell, method, Limits::default(), &mut Budget::new(WORK))
        .unwrap()
        .commit();
    assert!(receipt.diagnostics().maximum_scaled_residual <= 1e-12);
    assert_eq!(receipt.endpoint(), state.values());
    receipt
}

#[test]
fn crossing_waves_force_a_lid_blind_transverse_test_and_a_poloidal_test() {
    let order = VerticalOrder::new(2, 2).unwrap();
    let parameters = Parameters::new(DEFAULT).unwrap();
    let projection = SurfaceProjection::new(order, &Galerkin::new(parameters, order));
    let a = Q::new(1.into(), 8.into());
    let b = Q::new(3.into(), 8.into());
    let mut elevation = ModePhases::default();
    elevation[1][0] = a.clone();
    let height = Spectrum::from_phases(&elevation);
    let slopes: [Spectrum; 2] = from_fn(|axis| height.clone().derivative(axis, &Q::ONE));
    let area = AreaPotential::new(&dot(&slopes, &slopes)).area_factor();
    let mut shear = ModePhases::default();
    shear[0][0] = b.clone();
    let wind = [
        Spectrum::default(),
        Spectrum::from_phases(&shear),
        Spectrum::default(),
    ];
    let (d, _) = degrees(order, 2);
    let graph = projection.sample(
        &wind.each_ref().map(|load| area.product(load)),
        &graph_depth_powers(&height, d),
    );
    let lid = projection.sample(&wind, &[Spectrum::one()]);
    // With phi_y = sqrt(2) cos(2y), chi_1(1+a phi_y) = a phi_y+a² phi_y².
    // The x mean of phi_x phi_diag is phi_y/sqrt(2). The A-weighted mean
    // of phi_y^3 is zero and that of phi_y² is the polynomial below.
    let mean = Q::ONE + a.pow(2) - a.pow(4) + Q::new(5.into(), 2.into()) * a.pow(6);
    let transverse = ExactMean::from_parts([Q::ZERO, &a * &b * mean / BigInt::from(2)]);
    let poloidal = transverse.clone().scaled(&Q::new(4.into(), 5.into()));
    assert_eq!(graph[2].transverse[1][0], transverse);
    assert_eq!(graph[2].poloidal[0][1], poloidal);
    assert_eq!(lid[2].transverse[1][0], ExactMean::default());
    assert_eq!(lid[2].poloidal[0][1], ExactMean::default());
    assert!(transverse.outward_words()[0] > BigInt::ZERO);
    assert!(poloidal.outward_words()[0] > BigInt::ZERO);
}

fn dense_values(receipt: &Receipt<'_>, theta: f64) -> Coefficients {
    let weights = match receipt.method() {
        Method::BackwardEuler => [1.0 - theta, 0.0, theta],
        Method::RadauIIA => [
            3.0 * (theta - 1.0 / 3.0) * (theta - 1.0),
            -4.5 * theta * (theta - 1.0),
            1.5 * theta * (theta - 1.0 / 3.0),
        ],
    };
    let vertices = [receipt.source(), &receipt.stages()[0], receipt.endpoint()];
    from_fn(|mode| {
        let value = |field: fn(&ModeCoefficients, usize, usize) -> f64, row, phase| {
            vertices
                .iter()
                .zip(weights)
                .map(|(state, a)| a * field(&state[mode], row, phase))
                .sum()
        };
        ModeCoefficients {
            poloidal: from_fn(|j| from_fn(|phase| value(|v, j, p| v.poloidal[j][p], j, phase))),
            transverse: from_fn(|j| from_fn(|phase| value(|v, j, p| v.transverse[j][p], j, phase))),
            height: from_fn(|phase| value(|v, _, p| v.height[p], 0, phase)),
        }
    })
}

fn corrected_coefficients(
    receipt: &Receipt<'_>,
    corrected: &CorrectedEndpoint,
) -> (Coefficients, Coefficients) {
    let q_to_f64 = |rational, inverse_root_two: Q| {
        let value = ExactMean::from_parts([rational, inverse_root_two / BigInt::from(2)]);
        word_value(&value.outward_words()[0])
    };
    let mut result = *receipt.endpoint();
    let mut increment = ZERO_FIELD;
    for mode in 0..MODES {
        let r = &corrected.velocity.rational[mode];
        let t = &corrected.velocity.inverse_root_two[mode];
        let updated = &mut result[mode];
        let delta = &mut increment[mode];
        for (target, delta, u, v) in [
            (
                &mut updated.poloidal,
                &mut delta.poloidal,
                &r.poloidal,
                &t.poloidal,
            ),
            (
                &mut updated.transverse,
                &mut delta.transverse,
                &r.transverse,
                &t.transverse,
            ),
        ] {
            for ((target, delta), (u, v)) in target.iter_mut().zip(delta).zip(u.iter().zip(v)) {
                for phase in 0..2 {
                    let value = q_to_f64(u[phase].clone(), v[phase].clone());
                    delta[phase] = value - target[phase];
                    target[phase] = value;
                }
            }
        }
        assert_eq!(
            result[mode].height.map(f64::to_bits),
            corrected.height[mode]
        );
    }
    (result, increment)
}

fn cartesian_dot<const N: usize>(a: [f64; N], b: [f64; N]) -> f64 {
    a.into_iter().zip(b).map(|(u, v)| u * v).sum()
}

fn direct_power(receipt: &Receipt<'_>, increment: &Coefficients, theta: f64) -> [f64; 5] {
    let physical = receipt.operator().parameters().values();
    let [h, _, _, _, _, k0] = physical;
    let path = dense_values(receipt, theta);
    let affine_wind: [[[f64; 2]; 3]; MODES] = from_fn(|mode| {
        let [a, b] = [receipt.start_load()[mode], receipt.end_load()[mode]];
        let ends = [
            [a.shear[0], a.shear[1], a.normal],
            [b.shear[0], b.shear[1], b.normal],
        ];
        from_fn(|axis| from_fn(|p| (1.0 - theta) * ends[0][axis][p] + theta * ends[1][axis][p]))
    });
    let mut result = [0.0; 5];
    const GRID: i32 = 40;
    for ix in 0..GRID {
        for iy in 0..GRID {
            let phases = WAVES.map(|[x, y]| {
                let (s, c) = (TAU * f64::from(ix * x + iy * y) / f64::from(GRID)).sin_cos();
                [SQRT_2 * c, SQRT_2 * s]
            });
            let mut elevation = 0.0;
            let mut slope = [0.0; 2];
            let mut wind = [0.0; 3];
            for (mode, phase) in phases.into_iter().enumerate() {
                elevation += cartesian_dot(path[mode].height, phase);
                let derivative = cartesian_dot(path[mode].height, [-phase[1], phase[0]]);
                for (axis, value) in slope.iter_mut().enumerate() {
                    *value += k0 * f64::from(WAVES[mode][axis]) * derivative;
                }
                for (axis, value) in wind.iter_mut().enumerate() {
                    *value += cartesian_dot(affine_wind[mode][axis], phase);
                }
            }
            let depth = 1.0 + elevation / h;
            let square = cartesian_dot(slope, slope);
            let area = (1.0 + square).sqrt();
            let cubic = 1.0 + square * (0.5 + square * (-0.125 + square / 16.0));
            let pair = |data, r| {
                cartesian_dot(wind, point(physical, data, &ZERO_FIELD, phases, r).velocity)
            };
            let graph = area * pair(&path, depth);
            let flat = pair(&path, 1.0);
            let endpoint = receipt.endpoint();
            let kick_work = cubic * pair(endpoint, depth) - pair(endpoint, 1.0);
            let kick_self = (cubic * pair(increment, depth) - pair(increment, 1.0)) / 2.0;
            for (total, value) in
                result
                    .iter_mut()
                    .zip([graph, flat, graph - flat, kick_work, kick_self])
            {
                *total += value;
            }
        }
    }
    result.map(|sum| sum / f64::from(GRID * GRID))
}

fn numerical_reference(
    receipt: &Receipt<'_>,
    corrected: &CorrectedEndpoint,
    duration: f64,
) -> [f64; 6] {
    const GAUSS: [(f64, f64); 4] = [
        (0.1834346424956498, 0.362683783378362),
        (0.525532409916329, 0.3137066458778873),
        (0.7966664774136267, 0.2223810344533745),
        (0.9602898564975363, 0.1012285362903763),
    ];
    let (after, delta) = corrected_coefficients(receipt, corrected);
    let mut integrated = [0.0; 5];
    for (node, weight) in GAUSS {
        for theta in [(1.0 - node) / 2.0, (1.0 + node) / 2.0] {
            for (total, value) in integrated
                .iter_mut()
                .zip(direct_power(receipt, &delta, theta))
            {
                *total += duration * (weight / 2.0) * value;
            }
        }
    }
    let [graph, flat, geometry, endpoint, own] = integrated;
    let kinetic = |coefficients| receipt.operator().energy(coefficients).unwrap().kinetic;
    let change = kinetic(&after) - kinetic(receipt.endpoint());
    [graph, flat, geometry, endpoint, own, change]
}

fn check_enclosures(row: &WindImpulseCell, reference: [f64; METRICS.len()]) {
    for (i, (([lower, upper], value), name)) in
        row.words.iter().zip(reference).zip(METRICS).enumerate()
    {
        assert!(lower <= upper);
        if i != 0 && i != 2 {
            assert!(upper - lower <= BigInt::from(1));
        }
        let allowance = 1e-16 + 8e-12 * value.abs();
        let [lower, upper] = [word_value(lower), word_value(upper)];
        assert!(
            (lower - allowance..=upper + allowance).contains(&value),
            "{name}: Q96 [{lower:.16e}, {upper:.16e}], quadrature {value:.16e}"
        );
    }
}

#[test]
fn flat_committed_cell_has_exactly_zero_geometric_kick() {
    let op = Operator::new(Parameters::new(DEFAULT).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut source = ZERO_FIELD;
    source[0].transverse[0][0] = 0.25;
    let mut wind = ZERO_LOAD;
    wind[0].shear[1][0] = 0.125;
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let receipt = commit(&op, source, 0.0, 0.25, method, [ZERO_LOAD, wind]);
        let report = measure(&receipt);
        assert_eq!(report.clearance, Clearance::Proved);
        assert_eq!(report.words[0], report.words[1]);
        assert!(report.words[0][0] > BigInt::ZERO);
        assert!(
            report.words[2..]
                .iter()
                .flatten()
                .all(|n| n == &BigInt::ZERO)
        );
        assert_eq!(
            report.corrected.velocity.rational,
            exact_velocity(receipt.endpoint(), op.order())
        );
        assert!(rows_iter(&report.corrected.velocity.inverse_root_two).all(|x| x == &Q::ZERO));
        assert_eq!(report.corrected.height, [[0; 2]; MODES]);
    }
}

#[test]
fn both_committed_methods_reverse_endpoint_wind_power_over_the_cell() {
    let op = Operator::new(Parameters::new(DEFAULT).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut source = ZERO_FIELD;
    source[0].transverse[0][0] = 0.5;
    source[1].height[0] = 0.125;
    let mut loads = [ZERO_LOAD; 2];
    for (load, shear) in loads.iter_mut().zip([0.25, -0.0625]) {
        load[0].shear[1][0] = shear;
        load[1].normal[0] = 0.1875;
    }
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let receipt = commit(&op, source, 0.0, 0.1875, method, loads);
        let report = measure(&receipt);
        assert!(report.words[0][0] > BigInt::ZERO);
        assert!(report.words[2][0] > BigInt::ZERO);
        let endpoint = direct_power(&receipt, &ZERO_FIELD, 1.0);
        assert!(endpoint[0] < 0.0 && endpoint[2] < 0.0);
        assert_eq!(report.clearance, Clearance::Proved);
    }
}

#[test]
fn original_duration_and_whole_cell_bed_clearance_follow_the_receipt() {
    let scaled = Operator::new(
        Parameters::new(SCALED).unwrap(),
        VerticalOrder::new(4, 3).unwrap(),
    )
    .unwrap();
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let receipt = nonunit_receipt(&scaled, method);
        let row = measure(&receipt);
        let end = receipt.stage_times()[method.stages() - 1];
        let rounded = end - receipt.start();
        assert_ne!(rounded, receipt.duration());
        assert_eq!(row.corrected.time, end.to_bits());
        assert_eq!(row.start, receipt.start().to_bits());
        assert_eq!(row.duration, receipt.duration().to_bits());
        let expected = numerical_reference(&receipt, &row.corrected, receipt.duration());
        check_enclosures(&row, expected);
        let wrong = expected[1] * rounded / receipt.duration();
        assert!((wrong - word_value(&row.words[1][0])).abs() > 1e-14);
    }

    let op = Operator::new(Parameters::new(DEFAULT).unwrap(), VerticalOrder::STARTING).unwrap();
    let mut source = ZERO_FIELD;
    source[0].height[0] = 0.75;
    source[0].poloidal[0][0] = -1.25;
    let mut wind = ZERO_LOAD;
    let mat = op.matrices(0).unwrap();
    let f0 = mat.strain()[0][0] * (-1.25) + mat.restoring() * 0.125;
    let f1 = mat.strain()[1][0] * (-1.25);
    wind[0].normal[0] = f0 - 2.0 * f1;
    wind[0].shear[0][1] = -f1;
    let receipt = commit(&op, source, 0.0, 0.5, Method::BackwardEuler, [wind; 2]);
    assert_eq!(
        clearance(&Q::ONE, &height_phases(receipt.endpoint())),
        Clearance::Proved
    );
    assert_eq!(measure(&receipt).clearance, Clearance::Unresolved);
}

#[test]
fn opt_in_scan_and_both_coarsen_arms_match_independent_physical_work() {
    let options =
        parse(["--vertical", "coarsen", "--moving-graph-wind-impulse"].map(OsString::from))
            .unwrap()
            .unwrap();
    assert!(options.moving_graph_wind_impulse);
    assert_eq!(options.vertical, Vertical::Coarsen);
    let base = run(Options {
        moving_graph_wind_impulse: false,
        ..options
    })
    .unwrap();
    assert!(base.moving_graph_wind_impulse.is_none());
    let full = run(options).unwrap();
    let mut prefix = Vec::new();
    let mut extended = Vec::new();
    base.write(&mut prefix).unwrap();
    full.write(&mut extended).unwrap();
    assert!(extended.starts_with(&prefix));
    let new = std::str::from_utf8(&extended[prefix.len()..]).unwrap();
    assert!(new.contains("Matched moving-graph wind impulse"));
    assert!(new.contains("geometry_work_lower_q96_J_m-2"));
    let csv: Vec<_> = new
        .lines()
        .filter(|line| line.as_bytes().first().is_some_and(u8::is_ascii_digit))
        .collect();
    assert_eq!(csv.len(), 2 * (CELLS - 1));
    let report = full.moving_graph_wind_impulse.unwrap();
    for ((boundary, arms), expected) in report.rows.iter().zip(1..CELLS) {
        assert_eq!(*boundary, expected);
        assert!(arms.iter().all(|row| row.clearance == Clearance::Proved));
    }

    let parameters = Parameters::new(DEFAULT).unwrap();
    let coarse = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let fine = Operator::new(parameters, VerticalOrder::new(4, 3).unwrap()).unwrap();
    let trials = MatchedTrials::new(&fine, &coarse, JOIN_CELL, None).unwrap();
    let (boundary, rows) = &report.rows[JOIN_CELL - 1];
    assert_eq!(*boundary, JOIN_CELL);
    assert!(rows[1].words[0][0] > rows[0].words[0][1]);
    for (row, receipt) in rows.iter().zip(trials.successors()) {
        check_enclosures(
            row,
            numerical_reference(receipt, &row.corrected, receipt.duration()),
        );
        assert!(row.words[2][1] < BigInt::ZERO);
        assert!(row.words[4][0] > BigInt::ZERO);
        assert!(row.words[5][1] < BigInt::ZERO);
    }
}
