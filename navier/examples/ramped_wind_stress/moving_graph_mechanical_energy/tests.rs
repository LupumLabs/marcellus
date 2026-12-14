use super::*;
use crate::handoff_scan::MatchedTrials;
use crate::moving_graph_kinematics::height_phases;
use crate::moving_graph_kinetic_energy::quadrature::{
    nonunit_receipt, point, quadrature, receipt_rates, word_value,
};
use crate::moving_graph_kinetic_energy::tests::{DEFAULT, SCALED, measure_fixture};
use crate::{DURATION, JOIN_CELL, parse, run};
use navier::free_surface::response::{
    Coefficients, MODES, Method, ModeCoefficients, Operator, Receipt, Traction, WAVES,
};
use std::f64::consts::{SQRT_2, TAU};

const REST: Coefficients = [ModeCoefficients::ZERO; MODES];
const NO_LOAD: Loads = [Traction::ZERO; MODES];

#[test]
fn cubic_area_rate_and_variational_curvature_close_while_the_stress_proxy_does_not() {
    let mut values = REST;
    values[0].height[0] = 0.125;
    values[1].height[0] = 0.125;
    let mut rates = REST;
    rates[0].height[0] = 0.125;
    let height = Spectrum::from_phases(&height_phases(&values));
    let e = Spectrum::from_phases(&height_phases(&rates));
    let slopes: [Spectrum; 2] = from_fn(|axis| height.clone().derivative(axis, &Q::ONE));
    let gradient_rate = from_fn(|axis| e.clone().derivative(axis, &Q::ONE));
    let geometry = SurfaceGeometry::new(&slopes, &Q::ONE);
    let curvature = geometry.curvature();
    let area_rate = geometry
        .potential
        .slope_factor
        .mean_product(&dot(&slopes, &gradient_rate));
    let curvature_rate = curvature.mean_product(&e);
    assert_eq!(area_rate, curvature_rate.clone().scaled(&-Q::ONE));

    // A quadratic Taylor normalization of ((1 + q) L - Hs) does not
    // differentiate the cubic area potential on this two-direction graph.
    let q = dot(&slopes, &slopes);
    let mut one_plus_q = Spectrum::one();
    one_plus_q.add(q.clone());
    let mut inverse_cube = Spectrum::one().subtract(q.clone().scaled(&ratio(3, 2)));
    inverse_cube.add(q.product(&q).scaled(&ratio(15, 8)));
    let naive = one_plus_q
        .product(&geometry.laplacian)
        .subtract(geometry.slope_hessian)
        .product(&inverse_cube);
    let imbalance: ExactMean = [naive.mean_product(&e), curvature_rate.scaled(&-Q::ONE)]
        .into_iter()
        .sum();
    assert_eq!(imbalance.parts(), &[ratio(-1395, 67_108_864), Q::ZERO]);
}

#[test]
fn opposite_cartesian_loads_reverse_signed_wind_work_and_shift_traction_defect() {
    let mut values = REST;
    values[0].poloidal[0][0] = 0.125;
    values[0].transverse[0][0] = 0.5;
    let kinetic = measure_fixture(DEFAULT, &values, &REST);
    let parameters = Parameters::new(DEFAULT).unwrap();
    let mut load = NO_LOAD;
    load[0] = Traction {
        normal: [0.5, 0.0],
        shear: [[0.0, -0.125], [0.25, 0.0]],
    };
    let opposite = load.map(|traction| Traction {
        normal: traction.normal.map(|phase| -phase),
        shear: traction.shear.map(|axis| axis.map(|phase| -phase)),
    });
    let forward = measure(parameters, &load, &kinetic).unwrap();
    let reverse = measure(parameters, &opposite, &kinetic).unwrap();
    // The three independent Cartesian pairings are 1/16, 1/32 and 1/8.
    let wind_word = BigInt::from(7) << (FRACTIONAL_BITS - 5);
    assert_eq!(forward[6], [wind_word.clone(), wind_word.clone()]);
    assert_eq!(reverse[6], [-&wind_word, -&wind_word]);
    assert!(forward[7][1] < BigInt::ZERO);
    assert!(reverse[7][0] > BigInt::ZERO);
    for (p, n) in forward[7].iter().zip(&reverse[7]) {
        assert_eq!(n - p, &wind_word << 1_u32);
    }
    assert_eq!(&forward[..6], &reverse[..6]);
    assert_eq!(&forward[8..], &reverse[8..]);
}

fn real_dot<const N: usize>(a: [f64; N], b: [f64; N]) -> f64 {
    a.into_iter().zip(b).map(|(x, y)| x * y).sum()
}

#[derive(Default)]
struct SurfaceMeans {
    gravity_energy: f64,
    capillary_energy: f64,
    gravity_rate: f64,
    capillary_rate: f64,
    wind: f64,
    traction_defect: f64,
    kinematic: f64,
    largest_squared_slope: f64,
}

fn surface_quadrature(
    parameters: [f64; 6],
    values: &Coefficients,
    rates: &Coefficients,
    loads: &Loads,
) -> SurfaceMeans {
    const TURNS: i32 = 80;
    let [h, rho, mu, g, gamma, k0] = parameters;
    let weight = 1.0 / f64::from(TURNS * TURNS);
    let mut means = SurfaceMeans::default();
    for x in 0..TURNS {
        for y in 0..TURNS {
            let phases = WAVES.map(|[kx, ky]| {
                let (s, c) = (TAU * f64::from(kx * x + ky * y) / f64::from(TURNS)).sin_cos();
                [SQRT_2 * c, SQRT_2 * s]
            });
            let mut eta = 0.0;
            let mut eta_t = 0.0;
            let mut slope = [0.0; 2];
            let mut slope_t = [0.0; 2];
            let mut hessian = [[0.0; 2]; 2];
            let mut tau = [0.0; 3];
            for (mode, phase) in phases.into_iter().enumerate() {
                let wave = WAVES[mode].map(|n| f64::from(n) * k0);
                let derivative = [-phase[1], phase[0]];
                let eta_mode = real_dot(values[mode].height, phase);
                eta += eta_mode;
                eta_t += real_dot(rates[mode].height, phase);
                for (axis, k) in wave.into_iter().enumerate() {
                    slope[axis] += k * real_dot(values[mode].height, derivative);
                    slope_t[axis] += k * real_dot(rates[mode].height, derivative);
                    for (j, k_j) in wave.into_iter().enumerate() {
                        hessian[axis][j] -= k * k_j * eta_mode;
                    }
                }
                let load = loads[mode];
                for (component, load) in
                    tau.iter_mut()
                        .zip([load.shear[0], load.shear[1], load.normal])
                {
                    *component += real_dot(load, phase);
                }
            }
            let q = real_dot(slope, slope);
            let area = (1.0 + q).sqrt();
            let curvature = (hessian[0][0] + hessian[1][1]) / area
                - real_dot(slope, hessian.map(|row| real_dot(row, slope))) / area.powi(3);
            let restoring = rho * g * eta - gamma * curvature;
            let normal = [-slope[0], -slope[1], 1.0];
            let top = point(parameters, values, rates, phases, (h + eta) / h);
            let traction_defect = from_fn(|i| {
                let stress = from_fn(|j| mu * (top.gradient[i][j] + top.gradient[j][i]));
                real_dot(stress, normal) + (restoring - top.pressure) * normal[i] - area * tau[i]
            });
            means.gravity_energy += weight * rho * g * eta * eta / 2.0;
            means.capillary_energy += weight * gamma * q / (area + 1.0);
            means.gravity_rate += weight * rho * g * eta * eta_t;
            means.capillary_rate += weight * gamma * real_dot(slope, slope_t) / area;
            means.wind += weight * area * real_dot(tau, top.velocity);
            means.traction_defect += weight * real_dot(top.velocity, traction_defect);
            means.kinematic += weight * restoring * (eta_t - real_dot(top.velocity, normal));
            means.largest_squared_slope = means.largest_squared_slope.max(q);
        }
    }
    means
}

fn reference(receipt: &Receipt<'_>, duration: f64) -> [f64; METRICS.len()] {
    let surface = surface_quadrature(
        receipt.operator().parameters().values(),
        receipt.endpoint(),
        &receipt_rates(receipt, duration),
        receipt.end_load(),
    );
    let [
        energy,
        rate,
        dissipation,
        _,
        _,
        linear,
        advection,
        kinetic_slip,
    ] = quadrature(receipt, duration);
    [
        surface.gravity_energy,
        surface.capillary_energy,
        energy + surface.gravity_energy + surface.capillary_energy,
        surface.gravity_rate,
        surface.capillary_rate,
        rate + surface.gravity_rate + surface.capillary_rate,
        surface.wind,
        surface.traction_defect,
        surface.kinematic,
        dissipation,
        linear,
        advection,
        kinetic_slip,
    ]
}

fn contains([lower, upper]: &[BigInt; 2], value: f64, tolerance: f64) -> bool {
    word_value(lower) - tolerance <= value && value <= word_value(upper) + tolerance
}

fn check_quadrature(words: &EnergyWords, expected: [f64; METRICS.len()]) {
    for ((words, value), (metric, _)) in words.iter().zip(expected).zip(METRICS) {
        let allowance = 2e-18 + 1e-13 * value.abs();
        assert!(
            contains(words, value, allowance),
            "{metric}: [{:.15e}, {:.15e}] versus quadrature {value:.15e}",
            word_value(&words[0]),
            word_value(&words[1]),
        );
    }
}

#[test]
fn taylor_words_enclose_physical_surface_means_at_large_squared_slopes() {
    let parameters = [3.0, 1.5, 0.5, 1.25, 0.25, 4.0];
    let mut values = REST;
    values[0].height = [0.25, -0.125];
    values[1].height = [0.25, 0.125];
    values[0].poloidal[0] = [0.125, -0.0625];
    values[1].transverse[0] = [-0.03125, 0.0625];
    let mut rates = REST;
    for (rate, value) in rates.iter_mut().zip(values) {
        rate.height = value.height.map(|x| -x / 2.0);
    }
    let mut loads = NO_LOAD;
    loads[0].normal = [0.5, 0.25];
    loads[1].shear = [[0.25, -0.125], [0.125, -0.0625]];
    let kinetic = measure_fixture(parameters, &values, &rates);
    let words = measure(Parameters::new(parameters).unwrap(), &loads, &kinetic).unwrap();
    let physical = surface_quadrature(parameters, &values, &rates, &loads);
    assert!(physical.largest_squared_slope > 4.0);
    assert!(physical.capillary_rate < 0.0);
    for (metric, expected) in [
        (1, physical.capillary_energy),
        (4, physical.capillary_rate),
        (6, physical.wind),
        (7, physical.traction_defect),
        (8, physical.kinematic),
    ] {
        assert!(word_value(&words[metric][0]) < expected);
        assert!(expected < word_value(&words[metric][1]));
    }
}

#[test]
fn committed_nonunit_be_and_radau_use_original_duration_for_mechanical_power() {
    let operator = Operator::new(
        Parameters::new(SCALED).unwrap(),
        VerticalOrder::new(4, 3).unwrap(),
    )
    .unwrap();
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let receipt = nonunit_receipt(&operator, method);
        let endpoint = MeasuredKineticEndpoint::measure(&receipt).unwrap();
        let (parameters, load) = endpoint.parameters_and_end_load();
        let words = measure(parameters, load, endpoint.kinetic()).unwrap();
        let rounded_duration = receipt.stage_times()[method.stages() - 1] - receipt.start();
        assert_ne!(rounded_duration, receipt.duration());
        check_quadrature(&words, reference(&receipt, receipt.duration()));
        let wrong = reference(&receipt, rounded_duration);
        for channel in [3, 4, 5, 7, 8] {
            assert!(
                !contains(&words[channel], wrong[channel], 2e-18),
                "{method:?} {} unexpectedly encloses the rounded-clock result",
                METRICS[channel].0,
            );
        }
    }
}

#[test]
fn reported_b4_coarsen_arms_match_independent_physical_graph_and_volume_quadrature() {
    let options = parse(
        [
            "--vertical",
            "coarsen",
            "--moving-graph-mechanical-energy",
            "--moving-graph-kinetic-energy",
        ]
        .map(Into::into),
    )
    .unwrap()
    .unwrap();
    let mut table = Vec::new();
    run(options).unwrap().write(&mut table).unwrap();
    let result = std::str::from_utf8(&table).unwrap();
    let (prefix, report) = result
        .split_once("\nMatched moving-graph mechanical energy\n")
        .unwrap();
    assert!(prefix.contains("\nMatched moving-graph kinetic energy\n"));
    let mut rows = report
        .lines()
        .skip_while(|line| !line.starts_with("boundary,"));
    let header = rows.next().unwrap();
    let metric_names = METRICS
        .map(|(metric, unit)| format!(",{metric}_lower_q96_{unit},{metric}_upper_q96_{unit}"));
    assert_eq!(header, format!("{SITE_HEADER}{}", metric_names.concat()));
    let rows: Vec<_> = rows.map(|row| row.split(',').collect::<Vec<_>>()).collect();
    assert_eq!(rows.len(), 14);
    for (i, row) in rows.iter().enumerate() {
        let boundary = i / 2 + 1;
        assert_eq!(row.len(), 7 + 2 * METRICS.len());
        assert_eq!(row[0].parse::<usize>().unwrap(), boundary);
        assert_eq!(row[1].parse::<f64>().unwrap(), boundary as f64 * DURATION);
        assert_eq!(
            row[2].parse::<f64>().unwrap(),
            (boundary + 1) as f64 * DURATION
        );
        assert_eq!(row[3].parse::<f64>().unwrap(), DURATION);
        assert_eq!(&row[4..7], &["radau-iia", ARMS[i % 2], "proved"]);
    }
    let parameters = Parameters::new(DEFAULT).unwrap();
    let coarse = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let fine = Operator::new(parameters, VerticalOrder::new(4, 3).unwrap()).unwrap();
    let trials = MatchedTrials::new(&fine, &coarse, JOIN_CELL, None).unwrap();
    let [candidate, control] = trials.successors();
    for (arm, receipt) in [candidate, control].into_iter().enumerate() {
        let row = &rows[2 * (JOIN_CELL - 1) + arm];
        let words: EnergyWords =
            from_fn(|i| [row[7 + 2 * i], row[8 + 2 * i]].map(|word| word.parse().unwrap()));
        let physical = reference(receipt, receipt.duration());
        check_quadrature(&words, physical);
        assert!(
            (physical[5] + physical[9]
                - physical[6..9].iter().sum::<f64>()
                - physical[10..13].iter().sum::<f64>())
            .abs()
                < 1e-16
        );
        if arm == 0 {
            assert!(words[7][1] < BigInt::ZERO);
            assert!(words[10][0] > BigInt::ZERO);
        } else {
            assert!(words[7][0] > BigInt::ZERO);
            assert!(words[10][1] < BigInt::ZERO);
        }
    }
}
