use super::tests::{DEFAULT, SCALED};
use super::*;
use crate::handoff_scan::MatchedTrials;
use crate::{DURATION, JOIN_CELL, WORK};
use navier::free_surface::response::{
    Budget, Coefficients, Limits, MODES, ModeCoefficients, Operator, Parameters, Traction, WAVES,
};
use std::f64::consts::{SQRT_2, TAU};

fn dot<const N: usize>(a: [f64; N], b: [f64; N]) -> f64 {
    a.into_iter().zip(b).map(|(a, b)| a * b).sum()
}

pub(crate) fn receipt_rates(receipt: &Receipt<'_>, duration: f64) -> Coefficients {
    let [source, first, end] = [receipt.source(), &receipt.stages()[0], receipt.endpoint()];
    let derivative = |[a, b, c]: [f64; 3]| {
        let numerator = match receipt.method() {
            Method::BackwardEuler => c - a,
            Method::RadauIIA => 2.0 * (a - b) + 2.5 * (c - b),
        };
        numerator / duration
    };
    from_fn(|mode| {
        let vertices = [source[mode], first[mode], end[mode]];
        ModeCoefficients {
            height: from_fn(|phase| derivative(vertices.map(|v| v.height[phase]))),
            poloidal: from_fn(|index| {
                from_fn(|phase| derivative(vertices.map(|v| v.poloidal[index][phase])))
            }),
            transverse: from_fn(|index| {
                from_fn(|phase| derivative(vertices.map(|v| v.transverse[index][phase])))
            }),
        }
    })
}

// Reconstruct the analytic jets directly from these 4/3 shapes and the
// original receipt coordinates.
const BETA: [[f64; 6]; 4] = [
    [0.0, 0.0, 1.0, 0.0, 0.0, 0.0],
    [0.0, 0.0, -1.0, 1.0, 0.0, 0.0],
    [0.0, 0.0, 0.5, -1.0, 0.5, 0.0],
    [0.0, 0.0, -0.5, 2.0, -2.5, 1.0],
];
const CHI: [[f64; 4]; 3] = [
    [0.0, 1.0, 0.0, 0.0],
    [0.0, -1.0, 1.0, 0.0],
    [0.0, 1.0, -3.0, 2.0],
];

fn jet<const N: usize, const DEG: usize>(
    shapes: &[[f64; DEG]],
    coordinates: &[[f64; 2]],
    r: f64,
) -> [[f64; 2]; N] {
    from_fn(|derivative| {
        let mut result = [0.0; 2];
        for (shape, amplitude) in shapes.iter().zip(coordinates) {
            let factor = (derivative..DEG).rev().fold(0.0, |sum, power| {
                let derivative_scale = (0..derivative).fold(1.0, |p, j| p * (power - j) as f64);
                sum * r + derivative_scale * shape[power]
            });
            for phase in 0..2 {
                result[phase] += amplitude[phase] * factor;
            }
        }
        result
    })
}

#[derive(Default)]
pub(crate) struct Point {
    pub(crate) velocity: [f64; 3],
    velocity_rate: [f64; 3],
    pub(crate) gradient: [[f64; 3]; 3],
    laplacian: [f64; 3],
    pub(crate) pressure: f64,
    pressure_gradient: [f64; 3],
}

pub(crate) fn point(
    [h, rho, mu, _, _, k0]: [f64; 6],
    values: &Coefficients,
    rates: &Coefficients,
    phases: [[f64; 2]; MODES],
    r: f64,
) -> Point {
    let mut point = Point::default();
    for mode in 0..MODES {
        let k = WAVES[mode].map(|n| f64::from(n) * k0);
        let k2 = dot(k, k);
        let perp = [-k[1], k[0]];
        let phase = phases[mode];
        let derivative = [-phase[1], phase[0]];
        let w: [[f64; 2]; 5] = jet(&BETA, &values[mode].poloidal, r);
        let wt: [[f64; 2]; 3] = jet(&BETA, &rates[mode].poloidal, r);
        let transverse: [[f64; 2]; 3] = jet(&CHI, &values[mode].transverse, r);
        let [transverse_t] = jet(&CHI, &rates[mode].transverse, r);
        let pressure: [[f64; 2]; 2] = from_fn(|d| {
            from_fn(|phase| {
                (mu * (w[d + 3][phase] / (h * h) - k2 * w[d + 1][phase]) - rho * wt[d + 1][phase])
                    / (h * k2)
            })
        });
        point.pressure += dot(pressure[0], phase);
        point.pressure_gradient[2] += dot(pressure[1], phase) / h;
        point.velocity[2] += dot(w[0], phase);
        point.velocity_rate[2] += dot(wt[0], phase);
        point.gradient[2][2] += dot(w[1], phase) / h;
        point.laplacian[2] += dot(w[2], phase) / (h * h) - k2 * dot(w[0], phase);
        for i in 0..2 {
            let along = k[i] / (h * k2);
            let u =
                |d: usize| along * dot(w[d + 1], derivative) + perp[i] * dot(transverse[d], phase);
            point.velocity[i] += u(0);
            point.velocity_rate[i] +=
                along * dot(wt[1], derivative) + perp[i] * dot(transverse_t, phase);
            point.laplacian[i] += u(2) / (h * h) - k2 * u(0);
            point.gradient[i][2] += u(1) / h;
            point.gradient[2][i] += k[i] * dot(w[0], derivative);
            point.pressure_gradient[i] += k[i] * dot(pressure[0], derivative);
            for (j, wave_component) in k.into_iter().enumerate() {
                point.gradient[i][j] += wave_component
                    * (-along * dot(w[1], phase) + perp[i] * dot(transverse[0], derivative));
            }
        }
    }
    point
}

pub(crate) fn quadrature(receipt: &Receipt<'_>, duration: f64) -> [f64; 8] {
    let operator = receipt.operator();
    assert!(operator.order().poloidal() <= 4 && operator.order().transverse() <= 3);
    let parameters = operator.parameters().bits().map(f64::from_bits);
    let [h, rho, mu, _, _, k0] = parameters;
    let values = receipt.endpoint();
    let rates = receipt_rates(receipt, duration);
    // Gauss-Legendre nodes integrate degree-15 volume polynomials.
    // Forty points per horizontal axis resolve the generated waves.
    const GAUSS: [(f64, f64); 4] = [
        (0.1834346424956498, 0.362683783378362),
        (0.525532409916329, 0.3137066458778873),
        (0.7966664774136267, 0.2223810344533745),
        (0.9602898564975363, 0.1012285362903763),
    ];
    const TURNS: i32 = 40;
    let mut means = [0.0; 8];
    let mut advective_flux = 0.0;
    for x in 0..TURNS {
        for y in 0..TURNS {
            let phases = WAVES.map(|[kx, ky]| {
                let (s, c) = (TAU * f64::from(kx * x + ky * y) / f64::from(TURNS)).sin_cos();
                [SQRT_2 * c, SQRT_2 * s]
            });
            let mut depth = h;
            let mut normal = [0.0, 0.0, 1.0];
            let mut height_rate = 0.0;
            for (mode, phase) in phases.into_iter().enumerate() {
                depth += dot(values[mode].height, phase);
                height_rate += dot(rates[mode].height, phase);
                let slope = k0 * dot(values[mode].height, [-phase[1], phase[0]]);
                for i in 0..2 {
                    normal[i] -= slope * f64::from(WAVES[mode][i]);
                }
            }
            let surface = point(parameters, values, &rates, phases, depth / h);
            let u = surface.velocity;
            let surface_energy = rho * dot(u, u) / 2.0;
            let surface_flux = dot(u, normal);
            let traction = from_fn(|i| {
                mu * (0..3)
                    .map(|j| (surface.gradient[i][j] + surface.gradient[j][i]) * normal[j])
                    .sum::<f64>()
            });
            means[1] += surface_energy * height_rate;
            means[3] -= surface.pressure * surface_flux;
            means[4] += dot(u, traction);
            means[7] += surface_energy * (height_rate - surface_flux);
            advective_flux += surface_energy * surface_flux;
            for (node, weight) in GAUSS {
                for node in [-node, node] {
                    let dz = weight * depth / 2.0;
                    let r = (1.0 + node) * depth / (2.0 * h);
                    let local = point(parameters, values, &rates, phases, r);
                    let u = local.velocity;
                    let gradient = local.gradient;
                    let strain_squared: f64 = (0..3)
                        .flat_map(|i| {
                            (0..3).map(move |j| (gradient[i][j] + gradient[j][i]).powi(2))
                        })
                        .sum();
                    let linear_defect = from_fn(|i| {
                        rho * local.velocity_rate[i] + local.pressure_gradient[i]
                            - mu * local.laplacian[i]
                    });
                    means[0] += dz * rho * dot(u, u) / 2.0;
                    means[1] += dz * rho * dot(u, local.velocity_rate);
                    means[2] += dz * mu * strain_squared / 2.0;
                    means[5] += dz * dot(u, linear_defect);
                    means[6] += dz * rho * dot(u, gradient.map(|row| dot(row, u)));
                }
            }
        }
    }
    assert!((means[6] - advective_flux).abs() < 1e-11);
    means.map(|total| total / f64::from(TURNS * TURNS))
}

pub(crate) fn word_value(word: &BigInt) -> f64 {
    word.to_string().parse::<f64>().unwrap() * 2.0_f64.powi(-(FRACTIONAL_BITS as i32))
}

fn measure(receipt: &Receipt<'_>) -> EnergyEndpoint {
    EnergyEndpoint::new(&MeasuredKineticEndpoint::measure(receipt).unwrap())
}

fn check_quadrature(endpoint: &EnergyEndpoint, expected: [f64; 8]) {
    for (([lower, upper], reference), (metric, _)) in
        endpoint.words.iter().zip(expected).zip(METRICS)
    {
        assert!(lower <= upper && upper - lower <= BigInt::from(1));
        let value = word_value(lower);
        let error = (reference - value).abs();
        assert!(
            error <= 2e-15 + 2e-12 * value.abs(),
            "{metric}: Q96 {value:.16e}, quadrature {reference:.16e}, error {error:.3e}",
        );
    }
}

#[test]
fn actual_b4_coarsen_and_refine_arms_match_independent_three_dimensional_quadrature() {
    let parameters = Parameters::new(DEFAULT).unwrap();
    let coarse = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let fine = Operator::new(parameters, VerticalOrder::new(4, 3).unwrap()).unwrap();
    let coarsen = MatchedTrials::new(&fine, &coarse, JOIN_CELL, None).unwrap();
    let refine = MatchedTrials::new(&coarse, &fine, JOIN_CELL, None).unwrap();
    for (trials, coarsened) in [(&coarsen, true), (&refine, false)] {
        let [candidate, control] = trials.successors().map(|receipt| {
            assert_eq!(receipt.start(), 0.25);
            let endpoint = measure(receipt);
            assert_eq!(f64::from_bits(endpoint.site.time), 0.3125);
            assert_eq!(f64::from_bits(endpoint.site.duration), DURATION);
            assert_eq!(endpoint.site.method, Method::RadauIIA);
            assert_eq!(endpoint.site.clearance, Clearance::Proved);
            check_quadrature(&endpoint, quadrature(receipt, DURATION));
            endpoint
        });
        if coarsened {
            // Directed words certify the sign reversal in the linear bulk
            // work and positivity of both rates.
            assert!(candidate.words[5][0] > BigInt::ZERO);
            assert!(control.words[5][1] < BigInt::ZERO);
            assert!(candidate.words[1][0] > BigInt::ZERO);
            assert!(control.words[1][0] > BigInt::ZERO);
        }
    }
}

pub(crate) fn nonunit_receipt(operator: &Operator, method: Method) -> Receipt<'_> {
    let loads = [
        Traction {
            normal: [0.125, -0.03125],
            shear: [[0.0625, -0.125], [0.25, 0.0625]],
        },
        Traction {
            normal: [-0.09375, 0.125],
            shear: [[0.125, 0.0625], [-0.09375, 0.03125]],
        },
        Traction {
            normal: [0.0625, -0.125],
            shear: [[0.03125, -0.0625], [-0.0625, 0.125]],
        },
    ];
    let duration = DURATION + 2.0_f64.powi(-34);
    let mut state = operator.rest(1_048_576.0).unwrap();
    let mut budget = Budget::new(WORK);
    let start = operator
        .traction_cell(state.time(), DURATION, [Traction::ZERO; MODES], loads)
        .unwrap();
    state
        .prepare(&start, method, Limits::default(), &mut budget)
        .unwrap()
        .commit();
    let last = operator
        .traction_cell(state.time(), duration, loads, loads)
        .unwrap();
    let receipt = state
        .prepare(&last, method, Limits::default(), &mut budget)
        .unwrap()
        .commit();
    assert_eq!(receipt.stage_times()[method.stages() - 1], state.time());
    assert_eq!(receipt.duration(), duration);
    receipt
}

#[test]
fn committed_be_and_radau_use_original_duration_for_all_three_rate_channels() {
    let operator = Operator::new(
        Parameters::new(SCALED).unwrap(),
        VerticalOrder::new(4, 3).unwrap(),
    )
    .unwrap();
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let receipt = nonunit_receipt(&operator, method);
        let duration = receipt.duration();
        let end = receipt.stage_times()[method.stages() - 1];
        let rounded_duration = end - receipt.start();
        assert_ne!(rounded_duration, duration);
        let endpoint = measure(&receipt);
        assert_eq!(endpoint.site.time, end.to_bits());
        assert_eq!(endpoint.site.duration, duration.to_bits());
        assert_eq!(endpoint.site.method, method);
        let direct = quadrature(&receipt, duration);
        check_quadrature(&endpoint, direct);
        let wrong_clock = quadrature(&receipt, rounded_duration);
        for channel in [1, 3, 5, 7] {
            let delta = (direct[channel] - wrong_clock[channel]).abs();
            let exact_low = word_value(&endpoint.words[channel][0]);
            assert!(
                delta > 10.0 * (direct[channel] - exact_low).abs(),
                "{method:?}, {}: rounded and original durations differ by {delta:.3e}",
                METRICS[channel].0,
            );
        }
    }
}
