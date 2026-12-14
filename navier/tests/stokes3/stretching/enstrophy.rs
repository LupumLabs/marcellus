use super::*;
use navier::cartesian::{MomentumTransport3Limits, MomentumTransport3Outcome};

#[path = "centered.rs"]
mod centered;

const VISCOSITY: f64 = 0.025;
const DT: f64 = 1.0 / 128.0;
const RATE_TOLERANCE: f64 = 2e-11;

fn policy(op: &PeriodicStokes3) -> MomentumTransport3Limits {
    MomentumTransport3Limits {
        linear: Stokes3Limits {
            workspace_values: 64 * op.grid().cells() + 16384,
            ..limits(op)
        },
        cfl: 0.5,
        source_divergence: 1e-10,
        divergence_inheritance: 1e-12,
        predictor_residual: 1e-10,
        momentum_drift: 1e-9,
        advection_energy_growth: 1e-10,
        advection_energy_loss: 10.0,
    }
}

fn unforced<'s, 'a>(
    state: &'s mut StokesState3<'a>,
    timestep: f64,
) -> MomentumTransport3Outcome<'s, 'a> {
    let op = state.current().velocity().operator();
    let force = op.force(vec![0.0; op.grid().face_count()]).unwrap();
    state
        .prepare_momentum_transport(force, timestep, policy(op), &mut budget())
        .unwrap()
        .commit()
}

fn shift(g: Coordinates, mut point: [usize; 3], axis: usize, forward: bool) -> [usize; 3] {
    let step = if forward { 1 } else { g.shape[axis] - 1 };
    point[axis] = (point[axis] + step) % g.shape[axis];
    point
}

/// Average each face pair first, then difference in the tangential direction.
/// This coordinate oracle uses the component block encoding and no native
/// gradient, curl, or enstrophy code.
fn curl(g: Coordinates, faces: &[f64]) -> Vec<[f64; 3]> {
    let mut omega = vec![[0.0; 3]; g.n];
    let at_center = |component, point| {
        let offset = component * g.n;
        0.5 * (faces[offset + g.index(point)]
            + faces[offset + g.index(shift(g, point, component, false))])
    };
    g.each(|cell, point| {
        let derivative = |direction, component| {
            (at_center(component, shift(g, point, direction, true))
                - at_center(component, shift(g, point, direction, false)))
                / (2.0 * g.h[direction])
        };
        omega[cell] = [
            derivative(1, 2) - derivative(2, 1),
            derivative(2, 0) - derivative(0, 2),
            derivative(0, 1) - derivative(1, 0),
        ];
    });
    omega
}

fn mean_inner(left: &[[f64; 3]], right: &[[f64; 3]]) -> f64 {
    left.iter().zip(right).map(|(a, b)| dot(a, b)).sum::<f64>() / left.len() as f64
}

fn increment(from: &[[f64; 3]], to: &[[f64; 3]]) -> Vec<[f64; 3]> {
    from.iter()
        .zip(to)
        .map(|(f, t)| std::array::from_fn(|axis| t[axis] - f[axis]))
        .collect()
}

fn palinstrophy(g: Coordinates, omega: &[[f64; 3]]) -> f64 {
    let mut sum = 0.0;
    g.each(|cell, point| {
        for axis in 0..3 {
            let next = g.index(shift(g, point, axis, true));
            for (a, b) in omega[cell].iter().zip(omega[next]) {
                sum += ((b - a) / g.h[axis]).powi(2);
            }
        }
    });
    sum / g.n as f64
}

#[test]
fn committed_enstrophy_ledger_matches_an_independent_collocated_curl() {
    let shape = [5, 6, 7];
    let lengths = [TAU, 2.0 * TAU, 0.5 * TAU];
    let g = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, VISCOSITY);
    let u = sample(g, three_dimensional);
    let mut state = op.state(u.clone(), vec![0.0; g.n], 0.25).unwrap();
    let outcome = unforced(&mut state, DT);
    let receipt = outcome.receipt();
    let source = outcome.previous();
    let endpoint = outcome.committed();
    assert_eq!(source.velocity().as_slice(), u);
    assert_eq!(source.time(), receipt.source_time());
    assert_eq!(endpoint.time(), receipt.endpoint_time());
    assert_eq!(endpoint.time() - source.time(), DT);

    let w0 = curl(g, source.velocity().as_slice());
    let w1 = curl(g, receipt.predictor().as_slice());
    let w2 = curl(g, endpoint.velocity().as_slice());
    let d1 = increment(&w0, &w1);
    let d2 = increment(&w1, &w2);
    let pressure_gradient = op.gradient(endpoint.pressure()).unwrap();
    let pressure_curl = curl(g, &pressure_gradient);
    assert!(maximum(&pressure_gradient) > 1e-3);
    assert!(pressure_curl.iter().all(|value| maximum(value) < 1e-11));

    let linear_residual = curl(g, receipt.diagnostics().linear().momentum_residual());
    let rates = outcome.enstrophy_rates().unwrap();
    let [ax, ay, az] = std::array::from_fn(|j| (TAU / shape[j] as f64).sin() / g.h[j]);
    let exact_source = 3.0 / 8.0 * (ax.powi(2) + ay.powi(2)) + 0.25 * az.powi(2);
    assert_close(&[0.5 * mean_inner(&w0, &w0)], &[exact_source], 1e-13);
    assert_close(
        &[
            rates.change,
            rates.transport,
            rates.forward_euler,
            rates.diffusion,
            rates.backward_euler,
            rates.force,
            rates.residual,
            rates.defect,
        ],
        &[
            (mean_inner(&w2, &w2) - mean_inner(&w0, &w0)) / (2.0 * DT),
            mean_inner(&w0, &d1) / DT,
            mean_inner(&d1, &d1) / (2.0 * DT),
            -VISCOSITY * palinstrophy(g, &w2),
            -mean_inner(&d2, &d2) / (2.0 * DT),
            0.0,
            mean_inner(&w2, &linear_residual),
            0.0,
        ],
        RATE_TOLERANCE,
    );
}

#[test]
fn reversal_and_halved_timestep_separate_transport_from_euler_squares() {
    let g = Coordinates::new([8; 3], [TAU; 3]);
    let op = operator(g.shape, [TAU; 3], VISCOSITY);
    let u = sample(g, three_dimensional);
    let measure = |sign, timestep| {
        let source = u.iter().map(|v| sign * v).collect();
        let mut state = op.state(source, vec![0.0; g.n], 0.0).unwrap();
        unforced(&mut state, timestep).enstrophy_rates().unwrap()
    };
    let full = [measure(1.0, DT), measure(-1.0, DT)];
    let half = [measure(1.0, DT / 2.0), measure(-1.0, DT / 2.0)];
    let expected = three_dimensional_mean(g);
    for pair in [&full, &half] {
        let odd = 0.5 * (pair[0].transport - pair[1].transport);
        let even = 0.5 * (pair[0].transport + pair[1].transport);
        assert_close(&[odd], &[expected], RATE_TOLERANCE);
        assert!(even < -0.45);
        for rates in pair {
            assert!(rates.forward_euler > 0.0);
            assert!(rates.backward_euler < 0.0);
            assert!(rates.diffusion < 0.0);
            assert_eq!(rates.force, 0.0);
            assert!(rates.defect.abs() < RATE_TOLERANCE);
        }
    }
    for (full, half) in full.iter().zip(&half) {
        assert_close(
            &[full.transport, full.forward_euler],
            &[half.transport, 2.0 * half.forward_euler],
            RATE_TOLERANCE,
        );
        assert!((1.95..2.05).contains(&(full.backward_euler / half.backward_euler)));
    }
}

#[test]
fn forced_shear_from_rest_has_analytic_nonzero_enstrophy_work() {
    let shape = [6, 8, 10];
    let lengths = [TAU, 2.0 * TAU, 0.5 * TAU];
    let g = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, VISCOSITY);
    let dt = 1.0 / 8.0;
    let words = sample(g, |[_, y, _]| [y.sin(), 0.0, 0.0]);
    let force = op.force(words.clone()).unwrap();
    let mut state = op.state(vec![0.0; 3 * g.n], vec![0.0; g.n], 0.0).unwrap();
    let outcome = state
        .prepare_momentum_transport(force, dt, policy(&op), &mut budget())
        .unwrap()
        .commit();

    // Backward Euler maps the shear force to alpha times the same face mode.
    // Its collocated curl uses the centered-difference multiplier a_y.
    let phase = TAU / shape[1] as f64;
    let lambda = (2.0 * (phase / 2.0).sin() / g.h[1]).powi(2);
    let alpha = dt / (1.0 + dt * VISCOSITY * lambda);
    let ay = phase.sin() / g.h[1];
    let endpoint_enstrophy = (alpha * ay).powi(2) / 4.0;
    let expected: Vec<_> = words.into_iter().map(|value| alpha * value).collect();
    assert_close(outcome.committed().velocity().as_slice(), &expected, 2e-14);
    assert_eq!(maximum(outcome.receipt().predictor().as_slice()), 0.0);

    let rates = outcome.enstrophy_rates().unwrap();
    assert_eq!(rates.transport, 0.0);
    assert_eq!(rates.forward_euler, 0.0);
    assert!(rates.force > 0.01);
    assert_close(
        &[
            rates.change,
            rates.diffusion,
            rates.backward_euler,
            rates.force,
            rates.defect,
        ],
        &[
            endpoint_enstrophy / dt,
            -2.0 * VISCOSITY * lambda * endpoint_enstrophy,
            -endpoint_enstrophy / dt,
            2.0 * endpoint_enstrophy / alpha,
            0.0,
        ],
        RATE_TOLERANCE,
    );
}
