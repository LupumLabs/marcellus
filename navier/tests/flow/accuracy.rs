use std::f64::consts::TAU;

use navier::flow::initial::{abc, taylor_green};

use super::*;

/// The base-2 logarithms of the ratios of successive errors.
fn orders(errors: &[f64]) -> Vec<f64> {
    errors
        .windows(2)
        .map(|pair| (pair[0] / pair[1]).log2())
        .collect()
}

#[test]
fn taylor_green_in_a_mean_flow_converges_at_second_order() {
    let (mean, nu, end) = ([1.0, 0.5], viscosity(0.01), 1.0);
    let errors = [16, 32, 64].map(|n| {
        let domain = Domain::periodic([TAU; 2]).unwrap();
        let mut flow = Flow::new(domain, [n; 2], nu, taylor_green(mean, nu, 0.0)).unwrap();
        flow.run_until(end, TimeStep::Cfl(0.7), |_, _| {}).unwrap();
        root_mean_square(errors(&flow, taylor_green(mean, nu, end)).into_iter())
    });
    let orders = orders(&errors);
    assert!(
        orders.iter().all(|p| (1.9..2.1).contains(p)),
        "{errors:?} {orders:?}"
    );
}

/// The data have a divergence to remove and a convection that is no gradient,
/// so an error in either would show.
fn swirl(axis: usize, [x, y]: [f64; 2]) -> f64 {
    if axis == 0 {
        1.0 + (x + 0.3).sin() * (2.0 * y).cos()
    } else {
        0.5 + (2.0 * x).cos() * y.sin()
    }
}

#[test]
fn time_steps_converge_at_third_order_on_a_fixed_grid() {
    let moving = Domain::couette([TAU; 2], speed(1.0)).unwrap();
    for domain in [Domain::periodic([TAU; 2]).unwrap(), moving] {
        let ends = [16_u32, 32, 64, 128].map(|steps| {
            let mut flow = Flow::new(domain, [24; 2], viscosity(0.01), swirl).unwrap();
            let dt = TimeStep::Fixed(1.0 / f64::from(steps));
            flow.run_until(1.0, dt, |_, _| {}).unwrap();
            assert_eq!(flow.steps(), steps.into());
            values(&flow)
        });
        let errors: Vec<_> = ends
            .windows(2)
            .map(|pair| root_mean_square(pair[0].iter().zip(&pair[1]).map(|(a, b)| a - b)))
            .collect();
        let orders = orders(&errors);
        assert!(
            orders.iter().all(|p| (2.85..3.15).contains(p)),
            "{errors:?} {orders:?}"
        );
    }
}

/// Exact in three dimensions, with a convection that only pressure balances.
#[test]
fn abc_flow_decays_at_second_order() {
    let (amplitudes, nu, end) = ([1.0, 0.7, 0.4], viscosity(0.1), 0.5_f64);
    let exact = |axis, x| (-nu.get() * end).exp() * abc(amplitudes)(axis, x);
    let errors = [8, 16, 24].map(|n| {
        let domain = Domain::periodic([TAU; 3]).unwrap();
        let mut flow = Flow::new(domain, [n; 3], nu, abc(amplitudes)).unwrap();
        flow.run_until(end, TimeStep::Cfl(0.7), |_, _| {}).unwrap();
        root_mean_square(errors(&flow, exact).into_iter()) * (n * n) as f64
    });
    // At second order the error times n² settles.
    assert!((errors[1] / errors[2] - 1.0).abs() < 0.05, "{errors:?}");
    assert!((errors[0] / errors[2] - 1.0).abs() < 0.15, "{errors:?}");
}

#[test]
fn pressure_of_a_taylor_green_vortex_converges_at_second_order() {
    let nu = viscosity(0.01);
    let errors = [16, 32, 64].map(|n| {
        let domain = Domain::periodic([TAU; 2]).unwrap();
        let flow = Flow::new(domain, [n; 2], nu, taylor_green([1.0, 0.5], nu, 0.0)).unwrap();
        let pressure = flow.pressure().unwrap();
        let off = (0..n * n).map(|cell| {
            let index = [cell / n, cell % n];
            let [x, y] = pressure.layout().cell_position(index);
            pressure.get(index).unwrap() - 0.25 * ((2.0 * x).cos() + (2.0 * y).cos())
        });
        root_mean_square(off)
    });
    let orders = orders(&errors);
    assert!(
        orders.iter().all(|p| (1.95..2.05).contains(p)),
        "{errors:?} {orders:?}"
    );
}
