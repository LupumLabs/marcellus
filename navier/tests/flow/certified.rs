use std::f64::consts::TAU;

use navier::cartesian::{
    Axis3, Grid3, GridLimits, PeriodicStokes3, RadauTransport3Forcing, RadauTransport3Limits,
    Stokes3Budget, Stokes3Limits,
};

use super::*;

const N: usize = 6;
const CELLS: usize = N * N * N;
const VISCOSITY: f64 = 0.05;

/// Wide enough to admit every step below; the comparison is the test.
const LIMITS: RadauTransport3Limits = RadauTransport3Limits {
    endpoint: Stokes3Limits {
        workspace_values: 192 * CELLS + 32768,
        momentum: 1e-11,
        divergence: 1e-10,
        velocity_imaginary: 1e-10,
        pressure_imaginary: 1e-10,
        work_balance: 1e-8,
    },
    max_iterations: 12,
    outgoing_cfl: 0.25,
    source_divergence: 1e-10,
    divergence_inheritance: 1e-11,
    momentum_drift: 1e-8,
    residual_work: 1e-7,
    divergence_work: 1e-7,
    pressure_work: 1e-7,
    external_work: 0.0,
    temporal_loss: 1e6,
    stage_reconstruction: 1e-11,
    derivative_rounding: 1e-10,
    native_work: 1e-8,
    stage_time_error: 1e-12,
};

fn start(axis: usize, [x, y, z]: [f64; 3]) -> f64 {
    match axis {
        0 => 0.3 + 0.4 * (y + 0.2).sin() * z.cos(),
        1 => 0.5 * (x + z).cos() - 0.2,
        _ => 0.4 * (x - 0.7).sin() * (2.0 * y).cos(),
    }
}

/// The value of each certified face in a flow. The certified solver numbers the
/// upper face of a cell, a flow the lower one.
fn certified_order(operator: &PeriodicStokes3, flow: &Flow<3>) -> Vec<f64> {
    let (grid, faces) = (operator.grid(), flow.velocity().faces());
    let mut values = vec![0.0; grid.face_count()];
    for (a, axis) in [Axis3::X, Axis3::Y, Axis3::Z].into_iter().enumerate() {
        for cell in 0..CELLS {
            let mut index = grid.coordinates(cell).unwrap();
            index[a] = (index[a] + 1) % N;
            values[grid.face_index(cell, axis).unwrap()] = faces.get(a, index).unwrap();
        }
    }
    values
}

/// Both solvers advance the same equations in space: centred convection,
/// viscosity and pressure on staggered faces. They differ only in their
/// third-order steps, explicit here and Radau IIA there, so their distance
/// falls as the cube of the step.
#[test]
fn distance_to_the_certified_solver_falls_as_the_cube_of_the_step() {
    let limits = GridLimits {
        cells: CELLS,
        faces: 3 * CELLS,
    };
    let grid = Grid3::new([N; 3], [TAU; 3], limits).unwrap();
    let operator = PeriodicStokes3::new(grid, VISCOSITY).unwrap();
    let domain = Domain::periodic([TAU; 3]).unwrap();
    let distances = [4, 8, 16].map(|steps| {
        let dt = 0.5 / f64::from(steps);
        let mut flow = Flow::new(domain, [N; 3], viscosity(VISCOSITY), start).unwrap();
        let velocity = certified_order(&operator, &flow);
        let mut state = operator.state(velocity, vec![0.0; CELLS], 0.0).unwrap();
        for _ in 0..steps {
            flow.step(TimeStep::Fixed(dt)).unwrap();
            let still = || operator.force(vec![0.0; 3 * CELLS]).unwrap();
            let forcing = RadauTransport3Forcing::new(still(), still());
            let mut budget = Stokes3Budget::new(1_500_000_000);
            state
                .prepare_radau_transport(forcing, dt, LIMITS, &mut budget)
                .unwrap()
                .commit();
        }
        assert_eq!(flow.time(), state.current().time());
        let certified = state.current().velocity().as_slice();
        let ours = certified_order(&operator, &flow);
        root_mean_square(ours.iter().zip(certified).map(|(a, b)| a - b))
    });
    let orders: Vec<_> = distances.windows(2).map(|d| (d[0] / d[1]).log2()).collect();
    assert!(
        orders.iter().all(|p| (2.8..3.2).contains(p)),
        "{distances:?} {orders:?}"
    );
}
