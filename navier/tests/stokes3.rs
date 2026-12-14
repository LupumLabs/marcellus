use std::f64::consts::TAU;

use navier::Complex64;
use navier::cartesian::{
    Grid3, GridLimits, PeriodicStokes3, Stokes3Budget, Stokes3Cancellation, Stokes3Error,
    Stokes3Limits, Stokes3Stage, StokesFrame3, StokesState3,
};

#[path = "stokes3/centered.rs"]
mod centered;
#[path = "stokes3/decay.rs"]
mod decay;
#[path = "stokes3/fixtures.rs"]
mod fixtures;
#[path = "stokes3/momentum.rs"]
mod momentum;
#[path = "stokes3/momentum_squares.rs"]
mod momentum_squares;
#[path = "stokes3/paired_patch.rs"]
mod paired_patch;
#[path = "stokes3/patch_traction.rs"]
mod patch_traction;
#[path = "stokes3/positive_time_patch.rs"]
mod positive_time_patch;
#[cfg(any(unix, windows))]
#[path = "stokes3/publication_directory.rs"]
mod publication_directory;
#[path = "stokes3/radau.rs"]
mod radau;
#[path = "stokes3/stress.rs"]
mod stress;
#[path = "stokes3/stress_flux.rs"]
mod stress_flux;
#[path = "stokes3/stretching.rs"]
mod stretching;
#[path = "stokes3/terminal_bernstein.rs"]
mod terminal_bernstein;
#[path = "stokes3/terminal_centre.rs"]
mod terminal_centre;
#[path = "stokes3/terminal_chain.rs"]
mod terminal_chain;
#[path = "stokes3/terminal_continuation.rs"]
mod terminal_continuation;
#[path = "stokes3/terminal_convection.rs"]
mod terminal_convection;
#[path = "stokes3/terminal_decay.rs"]
mod terminal_decay;
#[path = "stokes3/terminal_energy.rs"]
mod terminal_energy;
#[path = "stokes3/terminal_energy_record.rs"]
mod terminal_energy_record;
#[path = "stokes3/terminal_pressure.rs"]
mod terminal_pressure;
#[path = "stokes3/terminal_record.rs"]
mod terminal_record;
#[path = "stokes3/terminal_record_input.rs"]
mod terminal_record_input;
#[path = "stokes3/terminal_reference.rs"]
mod terminal_reference;
#[path = "stokes3/terminal_stationary.rs"]
mod terminal_stationary;
#[path = "stokes3/terminal_supremum.rs"]
mod terminal_supremum;
#[path = "stokes3/terminal_synthesis.rs"]
mod terminal_synthesis;
#[path = "stokes3/terminal_tube.rs"]
mod terminal_tube;
#[path = "stokes3/terminal_verdict.rs"]
mod terminal_verdict;
#[path = "stokes3/transport.rs"]
mod transport;

/// Explicit periodic coordinate stencils; no Grid3 indexing or face traversal.
#[derive(Clone, Copy)]
struct Coordinates {
    shape: [usize; 3],
    h: [f64; 3],
    n: usize,
}

impl Coordinates {
    fn new(shape: [usize; 3], lengths: [f64; 3]) -> Self {
        Self {
            shape,
            h: std::array::from_fn(|i| lengths[i] / shape[i] as f64),
            n: shape.into_iter().product(),
        }
    }
    fn index(self, [x, y, z]: [usize; 3]) -> usize {
        x + self.shape[0] * (y + self.shape[1] * z)
    }
    fn each(self, mut visit: impl FnMut(usize, [usize; 3])) {
        for z in 0..self.shape[2] {
            for y in 0..self.shape[1] {
                for x in 0..self.shape[0] {
                    visit(self.index([x, y, z]), [x, y, z]);
                }
            }
        }
    }
    fn gradient(self, p: &[f64]) -> Vec<f64> {
        let mut result = vec![0.0; 3 * self.n];
        self.each(|cell, point| {
            for axis in 0..3 {
                let mut next = point;
                next[axis] = (next[axis] + 1) % self.shape[axis];
                result[axis * self.n + cell] = (p[self.index(next)] - p[cell]) / self.h[axis];
            }
        });
        result
    }
    fn divergence(self, u: &[f64]) -> Vec<f64> {
        let mut result = vec![0.0; self.n];
        self.each(|cell, point| {
            for axis in 0..3 {
                let mut previous = point;
                previous[axis] = (previous[axis] + self.shape[axis] - 1) % self.shape[axis];
                result[cell] += (u[axis * self.n + cell] - u[axis * self.n + self.index(previous)])
                    / self.h[axis];
            }
        });
        result
    }
    fn viscous(self, u: &[f64], viscosity: f64) -> Vec<f64> {
        let mut result = vec![0.0; u.len()];
        self.each(|cell, point| {
            for component in 0..u.len() / self.n {
                let offset = component * self.n;
                for axis in 0..3 {
                    let mut next = point;
                    let mut previous = point;
                    next[axis] = (next[axis] + 1) % self.shape[axis];
                    previous[axis] = (previous[axis] + self.shape[axis] - 1) % self.shape[axis];
                    result[offset + cell] += viscosity / self.h[axis].powi(2)
                        * (u[offset + self.index(next)] - 2.0 * u[offset + cell]
                            + u[offset + self.index(previous)]);
                }
            }
        });
        result
    }
    fn momentum(
        self,
        old: &[f64],
        u: &[f64],
        p: &[f64],
        force: &[f64],
        viscosity: f64,
        timestep: f64,
    ) -> Vec<f64> {
        let gradient = self.gradient(p);
        let viscous = self.viscous(u, viscosity);
        (0..u.len())
            .map(|i| (u[i] - old[i]) / timestep - viscous[i] + gradient[i] - force[i])
            .collect()
    }
    fn dissipation(self, u: &[f64], viscosity: f64) -> f64 {
        let mut sum = 0.0;
        self.each(|cell, point| {
            for component in 0..3 {
                for axis in 0..3 {
                    let mut next = point;
                    next[axis] = (next[axis] + 1) % self.shape[axis];
                    let difference = (u[component * self.n + self.index(next)]
                        - u[component * self.n + cell])
                        / self.h[axis];
                    sum += viscosity * difference.powi(2);
                }
            }
        });
        self.h.into_iter().product::<f64>() * sum
    }
}

fn operator(shape: [usize; 3], lengths: [f64; 3], viscosity: f64) -> PeriodicStokes3 {
    let cells = shape.into_iter().product::<usize>();
    PeriodicStokes3::new(
        Grid3::new(
            shape,
            lengths,
            GridLimits {
                cells,
                faces: 3 * cells,
            },
        )
        .unwrap(),
        viscosity,
    )
    .unwrap()
}

fn limits(op: &PeriodicStokes3) -> Stokes3Limits {
    Stokes3Limits {
        workspace_values: 32 * op.grid().cells() + 4096,
        momentum: 1e-8,
        divergence: 1e-10,
        velocity_imaginary: 1e-10,
        pressure_imaginary: 1e-10,
        work_balance: 1e-8,
    }
}

fn budget() -> Stokes3Budget {
    Stokes3Budget::new(100_000_000)
}

#[test]
fn prepare_work_credits_match_successful_native_charges() {
    for shape in [[4; 3], [3, 4, 5], [3, 3, 7]] {
        let op = operator(shape, shape.map(|n| n as f64), 0.25);
        let n = op.grid().cells();
        let velocity = vec![0.0; op.grid().face_count()];
        let mut state = op.state(velocity.clone(), vec![0.0; n], 0.0).unwrap();
        let credits = op.prepare_work_credits().unwrap();
        let mut exact = Stokes3Budget::new(credits);
        let trial = state
            .prepare(op.force(velocity).unwrap(), 0.25, limits(&op), &mut exact)
            .unwrap();
        assert_eq!(trial.receipt().operations(), credits);
        assert_eq!(exact.remaining(), 0);
    }
}

fn words(values: &[f64]) -> Vec<u64> {
    values.iter().map(|v| v.to_bits()).collect()
}

fn maximum(values: &[f64]) -> f64 {
    values.iter().fold(0.0_f64, |m, v| m.max(v.abs()))
}

fn dot(a: &[f64], b: &[f64]) -> f64 {
    a.iter().zip(b).map(|(a, b)| a * b).sum()
}

fn rms_error(a: &[f64], b: &[f64]) -> f64 {
    assert_eq!(a.len(), b.len());
    (a.iter().zip(b).map(|(a, b)| (a - b).powi(2)).sum::<f64>() / a.len() as f64).sqrt()
}

fn assert_close(actual: &[f64], expected: &[f64], tolerance: f64) {
    assert_eq!(actual.len(), expected.len());
    for (index, (&actual, &expected)) in actual.iter().zip(expected).enumerate() {
        assert!(
            (actual - expected).abs() <= tolerance,
            "index {index}: {actual} != {expected}, tolerance {tolerance}"
        );
    }
}

fn rank(mut matrix: Vec<Vec<f64>>) -> usize {
    let mut pivot_row = 0;
    for column in 0..matrix[0].len() {
        let pivot = (pivot_row..matrix.len())
            .max_by(|&i, &j| matrix[i][column].abs().total_cmp(&matrix[j][column].abs()));
        let Some(pivot) = pivot.filter(|&i| matrix[i][column].abs() > 1e-10) else {
            continue;
        };
        matrix.swap(pivot_row, pivot);
        for row in pivot_row + 1..matrix.len() {
            let scale = matrix[row][column] / matrix[pivot_row][column];
            let (earlier, later) = matrix.split_at_mut(row);
            for (value, basis) in later[0][column..]
                .iter_mut()
                .zip(&earlier[pivot_row][column..])
            {
                *value -= scale * basis;
            }
        }
        pivot_row += 1;
        if pivot_row == matrix.len() {
            break;
        }
    }
    pivot_row
}

/// A tiny independent dense saddle-point factorization in physical coordinates.
fn dense_step(
    geometry: Coordinates,
    viscosity: f64,
    timestep: f64,
    old: &[f64],
    force: &[f64],
) -> (Vec<f64>, Vec<f64>) {
    let m = 3 * geometry.n;
    let n = m + geometry.n - 1;
    let mut matrix = vec![vec![0.0; n]; n];
    for column in 0..m {
        let mut basis = vec![0.0; m];
        basis[column] = 1.0;
        for (row, value) in geometry.viscous(&basis, viscosity).into_iter().enumerate() {
            matrix[row][column] = -value;
        }
        matrix[column][column] += 1.0 / timestep;
    }
    for cell in 1..geometry.n {
        let mut basis = vec![0.0; geometry.n];
        basis[cell] = 1.0;
        for (face, value) in geometry.gradient(&basis).into_iter().enumerate() {
            matrix[face][m + cell - 1] = value;
            matrix[m + cell - 1][face] = value;
        }
    }
    let mut rhs = vec![0.0; n];
    for i in 0..m {
        rhs[i] = old[i] / timestep + force[i];
    }
    for column in 0..n {
        let pivot = (column..n)
            .max_by(|&i, &j| matrix[i][column].abs().total_cmp(&matrix[j][column].abs()))
            .unwrap();
        matrix.swap(column, pivot);
        rhs.swap(column, pivot);
        assert!(matrix[column][column].abs() > 1e-12);
        for row in column + 1..n {
            let scale = matrix[row][column] / matrix[column][column];
            let (earlier, later) = matrix.split_at_mut(row);
            for (value, basis) in later[0][column..]
                .iter_mut()
                .zip(&earlier[column][column..])
            {
                *value -= scale * basis;
            }
            rhs[row] -= scale * rhs[column];
        }
    }
    for row in (0..n).rev() {
        for column in row + 1..n {
            rhs[row] -= matrix[row][column] * rhs[column];
        }
        rhs[row] /= matrix[row][row];
    }
    let mut pressure = vec![0.0];
    pressure.extend_from_slice(&rhs[m..]);
    (rhs[..m].to_vec(), pressure)
}

#[test]
fn independent_coordinate_stencils_match_all_axes_and_pressure_gauge_rank() {
    for (shape, lengths) in [([3, 4, 5], [6.0, 2.0, 6.25]), ([4, 5, 3], [2.0, 10.0, 3.0])] {
        let geometry = Coordinates::new(shape, lengths);
        let op = operator(shape, lengths, 0.25);
        let u: Vec<_> = (0..3 * geometry.n)
            .map(|i| ((i * 17) % 29) as f64 / 8.0 - 1.5)
            .collect();
        let mut p: Vec<_> = (0..geometry.n)
            .map(|i| ((i * 11) % 19) as f64 / 4.0)
            .collect();
        p[0] = 0.0;
        let expected_g = geometry.gradient(&p);
        let expected_d = geometry.divergence(&u);
        let velocity = op.velocity(u.clone()).unwrap();
        let pressure = op.pressure(p.clone()).unwrap();
        assert_close(&op.gradient(&pressure).unwrap(), &expected_g, 2e-14);
        assert_close(&op.divergence(&velocity).unwrap(), &expected_d, 2e-14);
        assert_close(
            &op.viscous(&velocity).unwrap(),
            &geometry.viscous(&u, 0.25),
            2e-14,
        );
        assert!((dot(&u, &expected_g) + dot(&p, &expected_d)).abs() < 1e-11);
        assert!(expected_d.iter().sum::<f64>().abs() < 1e-12);
        assert!(
            geometry
                .gradient(&vec![1.0; geometry.n])
                .iter()
                .all(|&value| value == 0.0)
        );

        let mut laplacian = vec![vec![0.0; geometry.n]; geometry.n];
        for column in 0..geometry.n {
            let mut basis = vec![0.0; geometry.n];
            basis[column] = 1.0;
            let gradient = geometry.gradient(&basis);
            for (row, value) in geometry.divergence(&gradient).into_iter().enumerate() {
                laplacian[row][column] = value;
            }
            if column != 0 {
                assert_close(
                    &op.gradient(&op.pressure(basis).unwrap()).unwrap(),
                    &gradient,
                    2e-14,
                );
            }
        }
        assert_eq!(rank(laplacian.clone()), geometry.n - 1);
        assert_eq!(
            rank(laplacian[1..].iter().map(|row| row[1..].to_vec()).collect()),
            geometry.n - 1
        );
    }
}

#[test]
fn coupled_fft_step_matches_a_tiny_independent_dense_solve() {
    for shape in [[3, 3, 3], [3, 3, 4]] {
        let lengths = std::array::from_fn(|i| shape[i] as f64 * [2.0, 0.5, 1.0][i]);
        let geometry = Coordinates::new(shape, lengths);
        let op = operator(shape, lengths, 0.125);
        let old: Vec<_> = (0..3 * geometry.n)
            .map(|i| ((i * 7) % 13) as f64 / 16.0 - 0.25)
            .collect();
        let force: Vec<_> = (0..3 * geometry.n)
            .map(|i| ((i * 11) % 17) as f64 / 8.0 - 0.5)
            .collect();
        let timestep = 0.125;
        let (expected_u, expected_p) = dense_step(geometry, 0.125, timestep, &old, &force);
        let mut state = op.state(old.clone(), vec![0.0; geometry.n], 0.0).unwrap();
        let prepared = state
            .prepare(
                op.force(force.clone()).unwrap(),
                timestep,
                limits(&op),
                &mut budget(),
            )
            .unwrap();
        let candidate = prepared.candidate();
        assert_close(candidate.velocity().as_slice(), &expected_u, 2e-12);
        assert_close(candidate.pressure().as_slice(), &expected_p, 2e-11);
        assert!(
            maximum(&geometry.momentum(
                &old,
                candidate.velocity().as_slice(),
                candidate.pressure().as_slice(),
                &force,
                0.125,
                timestep
            )) < 1e-11
        );
        assert!(maximum(&geometry.divergence(candidate.velocity().as_slice())) < 1e-12);
    }
}

#[test]
fn odd_and_even_shear_modes_decay_by_the_discrete_backward_euler_factor() {
    for shape in [[3, 4, 5], [5, 7, 3], [4, 6, 8]] {
        let lengths = std::array::from_fn(|i| shape[i] as f64 * [0.5, 1.25, 2.0][i]);
        let geometry = Coordinates::new(shape, lengths);
        let viscosity = 0.2;
        let timestep = 0.13;
        let op = operator(shape, lengths, viscosity);
        let mut initial = vec![0.0; 3 * geometry.n];
        geometry.each(|cell, point| {
            initial[cell] = (TAU * point[1] as f64 / shape[1] as f64).cos();
            initial[geometry.n + cell] = 0.75 * (TAU * point[2] as f64 / shape[2] as f64).sin();
            initial[2 * geometry.n + cell] = -0.5 * (TAU * point[0] as f64 / shape[0] as f64).cos();
        });
        assert!(maximum(&geometry.divergence(&initial)) < 1e-14);
        let mut expected = initial.clone();
        for component in 0..3 {
            let axis = [1, 2, 0][component];
            let eigenvalue = 4.0 * (std::f64::consts::PI / shape[axis] as f64).sin().powi(2)
                / geometry.h[axis].powi(2);
            for value in &mut expected[component * geometry.n..(component + 1) * geometry.n] {
                *value /= 1.0 + timestep * viscosity * eigenvalue;
            }
        }
        let mut state = op.state(initial, vec![0.0; geometry.n], 0.0).unwrap();
        let outcome = state
            .prepare(
                op.force(vec![0.0; 3 * geometry.n]).unwrap(),
                timestep,
                limits(&op),
                &mut budget(),
            )
            .unwrap()
            .commit();
        assert_close(outcome.committed().velocity().as_slice(), &expected, 2e-14);
        assert!(maximum(outcome.committed().pressure().as_slice()) < 1e-13);
        assert!(
            outcome.receipt().diagnostics().work().energy
                < outcome.receipt().diagnostics().work().old_energy
        );
    }
}

#[test]
fn all_axis_nyquist_modes_stay_real_with_gradient_pressure_and_mean_forcing() {
    let shape = [4, 6, 8];
    let h = [0.5, 1.0, 2.0];
    let lengths = std::array::from_fn(|i| shape[i] as f64 * h[i]);
    let geometry = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, 0.25);
    let timestep = 0.2;
    let mean = [0.5, -0.75, 0.25];
    let acceleration = [1.0, -2.0, 0.5];
    let amplitude = [h[0], 2.0 * h[1], -3.0 * h[2]];
    let mut initial = vec![0.0; 3 * geometry.n];
    let mut target_p = vec![0.0; geometry.n];
    geometry.each(|cell, [x, y, z]| {
        let sign = if (x + y + z) % 2 == 0 { 1.0 } else { -1.0 };
        target_p[cell] = 0.125 * (sign - 1.0);
        for component in 0..3 {
            initial[component * geometry.n + cell] = mean[component] + amplitude[component] * sign;
        }
    });
    let mut force = geometry.gradient(&target_p);
    for component in 0..3 {
        for value in &mut force[component * geometry.n..(component + 1) * geometry.n] {
            *value += acceleration[component];
        }
    }
    let factor =
        1.0 / (1.0 + timestep * 0.25 * 4.0 * h.map(|h| 1.0 / (h * h)).into_iter().sum::<f64>());
    let mut expected = vec![0.0; initial.len()];
    geometry.each(|cell, [x, y, z]| {
        let sign = if (x + y + z) % 2 == 0 { 1.0 } else { -1.0 };
        for component in 0..3 {
            expected[component * geometry.n + cell] = mean[component]
                + timestep * acceleration[component]
                + factor * amplitude[component] * sign;
        }
    });
    let mut state = op.state(initial, vec![0.0; geometry.n], 0.0).unwrap();
    let outcome = state
        .prepare(
            op.force(force).unwrap(),
            timestep,
            limits(&op),
            &mut budget(),
        )
        .unwrap()
        .commit();
    assert_close(outcome.committed().velocity().as_slice(), &expected, 2e-14);
    assert_close(outcome.committed().pressure().as_slice(), &target_p, 2e-13);
    assert_eq!(
        outcome.committed().pressure().as_slice()[0].to_bits(),
        0.0_f64.to_bits()
    );
    assert!(outcome.receipt().diagnostics().velocity_imaginary() < 1e-13);
    assert!(outcome.receipt().diagnostics().pressure_imaginary() < 1e-13);
    for component in 0..3 {
        assert!(
            (outcome.receipt().diagnostics().mean_velocity()[component]
                - mean[component]
                - timestep * acceleration[component])
                .abs()
                < 1e-13
        );
    }
}

#[test]
fn mixed_complex_mode_keeps_its_staggered_phase_and_evolves_all_velocity_means() {
    let shape = [5, 6, 7];
    let lengths = [2.5, 9.0, 14.0];
    let geometry = Coordinates::new(shape, lengths);
    let viscosity = 0.25;
    let timestep = 0.375;
    let op = operator(shape, lengths, viscosity);

    let wave = [1.0, -2.0, 3.0];
    let theta = std::array::from_fn::<_, 3, _>(|a| TAU * wave[a] / shape[a] as f64);
    let backward = std::array::from_fn::<_, 3, _>(|a| {
        (Complex64::from_polar(1.0, -theta[a]) - 1.0) / geometry.h[a]
    });
    let a = Complex64::new(0.5, -0.25);
    let b = Complex64::new(0.125, 0.75);
    let transverse = [
        backward[1] * a,
        backward[2] * b - backward[0] * a,
        -backward[1] * b,
    ];
    let rate: f64 = (0..3)
        .map(|a| 2.0 * viscosity * (1.0 - theta[a].cos()) / geometry.h[a].powi(2))
        .sum();
    let decay = 1.0 / (1.0 + timestep * rate);
    let pressure = Complex64::new(-0.75, 0.25);
    let mean = [0.5, -0.75, 1.0];
    let acceleration = [1.0, -2.0, 0.25];
    let mut initial = vec![0.0; 3 * geometry.n];
    let mut expected_velocity = vec![0.0; initial.len()];
    let mut expected_pressure = vec![0.0; geometry.n];
    geometry.each(|cell, point| {
        let phase = theta.iter().zip(point).map(|(t, x)| t * x as f64).sum();
        let phase = Complex64::from_polar(1.0, phase);
        expected_pressure[cell] = (pressure * phase).re - pressure.re;
        for component in 0..3 {
            let index = component * geometry.n + cell;
            let perturbation = (transverse[component] * phase).re;
            initial[index] = mean[component] + perturbation;
            expected_velocity[index] =
                mean[component] + timestep * acceleration[component] + perturbation * decay;
        }
    });
    let mut force = geometry.gradient(&expected_pressure);
    for (block, acceleration) in force.chunks_exact_mut(geometry.n).zip(acceleration) {
        for value in block {
            *value += acceleration;
        }
    }

    let mut state = op.state(initial, vec![0.0; geometry.n], 0.0).unwrap();
    let outcome = state
        .prepare(
            op.force(force).unwrap(),
            timestep,
            limits(&op),
            &mut budget(),
        )
        .unwrap()
        .commit();
    let actual_pressure = outcome.committed().pressure().as_slice();
    assert_close(
        outcome.committed().velocity().as_slice(),
        &expected_velocity,
        5e-14,
    );
    assert_close(actual_pressure, &expected_pressure, 5e-13);
    assert_eq!(actual_pressure[0].to_bits(), 0.0_f64.to_bits());
}

#[derive(Debug, PartialEq, Eq)]
struct FrameSnapshot {
    velocity: Vec<u64>,
    pressure: Vec<u64>,
    velocity_pointer: usize,
    pressure_pointer: usize,
    time: u64,
    step: u64,
}

fn snapshot(frame: &StokesFrame3<'_>) -> FrameSnapshot {
    FrameSnapshot {
        velocity: words(frame.velocity().as_slice()),
        pressure: words(frame.pressure().as_slice()),
        velocity_pointer: frame.velocity().as_slice().as_ptr() as usize,
        pressure_pointer: frame.pressure().as_slice().as_ptr() as usize,
        time: frame.time().to_bits(),
        step: frame.step(),
    }
}

fn state_snapshot(state: &StokesState3<'_>) -> (FrameSnapshot, Option<FrameSnapshot>) {
    (snapshot(state.current()), state.previous().map(snapshot))
}

#[test]
fn commit_installs_the_reviewed_pair_without_work_and_retires_complete_history() {
    let op = operator([3, 4, 5], [3.0, 4.0, 5.0], 0.25);
    let n = op.grid().cells();
    let initial: Vec<_> = (0..3 * n)
        .map(|i| ((i * 7) % 19) as f64 / 16.0 - 0.5)
        .collect();
    let mut state = op.state(initial, vec![0.0; n], 0.25).unwrap();
    let original = snapshot(state.current());
    let mut allowance = budget();
    let first = state
        .prepare(
            op.force(vec![0.25; 3 * n]).unwrap(),
            0.125,
            limits(&op),
            &mut allowance,
        )
        .unwrap();
    assert_eq!(snapshot(first.source()), original);
    let candidate = snapshot(first.candidate());
    let residual_words = words(first.receipt().diagnostics().momentum_residual());
    let residual_pointer = first.receipt().diagnostics().momentum_residual().as_ptr();
    let remaining = allowance.remaining();
    let spent = 100_000_000 - remaining;
    let outcome = first.commit();
    assert_eq!(allowance.remaining(), remaining);
    assert_eq!(snapshot(outcome.committed()), candidate);
    assert_eq!(snapshot(outcome.previous()), original);
    assert!(outcome.retired_history().is_none());
    assert_eq!(
        words(outcome.receipt().diagnostics().momentum_residual()),
        residual_words
    );
    assert_eq!(
        outcome.receipt().diagnostics().momentum_residual().as_ptr(),
        residual_pointer
    );
    assert_eq!(outcome.receipt().operations(), spent);
    assert_eq!(outcome.receipt().source_time(), 0.25);
    assert_eq!(outcome.receipt().endpoint_time(), 0.375);
    assert_eq!(outcome.receipt().timestep(), 0.125);
    assert_eq!(outcome.receipt().step(), 1);
    assert!(std::ptr::eq(outcome.receipt().force().operator(), &op));
    assert_eq!(outcome.receipt().force().as_slice(), vec![0.25; 3 * n]);

    let previous_current = snapshot(state.current());
    let second = state
        .prepare(
            op.force(vec![0.0; 3 * n]).unwrap(),
            0.125,
            limits(&op),
            &mut allowance,
        )
        .unwrap();
    let second_candidate = snapshot(second.candidate());
    let remaining = allowance.remaining();
    let outcome = second.commit();
    assert_eq!(allowance.remaining(), remaining);
    assert_eq!(snapshot(outcome.committed()), second_candidate);
    assert_eq!(snapshot(outcome.previous()), previous_current);
    assert_eq!(snapshot(outcome.retired_history().unwrap()), original);
    assert_eq!(outcome.receipt().step(), 2);
    assert_eq!(state.current().time(), 0.5);
}

#[test]
fn dropped_preparation_and_work_storage_cancellation_failures_preserve_history() {
    let op = operator([3, 4, 5], [3.0, 4.0, 5.0], 0.25);
    let n = op.grid().cells();
    let mut state = op.state(vec![1.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    state
        .prepare(
            op.force(vec![0.25; 3 * n]).unwrap(),
            0.125,
            limits(&op),
            &mut budget(),
        )
        .unwrap()
        .commit();
    let retained = state_snapshot(&state);
    let mut allowance = budget();
    let dropped = state
        .prepare(
            op.force(vec![0.5; 3 * n]).unwrap(),
            0.125,
            limits(&op),
            &mut allowance,
        )
        .unwrap();
    assert_eq!(snapshot(dropped.source()), retained.0);
    let admitted_workspace = dropped.receipt().workspace_values();
    drop(dropped);
    assert_eq!(state_snapshot(&state), retained);
    assert!(allowance.remaining() < 100_000_000);

    let mut work = Stokes3Budget::new(1);
    assert_eq!(
        state
            .prepare(
                op.force(vec![0.5; 3 * n]).unwrap(),
                0.125,
                limits(&op),
                &mut work
            )
            .unwrap_err(),
        Stokes3Error::Work
    );
    assert_eq!(work.remaining(), 0);
    assert_eq!(state_snapshot(&state), retained);

    let mut allowance = budget();
    let error = state
        .prepare(
            op.force(vec![0.5; 3 * n]).unwrap(),
            0.125,
            Stokes3Limits {
                workspace_values: admitted_workspace - 1,
                ..limits(&op)
            },
            &mut allowance,
        )
        .unwrap_err();
    assert!(
        matches!(error, Stokes3Error::Storage { requested, limit } if requested == admitted_workspace && limit == admitted_workspace - 1)
    );
    assert_eq!(allowance.remaining(), 100_000_000);
    assert_eq!(state_snapshot(&state), retained);

    let cancellation = Stokes3Cancellation::default();
    assert!(!cancellation.is_cancelled());
    cancellation.cancel();
    assert!(cancellation.is_cancelled());
    let mut allowance = Stokes3Budget::with_cancellation(100_000_000, cancellation);
    assert_eq!(
        state
            .prepare(
                op.force(vec![0.5; 3 * n]).unwrap(),
                0.125,
                limits(&op),
                &mut allowance
            )
            .unwrap_err(),
        Stokes3Error::Cancelled
    );
    assert_eq!(allowance.remaining(), 100_000_000);
    assert_eq!(state_snapshot(&state), retained);

    let arbitrary: Vec<_> = (0..3 * n).map(|i| ((i * 13) % 23) as f64 / 7.0).collect();
    let mut allowance = budget();
    let strict = Stokes3Limits {
        momentum: 0.0,
        divergence: 0.0,
        velocity_imaginary: 0.0,
        pressure_imaginary: 0.0,
        work_balance: 0.0,
        ..limits(&op)
    };
    assert!(matches!(
        state.prepare(op.force(arbitrary).unwrap(), 0.13, strict, &mut allowance),
        Err(Stokes3Error::Diagnostic { .. })
    ));
    assert!(allowance.remaining() < 100_000_000);
    assert_eq!(state_snapshot(&state), retained);
}

#[test]
fn wide_exact_mode_admission_counts_the_live_fft_buffers_and_reports_the_peak() {
    let op = operator([3; 3], [3.0; 3], 0.25);
    let n = op.grid().cells();
    // Keep the reciprocal finite and the first nonmean pressure denominator subnormal.
    let timestep = 6e-309;
    let mut planner = rustfft::FftPlanner::<f64>::new();
    let scratch = planner
        .plan_fft_forward(3)
        .get_inplace_scratch_len()
        .max(planner.plan_fft_inverse(3).get_inplace_scratch_len());
    let fft_values = 2 * (3 + scratch);
    let ordinary_workspace = 16 * n + fft_values;
    let exact_workspace = 8 * n + fft_values + ::stokes::BACKWARD_EULER_EXACT_WORKSPACE_VALUES;
    assert!(exact_workspace > ordinary_workspace);

    let mut state = op.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    let original = state_snapshot(&state);
    let force = || op.force(vec![0.0; 3 * n]).unwrap();
    let policy = |workspace_values| Stokes3Limits {
        workspace_values,
        ..limits(&op)
    };
    let ordinary = state
        .prepare(force(), 0.25, policy(ordinary_workspace), &mut budget())
        .unwrap();
    assert_eq!(ordinary.receipt().workspace_values(), ordinary_workspace);
    let ordinary_operations = ordinary.receipt().operations();
    drop(ordinary);

    let limit = exact_workspace - 1;
    let mut allowance = budget();
    let before = allowance.remaining();
    assert_eq!(
        state
            .prepare(force(), timestep, policy(limit), &mut allowance)
            .unwrap_err(),
        Stokes3Error::Storage {
            requested: exact_workspace,
            limit,
        }
    );
    // Three source blocks, three forward FFTs, then the first two modes.
    let spent_at_exact_mode = 6 * n + 2;
    assert_eq!(before - allowance.remaining(), spent_at_exact_mode as u64);
    assert_eq!(state_snapshot(&state), original);

    let exact = state
        .prepare(force(), timestep, policy(exact_workspace), &mut budget())
        .unwrap();
    assert_eq!(exact.receipt().workspace_values(), exact_workspace);
    assert_eq!(exact.receipt().operations(), ordinary_operations);
    assert_eq!(exact.candidate().velocity().as_slice(), vec![0.0; 3 * n]);
    assert_eq!(exact.candidate().pressure().as_slice(), vec![0.0; n]);
    drop(exact);
    assert_eq!(state_snapshot(&state), original);
}

#[test]
fn compact_exact_mode_admission_honors_selected_storage_and_the_ordinary_cap() {
    use ::stokes::{
        BACKWARD_EULER_EXACT_WORKSPACE_VALUES, BackwardEulerError, Complex64, StaggeredMode,
        solve_backward_euler_mode_with_admission,
    };

    let timestep = 0.25;
    let side = 4;
    let op = operator([side; 3], [4.0; 3], 0.25);
    let n = op.grid().cells();
    let mut velocity = vec![0.0; 3 * n];
    for cell in 0..n {
        let word = if (cell % side + cell / side % side).is_multiple_of(2) {
            1.0
        } else {
            -1.0
        };
        velocity[cell] = word;
        velocity[n + cell] = -word;
    }
    let real = |value| Complex64::new(value, 0.0);
    let nyquist = StaggeredMode::NonMean {
        gradient: [-2.0, -2.0, 0.0].map(real),
        viscous_rate: 2.0,
    };
    let mut compact_words = None;
    solve_backward_euler_mode_with_admission::<BackwardEulerError>(
        nyquist,
        [n as f64, -(n as f64), 0.0].map(real),
        timestep,
        |words| {
            assert!(compact_words.replace(words).is_none());
            Ok(())
        },
    )
    .unwrap();
    let compact_words = compact_words.expect("transverse Nyquist mode admits exact scratch");
    assert!(compact_words < BACKWARD_EULER_EXACT_WORKSPACE_VALUES);

    let mut planner = rustfft::FftPlanner::<f64>::new();
    let scratch = planner
        .plan_fft_forward(side)
        .get_inplace_scratch_len()
        .max(planner.plan_fft_inverse(side).get_inplace_scratch_len());
    let fft_values = 2 * (side + scratch);
    let ordinary_peak = 16 * n + fft_values;
    let compact_peak = 8 * n + fft_values + compact_words;
    let wide_peak = 8 * n + fft_values + BACKWARD_EULER_EXACT_WORKSPACE_VALUES;
    assert!(compact_peak < ordinary_peak && ordinary_peak < wide_peak);

    let expected = velocity.iter().map(|word| word / 1.5).collect::<Vec<_>>();
    let mut state = op.state(velocity, vec![0.0; n], 0.0).unwrap();
    let original = state_snapshot(&state);
    let force = || op.force(vec![0.0; 3 * n]).unwrap();
    let policy = |workspace_values| Stokes3Limits {
        workspace_values,
        ..limits(&op)
    };
    let mut allowance = budget();
    let before = allowance.remaining();
    assert_eq!(
        state
            .prepare(force(), timestep, policy(ordinary_peak - 1), &mut allowance)
            .unwrap_err(),
        Stokes3Error::Storage {
            requested: ordinary_peak,
            limit: ordinary_peak - 1,
        }
    );
    assert_eq!(allowance.remaining(), before);
    assert_eq!(state_snapshot(&state), original);

    let prepared = state
        .prepare(force(), timestep, policy(ordinary_peak), &mut budget())
        .unwrap();
    assert_eq!(prepared.receipt().workspace_values(), ordinary_peak);
    assert_eq!(prepared.candidate().velocity().as_slice(), expected);
    assert_eq!(prepared.candidate().pressure().as_slice(), vec![0.0; n]);
    drop(prepared);
    assert_eq!(state_snapshot(&state), original);
}

#[test]
fn field_admission_rejects_wrong_shape_nonfinite_words_and_pressure_gauge() {
    let op = operator([3, 4, 5], [3.0, 4.0, 5.0], 0.25);
    let n = op.grid().cells();
    assert_eq!(
        op.velocity(vec![0.0; 3 * n - 1]).unwrap_err(),
        Stokes3Error::Shape {
            expected: 3 * n,
            actual: 3 * n - 1
        }
    );
    assert_eq!(
        op.force(vec![0.0; 3 * n + 1]).unwrap_err(),
        Stokes3Error::Shape {
            expected: 3 * n,
            actual: 3 * n + 1
        }
    );
    assert_eq!(
        op.pressure(vec![0.0; n - 1]).unwrap_err(),
        Stokes3Error::Shape {
            expected: n,
            actual: n - 1
        }
    );
    for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let mut face = vec![0.0; 3 * n];
        face[n + 1] = value;
        assert_eq!(
            op.velocity(face.clone()).unwrap_err(),
            Stokes3Error::Nonfinite { index: n + 1 }
        );
        assert_eq!(
            op.force(face).unwrap_err(),
            Stokes3Error::Nonfinite { index: n + 1 }
        );
        let mut pressure = vec![0.0; n];
        pressure[7] = value;
        assert_eq!(
            op.pressure(pressure).unwrap_err(),
            Stokes3Error::Nonfinite { index: 7 }
        );
    }
    assert_eq!(op.pressure(vec![1.0; n]).unwrap_err(), Stokes3Error::Gauge);
    let mut pressure = vec![1.0; n];
    pressure[0] = -0.0;
    assert!(op.pressure(pressure).is_ok());
}

#[test]
fn equal_geometry_does_not_authorize_fields_from_another_operator() {
    let first = operator([3, 4, 5], [3.0, 4.0, 5.0], 0.25);
    let second = operator([3, 4, 5], [3.0, 4.0, 5.0], 0.25);
    let n = first.grid().cells();
    let u = second.velocity(vec![0.0; 3 * n]).unwrap();
    let p = second.pressure(vec![0.0; n]).unwrap();
    assert_eq!(first.gradient(&p).unwrap_err(), Stokes3Error::Owner);
    assert_eq!(first.divergence(&u).unwrap_err(), Stokes3Error::Owner);
    assert_eq!(first.viscous(&u).unwrap_err(), Stokes3Error::Owner);
    assert!(std::ptr::eq(u.operator(), &second));
    assert!(std::ptr::eq(p.operator(), &second));
    let own_u = first.velocity(vec![0.0; 3 * n]).unwrap();
    let own_p = first.pressure(vec![0.0; n]).unwrap();
    let own_f = first.force(vec![0.0; 3 * n]).unwrap();
    assert_eq!(
        first
            .measure(&u, &own_u, &own_p, &own_f, 0.1, &mut budget())
            .unwrap_err(),
        Stokes3Error::Owner
    );
    assert_eq!(
        first
            .measure(&own_u, &own_u, &p, &own_f, 0.1, &mut budget())
            .unwrap_err(),
        Stokes3Error::Owner
    );
    let mut state = first.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    let retained = state_snapshot(&state);
    let mut allowance = budget();
    assert_eq!(
        state
            .prepare(
                second.force(vec![0.0; 3 * n]).unwrap(),
                0.1,
                limits(&first),
                &mut allowance
            )
            .unwrap_err(),
        Stokes3Error::Owner
    );
    assert_eq!(allowance.remaining(), 100_000_000);
    assert_eq!(state_snapshot(&state), retained);
}

#[test]
fn invalid_time_limits_geometry_and_extreme_arithmetic_refuse_without_installation() {
    for viscosity in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        let grid = Grid3::new(
            [3; 3],
            [3.0; 3],
            GridLimits {
                cells: 27,
                faces: 81,
            },
        )
        .unwrap();
        assert_eq!(
            PeriodicStokes3::new(grid, viscosity).unwrap_err(),
            Stokes3Error::Viscosity
        );
    }
    for lengths in [[3e-200, 3e200, 3.0], [3e200, 3e-200, 3.0]] {
        let grid = Grid3::new(
            [3; 3],
            lengths,
            GridLimits {
                cells: 27,
                faces: 81,
            },
        )
        .unwrap();
        assert!(matches!(
            PeriodicStokes3::new(grid, 0.25),
            Err(Stokes3Error::Geometry { .. })
        ));
    }
    let op = operator([3; 3], [3.0; 3], 0.25);
    let n = op.grid().cells();
    for time in [-1.0, f64::NAN, f64::INFINITY] {
        assert_eq!(
            op.state(vec![0.0; 3 * n], vec![0.0; n], time).unwrap_err(),
            Stokes3Error::Time
        );
    }
    let mut state = op.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    let retained = state_snapshot(&state);
    for timestep in [0.0, -1.0, f64::NAN, f64::INFINITY, f64::from_bits(1)] {
        let mut allowance = budget();
        assert_eq!(
            state
                .prepare(
                    op.force(vec![0.0; 3 * n]).unwrap(),
                    timestep,
                    limits(&op),
                    &mut allowance
                )
                .unwrap_err(),
            Stokes3Error::Time
        );
        assert_eq!(allowance.remaining(), 100_000_000);
        assert_eq!(state_snapshot(&state), retained);
    }
    for field in 0..5 {
        for invalid in [-1.0, f64::NAN, f64::INFINITY] {
            let mut policy = limits(&op);
            match field {
                0 => policy.momentum = invalid,
                1 => policy.divergence = invalid,
                2 => policy.velocity_imaginary = invalid,
                3 => policy.pressure_imaginary = invalid,
                _ => policy.work_balance = invalid,
            }
            assert_eq!(
                state
                    .prepare(
                        op.force(vec![0.0; 3 * n]).unwrap(),
                        0.1,
                        policy,
                        &mut budget()
                    )
                    .unwrap_err(),
                Stokes3Error::Limits
            );
            assert_eq!(state_snapshot(&state), retained);
        }
    }
    assert!(matches!(
        state.prepare(
            op.force(vec![0.0; 3 * n]).unwrap(),
            f64::MAX,
            limits(&op),
            &mut budget()
        ),
        Err(Stokes3Error::Arithmetic(Stokes3Stage::Symbol))
    ));
    assert_eq!(state_snapshot(&state), retained);
    assert!(matches!(
        state.prepare(
            op.force(vec![f64::MAX; 3 * n]).unwrap(),
            2.0,
            limits(&op),
            &mut budget()
        ),
        Err(Stokes3Error::Arithmetic(Stokes3Stage::Source))
    ));
    assert_eq!(state_snapshot(&state), retained);
    let mut initial = vec![0.0; 3 * n];
    initial[0] = 16.0;
    let mut short_step = op.state(initial, vec![0.0; n], 0.0).unwrap();
    let short_step_source = state_snapshot(&short_step);
    assert!(matches!(
        short_step.prepare(
            op.force(vec![0.0; 3 * n]).unwrap(),
            1e-308,
            limits(&op),
            &mut budget()
        ),
        Err(Stokes3Error::Arithmetic(Stokes3Stage::Transform))
    ));
    assert_eq!(state_snapshot(&short_step), short_step_source);
    let mut late = op.state(vec![0.0; 3 * n], vec![0.0; n], f64::MAX).unwrap();
    let retained = state_snapshot(&late);
    assert_eq!(
        late.prepare(
            op.force(vec![0.0; 3 * n]).unwrap(),
            1.0,
            limits(&op),
            &mut budget()
        )
        .unwrap_err(),
        Stokes3Error::Time
    );
    assert_eq!(state_snapshot(&late), retained);
}

#[test]
fn complete_diagnostics_expose_wrong_pressure_even_with_exact_velocity_and_energy() {
    let geometry = Coordinates::new([3, 4, 5], [3.0, 4.0, 5.0]);
    let op = operator(geometry.shape, [3.0, 4.0, 5.0], 0.25);
    let p: Vec<_> = (0..geometry.n)
        .map(|i| ((i * 7) % 17) as f64 / 4.0)
        .collect();
    let force = op.force(geometry.gradient(&p)).unwrap();
    let u = op.velocity(vec![1.0; 3 * geometry.n]).unwrap();
    let wrong_pressure = op.pressure(vec![0.0; geometry.n]).unwrap();
    let diagnostic = op
        .measure(&u, &u, &wrong_pressure, &force, 0.125, &mut budget())
        .unwrap();
    let expected = geometry.momentum(
        u.as_slice(),
        u.as_slice(),
        wrong_pressure.as_slice(),
        force.as_slice(),
        0.25,
        0.125,
    );
    assert_close(diagnostic.momentum_residual(), &expected, 0.0);
    assert!(diagnostic.maximum_momentum() > 1.0);
    assert_eq!(diagnostic.maximum_divergence(), 0.0);
    assert_eq!(diagnostic.work().energy, diagnostic.work().old_energy);
    assert_eq!(diagnostic.work().temporal_dissipation, 0.0);
    assert_eq!(diagnostic.work().viscous_dissipation, 0.0);
    assert!(diagnostic.work().defect.abs() < 1e-12);
    let correct = op.pressure(p).unwrap();
    let diagnostic = op
        .measure(&u, &u, &correct, &force, 0.125, &mut budget())
        .unwrap();
    assert_eq!(diagnostic.maximum_momentum(), 0.0);
}

#[test]
fn a_divergence_only_defect_has_zero_momentum_and_nonzero_pressure_work() {
    let geometry = Coordinates::new([3; 3], [3.0; 3]);
    let viscosity = 0.25;
    let timestep = 0.5;
    let op = operator(geometry.shape, [3.0; 3], viscosity);
    let q: Vec<_> = (0..geometry.n)
        .map(|i| ((i * 7) % 13) as f64 - 6.0)
        .collect();
    let old = op.velocity(vec![0.0; 3 * geometry.n]).unwrap();
    let u = op.velocity(geometry.gradient(&q)).unwrap();
    let laplacian = geometry.viscous(&q, viscosity);
    let mut p: Vec<_> = q
        .iter()
        .zip(laplacian)
        .map(|(q, laplacian)| -q / timestep + laplacian)
        .collect();
    let gauge = p[0];
    for value in &mut p {
        *value -= gauge;
    }
    let pressure = op.pressure(p).unwrap();
    let force = op.force(vec![0.0; 3 * geometry.n]).unwrap();
    let diagnostic = op
        .measure(&old, &u, &pressure, &force, timestep, &mut budget())
        .unwrap();
    let divergence = geometry.divergence(u.as_slice());
    assert_eq!(diagnostic.maximum_momentum(), 0.0);
    assert_close(diagnostic.divergence(), &divergence, 0.0);
    assert!(diagnostic.maximum_divergence() > 1.0);
    let volume = geometry.h.into_iter().product::<f64>();
    let work = diagnostic.work();
    assert_eq!(work.old_energy, 0.0);
    assert_eq!(work.energy, 0.5 * volume * dot(u.as_slice(), u.as_slice()));
    assert_eq!(work.temporal_dissipation, work.energy);
    assert_eq!(
        work.viscous_dissipation,
        geometry.dissipation(u.as_slice(), viscosity)
    );
    assert_eq!(work.force_work, 0.0);
    assert_eq!(work.residual_work, 0.0);
    assert_eq!(
        work.pressure_work,
        timestep * volume * dot(pressure.as_slice(), &divergence)
    );
    assert!(work.pressure_work > 0.0);
    assert_eq!(work.defect, 0.0);
    assert_eq!(
        work.energy + work.temporal_dissipation + timestep * work.viscous_dissipation,
        work.pressure_work
    );
}

#[test]
fn physical_work_survives_raw_square_underflow_and_overflow() {
    for (lengths, viscosity, amplitude, expected_energy) in [
        ([3e100; 3], 1.0, 1e-170, 4.05e-39),
        ([3e-50; 3], 1e-100, 1e160, 4.05e171),
    ] {
        let op = operator([3; 3], lengths, viscosity);
        let u = op.velocity(vec![amplitude; 81]).unwrap();
        let p = op.pressure(vec![0.0; 27]).unwrap();
        let force = op.force(vec![0.0; 81]).unwrap();
        let diagnostic = op.measure(&u, &u, &p, &force, 1.0, &mut budget()).unwrap();
        let work = diagnostic.work();
        assert!((work.energy / expected_energy - 1.0).abs() < 2e-15);
        assert_eq!(work.old_energy, work.energy);
        assert_eq!(work.temporal_dissipation, 0.0);
        assert_eq!(work.viscous_dissipation, 0.0);
        assert_eq!(work.force_work, 0.0);
        assert_eq!(work.residual_work, 0.0);
        assert_eq!(work.pressure_work, 0.0);
        assert_eq!(work.defect, 0.0);
        assert_eq!(diagnostic.maximum_momentum(), 0.0);
        assert_eq!(diagnostic.maximum_divergence(), 0.0);
    }
}

#[test]
fn weighted_nonzero_dissipation_and_signed_force_cancellation_keep_the_work_identity() {
    for (spacing_power, amplitude_power) in [(330, -565), (-170, 550)] {
        let h = 2.0_f64.powi(spacing_power);
        let viscosity = 2.0_f64.powi(2 * spacing_power);
        let amplitude = 2.0_f64.powi(amplitude_power);
        let geometry = Coordinates::new([3; 3], [3.0 * h; 3]);
        let op = operator([3; 3], [3.0 * h; 3], viscosity);
        let mut values = vec![0.0; 81];
        geometry.each(|cell, [x, _, _]| {
            for component in 0..3 {
                values[component * 27 + cell] = (x as f64 - 1.0) * amplitude;
            }
        });
        let u = op.velocity(values).unwrap();
        let pressure = op.pressure(vec![0.0; 27]).unwrap();
        let force = op.force(vec![amplitude; 81]).unwrap();
        let diagnostic = op
            .measure(&u, &u, &pressure, &force, 1.0, &mut budget())
            .unwrap();
        let weighted_square = 2.0_f64.powi(3 * spacing_power + 2 * amplitude_power);
        let work = diagnostic.work();
        assert_eq!(work.old_energy, 27.0 * weighted_square);
        assert_eq!(work.energy, work.old_energy);
        assert_eq!(work.temporal_dissipation, 0.0);
        // Each three-cell line contributes 1²+1²+(-2)²; there are 27 lines.
        assert_eq!(work.viscous_dissipation, 162.0 * weighted_square);
        assert_eq!(work.force_work, 0.0);
        assert_eq!(work.residual_work, work.viscous_dissipation);
        assert_eq!(work.pressure_work, 0.0);
        assert_eq!(work.defect, 0.0);
    }
}

#[test]
fn analytic_continuum_face_averages_refine_in_all_components_and_gauged_pressure() {
    let viscosity = 0.2;
    let timestep = 1e-5;
    let mut errors = [Vec::new(), Vec::new(), Vec::new(), Vec::new()];
    for size in [12, 24, 48] {
        let shape = [size; 3];
        let op = operator(shape, [TAU; 3], viscosity);
        let n = op.grid().cells();
        let initial = fixtures::velocity(shape, 0.0);
        let initial_divergence = Coordinates::new(shape, [TAU; 3]).divergence(&initial);
        assert!(maximum(&initial_divergence) < 1e-13);
        let mut state = op
            .state(initial, fixtures::pressure(shape, 0.0), 0.0)
            .unwrap();
        let outcome = state
            .prepare(
                op.force(fixtures::force(shape, viscosity, timestep))
                    .unwrap(),
                timestep,
                limits(&op),
                &mut budget(),
            )
            .unwrap()
            .commit();
        let continuum_u = fixtures::velocity(shape, timestep);
        let continuum_p = fixtures::pressure(shape, timestep);
        let (discrete_u, discrete_p) = fixtures::cube_discrete_step(size, viscosity, timestep);
        for (component, component_errors) in errors.iter_mut().enumerate().take(3) {
            let range = component * n..(component + 1) * n;
            let actual = &outcome.committed().velocity().as_slice()[range.clone()];
            let refinement_error = rms_error(actual, &continuum_u[range.clone()]);
            let measured_solve_error = rms_error(actual, &discrete_u[range]);
            assert!(refinement_error > 0.0);
            assert!(
                measured_solve_error < 0.01 * refinement_error,
                "component {component}, n={size}: solve {measured_solve_error}, refinement {refinement_error}"
            );
            component_errors.push(refinement_error);
        }
        let refinement_error = rms_error(outcome.committed().pressure().as_slice(), &continuum_p);
        let measured_solve_error =
            rms_error(outcome.committed().pressure().as_slice(), &discrete_p);
        assert!(
            measured_solve_error < 0.01 * refinement_error,
            "pressure n={size}: solve {measured_solve_error}, refinement {refinement_error}"
        );
        errors[3].push(refinement_error);
        assert_eq!(outcome.committed().pressure().as_slice()[0], 0.0);
        assert!(outcome.receipt().diagnostics().maximum_divergence() < 1e-12);
    }
    for (component, errors) in errors.iter().enumerate() {
        for pair in errors.windows(2) {
            let ratio = pair[0] / pair[1];
            assert!(
                (3.5..4.15).contains(&ratio),
                "component/pressure {component}: {errors:?}, ratio {ratio}"
            );
        }
    }
}

#[test]
fn independently_forced_finite_modes_refine_in_time_without_a_spatial_floor() {
    let shape = [5, 6, 7];
    let geometry = Coordinates::new(shape, [TAU; 3]);
    let op = operator(shape, [TAU; 3], 0.1);
    let (_, mode) = fixtures::velocity_modes(shape);
    let pressure_mode = fixtures::pressure(shape, 0.0);
    let pressure_gradient = geometry.gradient(&pressure_mode);
    let decay_rate = 0.1 * fixtures::discrete_eigenvalue(shape, [1, 2, 1]);
    assert!(maximum(&geometry.divergence(&mode)) < 1e-14);
    let mut errors = [Vec::new(), Vec::new(), Vec::new()];
    for steps in [8, 16, 32] {
        let timestep = 1.0 / steps as f64;
        let mut state = op.state(mode.clone(), pressure_mode.clone(), 0.0).unwrap();
        let mut amplitude = 1.0;
        for step in 1..=steps {
            let time = step as f64 * timestep;
            let decay = (-time).exp();
            let force: Vec<_> = mode
                .iter()
                .zip(&pressure_gradient)
                .map(|(u, g)| decay * ((decay_rate - 1.0) * u + g))
                .collect();
            state
                .prepare(
                    op.force(force).unwrap(),
                    timestep,
                    limits(&op),
                    &mut budget(),
                )
                .unwrap()
                .commit();
            amplitude =
                (amplitude + timestep * decay * (decay_rate - 1.0)) / (1.0 + timestep * decay_rate);
            let pressure_expected: Vec<_> = pressure_mode.iter().map(|p| decay * p).collect();
            assert_close(
                state.current().pressure().as_slice(),
                &pressure_expected,
                2e-12,
            );
            assert_eq!(state.current().step(), step as u64);
        }
        let exact: Vec<_> = mode.iter().map(|u| (-1.0_f64).exp() * u).collect();
        let discrete: Vec<_> = mode.iter().map(|u| amplitude * u).collect();
        for (component, component_errors) in errors.iter_mut().enumerate() {
            let range = component * geometry.n..(component + 1) * geometry.n;
            let actual = &state.current().velocity().as_slice()[range.clone()];
            let refinement_error = rms_error(actual, &exact[range.clone()]);
            assert!(rms_error(actual, &discrete[range]) < 0.01 * refinement_error);
            component_errors.push(refinement_error);
        }
        assert_eq!(state.current().time(), 1.0);
    }
    for errors in errors {
        for pair in errors.windows(2) {
            assert!((1.8..2.1).contains(&(pair[0] / pair[1])), "{errors:?}");
        }
    }
}

#[test]
fn actual_continuum_forcing_refines_in_time_against_an_independent_semidiscrete_response() {
    let size = 12;
    let shape = [size; 3];
    let viscosity = 0.2;
    let final_time = 0.25;
    let op = operator(shape, [TAU; 3], viscosity);
    let n = op.grid().cells();
    let (low, high) = fixtures::velocity_modes(shape);
    let mu_low = viscosity * fixtures::discrete_eigenvalue(shape, [1, 0, 1]);
    let mu_high = viscosity * fixtures::discrete_eigenvalue(shape, [1, 2, 1]);
    let (semidiscrete_u, semidiscrete_p) =
        fixtures::cube_semidiscrete_response(size, viscosity, final_time);
    let pressure_scale = fixtures::sinc(TAU / (2.0 * size as f64)).powi(2);
    let mut errors = [Vec::new(), Vec::new(), Vec::new()];
    for steps in [4, 8, 16] {
        let timestep = final_time / steps as f64;
        let mut state = op
            .state(
                fixtures::velocity(shape, 0.0),
                fixtures::pressure(shape, 0.0),
                0.0,
            )
            .unwrap();
        let mut low_amplitude = 1.0;
        let mut high_amplitude = 1.0;
        for step in 1..=steps {
            let endpoint = step as f64 * timestep;
            let decay = (-endpoint).exp();
            state
                .prepare(
                    op.force(fixtures::force(shape, viscosity, endpoint))
                        .unwrap(),
                    timestep,
                    limits(&op),
                    &mut budget(),
                )
                .unwrap()
                .commit();
            low_amplitude = (low_amplitude + timestep * decay * (2.0 * viscosity - 1.0))
                / (1.0 + timestep * mu_low);
            high_amplitude = (high_amplitude + timestep * decay * (6.0 * viscosity - 1.0))
                / (1.0 + timestep * mu_high);
            let pressure_expected: Vec<_> = fixtures::pressure(shape, endpoint)
                .into_iter()
                .map(|p| p / pressure_scale)
                .collect();
            assert_close(
                state.current().pressure().as_slice(),
                &pressure_expected,
                2e-12,
            );
        }
        let recurrence: Vec<_> = low
            .iter()
            .zip(&high)
            .map(|(low, high)| low_amplitude * low + high_amplitude * high)
            .collect();
        for (component, component_errors) in errors.iter_mut().enumerate() {
            let range = component * n..(component + 1) * n;
            let actual = &state.current().velocity().as_slice()[range.clone()];
            let time_error = rms_error(actual, &semidiscrete_u[range.clone()]);
            let measured_solve_error = rms_error(actual, &recurrence[range]);
            assert!(time_error > 0.0);
            assert!(
                measured_solve_error < 0.01 * time_error,
                "component {component}, steps {steps}: solve {measured_solve_error}, time {time_error}"
            );
            component_errors.push(time_error);
        }
        assert_close(
            state.current().pressure().as_slice(),
            &semidiscrete_p,
            2e-12,
        );
        assert_eq!(state.current().time(), final_time);
    }
    for (component, errors) in errors.iter().enumerate() {
        for pair in errors.windows(2) {
            assert!(
                (1.8..2.1).contains(&(pair[0] / pair[1])),
                "component {component}: {errors:?}"
            );
        }
    }
}
