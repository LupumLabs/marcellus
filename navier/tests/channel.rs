use navier::cartesian::{Axis, Channel2, ChannelError, ChannelWall, GridLimits, ProjectionError};
use proptest::prelude::*;

#[path = "channel/transient.rs"]
mod transient;

fn channel(shape: [usize; 2], lengths: [f64; 2], viscosity: f64) -> Channel2 {
    Channel2::new(
        shape,
        lengths,
        viscosity,
        GridLimits {
            cells: 4096,
            faces: 8192,
        },
    )
    .unwrap()
}

fn index(op: &Channel2, axis: Axis, x: usize, y: usize) -> usize {
    let cell = y * op.grid().shape()[0] + x;
    op.grid()
        .faces()
        .position(|f| f.axis() == axis && f.tail() == cell)
        .unwrap()
}

// Central second differences with explicit odd tangential ghost velocities.
fn dense_viscosity(op: &Channel2) -> Vec<Vec<f64>> {
    let [nx, ny] = op.grid().shape();
    let [hx, hy] = op.grid().spacing();
    let rx = op.viscosity() / hx / hx;
    let ry = op.viscosity() / hy / hy;
    let mut matrix = vec![vec![0.0; op.grid().face_count()]; op.grid().face_count()];
    for (i, face) in op.grid().faces().enumerate() {
        let x = face.tail() % nx;
        let y = face.tail() / nx;
        let rows = ny - usize::from(face.axis() == Axis::Y);
        matrix[i][i] = 2.0 * rx + 2.0 * ry;
        for neighbour in [(x + nx - 1) % nx, (x + 1) % nx] {
            matrix[i][index(op, face.axis(), neighbour, y)] -= rx;
        }
        if y > 0 {
            matrix[i][index(op, face.axis(), x, y - 1)] -= ry;
        } else if face.axis() == Axis::X {
            matrix[i][i] += ry;
        }
        if y + 1 < rows {
            matrix[i][index(op, face.axis(), x, y + 1)] -= ry;
        } else if face.axis() == Axis::X {
            matrix[i][i] += ry;
        }
    }
    matrix
}

fn multiply(matrix: &[Vec<f64>], values: &[f64]) -> Vec<f64> {
    matrix
        .iter()
        .map(|row| row.iter().zip(values).map(|(a, b)| a * b).sum())
        .collect()
}

fn solve(mut matrix: Vec<Vec<f64>>, mut rhs: Vec<f64>) -> Vec<f64> {
    let n = rhs.len();
    for k in 0..n {
        let pivot = (k..n)
            .max_by(|&i, &j| matrix[i][k].abs().total_cmp(&matrix[j][k].abs()))
            .unwrap();
        matrix.swap(k, pivot);
        rhs.swap(k, pivot);
        assert!(matrix[k][k].abs() > 1e-14);
        for i in k + 1..n {
            let factor = matrix[i][k] / matrix[k][k];
            let (earlier, later) = matrix.split_at_mut(i);
            for (value, pivot_value) in later[0][k..].iter_mut().zip(&earlier[k][k..]) {
                *value -= factor * pivot_value;
            }
            rhs[i] -= factor * rhs[k];
        }
    }
    for k in (0..n).rev() {
        for j in k + 1..n {
            rhs[k] -= matrix[k][j] * rhs[j];
        }
        rhs[k] /= matrix[k][k];
    }
    rhs
}

#[test]
fn admission_binds_fields_and_keeps_wall_geometry_active_for_one_row() {
    let op = channel([3, 1], [6.0, 1.0], 0.25);
    assert_eq!(op.projection().inverse_spacing(Axis::Y), None);
    assert_eq!(op.rate(Axis::Y), 0.25);
    let velocity = op.velocity(vec![2.0; 3]).unwrap();
    assert!(std::ptr::eq(velocity.channel(), &op));
    assert!(std::ptr::eq(
        velocity.face_velocity().operator(),
        op.projection()
    ));
    let applied = velocity.viscous().unwrap();
    assert!(std::ptr::eq(applied.channel(), &op));
    assert_eq!(applied.as_slice(), &[-2.0; 3]);
    assert_eq!(applied.receipt().interior_dissipation(), 0.0);
    assert_eq!(applied.receipt().wall_dissipation(), 24.0);
    for wall in [ChannelWall::Lower, ChannelWall::Upper] {
        assert_eq!(applied.receipt().wall_momentum_rate(wall, Axis::X), -6.0);
        assert_eq!(applied.receipt().wall_momentum_rate(wall, Axis::Y), 0.0);
    }
    assert!(matches!(
        op.velocity(vec![0.0; 2]),
        Err(ChannelError::Projection(ProjectionError::Shape { .. }))
    ));
    assert!(matches!(
        op.velocity(vec![f64::NAN; 3]),
        Err(ChannelError::Projection(ProjectionError::Nonfinite { .. }))
    ));
}

#[test]
fn invalid_viscosity_geometry_and_unrepresentable_wall_rates_refuse() {
    let limits = GridLimits {
        cells: 30,
        faces: 60,
    };
    for nu in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        assert_eq!(
            Channel2::new([3, 2], [3.0, 2.0], nu, limits).unwrap_err(),
            ChannelError::Viscosity
        );
    }
    for shape in [[0, 2], [2, 2], [3, 0], [31, 1], [usize::MAX, 2]] {
        assert!(matches!(
            Channel2::new(shape, [3.0, 2.0], 1.0, limits),
            Err(ChannelError::Grid(_))
        ));
    }
    for (lengths, viscosity) in [
        ([3.0, 1.0], 1e308),
        ([3.0, 1e-200], 1.0),
        ([3.0, 1e200], 1.0),
    ] {
        assert!(matches!(
            Channel2::new([3, 1], lengths, viscosity, limits),
            Err(ChannelError::Rate { .. })
        ));
    }
}

#[test]
fn arbitrary_velocity_matches_independent_ghost_stencil() {
    for shape in [[3, 1], [3, 2], [4, 3], [7, 5]] {
        let op = channel(shape, [2.0 * shape[0] as f64, shape[1] as f64], 0.25);
        let input: Vec<_> = (0..op.grid().face_count())
            .map(|i| (i as f64 - 7.0) / 4.0)
            .collect();
        let expected = multiply(&dense_viscosity(&op), &input);
        let velocity = op.velocity(input).unwrap();
        let result = velocity.viscous().unwrap();
        for (actual, expected) in result.as_slice().iter().zip(expected) {
            assert_eq!(*actual, -expected);
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn signed_work_and_wall_momentum_balance(words in prop::collection::vec(-32i32..33, 28)) {
        let op = channel([4, 4], [8.0, 4.0], 0.25);
        let values: Vec<_> = words.into_iter().map(|v| f64::from(v) / 4.0).collect();
        let velocity = op.velocity(values).unwrap();
        let result = velocity.viscous().unwrap();
        let work: f64 = velocity.as_slice().iter().zip(result.as_slice()).map(|(a,b)| a*b).sum();
        let receipt = result.receipt();
        prop_assert_eq!(op.grid().cell_area() * work, -receipt.dissipation());
        prop_assert!(receipt.dissipation() >= 0.0);
        for axis in [Axis::X, Axis::Y] {
            let rate: f64 = op.grid().faces().zip(result.as_slice()).filter(|(f,_)| f.axis() == axis)
                .map(|(_,v)| v).sum();
            prop_assert_eq!(op.grid().cell_area() * rate,
                receipt.wall_momentum_rate(ChannelWall::Lower, axis)
                + receipt.wall_momentum_rate(ChannelWall::Upper, axis));
        }
    }
}

#[test]
fn zero_and_extreme_velocities_preserve_source_on_every_outcome() {
    let op = channel([3, 2], [3.0, 2.0], 1.0);
    let count = op.grid().face_count();
    let zero = op.velocity(vec![0.0; count]).unwrap().viscous().unwrap();
    assert!(zero.as_slice().iter().all(|&v| v == 0.0));
    assert_eq!(zero.receipt().dissipation(), 0.0);
    for amplitude in [1e200, f64::MAX] {
        let input: Vec<_> = (0..count)
            .map(|i| if i % 2 == 0 { amplitude } else { -amplitude })
            .collect();
        let words: Vec<_> = input.iter().map(|v| v.to_bits()).collect();
        let velocity = op.velocity(input).unwrap();
        assert!(matches!(
            velocity.viscous(),
            Err(ChannelError::Arithmetic(_))
        ));
        assert_eq!(
            velocity
                .as_slice()
                .iter()
                .map(|v| v.to_bits())
                .collect::<Vec<_>>(),
            words
        );
    }
}

#[test]
fn both_staggered_components_refine_for_two_dimensional_smooth_fields() {
    let mut errors = [Vec::new(), Vec::new()];
    for n in [8, 16, 32] {
        let op = channel([n, n], [2.0, 1.0], 0.5);
        let [hx, hy] = op.grid().spacing();
        let input: Vec<_> = op
            .grid()
            .faces()
            .map(|f| {
                let x = f.tail() % n;
                let y = f.tail() / n;
                let (x, y) = match f.axis() {
                    Axis::X => ((x as f64 + 1.0) * hx, (y as f64 + 0.5) * hy),
                    Axis::Y => ((x as f64 + 0.5) * hx, (y as f64 + 1.0) * hy),
                };
                let along = match f.axis() {
                    Axis::X => (std::f64::consts::PI * x).sin(),
                    Axis::Y => (std::f64::consts::PI * x).cos(),
                };
                along * (std::f64::consts::PI * y).sin()
            })
            .collect();
        let velocity = op.velocity(input).unwrap();
        let result = velocity.viscous().unwrap();
        for (component, axis) in [Axis::X, Axis::Y].into_iter().enumerate() {
            let error = op
                .grid()
                .faces()
                .zip(velocity.as_slice())
                .zip(result.as_slice())
                .filter(|((f, _), _)| f.axis() == axis)
                .map(|((_, u), a)| (a + std::f64::consts::PI.powi(2) * u).abs())
                .fold(0.0, f64::max);
            errors[component].push(error);
        }
    }
    for errors in errors {
        for pair in errors.windows(2) {
            assert!(pair[0] / pair[1] > 3.6);
        }
    }
}

#[test]
fn poiseuille_velocity_flux_shear_and_dissipation_converge() {
    let mut profile_errors = Vec::new();
    let mut flux_errors = Vec::new();
    let mut dissipation_errors = Vec::new();
    for ny in [4, 8, 16] {
        let op = channel([3, ny], [2.0, 1.0], 0.5);
        let forcing: Vec<_> = op
            .grid()
            .faces()
            .map(|f| if f.axis() == Axis::X { 1.0 } else { 0.0 })
            .collect();
        let solution = solve(dense_viscosity(&op), forcing.clone());
        let velocity = op.velocity(solution).unwrap();
        let result = velocity.viscous().unwrap();
        assert!(velocity.face_velocity().divergence().unwrap().maximum() < 1e-12);
        for (a, b) in result.as_slice().iter().zip(&forcing) {
            assert!((a + b).abs() < 1e-11);
        }
        let mut error = 0.0_f64;
        let mut flux = 0.0;
        for j in 0..ny {
            let y = (j as f64 + 0.5) / ny as f64;
            let actual = velocity.as_slice()[index(&op, Axis::X, 0, j)];
            error = error.max((actual - y * (1.0 - y)).abs());
            flux += actual / ny as f64;
        }
        profile_errors.push(error);
        flux_errors.push((flux - 1.0 / 6.0).abs());
        let receipt = result.receipt();
        dissipation_errors.push((receipt.dissipation() - 1.0 / 3.0).abs());
        for wall in [ChannelWall::Lower, ChannelWall::Upper] {
            // Integrated shear balances half the body force, including coarse meshes.
            assert!((receipt.wall_momentum_rate(wall, Axis::X) + 1.0).abs() < 1e-12);
        }
        let work: f64 = forcing
            .iter()
            .zip(velocity.as_slice())
            .map(|(f, u)| f * u * op.grid().cell_area())
            .sum();
        assert!((work - receipt.dissipation()).abs() < 1e-12);
    }
    for errors in [profile_errors, flux_errors, dissipation_errors] {
        for pair in errors.windows(2) {
            assert!(pair[0] / pair[1] > 3.9);
        }
    }
}

#[test]
fn pressure_work_retains_the_divergence_defect() {
    let op = channel([4, 3], [8.0, 3.0], 0.5);
    let velocity = op
        .velocity(
            (0..op.grid().face_count())
                .map(|i| ((i * 7) % 13) as f64 / 4.0 - 1.0)
                .collect(),
        )
        .unwrap();
    // Kinematic pressure for the instantaneous momentum equation, in m²/s².
    let pressure: Vec<_> = (0..op.grid().cells())
        .map(|i| ((i * 5) % 11) as f64 / 2.0)
        .collect();
    let divergence = velocity.face_velocity().divergence().unwrap();
    let defect: f64 = pressure
        .iter()
        .zip(divergence.as_slice())
        .map(|(p, d)| p * d * op.grid().cell_area())
        .sum();
    assert_ne!(defect, 0.0);
    let viscous = velocity.viscous().unwrap();
    let work: f64 = op
        .grid()
        .faces()
        .zip(velocity.as_slice())
        .zip(viscous.as_slice())
        .map(|((face, u), a)| {
            let h = op.grid().spacing()[usize::from(face.axis() == Axis::Y)];
            let gradient = (pressure[face.head()] - pressure[face.tail()]) / h;
            u * (a - gradient) * op.grid().cell_area()
        })
        .sum();
    assert_eq!(work, -viscous.receipt().dissipation() + defect);
}

#[test]
fn coupled_stokes_oracle_exercises_pressure_and_both_velocity_components() {
    let op = channel([4, 3], [4.0, 3.0], 0.5);
    let faces: Vec<_> = op.grid().faces().collect();
    let count = faces.len();
    let n = count + op.grid().cells() - 1;
    let mut system = vec![vec![0.0; n]; n];
    for (i, row) in dense_viscosity(&op).into_iter().enumerate() {
        system[i][..count].copy_from_slice(&row);
    }
    for (i, f) in faces.iter().enumerate() {
        let k = 1.0 / op.grid().spacing()[usize::from(f.axis() == Axis::Y)];
        for (cell, sign) in [(f.tail(), -1.0), (f.head(), 1.0)] {
            if cell != 0 {
                system[i][count + cell - 1] += sign * k;
                system[count + cell - 1][i] += sign * k;
            }
        }
    }
    let mut forcing = vec![0.0; n];
    for (i, value) in forcing[..count].iter_mut().enumerate() {
        *value = ((i * 11) % 17) as f64 - 8.0;
    }
    let solution = solve(system, forcing.clone());
    let velocity = op.velocity(solution[..count].to_vec()).unwrap();
    assert!(velocity.face_velocity().divergence().unwrap().maximum() < 1e-12);
    for axis in [Axis::X, Axis::Y] {
        assert!(
            faces
                .iter()
                .zip(velocity.as_slice())
                .any(|(f, u)| f.axis() == axis && u.abs() > 0.01)
        );
    }
    assert!(solution[count..].iter().any(|p| p.abs() > 0.01));
    let viscous = velocity.viscous().unwrap();
    let pressure = |cell| {
        if cell == 0 {
            0.0
        } else {
            solution[count + cell - 1]
        }
    };
    for (i, face) in faces.iter().enumerate() {
        let gradient = (pressure(face.head()) - pressure(face.tail()))
            / op.grid().spacing()[usize::from(face.axis() == Axis::Y)];
        assert!((-viscous.as_slice()[i] + gradient - forcing[i]).abs() < 1e-12);
    }
    let work: f64 = forcing
        .iter()
        .zip(velocity.as_slice())
        .map(|(f, u)| f * u * op.grid().cell_area())
        .sum();
    assert!((work - viscous.receipt().dissipation()).abs() < 1e-11);
}
