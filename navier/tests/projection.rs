use navier::cartesian::{
    Axis, Boundary, Grid2, GridLimits, Projection2, ProjectionBudget, ProjectionError,
    ProjectionLimits, ProjectionStage,
};
use proptest::prelude::*;

#[path = "projection/gradient_defect.rs"]
mod gradient_defect;

fn operator(shape: [usize; 2], boundary: [Boundary; 2]) -> Projection2 {
    let grid = Grid2::new(
        shape,
        [2.0 * shape[0] as f64, shape[1] as f64],
        boundary,
        GridLimits {
            cells: 4096,
            faces: 8192,
        },
    )
    .unwrap();
    Projection2::new(grid).unwrap()
}

fn limits(iterations: u32) -> ProjectionLimits {
    ProjectionLimits::new(1e-10, 1e-12, iterations).unwrap()
}
fn norm(values: &[f64]) -> f64 {
    values.iter().map(|v| v * v).sum()
}

fn manufactured(op: &Projection2) -> (Vec<f64>, Vec<f64>, Vec<f64>) {
    let nx = op.grid().shape()[0];
    let potential: Vec<_> = (0..op.grid().cells())
        .map(|i| ((i * 7) % 13) as f64 / 4.0)
        .collect();
    let mut base = vec![0.0; op.grid().face_count()];
    for (i, f) in op.grid().faces().enumerate() {
        let flux = match (f.tail(), f.head()) {
            (0, 1) => 1.0,
            (a, b) if a == 1 && b == nx + 1 => 1.0,
            (a, b) if a == nx && b == nx + 1 => -1.0,
            (0, b) if b == nx => -1.0,
            _ => 0.0,
        };
        base[i] = flux / op.inverse_spacing(f.axis()).unwrap();
    }
    let gradient = op.potential(potential.clone()).unwrap().gradient().unwrap();
    let source = base
        .iter()
        .zip(gradient.as_slice())
        .map(|(u, g)| u + g)
        .collect();
    (source, base, potential)
}

#[test]
fn admission_preserves_gauge_shape_and_finite_fields() {
    let op = operator([3, 4], [Boundary::Periodic; 2]);
    assert!(matches!(
        op.velocity(vec![0.0]),
        Err(ProjectionError::Shape { .. })
    ));
    for value in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        assert!(matches!(
            op.velocity(vec![value; op.grid().face_count()]),
            Err(ProjectionError::Nonfinite { index: 0 })
        ));
    }
    assert_eq!(
        op.potential(vec![1.0; 12]).unwrap_err(),
        ProjectionError::Gauge
    );
    for invalid in [-1.0, f64::INFINITY, f64::NAN] {
        assert_eq!(
            ProjectionLimits::new(invalid, 0.0, 1).unwrap_err(),
            ProjectionError::Limits
        );
        assert_eq!(
            ProjectionLimits::new(0.0, invalid, 1).unwrap_err(),
            ProjectionError::Limits
        );
    }
    let p = op.potential(vec![0.0; 12]).unwrap();
    assert!(std::ptr::eq(p.operator(), &op));
    let gradient = p.gradient().unwrap();
    assert!(std::ptr::eq(gradient.operator(), &op));
    assert_eq!(gradient.as_slice(), vec![0.0; 24]);
}

#[test]
fn inverse_spacing_requires_only_active_axes_to_be_representable() {
    let make = |shape, lengths| {
        Grid2::new(
            shape,
            lengths,
            [Boundary::Insulated; 2],
            GridLimits {
                cells: 10,
                faces: 10,
            },
        )
        .unwrap()
    };
    let inactive = Projection2::new(make([1, 3], [f64::from_bits(1), 3.0])).unwrap();
    assert_eq!(inactive.inverse_spacing(Axis::X), None);
    assert_eq!(inactive.inverse_spacing(Axis::Y), Some(1.0));
    assert_eq!(
        Projection2::new(make([3, 1], [f64::from_bits(3), 1e308])).unwrap_err(),
        ProjectionError::Geometry { axis: Axis::X }
    );
}

#[test]
fn unresolved_extreme_scales_refuse_without_installation() {
    let op = operator([3, 1], [Boundary::Insulated; 2]);
    for value in [1e-300, 1e300] {
        let source = vec![value, -value];
        let mut state = op.velocity(source.clone()).unwrap();
        let mut budget = ProjectionBudget::new(10);
        assert!(matches!(
            state.prepare(ProjectionLimits::new(0.0, 0.0, 10).unwrap(), &mut budget),
            Err(ProjectionError::Arithmetic(_))
        ));
        assert_eq!(state.as_slice(), source);
        let mut budget = ProjectionBudget::new(2);
        assert!(matches!(
            state.prepare(ProjectionLimits::new(0.0, 0.0, 0).unwrap(), &mut budget),
            Err(ProjectionError::Residual { iterations: 0, .. })
        ));
        assert_eq!(budget.remaining(), 0);
        assert_eq!(state.as_slice(), source);
    }
}

#[test]
fn manufactured_gradient_is_removed_and_circulation_is_retained() {
    for boundary in [
        [Boundary::Periodic; 2],
        [Boundary::Insulated; 2],
        [Boundary::Periodic, Boundary::Insulated],
    ] {
        let op = operator([5, 4], boundary);
        let (source, base, potential) = manufactured(&op);
        assert_eq!(
            op.velocity(base.clone())
                .unwrap()
                .divergence()
                .unwrap()
                .maximum(),
            0.0
        );
        let mut state = op.velocity(source.clone()).unwrap();
        let mut budget = ProjectionBudget::new(1000);
        let prepared = state.prepare(limits(200), &mut budget).unwrap();
        assert!(prepared.receipt().final_divergence() <= 1e-10);
        assert!(prepared.receipt().relative_energy_change() <= 0.0);
        for (actual, expected) in prepared.candidate().iter().zip(&base) {
            assert!((actual - expected).abs() < 1e-9);
        }
        for (actual, expected) in prepared.potential().as_slice().iter().zip(potential) {
            assert!((actual - expected).abs() < 1e-9);
        }
        let receipt = prepared.receipt();
        assert_eq!(receipt.phases(), 2 + 2 * receipt.iterations());
        assert_eq!(budget.remaining(), 1000 - receipt.phases());
        let outcome = prepared.commit();
        assert_eq!(outcome.retired.as_slice(), source);
        assert_eq!(outcome.potential.as_slice()[0], 0.0);
        let div = state.divergence().unwrap();
        assert!(std::ptr::eq(div.operator(), &op));
        assert_eq!(div.maximum(), outcome.receipt.final_divergence());
        assert!(norm(state.as_slice()) <= norm(outcome.retired.as_slice()));
    }
}

#[test]
fn cancellation_and_all_budget_refusals_preserve_source_words() {
    let op = operator([4, 4], [Boundary::Periodic; 2]);
    let (source, _, _) = manufactured(&op);
    let mut complete = op.velocity(source.clone()).unwrap();
    let phases = complete
        .prepare(limits(200), &mut ProjectionBudget::new(1000))
        .unwrap()
        .receipt()
        .phases();
    let words: Vec<_> = source.iter().map(|v| v.to_bits()).collect();
    for credits in 0..phases {
        let mut state = op.velocity(source.clone()).unwrap();
        let mut budget = ProjectionBudget::new(credits);
        assert_eq!(
            state.prepare(limits(200), &mut budget).unwrap_err(),
            ProjectionError::Work
        );
        assert_eq!(budget.remaining(), 0);
        assert_eq!(
            state
                .as_slice()
                .iter()
                .map(|v| v.to_bits())
                .collect::<Vec<_>>(),
            words
        );
    }
    let mut state = op.velocity(source).unwrap();
    let mut budget = ProjectionBudget::new(phases);
    drop(state.prepare(limits(200), &mut budget).unwrap());
    assert_eq!(budget.remaining(), 0);
    assert_eq!(
        state
            .as_slice()
            .iter()
            .map(|v| v.to_bits())
            .collect::<Vec<_>>(),
        words
    );
    let mut budget = ProjectionBudget::new(20);
    assert!(matches!(
        state.prepare(limits(0), &mut budget),
        Err(ProjectionError::Residual { iterations: 0, .. })
    ));
    assert_eq!(budget.remaining(), 18);
    assert_eq!(
        state
            .as_slice()
            .iter()
            .map(|v| v.to_bits())
            .collect::<Vec<_>>(),
        words
    );
}

#[test]
fn periodic_uniform_flow_and_the_empty_face_space_need_no_solve() {
    let op = operator([3, 4], [Boundary::Periodic; 2]);
    let source: Vec<_> = op
        .grid()
        .faces()
        .map(|f| if f.axis() == Axis::X { 2.0 } else { -0.5 })
        .collect();
    let mut state = op.velocity(source.clone()).unwrap();
    let result = state
        .prepare(
            ProjectionLimits::new(0.0, 0.0, 0).unwrap(),
            &mut ProjectionBudget::new(2),
        )
        .unwrap()
        .commit();
    assert_eq!(result.receipt.iterations(), 0);
    assert_eq!(state.as_slice(), source);
    let point = operator([1, 1], [Boundary::Insulated; 2]);
    let mut state = point.velocity(vec![]).unwrap();
    let result = state
        .prepare(limits(0), &mut ProjectionBudget::new(2))
        .unwrap()
        .commit();
    assert_eq!(result.potential.as_slice(), &[0.0]);
    assert_eq!(result.receipt.final_divergence(), 0.0);
}

#[test]
fn one_dimensional_closed_projection_retains_no_through_flow() {
    for shape in [[1, 5], [5, 1]] {
        let op = operator(shape, [Boundary::Insulated; 2]);
        let mut state = op.velocity(vec![1.0; 4]).unwrap();
        state
            .prepare(limits(20), &mut ProjectionBudget::new(50))
            .unwrap()
            .commit();
        assert!(state.as_slice().iter().all(|v| v.abs() < 1e-10));
    }
}

#[test]
fn overflow_refuses_before_replacing_live_velocity() {
    let op = operator([3, 3], [Boundary::Insulated; 2]);
    let source = vec![f64::MAX; op.grid().face_count()];
    let mut state = op.velocity(source.clone()).unwrap();
    let mut budget = ProjectionBudget::new(10);
    assert!(matches!(
        state.prepare(limits(10), &mut budget),
        Err(ProjectionError::Arithmetic(_))
    ));
    assert_eq!(state.as_slice(), source);
    assert_eq!(budget.remaining(), 9);
    let mut potential = vec![0.0; op.grid().cells()];
    potential[1] = f64::MAX;
    potential[2] = -f64::MAX;
    assert!(matches!(
        op.potential(potential).unwrap().gradient(),
        Err(ProjectionError::Arithmetic(
            ProjectionStage::PotentialDifference
        ))
    ));
}

#[test]
fn acceptance_checks_the_eliminated_gauge_cell() {
    let op = operator([3, 3], [Boundary::Insulated; 2]);
    let source: Vec<_> = op
        .grid()
        .faces()
        .map(|f| {
            if f.tail() == 0 {
                0.75 / op.inverse_spacing(f.axis()).unwrap()
            } else {
                0.0
            }
        })
        .collect();
    let mut state = op.velocity(source.clone()).unwrap();
    let divergence = state.divergence().unwrap();
    assert_eq!(divergence.as_slice()[0], 1.5);
    assert!(divergence.as_slice()[1..].iter().all(|v| v.abs() <= 1.0));
    assert_eq!(
        state
            .prepare(
                ProjectionLimits::new(1.0, 0.0, 0).unwrap(),
                &mut ProjectionBudget::new(2)
            )
            .unwrap_err(),
        ProjectionError::Residual {
            iterations: 0,
            divergence: 1.5
        }
    );
    assert_eq!(state.as_slice(), source);
}

#[test]
fn measured_energy_growth_requires_the_callers_allowance() {
    let op = operator([3, 3], [Boundary::Periodic; 2]);
    // A small perturbation of uniform flow makes roundoff dominate the energy change.
    let source: Vec<_> = (0..op.grid().face_count())
        .map(|i| 1.0 + 2.0_f64.powi(-30) * (((i * 13) % 47) as f64 - 23.0))
        .collect();
    let mut state = op.velocity(source.clone()).unwrap();
    let mut strict_budget = ProjectionBudget::new(402);
    let ProjectionError::Energy { actual, limit } = state
        .prepare(
            ProjectionLimits::new(1e-12, 0.0, 200).unwrap(),
            &mut strict_budget,
        )
        .unwrap_err()
    else {
        panic!("expected measured energy rejection")
    };
    assert!(actual > 0.0 && actual < 1e-12);
    assert_eq!(limit, 0.0);
    assert_eq!(
        state
            .as_slice()
            .iter()
            .map(|v| v.to_bits())
            .collect::<Vec<_>>(),
        source.iter().map(|v| v.to_bits()).collect::<Vec<_>>()
    );
    let mut budget = ProjectionBudget::new(402);
    let prepared = state
        .prepare(
            ProjectionLimits::new(1e-12, 1e-12, 200).unwrap(),
            &mut budget,
        )
        .unwrap();
    assert_eq!(budget.remaining(), strict_budget.remaining());
    assert_eq!(
        prepared.receipt().relative_energy_change().to_bits(),
        actual.to_bits()
    );
    assert!(prepared.receipt().final_divergence() <= 1e-12);
    prepared.commit();
}

// Independent dense factorization of the pinned graph Laplacian, only for small oracles.
fn dense_potential(op: &Projection2, source: &[f64]) -> Vec<f64> {
    let n = op.grid().cells() - 1;
    let mut matrix = vec![vec![0.0; n]; n];
    let mut rhs = vec![0.0; n];
    for (face, &velocity) in op.grid().faces().zip(source) {
        let k = op.inverse_spacing(face.axis()).unwrap();
        let a = face.tail();
        let b = face.head();
        if a != 0 {
            matrix[a - 1][a - 1] += k * k;
            rhs[a - 1] -= k * velocity;
        }
        if b != 0 {
            matrix[b - 1][b - 1] += k * k;
            rhs[b - 1] += k * velocity;
        }
        if a != 0 && b != 0 {
            matrix[a - 1][b - 1] -= k * k;
            matrix[b - 1][a - 1] -= k * k;
        }
    }
    let mut lower = vec![vec![0.0; n]; n];
    for i in 0..n {
        for j in 0..=i {
            let inner: f64 = (0..j).map(|k| lower[i][k] * lower[j][k]).sum();
            lower[i][j] = if i == j {
                (matrix[i][i] - inner).sqrt()
            } else {
                (matrix[i][j] - inner) / lower[j][j]
            };
        }
    }
    let mut intermediate = vec![0.0; n];
    for i in 0..n {
        intermediate[i] =
            (rhs[i] - (0..i).map(|j| lower[i][j] * intermediate[j]).sum::<f64>()) / lower[i][i];
    }
    let mut potential = vec![0.0; n + 1];
    for i in (0..n).rev() {
        potential[i + 1] = (intermediate[i]
            - (i + 1..n)
                .map(|j| lower[j][i] * potential[j + 1])
                .sum::<f64>())
            / lower[i][i];
    }
    potential
}

#[test]
fn periodic_smooth_projection_has_second_order_spatial_consistency() {
    use std::f64::consts::TAU;
    let mut errors = Vec::new();
    for n in [12, 24, 48] {
        let op = Projection2::new(
            Grid2::new(
                [n, n],
                [1.0; 2],
                [Boundary::Periodic; 2],
                GridLimits {
                    cells: 4096,
                    faces: 8192,
                },
            )
            .unwrap(),
        )
        .unwrap();
        let mut source = Vec::new();
        let mut expected = Vec::new();
        for f in op.grid().faces() {
            let mut x = (f.tail() % n) as f64 + 0.5;
            let mut y = (f.tail() / n) as f64 + 0.5;
            match f.axis() {
                Axis::X => x += 0.5,
                Axis::Y => y += 0.5,
            }
            x /= n as f64;
            y /= n as f64;
            let (base, gradient) = match f.axis() {
                Axis::X => (
                    (TAU * y).sin(),
                    TAU * (TAU * x).cos() * (2.0 * TAU * y).sin(),
                ),
                Axis::Y => (
                    (TAU * x).cos(),
                    2.0 * TAU * (TAU * x).sin() * (2.0 * TAU * y).cos(),
                ),
            };
            source.push(base + gradient);
            expected.push(base);
        }
        let mut state = op.velocity(source).unwrap();
        let outcome = state
            .prepare(
                ProjectionLimits::new(1e-8, 1e-12, 2000).unwrap(),
                &mut ProjectionBudget::new(4002),
            )
            .unwrap()
            .commit();
        assert!(outcome.receipt.final_divergence() <= 1e-8);
        let error = (state
            .as_slice()
            .iter()
            .zip(expected)
            .map(|(u, v)| (u - v).powi(2))
            .sum::<f64>()
            / op.grid().face_count() as f64)
            .sqrt();
        errors.push(error);
    }
    for pair in errors.windows(2) {
        assert!((3.8..4.2).contains(&(pair[0] / pair[1])), "{errors:?}");
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]
    #[test]
    fn compatible_operators_satisfy_the_discrete_work_identity(
        nx in 3_usize..7, ny in 3_usize..7, periodic in prop::array::uniform2(any::<bool>()), seed in 0_usize..1000,
    ) {
        let op = operator([nx, ny], periodic.map(|p| if p { Boundary::Periodic } else { Boundary::Insulated }));
        let mut p: Vec<_> = (0..nx*ny).map(|i| ((i * 11 + seed) % 97) as f64 - 48.0).collect();
        p[0] = 0.0;
        let u: Vec<_> = (0..op.grid().face_count()).map(|i| ((i * 13 + seed) % 47) as f64 - 23.0).collect();
        let potential = op.potential(p.clone()).unwrap();
        let gradient = potential.gradient().unwrap();
        let velocity = op.velocity(u.clone()).unwrap();
        let divergence = velocity.divergence().unwrap();
        prop_assert_eq!(divergence.as_slice().iter().sum::<f64>(), 0.0);
        let cell_work: f64 = p.iter().zip(divergence.as_slice()).map(|(p, d)| p*d).sum();
        let face_work: f64 = gradient.as_slice().iter().zip(&u).map(|(g, u)| g*u).sum();
        prop_assert_eq!(cell_work, -face_work);
    }

    #[test]
    fn matrix_free_projection_matches_dense_factorization(
        nx in 3_usize..6, ny in 3_usize..6, periodic in prop::array::uniform2(any::<bool>()), seed in 0_usize..1000,
    ) {
        let op = operator([nx, ny], periodic.map(|p| if p { Boundary::Periodic } else { Boundary::Insulated }));
        let source: Vec<_> = (0..op.grid().face_count()).map(|i| ((i * 13 + seed) % 47) as f64 - 23.0).collect();
        let expected = dense_potential(&op, &source);
        let mut state = op.velocity(source).unwrap();
        let prepared = state.prepare(limits(200), &mut ProjectionBudget::new(402)).unwrap();
        for (actual, expected) in prepared.potential().as_slice().iter().zip(expected) {
            prop_assert!((actual - expected).abs() < 1e-8);
        }
    }
}
