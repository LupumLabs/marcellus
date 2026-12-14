use super::*;
fn amplitude(t: f64) -> (f64, f64) {
    let e = (-t).exp();
    let a = 1.0 + 0.25 * (4.0 * t).sin();
    (e * a, e * (-a + (4.0 * t).cos()))
}
fn exact(g: Coordinates, t: f64) -> (Vec<f64>, Vec<f64>) {
    let (a, _) = amplitude(t);
    let u = fixtures::velocity(g.shape, 0.0)
        .into_iter()
        .map(|v| a * v)
        .collect();
    let p = fixtures::pressure(g.shape, 0.0)
        .into_iter()
        .map(|p| (-2.0 * t).exp() * p)
        .collect();
    (u, p)
}
fn manufactured_force(g: Coordinates, nu: f64, t: f64) -> Vec<f64> {
    let (u, p) = exact(g, t);
    let (a, adot) = amplitude(t);
    let c = convection(g, &u).0;
    let ar = g.viscous(&u, nu);
    let gp = g.gradient(&p);
    (0..u.len())
        .map(|i| adot / a * u[i] + c[i] - ar[i] + gp[i])
        .collect()
}
struct ResultRow {
    u: Vec<f64>,
    p: Vec<f64>,
    error: [f64; 2],
    operations: u64,
    max_residual: f64,
    max_iterations: usize,
}
fn run(steps: usize, tolerance: f64, budget: &mut Stokes3Budget) -> ResultRow {
    let g = Coordinates::new([8; 3], [TAU; 3]);
    let op = operator(g.shape, [TAU; 3], 0.15);
    let (initial, p) = exact(g, 0.0);
    let mut state = op.state(initial, p, 0.0).unwrap();
    let dt = 0.125 / steps as f64;
    let before = budget.remaining();
    let mut max_residual = 0.0_f64;
    let mut max_iterations = 0;
    let mut l = policy(&op);
    l.endpoint.momentum = tolerance;
    for _ in 0..steps {
        let t = state.radau_stage_times(dt).unwrap();
        let outcome = state
            .prepare_radau_transport(
                forces(
                    &op,
                    [
                        manufactured_force(g, op.viscosity(), t.one_third),
                        manufactured_force(g, op.viscosity(), t.endpoint),
                    ],
                ),
                dt,
                l,
                budget,
            )
            .unwrap()
            .commit();
        for stage in STAGES {
            max_residual =
                max_residual.max(outcome.receipt().diagnostics().maximum_momentum(stage));
        }
        max_iterations = max_iterations.max(outcome.receipt().iterations().len());
    }
    let (expected, p) = exact(g, 0.125);
    ResultRow {
        u: state.current().velocity().as_slice().to_vec(),
        p: state.current().pressure().as_slice().to_vec(),
        error: [
            rms_error(state.current().velocity().as_slice(), &expected),
            rms_error(state.current().pressure().as_slice(), &p),
        ],
        operations: before - budget.remaining(),
        max_residual,
        max_iterations,
    }
}
#[test]
fn radau_semidiscrete_velocity_and_endpoint_pressure_are_third_order_with_actual_tight_solve_controls()
 {
    let mut budget = ample();
    let rows: Vec<_> = [4, 8, 16, 32]
        .into_iter()
        .map(|steps| run(steps, 1e-11, &mut budget))
        .collect();
    for (i, row) in rows.iter().enumerate() {
        eprintln!(
            "radau3 temporal steps{} errors{:?} ops{} residual{} iterations{}",
            [4, 8, 16, 32][i],
            row.error,
            row.operations,
            row.max_residual,
            row.max_iterations
        );
    }
    for field in 0..2 {
        for (i, pair) in rows.windows(2).enumerate() {
            let order = (pair[0].error[field] / pair[1].error[field]).log2();
            eprintln!("radau3 temporal field{field} interval{i} order{order}");
            assert!(
                order >= if i == 2 { 2.8 } else { 2.7 },
                "field{field} interval{i} order{order}"
            );
        }
    }
    for (index, steps) in [16, 32].into_iter().enumerate() {
        let tight = run(steps, 1e-12, &mut budget);
        let row = &rows[index + 2];
        let previous = &rows[index + 1];
        for (field, (normal, tighter, coarse)) in [
            (&row.u, &tight.u, &previous.u),
            (&row.p, &tight.p, &previous.p),
        ]
        .into_iter()
        .enumerate()
        {
            let contamination = rms_error(normal, tighter) / rms_error(normal, coarse);
            eprintln!(
                "radau3 tighter steps{steps} field{field} actual-field contamination{contamination}"
            );
            assert!(contamination < 0.01);
        }
    }
    eprintln!(
        "radau3 forced study total credits{}",
        1_500_000_000 - budget.remaining()
    );
}
