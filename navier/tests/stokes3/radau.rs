use super::*;

#[test]
fn radau_exact_clock_limit_never_uses_a_rounded_down_or_underflowed_readout() {
    let op = operator([3; 3], [3.0; 3], 0.25);
    let n = op.grid().cells();
    for dt in [1.0, f64::from_bits(1_u64 << 51)] {
        let mut state = op.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
        let times = state.radau_stage_times(dt).unwrap();
        assert!(times.one_third_rounding_nonzero);
        assert!(!times.endpoint_rounding_nonzero);
        if dt < 1.0 {
            assert_eq!(times.one_third_rounding, 0.0);
        }
        let before = state_snapshot(&state);
        let mut l = policy(&op);
        l.stage_time_error = times.one_third_rounding.abs();
        let mut work = ample();
        let available = work.remaining();
        assert!(matches!(
            state.prepare_radau_transport(zero_forces(&op), dt, l, &mut work),
            Err(Error::Clock {
                stage: Stage::OneThird,
                ..
            })
        ));
        assert_eq!(work.remaining(), available);
        assert_eq!(state_snapshot(&state), before);
        l.stage_time_error = f64::from_bits(l.stage_time_error.to_bits() + 1);
        let prepared = state
            .prepare_radau_transport(zero_forces(&op), dt, l, &mut work)
            .unwrap();
        assert!(prepared.receipt().times().one_third_rounding_nonzero);
        drop(prepared);
        assert_eq!(state_snapshot(&state), before);
    }
}

#[test]
fn radau_tiny_source_clock_terms_survive_exact_cancellation_and_limit_comparison() {
    let op = operator([3; 3], [3.0; 3], 0.25);
    let n = op.grid().cells();
    let tiny = 2.0_f64.powi(-200);
    let mut state = op.state(vec![0.0; 3 * n], vec![0.0; n], tiny).unwrap();
    let times = state.radau_stage_times(3.0).unwrap();
    assert_eq!(times.one_third, 1.0);
    assert_eq!(times.endpoint, 3.0);
    assert_eq!(times.one_third_rounding, -tiny);
    assert_eq!(times.endpoint_rounding, -tiny);
    let before = state_snapshot(&state);
    let mut strict = policy(&op);
    strict.stage_time_error = 0.0;
    let mut work = ample();
    let available = work.remaining();
    assert!(matches!(
        state.prepare_radau_transport(zero_forces(&op), 3.0, strict, &mut work),
        Err(Error::Clock {stage:Stage::OneThird, reading, limit:0.0}) if reading == -tiny
    ));
    assert_eq!(work.remaining(), available);
    assert_eq!(state_snapshot(&state), before);
    strict.stage_time_error = f64::from_bits(tiny.to_bits() - 1);
    assert!(
        state
            .prepare_radau_transport(zero_forces(&op), 3.0, strict, &mut work)
            .is_err()
    );
    assert_eq!(work.remaining(), available);
    strict.stage_time_error = tiny;
    let prepared = state
        .prepare_radau_transport(zero_forces(&op), 3.0, strict, &mut work)
        .unwrap();
    assert_eq!(prepared.receipt().times().one_third_rounding, -tiny);
    drop(prepared);
    assert_eq!(state_snapshot(&state), before);
}

#[test]
fn radau_endpoint_timestamp_rounding_is_reported_and_gated_across_a_binade() {
    let op = operator([3; 3], [3.0; 3], 0.25);
    let n = op.grid().cells();
    let mut strict = policy(&op);
    strict.stage_time_error = 0.0;
    for (source, dt, error) in [
        (2.0_f64.powi(53) - 2.0, 3.0, -1.0),
        (2.0_f64.powi(53) - 3.0, 6.0, 1.0),
    ] {
        let mut state = op
            .state(vec![0.0; 3 * n], vec![0.0; n], source - 3.0)
            .unwrap();
        state
            .prepare_radau_transport(zero_forces(&op), 3.0, strict, &mut ample())
            .unwrap()
            .commit();
        assert_eq!(state.current().time(), source);
        let before = state_snapshot(&state);
        let times = state.radau_stage_times(dt).unwrap();
        assert_eq!(times.one_third_rounding, 0.0);
        assert_eq!(times.endpoint_rounding, error);
        assert!(times.source < times.one_third && times.one_third < times.endpoint);
        let mut work = ample();
        let available = work.remaining();
        assert!(matches!(
            state.prepare_radau_transport(zero_forces(&op), dt, strict, &mut work),
            Err(Error::Clock {
                stage: Stage::Endpoint,
                limit: 0.0,
                ..
            })
        ));
        assert_eq!(work.remaining(), available);
        assert_eq!(state_snapshot(&state), before);
        let mut admitted = strict;
        admitted.stage_time_error = 1.0;
        let prepared = state
            .prepare_radau_transport(zero_forces(&op), dt, admitted, &mut work)
            .unwrap();
        assert_eq!(prepared.receipt().times().endpoint_rounding, error);
        assert_eq!(prepared.receipt().timestep(), dt);
        assert_eq!(prepared.candidate().time(), times.endpoint);
        drop(prepared);
        assert_eq!(state_snapshot(&state), before);
    }
    // Every endpoint in the frozen forced/autonomous matrices is binary-exact.
    for power in 5..=10 {
        let dt = 2.0_f64.powi(-power);
        for step in 0..(1_usize << (power - 2)) {
            let source = step as f64 * dt;
            let state = op.state(vec![0.0; 3 * n], vec![0.0; n], source).unwrap();
            assert_eq!(state.radau_stage_times(dt).unwrap().endpoint_rounding, 0.0);
        }
    }
}

#[test]
fn radau_fresh_gather_rejects_an_exact_stale_inner_stage_pair_despite_account_closure() {
    let g = Coordinates::new([3, 4, 3], [1.5, 4.0, 6.0]);
    let op = operator(g.shape, [1.5, 4.0, 6.0], 0.25);
    let u0 = solenoidal(g);
    let dt = 1.0 / 64.0;
    let c0 = convection(g, &u0).0;
    let block = 4 * g.n - 1;
    let mut rhs = vec![0.0; 2 * block];
    for i in 0..2 {
        for k in 0..3 * g.n {
            rhs[i * block + k] = if i == 0 {
                2.0 * u0[k] / dt
            } else {
                -2.0 * u0[k] / dt
            } - c0[k];
        }
    }
    let pair = stage_matrix(g, op.viscosity(), dt).solve(rhs);
    let raw = [
        pair[..3 * g.n].to_vec(),
        pair[block..block + 3 * g.n].to_vec(),
    ];
    let pressures = std::array::from_fn::<_, 2, _>(|i| {
        let mut p = vec![0.0; g.n];
        p[1..].copy_from_slice(&pair[i * block + 3 * g.n..(i + 1) * block]);
        p
    });
    let [a, b] = raw;
    let y1 = op.velocity(a).unwrap();
    let y2 = op.velocity(b).unwrap();
    let [a, b] = pressures;
    let p1 = op.pressure(a).unwrap();
    let p2 = op.pressure(b).unwrap();
    let source = op.velocity(u0.clone()).unwrap();
    let f = zero_forces(&op);
    let d = op
        .measure_radau_transport(&source, [(&y1, &p1), (&y2, &p2)], &f, dt, &mut ample())
        .unwrap();
    for (i, u) in [y1.as_slice(), y2.as_slice()].into_iter().enumerate() {
        let fresh = convection(g, u).0;
        let expected: Vec<_> = fresh.iter().zip(&c0).map(|(a, b)| a - b).collect();
        assert_close(d.momentum_residual(STAGES[i]), &expected, 2e-11);
        assert!(maximum(&expected) > 1e-4);
    }
    assert!(d.work().defect.abs() < 1e-10);
    // An exact zero account still need not describe solved stages.
    let zero = op.velocity(vec![0.0; 3 * g.n]).unwrap();
    let constant = op.velocity(vec![1.0; 3 * g.n]).unwrap();
    let p = op.pressure(vec![0.0; g.n]).unwrap();
    let d = op
        .measure_radau_transport(
            &zero,
            [(&constant, &p), (&constant, &p)],
            &f,
            0.125,
            &mut ample(),
        )
        .unwrap();
    assert_eq!(d.work().defect, 0.0);
    assert_eq!(d.maximum_momentum(Stage::OneThird), 16.0);
    assert_eq!(d.maximum_momentum(Stage::Endpoint), 16.0);
}

#[test]
fn radau_candidate_cfl_conservative_range_refusal_and_late_cancellation_preserve_authority() {
    let op = operator([3; 3], [3.0; 3], 0.25);
    let n = op.grid().cells();
    let mut state = op.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    let original = state_snapshot(&state);
    let strong = (0..3 * n)
        .map(|i| if i < n { 32.0 } else { 0.0 })
        .collect::<Vec<_>>();
    let mut budget = ample();
    let before = budget.remaining();
    assert!(matches!(
        state.prepare_radau_transport(
            forces(&op, [strong.clone(), strong]),
            0.125,
            policy(&op),
            &mut budget
        ),
        Err(Error::Cfl { stage: Some(_), .. })
    ));
    assert!(budget.remaining() < before);
    assert_eq!(state_snapshot(&state), original);
    let mut hidden = vec![0.0; 3 * n];
    hidden[..n].fill(0.25);
    hidden[n..2 * n].fill(2.0_f64.powi(-57));
    let mut hidden_state = op.state(hidden, vec![0.0; n], 0.0).unwrap();
    assert!(matches!(
        hidden_state.prepare_radau_transport(zero_forces(&op), 1.0, policy(&op), &mut ample()),
        Err(Error::Cfl {
            stage: None,
            reading: 0.25,
            ..
        })
    ));
    // Extreme finite physical inputs can overflow the measured work channels
    // before stage construction. No refusal installs a partial stage.
    let extreme = vec![1.0e308; 3 * n];
    let mut budget = ample();
    let before = budget.remaining();
    assert!(matches!(
        state.prepare_radau_transport(
            forces(&op, [extreme.clone(), extreme]),
            1.0,
            policy(&op),
            &mut budget
        ),
        Err(Error::Arithmetic) | Err(Error::Stokes(Stokes3Error::Arithmetic(_)))
    ));
    assert!(budget.remaining() < before);
    assert_eq!(state_snapshot(&state), original);
    let token = Stokes3Cancellation::default();
    let mut budget = Stokes3Budget::with_cancellation(1000000, token.clone());
    let prepared = state
        .prepare_radau_transport(zero_forces(&op), 0.125, policy(&op), &mut budget)
        .unwrap();
    let pointer = prepared.candidate().velocity().as_slice().as_ptr();
    let before = budget.remaining();
    token.cancel();
    let result = prepared.commit();
    assert_eq!(result.committed().velocity().as_slice().as_ptr(), pointer);
    assert_eq!(result.previous().step(), 0);
    assert_eq!(result.committed().step(), 1);
    assert_eq!(budget.remaining(), before);
}
#[test]
fn radau_standalone_assessment_checks_every_stage_owner() {
    let op = operator([3; 3], [3.0; 3], 0.25);
    let foreign = operator([3; 3], [3.0; 3], 0.25);
    let n = op.grid().cells();
    let u = op.velocity(vec![0.0; 3 * n]).unwrap();
    let v = foreign.velocity(vec![0.0; 3 * n]).unwrap();
    let p = op.pressure(vec![0.0; n]).unwrap();
    let q = foreign.pressure(vec![0.0; n]).unwrap();
    for (a, b, c, d) in [
        (&v, &p, &u, &p),
        (&u, &q, &u, &p),
        (&u, &p, &v, &p),
        (&u, &p, &u, &q),
    ] {
        let mut budget = ample();
        let before = budget.remaining();
        assert!(matches!(
            op.measure_radau_transport(&u, [(a, b), (c, d)], &zero_forces(&op), 0.125, &mut budget),
            Err(Error::Stokes(Stokes3Error::Owner))
        ));
        assert_eq!(budget.remaining(), before);
    }
}

use navier::cartesian::{
    RadauTransport3Error as Error, RadauTransport3Forcing as Forcing,
    RadauTransport3Limits as Limits, RadauTransport3Stage as Stage,
};
#[path = "radau/endpoint_divergence.rs"]
mod endpoint_divergence;
#[path = "radau/modes.rs"]
mod modes;
#[path = "radau/refinement.rs"]
mod refinement;
const STAGES: [Stage; 2] = [Stage::OneThird, Stage::Endpoint];

fn policy(op: &PeriodicStokes3) -> Limits {
    Limits {
        endpoint: Stokes3Limits {
            workspace_values: 192 * op.grid().cells() + 32768,
            momentum: 1e-11,
            ..limits(op)
        },
        max_iterations: 12,
        outgoing_cfl: 0.25,
        source_divergence: 1e-10,
        divergence_inheritance: 1e-11,
        momentum_drift: 1e-8,
        residual_work: 1e-7,
        divergence_work: 1e-7,
        pressure_work: 1e-7,
        external_work: 1e6,
        temporal_loss: 1e6,
        stage_reconstruction: 1e-11,
        derivative_rounding: 1e-10,
        native_work: 1e-8,
        stage_time_error: 1e-12,
    }
}
fn ample() -> Stokes3Budget {
    Stokes3Budget::new(1_500_000_000)
}
fn forces<'a>(op: &'a PeriodicStokes3, f: [Vec<f64>; 2]) -> Forcing<'a> {
    let [a, b] = f;
    Forcing::new(op.force(a).unwrap(), op.force(b).unwrap())
}
fn zero_forces(op: &PeriodicStokes3) -> Forcing<'_> {
    forces(
        op,
        [
            vec![0.0; op.grid().face_count()],
            vec![0.0; op.grid().face_count()],
        ],
    )
}
fn shift(g: Coordinates, mut p: [usize; 3], a: usize, forward: bool) -> usize {
    p[a] = (p[a] + if forward { 1 } else { g.shape[a] - 1 }) % g.shape[a];
    g.index(p)
}
/// Independent physical-coordinate flux oracle, all nine component/direction pairs.
fn convection(g: Coordinates, u: &[f64]) -> (Vec<f64>, Vec<f64>) {
    let mut c = vec![0.0; 3 * g.n];
    let mut d = vec![0.0; 3 * g.n];
    g.each(|k, p| {
        for a in 0..3 {
            for b in 0..3 {
                let ka = shift(g, p, a, true);
                let kb = shift(g, p, b, true);
                let back = shift(g, p, b, false);
                let mut pb = p;
                pb[b] = (pb[b] + g.shape[b] - 1) % g.shape[b];
                let back_a = shift(g, pb, a, true);
                let speed = (u[b * g.n + k] + u[b * g.n + ka]) / 2.0;
                let incoming = (u[b * g.n + back] + u[b * g.n + back_a]) / 2.0;
                c[a * g.n + k] += (speed * (u[a * g.n + k] + u[a * g.n + kb]) / 2.0
                    - incoming * (u[a * g.n + back] + u[a * g.n + k]) / 2.0)
                    / g.h[b];
                d[a * g.n + k] += (speed - incoming) / g.h[b];
            }
        }
    });
    (c, d)
}
fn solenoidal(g: Coordinates) -> Vec<f64> {
    let potential: Vec<_> = (0..3 * g.n)
        .map(|i| ((i * 17) % 23) as f64 / 16.0 - 0.5)
        .collect();
    let mut u = vec![0.0; 3 * g.n];
    g.each(|k, p| {
        let delta = |a: usize, b: usize| {
            (potential[a * g.n + k] - potential[a * g.n + shift(g, p, b, false)]) / g.h[b]
        };
        u[k] = delta(2, 1) - delta(1, 2);
        u[g.n + k] = delta(0, 2) - delta(2, 0);
        u[2 * g.n + k] = delta(1, 0) - delta(0, 1);
    });
    u
}
/// Test-only dense LU, factored independently once, in physical coordinates.
struct Dense {
    lu: Vec<Vec<f64>>,
    pivots: Vec<usize>,
}
impl Dense {
    fn new(mut a: Vec<Vec<f64>>) -> Self {
        let n = a.len();
        let mut pivots = Vec::new();
        for k in 0..n {
            let p = (k..n)
                .max_by(|&i, &j| a[i][k].abs().total_cmp(&a[j][k].abs()))
                .unwrap();
            assert!(a[p][k].abs() > 1e-12);
            a.swap(k, p);
            pivots.push(p);
            for i in k + 1..n {
                a[i][k] /= a[k][k];
                let scale = a[i][k];
                let (earlier, later) = a.split_at_mut(i);
                for (v, b) in later[0][k + 1..].iter_mut().zip(&earlier[k][k + 1..]) {
                    *v -= scale * b;
                }
            }
        }
        Self { lu: a, pivots }
    }
    fn solve(&self, mut b: Vec<f64>) -> Vec<f64> {
        let n = b.len();
        for (k, &pivot) in self.pivots[..n].iter().enumerate() {
            b.swap(k, pivot);
        }
        for i in 0..n {
            for j in 0..i {
                b[i] -= self.lu[i][j] * b[j];
            }
        }
        for i in (0..n).rev() {
            for j in i + 1..n {
                b[i] -= self.lu[i][j] * b[j];
            }
            b[i] /= self.lu[i][i];
        }
        b
    }
}
fn stage_matrix(g: Coordinates, nu: f64, dt: f64) -> Dense {
    let m = 3 * g.n;
    let block = 4 * g.n - 1;
    let size = 2 * block;
    let mut matrix = vec![vec![0.0; size]; size];
    for i in 0..2 {
        for j in 0..2 {
            let coefficient = [[3.0, 1.0], [-9.0, 5.0]][i][j] / (2.0 * dt);
            for face in 0..m {
                matrix[i * block + face][j * block + face] = coefficient;
            }
        }
        for col in 0..m {
            let mut u = vec![0.0; m];
            u[col] = 1.0;
            for (row, a) in g.viscous(&u, nu).into_iter().enumerate() {
                matrix[i * block + row][i * block + col] -= a;
            }
            for (cell, d) in g.divergence(&u).into_iter().enumerate().skip(1) {
                matrix[i * block + m + cell - 1][i * block + col] = d;
            }
        }
        for cell in 1..g.n {
            let mut p = vec![0.0; g.n];
            p[cell] = 1.0;
            for (row, v) in g.gradient(&p).into_iter().enumerate() {
                matrix[i * block + row][i * block + m + cell - 1] = v;
            }
        }
    }
    Dense::new(matrix)
}
fn dense_stages(
    g: Coordinates,
    nu: f64,
    dt: f64,
    u0: &[f64],
    f: [&[f64]; 2],
) -> ([Vec<f64>; 2], [Vec<f64>; 2]) {
    let dense = stage_matrix(g, nu, dt);
    let block = 4 * g.n - 1;
    let mut y = [u0.to_vec(), u0.to_vec()];
    let mut pressure = [vec![0.0; g.n], vec![0.0; g.n]];
    let mut converged = false;
    for _ in 0..40 {
        let mut rhs = vec![0.0; 2 * block];
        for i in 0..2 {
            let c = convection(g, &y[i]).0;
            for k in 0..3 * g.n {
                rhs[i * block + k] = if i == 0 {
                    2.0 * u0[k] / dt
                } else {
                    -2.0 * u0[k] / dt
                } + f[i][k]
                    - c[k];
            }
        }
        let v = dense.solve(rhs);
        let mut change = 0.0_f64;
        for i in 0..2 {
            change = change.max(rms_error(&y[i], &v[i * block..i * block + 3 * g.n]));
            y[i].copy_from_slice(&v[i * block..i * block + 3 * g.n]);
            pressure[i][1..].copy_from_slice(&v[i * block + 3 * g.n..(i + 1) * block]);
        }
        if change < 1e-14 {
            converged = true;
            break;
        }
    }
    assert!(
        converged,
        "independent dense nonlinear oracle exhausted40iterations"
    );
    for i in 0..2 {
        assert!(
            maximum(&residual(
                g,
                nu,
                dt,
                u0,
                [&y[0], &y[1]],
                (&pressure[i], f[i], i)
            )) < 1e-10
        );
    }
    (y, pressure)
}
fn residual(
    g: Coordinates,
    nu: f64,
    dt: f64,
    u0: &[f64],
    y: [&[f64]; 2],
    stage: (&[f64], &[f64], usize),
) -> Vec<f64> {
    let (p, f, i) = stage;
    let c = convection(g, y[i]).0;
    let a = g.viscous(y[i], nu);
    let gp = g.gradient(p);
    (0..3 * g.n)
        .map(|k| {
            let derivative = if i == 0 {
                3.0 * y[0][k] + y[1][k] - 4.0 * u0[k]
            } else {
                -9.0 * y[0][k] + 5.0 * y[1][k] + 4.0 * u0[k]
            };
            derivative / (2.0 * dt) + c[k] - a[k] + gp[k] - f[k]
        })
        .collect()
}
#[test]
fn radau_both_original_source_stages_match_independent_dense_oracle_and_all_work() {
    let g = Coordinates::new([3, 4, 3], [1.5, 4.0, 6.0]);
    let op = operator(g.shape, [1.5, 4.0, 6.0], 0.2);
    let u0 = solenoidal(g);
    assert_eq!(maximum(&g.divergence(&u0)), 0.0);
    let dt = 1.0 / 128.0;
    let f = std::array::from_fn::<_, 2, _>(|i| {
        (0..3 * g.n)
            .map(|k| [0.125, -0.25, 0.375][k / g.n] * (i + 1) as f64)
            .collect::<Vec<_>>()
    });
    let (y, p) = dense_stages(g, op.viscosity(), dt, &u0, [&f[0], &f[1]]);
    let mut state = op.state(u0.clone(), vec![0.0; g.n], 0.0).unwrap();
    let original = state_snapshot(&state);
    let mut work = ample();
    let before = work.remaining();
    let prepared = state
        .prepare_radau_transport(forces(&op, f.clone()), dt, policy(&op), &mut work)
        .unwrap();
    let r = prepared.receipt();
    let actual = [
        r.one_third().velocity().as_slice(),
        prepared.candidate().velocity().as_slice(),
    ];
    let actualp = [
        r.one_third().pressure().as_slice(),
        prepared.candidate().pressure().as_slice(),
    ];
    assert_eq!(snapshot(prepared.source()), original.0);
    let mut expected = [0.0; 8];
    let volume = g.h.into_iter().product::<f64>();
    for i in 0..2 {
        assert_close(actual[i], &y[i], 3e-12);
        assert_close(actualp[i], &p[i], 1e-10);
        assert_eq!(r.forcing().at(STAGES[i]).as_slice(), f[i]);
        let full = residual(g, op.viscosity(), dt, &u0, actual, (actualp[i], &f[i], i));
        assert_close(r.diagnostics().momentum_residual(STAGES[i]), &full, 4e-12);
        let div = g.divergence(actual[i]);
        let dual = convection(g, actual[i]).1;
        let b = [0.75, 0.25][i];
        let terms = [
            dt * b * g.dissipation(actual[i], op.viscosity()),
            dt * volume
                * b
                * 0.5
                * actual[i]
                    .iter()
                    .zip(dual)
                    .map(|(u, d)| u * u * d)
                    .sum::<f64>(),
            dt * volume * b * dot(actual[i], &f[i]),
            dt * volume * b * dot(actual[i], &full),
            dt * volume * b * dot(actualp[i], &div),
        ];
        let sw = r.diagnostics().stage_work(STAGES[i]);
        for (actual, expected) in [
            sw.viscous_loss,
            sw.divergence_work,
            sw.external_work,
            sw.residual_work,
            sw.pressure_work,
        ]
        .into_iter()
        .zip(terms)
        {
            assert!((actual - expected).abs() < 2e-11);
        }
        for j in 0..5 {
            expected[j] += terms[j];
        }
        assert!(r.diagnostics().stage_reconstruction(STAGES[i]) < 1e-14);
        assert!(r.diagnostics().derivative_rounding(STAGES[i]) < 1e-13);
    }
    let w = r.diagnostics().work();
    let t = volume / 8.0
        * (0..3 * g.n)
            .map(|k| (3.0 * actual[0][k] - actual[1][k] - 2.0 * u0[k]).powi(2))
            .sum::<f64>();
    assert!((w.temporal_dissipation - t).abs() < 1e-12);
    assert!((w.viscous_loss - expected[0]).abs() < 1e-11);
    assert!(w.defect.abs() < 1e-10);
    assert_eq!(r.operations(), before - work.remaining());
    assert!(r.operations() <= r.cost().worst_case_operations);
    let mut previous = r.initial_residual();
    for item in r.iterations() {
        let residual = item.residual.into_iter().fold(0.0_f64, f64::max);
        assert!(residual <= 1e-11 || residual <= 0.5 * previous);
        previous = residual;
    }
    let result = snapshot(prepared.candidate());
    let remaining = work.remaining();
    let outcome = prepared.commit();
    assert_eq!(snapshot(outcome.committed()), result);
    assert_eq!(snapshot(outcome.previous()), original.0);
    assert_eq!(remaining, work.remaining());
}
#[test]
fn radau_zero_account_with_stale_or_corrupted_stages_is_not_a_solution() {
    let g = Coordinates::new([3, 4, 5], [1.5, 4.0, 20.0]);
    let op = operator(g.shape, [1.5, 4.0, 20.0], 0.25);
    let u0 = op.velocity(solenoidal(g)).unwrap();
    let y1 = op
        .velocity(
            (0..3 * g.n)
                .map(|i| ((i * 17 + 3) % 31) as f64 / 8.0 - 1.5)
                .collect(),
        )
        .unwrap();
    let y2 = op
        .velocity(y1.as_slice().iter().map(|v| 0.5 * v + 0.125).collect())
        .unwrap();
    let p1 = op
        .pressure((0..g.n).map(|i| (i % 7) as f64 / 8.0).collect())
        .unwrap();
    let p2 = op
        .pressure((0..g.n).map(|i| (i % 5) as f64 / 4.0).collect())
        .unwrap();
    let dt = 0.125;
    let f = zero_forces(&op);
    let d = op
        .measure_radau_transport(&u0, [(&y1, &p1), (&y2, &p2)], &f, dt, &mut ample())
        .unwrap();
    assert!(d.work().defect.abs() < 1e-10);
    assert!(d.maximum_momentum(Stage::OneThird) > 1.0 && d.maximum_momentum(Stage::Endpoint) > 1.0);
    assert!(d.work().absolute_pressure_work > 0.0 && d.work().absolute_divergence_work > 0.0);
    for i in 0..2 {
        let y = [y1.as_slice(), y2.as_slice()];
        let p = [p1.as_slice(), p2.as_slice()];
        assert_close(
            d.momentum_residual(STAGES[i]),
            &residual(
                g,
                op.viscosity(),
                dt,
                u0.as_slice(),
                y,
                (p[i], f.at(STAGES[i]).as_slice(), i),
            ),
            1e-12,
        );
    }
    let wrong = op.pressure(vec![0.0; g.n]).unwrap();
    let bad = op
        .measure_radau_transport(&u0, [(&y1, &wrong), (&y2, &wrong)], &f, dt, &mut ample())
        .unwrap();
    assert_ne!(
        words(bad.momentum_residual(Stage::OneThird)),
        words(d.momentum_residual(Stage::OneThird))
    );
}
#[test]
fn radau_refusal_history_budget_exact_cfl_times_and_foreign_owners() {
    let op = operator([3; 3], [3.0; 3], 0.25);
    let n = op.grid().cells();
    let mut state = op.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    state
        .prepare_radau_transport(zero_forces(&op), 0.125, policy(&op), &mut ample())
        .unwrap()
        .commit();
    let before = state_snapshot(&state);
    let mut short = Stokes3Budget::new(
        op.radau_transport_cost(policy(&op))
            .unwrap()
            .worst_case_operations
            - 1,
    );
    let available = short.remaining();
    assert!(matches!(
        state.prepare_radau_transport(zero_forces(&op), 0.125, policy(&op), &mut short),
        Err(Error::WorkAdmission { .. })
    ));
    assert_eq!(short.remaining(), available);
    let mut small = policy(&op);
    small.endpoint.workspace_values = op
        .radau_transport_cost(small)
        .unwrap()
        .minimum_workspace_values
        - 1;
    let mut work = ample();
    let available = work.remaining();
    assert!(matches!(
        state.prepare_radau_transport(zero_forces(&op), 0.125, small, &mut work),
        Err(Error::Stokes(Stokes3Error::Storage { .. }))
    ));
    assert_eq!(work.remaining(), available);
    let token = Stokes3Cancellation::default();
    token.cancel();
    let mut cancelled = Stokes3Budget::with_cancellation(100000, token);
    assert!(matches!(
        state.prepare_radau_transport(zero_forces(&op), 0.125, policy(&op), &mut cancelled),
        Err(Error::Stokes(Stokes3Error::Cancelled))
    ));
    assert_eq!(state_snapshot(&state), before);
    let other = operator([3; 3], [3.0; 3], 0.25);
    assert!(
        state
            .prepare_radau_transport(
                Forcing::new(
                    op.force(vec![0.0; 3 * n]).unwrap(),
                    other.force(vec![0.0; 3 * n]).unwrap()
                ),
                0.125,
                policy(&op),
                &mut ample()
            )
            .is_err()
    );
    let mut huge_time = op
        .state(vec![0.0; 3 * n], vec![0.0; n], 2.0_f64.powi(52))
        .unwrap();
    assert!(matches!(huge_time.radau_stage_times(1.0), Err(Error::Time)));
    assert!(
        huge_time
            .prepare_radau_transport(zero_forces(&op), 1.0, policy(&op), &mut ample())
            .is_err()
    );
    let times = state.radau_stage_times(0.125).unwrap();
    assert!(times.source < times.one_third && times.one_third < times.endpoint);
    let mut source = vec![0.0; 3 * n];
    source[..n].fill(1.0);
    let mut cfl = op.state(source, vec![0.0; n], 0.0).unwrap();
    let mut below = policy(&op);
    below.outgoing_cfl = f64::from_bits(0.25_f64.to_bits() - 1);
    assert!(matches!(
        cfl.prepare_radau_transport(zero_forces(&op), 0.25, below, &mut ample()),
        Err(Error::Cfl { stage: None, .. })
    ));
    let value = state
        .prepare_radau_transport(zero_forces(&op), 0.125, policy(&op), &mut ample())
        .unwrap();
    drop(value);
    assert_eq!(state_snapshot(&state), before);
}
#[test]
fn radau_actual_fft_scratch_and_iteration_exhaustion_retain_spent_work() {
    let op = operator([37, 3, 3], [37.0, 3.0, 3.0], 0.25);
    let n = op.grid().cells();
    let mut state = op.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    state
        .prepare_radau_transport(zero_forces(&op), 0.125, policy(&op), &mut ample())
        .unwrap()
        .commit();
    let before = state_snapshot(&state);
    let mut l = policy(&op);
    let minimum = op.radau_transport_cost(l).unwrap().minimum_workspace_values;
    l.endpoint.workspace_values = minimum;
    let mut work = ample();
    let available = work.remaining();
    assert!(
        matches!(state.prepare_radau_transport(zero_forces(&op),0.125,l,&mut work),Err(Error::Stokes(Stokes3Error::Storage{requested,limit})) if requested>minimum&&limit==minimum)
    );
    assert!(work.remaining() < available);
    assert_eq!(state_snapshot(&state), before);
    let g = Coordinates::new([3, 4, 3], [1.5, 4.0, 6.0]);
    let op = operator(g.shape, [1.5, 4.0, 6.0], 0.25);
    let mut state = op.state(solenoidal(g), vec![0.0; g.n], 0.0).unwrap();
    let before = state_snapshot(&state);
    let mut l = policy(&op);
    l.max_iterations = 1;
    let bound = op.radau_transport_cost(l).unwrap().worst_case_operations;
    let mut work = Stokes3Budget::new(bound);
    assert!(matches!(
        state.prepare_radau_transport(zero_forces(&op), 1.0 / 128.0, l, &mut work),
        Err(Error::Exhausted { iterations: 1, .. })
    ));
    assert_eq!(work.remaining(), 0);
    assert_eq!(state_snapshot(&state), before);
}
