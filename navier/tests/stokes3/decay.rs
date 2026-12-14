use super::*;
use std::io::{self, Write};

#[path = "../../examples/periodic_vortex_decay3/runner.rs"]
mod runner;
use runner::{Case, Error, Experiment, Resources, ledger, observation};

fn case(shape: [usize; 3], steps: usize, stride: usize) -> Case {
    Case {
        label: "test",
        shape,
        steps,
        timestep: 1.0 / 128.0,
        stride,
    }
}

fn scalar_snapshot(ledger: &ledger::Ledger) -> String {
    format!("{ledger:?}")
}

/// Complete coordinate-only frozen-source donor/dual-divergence oracle.
fn convection(g: Coordinates, u: &[f64]) -> (Vec<f64>, Vec<f64>, f64) {
    let mut c = vec![0.0; u.len()];
    let mut d = vec![0.0; u.len()];
    let mut loss = 0.0;
    g.each(|k, p| {
        for a in 0..3 {
            for b in 0..3 {
                let mut pa = p;
                pa[a] = (pa[a] + 1) % g.shape[a];
                let ka = g.index(pa);
                let mut pb = p;
                pb[b] = (pb[b] + 1) % g.shape[b];
                let kb = g.index(pb);
                let mut pm = p;
                pm[b] = (pm[b] + g.shape[b] - 1) % g.shape[b];
                let km = g.index(pm);
                let mut pma = pm;
                pma[a] = (pma[a] + 1) % g.shape[a];
                let kma = g.index(pma);
                let forward = 0.5 * (u[b * g.n + k] + u[b * g.n + ka]);
                let backward = 0.5 * (u[b * g.n + km] + u[b * g.n + kma]);
                c[a * g.n + k] += (forward * u[a * g.n + if forward >= 0.0 { k } else { kb }]
                    - backward * u[a * g.n + if backward >= 0.0 { km } else { k }])
                    / g.h[b];
                d[a * g.n + k] += (forward - backward) / g.h[b];
                loss += forward.abs() * (u[a * g.n + kb] - u[a * g.n + k]).powi(2) / g.h[b];
            }
        }
    });
    (c, d, loss)
}

#[test]
fn unforced_multistep_dense_oracle_reconstructs_every_accumulated_channel() {
    let shape = [3, 4, 3];
    let g = Coordinates::new(shape, [TAU; 3]);
    let op = runner::operator(shape).unwrap();
    let mut resources = Resources::new();
    let mut experiment = Experiment::new(&op, case(shape, 3, 1), &mut resources).unwrap();
    assert_close(
        experiment.state.current().velocity().as_slice(),
        &fixtures::velocity(shape, 0.0),
        1e-15,
    );
    let mut expected = [0.0; 12];
    let mut reference = experiment.state.current().velocity().as_slice().to_vec();
    let initial = experiment.ledger.initial_energy;
    let v = g.h.into_iter().product::<f64>();
    let dt = experiment.case.timestep;
    for _ in 0..3 {
        let source = experiment.state.current().velocity().as_slice().to_vec();
        let (c, d, loss) = convection(g, &source);
        let predictor: Vec<_> = source.iter().zip(&c).map(|(u, c)| u - dt * c).collect();
        let (c_ref, _, _) = convection(g, &reference);
        let ref_predictor: Vec<_> = reference
            .iter()
            .zip(c_ref)
            .map(|(u, c)| u - dt * c)
            .collect();
        let (ref_endpoint, _) =
            dense_step(g, op.viscosity(), dt, &ref_predictor, &vec![0.0; 3 * g.n]);
        let (dense, p_dense) = dense_step(g, op.viscosity(), dt, &predictor, &vec![0.0; 3 * g.n]);
        let outcome = runner::advance(
            &mut experiment.state,
            &mut experiment.ledger,
            experiment.limits,
            experiment.cumulative,
            dt,
            &mut resources,
        )
        .unwrap();
        let u = outcome.committed().velocity().as_slice();
        let p = outcome.committed().pressure().as_slice();
        assert_close(u, &dense, 3e-13);
        assert_close(p, &p_dense, 3e-12);
        assert_close(u, &ref_endpoint, 5e-13);
        assert_eq!(
            outcome.receipt().external_force().as_slice(),
            vec![0.0; 3 * g.n]
        );
        let actual_predictor = outcome.receipt().predictor().as_slice();
        let predictor_r: Vec<_> = actual_predictor
            .iter()
            .zip(&source)
            .zip(&c)
            .map(|((a, b), c)| (a - b) / dt + c)
            .collect();
        let stokes_r = g.momentum(
            actual_predictor,
            u,
            p,
            &vec![0.0; 3 * g.n],
            op.viscosity(),
            dt,
        );
        let div = g.divergence(u);
        let energy = |u: &[f64]| v * 0.5 * dot(u, u);
        let upwind = dt * v * 0.5 * loss;
        let fe = v
            * 0.5
            * actual_predictor
                .iter()
                .zip(&source)
                .map(|(a, b)| (a - b).powi(2))
                .sum::<f64>();
        let be = v
            * 0.5
            * u.iter()
                .zip(actual_predictor)
                .map(|(a, b)| (a - b).powi(2))
                .sum::<f64>();
        let physical = dt * g.dissipation(u, op.viscosity());
        let q = dt * v * 0.5 * source.iter().zip(d).map(|(u, d)| u * u * d).sum::<f64>();
        let s = dt * v * dot(&source, &predictor_r);
        let wr = dt * v * dot(u, &stokes_r);
        let wp = dt * v * dot(p, &div);
        let defect = energy(u) - energy(&source) + upwind + q - fe - s + be + physical - wr - wp;
        for (sum, value) in expected.iter_mut().zip([
            upwind,
            fe,
            be,
            physical,
            q,
            s,
            wr,
            wp,
            0.0,
            defect,
            defect.abs(),
            q.abs() + s.abs() + wr.abs() + wp.abs(),
        ]) {
            *sum += value;
        }
        let t = experiment.ledger.totals;
        assert_close(
            &[
                t.upwind,
                t.forward_euler,
                t.backward_euler,
                t.physical,
                t.divergence,
                t.predictor_residual,
                t.stokes_residual,
                t.pressure,
                t.external,
                t.defect,
                t.absolute_defect,
                t.absolute_correction,
            ],
            &expected,
            2e-11,
        );
        assert!((t.numerical - (expected[0] - expected[1] + expected[2])).abs() < 2e-12);
        assert!(
            (t.correction - (expected[4] - expected[5] - expected[6] - expected[7])).abs() < 2e-11
        );
        assert!(
            (experiment.ledger.energy - initial + t.numerical + t.physical + t.correction
                - t.external
                - t.defect)
                .abs()
                < 1e-11
        );
        reference = ref_endpoint;
    }
    assert_eq!(experiment.ledger.steps, 3);
    assert_eq!(experiment.ledger.totals.external, 0.0);
}

#[test]
fn autonomous_three_axis_flow_has_nonlinear_coupling_beyond_linear_decay() {
    let shape = [6, 8, 6];
    let op = runner::operator(shape).unwrap();
    let n = op.grid().cells();
    let initial = runner::initial_velocity(op.grid()).unwrap();
    let g = Coordinates::new(shape, [TAU; 3]);
    assert!(maximum(&g.divergence(&initial)) < 1e-14);
    let mut resources = Resources::new();
    let mut nonlinear = Experiment::new(&op, case(shape, 4, 4), &mut resources).unwrap();
    let mut linear = op.state(initial.clone(), vec![0.0; n], 0.0).unwrap();
    for _ in 0..4 {
        runner::advance(
            &mut nonlinear.state,
            &mut nonlinear.ledger,
            nonlinear.limits,
            nonlinear.cumulative,
            nonlinear.case.timestep,
            &mut resources,
        )
        .unwrap();
        linear
            .prepare(
                op.force(vec![0.0; 3 * n]).unwrap(),
                nonlinear.case.timestep,
                limits(&op),
                &mut budget(),
            )
            .unwrap()
            .commit();
    }
    for a in 0..3 {
        let range = a * n..(a + 1) * n;
        assert!(
            rms_error(
                &nonlinear.state.current().velocity().as_slice()[range.clone()],
                &linear.current().velocity().as_slice()[range]
            ) > 1e-5
        );
    }
    let t = nonlinear.ledger.totals;
    assert!(
        t.physical > 0.0
            && t.numerical > 0.0
            && t.numerical < 0.5 * nonlinear.ledger.initial_energy
    );
    assert!(nonlinear.ledger.energy < nonlinear.ledger.initial_energy);
    assert!(t.absolute_correction < 1e-10 * nonlinear.ledger.initial_energy);
    assert!(t.absolute_defect < 1e-10 * nonlinear.ledger.initial_energy);
    assert_eq!(t.external, 0.0);
}

fn coordinate_curl(g: Coordinates, u: &[f64]) -> Vec<f64> {
    let mut curl = vec![0.0; 3 * g.n];
    g.each(|k, p| {
        let delta = |component: usize, axis: usize| {
            let mut q = p;
            q[axis] = (q[axis] + 1) % g.shape[axis];
            (u[component * g.n + g.index(q)] - u[component * g.n + k]) / g.h[axis]
        };
        curl[k] = delta(2, 1) - delta(1, 2);
        curl[g.n + k] = delta(0, 2) - delta(2, 0);
        curl[2 * g.n + k] = delta(1, 0) - delta(0, 1);
    });
    curl
}

#[test]
fn oriented_edge_curl_and_hodge_cover_anisotropic_seams_gradients_and_nonzero_divergence() {
    for (shape, lengths) in [([3, 4, 5], [1.5, 4.0, 10.0]), ([4, 5, 3], [4.0, 2.5, 6.0])] {
        let g = Coordinates::new(shape, lengths);
        let op = operator(shape, lengths, 0.25);
        let arbitrary: Vec<_> = (0..3 * g.n)
            .map(|i| ((i * 13) % 29) as f64 / 8.0 - 1.5)
            .collect();
        let pressure: Vec<_> = (0..g.n).map(|i| ((i * 7) % 23) as f64 / 16.0).collect();
        for raw in [vec![0.5; 3 * g.n], arbitrary, g.gradient(&pressure)] {
            let u = op.velocity(raw.clone()).unwrap();
            let expected = coordinate_curl(g, &raw);
            let mut resources = Resources::new();
            for cell in 0..g.n {
                let actual = observation::edge_curl(&op, &u, cell);
                for a in 0..3 {
                    assert_eq!(actual[a], expected[a * g.n + cell]);
                }
            }
            let o = observation::measure(&op, &u, &mut resources).unwrap();
            let volume = g.h.into_iter().product::<f64>();
            let div = g.divergence(&raw);
            assert_eq!(o.enstrophy, volume * 0.5 * dot(&expected, &expected));
            assert_eq!(o.divergence_square, volume * dot(&div, &div));
            assert!(o.hodge_gap.abs() <= 1e-12 * o.gradient_square);
            let physical = g.dissipation(&raw, op.viscosity());
            assert!(
                (physical / op.viscosity() - 2.0 * o.enstrophy - o.divergence_square).abs()
                    <= 1e-11 * o.gradient_square
            );
            assert!((o.viscous_rate - physical).abs() <= 1e-12 * physical);
            if raw == g.gradient(&pressure) {
                assert_eq!(o.enstrophy, 0.0);
                assert!(o.divergence_square > 0.0);
            }
        }
    }
}

#[test]
fn output_cadence_changes_observations_but_preserves_final_words_ledger_and_numerical_debit() {
    let shape = [5, 6, 7];
    let op = runner::operator(shape).unwrap();
    let mut reference = None;
    for stride in [1, 3, 64] {
        let mut resources = Resources::new();
        let mut experiment = Experiment::new(&op, case(shape, 4, stride), &mut resources).unwrap();
        let mut csv = Vec::new();
        runner::write_header(&mut csv, &mut resources).unwrap();
        let summary = experiment.run(&mut resources, &mut csv).unwrap();
        assert!(summary.seconds >= 0.0);
        assert_eq!(summary.case.stride, stride);
        assert_eq!(summary.ledger.steps, 4);
        assert!(summary.observation.enstrophy > 0.0 && summary.observation_operations > 0);
        let row_count = if stride == 1 {
            6
        } else if stride == 3 {
            4
        } else {
            3
        };
        assert_eq!(resources.rows_spent, row_count);
        let csv = String::from_utf8(csv).unwrap();
        assert_eq!(csv.lines().count(), row_count);
        let mut lines = csv.lines();
        let header: Vec<_> = lines.next().unwrap().split(',').collect();
        let receipt_gap = header
            .iter()
            .position(|h| *h == "receipt_hodge_m3_s2")
            .unwrap();
        for (index, line) in lines.enumerate() {
            let columns: Vec<_> = line.split(',').collect();
            assert_eq!(columns.len(), header.len());
            assert_eq!(columns[receipt_gap].is_empty(), index == 0);
        }
        let result = (
            words(experiment.state.current().velocity().as_slice()),
            words(experiment.state.current().pressure().as_slice()),
            scalar_snapshot(&experiment.ledger),
            resources.numerical.remaining(),
        );
        if let Some(expected) = &reference {
            assert_eq!(&result, expected);
        } else {
            reference = Some(result);
        }
    }
}

#[test]
fn cumulative_refusal_and_numerical_budget_cancellation_preserve_source_and_ledger() {
    let shape = [5, 6, 7];
    let op = runner::operator(shape).unwrap();
    let mut resources = Resources::new();
    let mut e = Experiment::new(&op, case(shape, 3, 1), &mut resources).unwrap();
    runner::advance(
        &mut e.state,
        &mut e.ledger,
        e.limits,
        e.cumulative,
        e.case.timestep,
        &mut resources,
    )
    .unwrap();
    let original = state_snapshot(&e.state);
    let ledger = scalar_snapshot(&e.ledger);
    let before = resources.numerical.remaining();
    let strict = ledger::Limits {
        numerical_loss: 0.0,
        ..e.cumulative
    };
    assert!(matches!(
        runner::advance(
            &mut e.state,
            &mut e.ledger,
            e.limits,
            strict,
            e.case.timestep,
            &mut resources
        ),
        Err(Error::LedgerLimit {
            quantity: "numerical loss",
            ..
        })
    ));
    assert_eq!(state_snapshot(&e.state), original);
    assert_eq!(scalar_snapshot(&e.ledger), ledger);
    assert!(resources.numerical.remaining() < before);
    // Near-zero solenoidal work cannot substitute for zero supplied force.
    let potential: Vec<_> = (0..op.grid().cells())
        .map(|k| (k % shape[0]) as f64 * 0.125)
        .collect();
    let force = op.gradient(&op.pressure(potential).unwrap()).unwrap();
    assert!(maximum(&force) > 0.0);
    let prepared = e
        .state
        .prepare_momentum_transport(
            op.force(force).unwrap(),
            e.case.timestep,
            e.limits,
            &mut resources.numerical,
        )
        .unwrap();
    assert!(prepared.receipt().diagnostics().work().external_work.abs() < 1e-12);
    assert!(matches!(
        e.ledger.append(prepared.receipt(), e.cumulative),
        Err(Error::ExternalForce)
    ));
    drop(prepared);
    assert_eq!(state_snapshot(&e.state), original);
    assert_eq!(scalar_snapshot(&e.ledger), ledger);
    let mut exhausted = Resources::bounded(0, 10000, 10, 10000, None);
    assert!(matches!(
        runner::advance(
            &mut e.state,
            &mut e.ledger,
            e.limits,
            e.cumulative,
            e.case.timestep,
            &mut exhausted
        ),
        Err(Error::Transport(
            navier::cartesian::MomentumTransport3Error::Stokes(Stokes3Error::Work)
        ))
    ));
    assert_eq!(state_snapshot(&e.state), original);
    assert_eq!(scalar_snapshot(&e.ledger), ledger);
    let token = Stokes3Cancellation::default();
    let mut cancelled = Resources::bounded(10000, 10000, 10, 10000, Some(token.clone()));
    token.cancel();
    assert!(matches!(
        runner::advance(
            &mut e.state,
            &mut e.ledger,
            e.limits,
            e.cumulative,
            e.case.timestep,
            &mut cancelled
        ),
        Err(Error::Transport(
            navier::cartesian::MomentumTransport3Error::Stokes(Stokes3Error::Cancelled)
        ))
    ));
    assert_eq!(cancelled.numerical.remaining(), 10000);
    assert_eq!(state_snapshot(&e.state), original);
    assert_eq!(scalar_snapshot(&e.ledger), ledger);
    assert!(matches!(
        observation::measure(&op, e.state.current().velocity(), &mut cancelled),
        Err(Error::ObservationCancelled)
    ));
}

struct FailAfterOneRow {
    rows: usize,
}
impl Write for FailAfterOneRow {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.rows == 1 {
            return Err(io::Error::other("deliberate observation sink failure"));
        }
        self.rows += 1;
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

#[test]
fn output_and_observation_failure_keep_already_committed_physical_state_and_ledger() {
    let shape = [4, 5, 6];
    let op = runner::operator(shape).unwrap();
    for fault in 0..4 {
        let mut resources = Resources::bounded(
            100000,
            if fault == 1 {
                op.grid().cells() as u64
            } else {
                10000
            },
            if fault == 2 { 1 } else { 10 },
            if fault == 3 { 1 } else { 10000 },
            None,
        );
        let mut e = Experiment::new(&op, case(shape, 3, 1), &mut resources).unwrap();
        let result = if fault == 0 {
            e.run(&mut resources, &mut FailAfterOneRow { rows: 0 })
        } else {
            e.run(&mut resources, &mut Vec::new())
        };
        match fault {
            0 => assert!(matches!(result, Err(Error::Io(_)))),
            1 => assert!(matches!(result, Err(Error::ObservationWork))),
            _ => assert!(matches!(result, Err(Error::OutputLimit))),
        }
        let expected = if fault == 3 { 0 } else { 1 };
        assert_eq!(e.state.current().step(), expected);
        assert_eq!(e.ledger.steps, expected);
        if expected == 1 {
            assert!(e.ledger.totals.physical > 0.0);
            assert!(matches!(
                e.run(&mut resources, &mut Vec::new()),
                Err(Error::AlreadyRun)
            ));
        }
    }
}
