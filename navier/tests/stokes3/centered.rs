use super::*;
use navier::cartesian::{CenteredTransport3Error as Error, CenteredTransport3Limits as Limits};
#[path = "centered/modes.rs"]
mod modes;
#[path = "centered/refinement.rs"]
mod refinement;

fn policy(op: &PeriodicStokes3) -> Limits {
    Limits {
        endpoint: Stokes3Limits {
            workspace_values: 128 * op.grid().cells() + 32768,
            momentum: 1e-10,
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
        temporal_loss: 1e6,
    }
}
fn ample() -> Stokes3Budget {
    Stokes3Budget::new(2_000_000_000)
}
fn shift(g: Coordinates, mut p: [usize; 3], a: usize, forward: bool) -> usize {
    p[a] = (p[a] + if forward { 1 } else { g.shape[a] - 1 }) % g.shape[a];
    g.index(p)
}

/// Independent coordinate centered transport and dual divergence, all nine pairs.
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
                let speed = 0.5 * (u[b * g.n + k] + u[b * g.n + ka]);
                let incoming = 0.5 * (u[b * g.n + back] + u[b * g.n + back_a]);
                c[a * g.n + k] += (speed * 0.5 * (u[a * g.n + k] + u[a * g.n + kb])
                    - incoming * 0.5 * (u[a * g.n + back] + u[a * g.n + k]))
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

#[test]
fn centered_full_nonlinear_pair_matches_coordinate_dense_oracle_and_original_mean_force() {
    let g = Coordinates::new([3, 4, 3], [1.5, 4.0, 6.0]);
    let op = operator(g.shape, [1.5, 4.0, 6.0], 0.2);
    let u0 = solenoidal(g);
    assert_eq!(maximum(&g.divergence(&u0)), 0.0);
    let force: Vec<_> = (0..3 * g.n)
        .map(|i| [0.125, -0.25, 0.375][i / g.n])
        .collect();
    let dt = 1.0 / 128.0;
    let mut iterate = u0.clone();
    let mut reference = None;
    let mut reference_converged = false;
    for _ in 0..40 {
        let c = convection(g, &iterate).0;
        let effective: Vec<_> = force.iter().zip(c).map(|(f, c)| f - c).collect();
        let (u, p) = dense_step(g, op.viscosity(), dt, &u0, &effective);
        let change = maximum(
            &u.iter()
                .zip(&iterate)
                .map(|(a, b)| a - b)
                .collect::<Vec<_>>(),
        );
        iterate = u.clone();
        reference = Some((u, p));
        if change < 1e-14 {
            reference_converged = true;
            break;
        }
    }
    assert!(
        reference_converged,
        "independent dense nonlinear oracle exhausted its own convergence bound"
    );
    let (reference, p) = reference.unwrap();
    let mut reference_residual = g.momentum(&u0, &reference, &p, &force, op.viscosity(), dt);
    for (r, c) in reference_residual
        .iter_mut()
        .zip(convection(g, &reference).0)
    {
        *r += c;
    }
    assert!(
        maximum(&reference_residual) < 1e-10,
        "independent dense original-state residual did not converge"
    );
    let mut state = op.state(u0.clone(), vec![0.0; g.n], 0.0).unwrap();
    let original = state_snapshot(&state);
    let mut work = ample();
    let before = work.remaining();
    let prepared = state
        .prepare_centered_transport(op.force(force.clone()).unwrap(), dt, policy(&op), &mut work)
        .unwrap();
    assert_eq!(snapshot(prepared.source()), original.0);
    assert_close(
        prepared.candidate().velocity().as_slice(),
        &reference,
        2e-12,
    );
    assert_close(prepared.candidate().pressure().as_slice(), &p, 3e-11);
    let receipt = prepared.receipt();
    assert!(receipt.iterations().len() > 1);
    assert_eq!(receipt.external_force().as_slice(), force);
    assert_eq!(receipt.operations(), before - work.remaining());
    assert!(receipt.operations() <= receipt.cost().worst_case_operations);
    let mut previous = receipt.initial_residual();
    for iteration in receipt.iterations() {
        assert!(
            iteration.residual <= policy(&op).endpoint.momentum
                || iteration.residual <= 0.5 * previous
        );
        previous = iteration.residual;
    }
    let u = prepared.candidate().velocity().as_slice();
    let p = prepared.candidate().pressure().as_slice();
    let (c, d) = convection(g, u);
    let mut residual = g.momentum(&u0, u, p, &force, op.viscosity(), dt);
    for (r, c) in residual.iter_mut().zip(&c) {
        *r += c;
    }
    assert_close(receipt.diagnostics().momentum_residual(), &residual, 2e-12);
    let stale = convection(g, &u0).0;
    assert!(maximum(&c.iter().zip(stale).map(|(a, b)| a - b).collect::<Vec<_>>()) > 1e-4);
    let volume = g.h.into_iter().product::<f64>();
    let w = receipt.diagnostics().work();
    let b = volume * 0.5 * u.iter().zip(&u0).map(|(a, b)| (a - b).powi(2)).sum::<f64>();
    let q = dt * volume * 0.5 * u.iter().zip(d).map(|(u, d)| u * u * d).sum::<f64>();
    assert!((w.temporal_dissipation - b).abs() < 1e-12);
    assert!((w.divergence_work - q).abs() < 1e-12);
    assert!((w.external_work - dt * volume * dot(u, &force)).abs() < 1e-12);
    assert!((w.viscous_dissipation - g.dissipation(u, op.viscosity())).abs() < 1e-11);
    assert!((w.residual_work - dt * volume * dot(u, &residual)).abs() < 1e-11);
    assert!(w.defect.abs() < 1e-10);
    for a in 0..3 {
        let old = u0[a * g.n..(a + 1) * g.n].iter().sum::<f64>() / g.n as f64;
        assert!(
            (receipt.diagnostics().mean_velocity()[a] - old - dt * [0.125, -0.25, 0.375][a]).abs()
                < 1e-13
        );
    }
    let candidate = snapshot(prepared.candidate());
    let remaining = work.remaining();
    let outcome = prepared.commit();
    assert_eq!(snapshot(outcome.committed()), candidate);
    assert_eq!(snapshot(outcome.previous()), original.0);
    assert_eq!(work.remaining(), remaining);
}

#[test]
fn centered_measurement_gathers_all_axes_even_when_stale_linear_equation_is_satisfied() {
    let g = Coordinates::new([3, 4, 5], [1.5, 4.0, 10.0]);
    let op = operator(g.shape, [1.5, 4.0, 10.0], 0.25);
    let source = solenoidal(g);
    let force = vec![0.0; 3 * g.n];
    let dt = 1.0 / 64.0;
    let c0 = convection(g, &source).0;
    let effective: Vec<_> = c0.iter().map(|c| -c).collect();
    let (u, p) = dense_step(g, op.viscosity(), dt, &source, &effective);
    let c1 = convection(g, &u).0;
    let source = op.velocity(source).unwrap();
    let u = op.velocity(u).unwrap();
    let p = op.pressure(p).unwrap();
    let f = op.force(force).unwrap();
    let d = op
        .measure_centered_transport(&source, &u, &p, &f, dt, &mut ample())
        .unwrap();
    assert!(d.maximum_momentum() > 1e-3);
    assert_close(
        d.momentum_residual(),
        &c1.iter().zip(c0).map(|(a, b)| a - b).collect::<Vec<_>>(),
        1e-11,
    );
    assert!(d.work().absolute_residual_work >= d.work().residual_work.abs());
}

#[test]
fn centered_nonzero_divergence_pressure_and_residual_account_is_not_a_solved_certificate() {
    let g = Coordinates::new([3, 4, 5], [1.5, 4.0, 20.0]);
    let op = operator(g.shape, [1.5, 4.0, 20.0], 0.25);
    let raw: Vec<_> = (0..3 * g.n)
        .map(|i| ((i * 17 + 3) % 31) as f64 / 8.0 - 1.5)
        .collect();
    let (c, dual) = convection(g, &raw);
    let div = g.divergence(&raw);
    let p: Vec<_> = div.iter().map(|d| d - div[0]).collect();
    let gp = g.gradient(&p);
    let a = g.viscous(&raw, op.viscosity());
    let f: Vec<_> = gp.iter().zip(a).map(|(gp, a)| gp - a).collect();
    let u = op.velocity(raw.clone()).unwrap();
    let p = op.pressure(p).unwrap();
    let f = op.force(f).unwrap();
    let dt = 1.0 / 64.0;
    let d = op
        .measure_centered_transport(&u, &u, &p, &f, dt, &mut ample())
        .unwrap();
    assert_close(d.momentum_residual(), &c, 0.0);
    assert_close(d.divergence(), &div, 0.0);
    for alpha in 0..3 {
        assert_eq!(c[alpha * g.n..(alpha + 1) * g.n].iter().sum::<f64>(), 0.0);
    }
    assert_eq!(
        dot(&raw, &c),
        0.5 * raw.iter().zip(dual).map(|(u, d)| u * u * d).sum::<f64>()
    );
    let w = d.work();
    assert!(d.maximum_momentum() > 1.0 && d.maximum_divergence() > 1.0);
    assert!(
        w.pressure_work > 0.0
            && w.divergence_work.abs() > 1e-4
            && w.absolute_residual_work > w.residual_work.abs()
    );
    assert_eq!(w.residual_work, w.divergence_work);
    assert_eq!(w.temporal_dissipation, 0.0);
    assert_eq!(w.defect, 0.0);
}

#[test]
fn centered_preflight_cfl_iteration_exhaustion_and_cancellation_preserve_history() {
    let g = Coordinates::new([3, 4, 3], [1.5, 4.0, 6.0]);
    let op = operator(g.shape, [1.5, 4.0, 6.0], 0.2);
    let dt = 1.0 / 128.0;
    let mut state = op.state(solenoidal(g), vec![0.0; g.n], 0.0).unwrap();
    state
        .prepare_centered_transport(
            op.force(vec![0.0; 3 * g.n]).unwrap(),
            dt,
            policy(&op),
            &mut ample(),
        )
        .unwrap()
        .commit();
    let original = state_snapshot(&state);
    let mut limits = policy(&op);
    limits.max_iterations = 1;
    let cost = op.centered_transport_cost(limits).unwrap();
    let mut work = Stokes3Budget::new(cost.worst_case_operations);
    assert!(matches!(
        state.prepare_centered_transport(
            op.force(vec![0.0; 3 * g.n]).unwrap(),
            dt,
            limits,
            &mut work
        ),
        Err(Error::Exhausted { iterations: 1, .. })
    ));
    assert_eq!(work.remaining(), 0);
    assert_eq!(state_snapshot(&state), original);
    let mut short = Stokes3Budget::new(cost.worst_case_operations - 1);
    assert!(matches!(
        state.prepare_centered_transport(
            op.force(vec![0.0; 3 * g.n]).unwrap(),
            dt,
            limits,
            &mut short
        ),
        Err(Error::WorkAdmission { .. })
    ));
    assert_eq!(short.remaining(), cost.worst_case_operations - 1);
    assert_eq!(state_snapshot(&state), original);
    limits.endpoint.workspace_values = cost.minimum_workspace_values - 1;
    let mut workspace_work = ample();
    let workspace_before = workspace_work.remaining();
    assert!(matches!(
        state.prepare_centered_transport(
            op.force(vec![0.0; 3 * g.n]).unwrap(),
            dt,
            limits,
            &mut workspace_work
        ),
        Err(Error::Stokes(Stokes3Error::Storage { .. }))
    ));
    assert_eq!(workspace_work.remaining(), workspace_before);
    let token = Stokes3Cancellation::default();
    token.cancel();
    let mut cancelled = Stokes3Budget::with_cancellation(1_000_000, token);
    assert!(matches!(
        state.prepare_centered_transport(
            op.force(vec![0.0; 3 * g.n]).unwrap(),
            dt,
            policy(&op),
            &mut cancelled
        ),
        Err(Error::Stokes(Stokes3Error::Cancelled))
    ));
    assert_eq!(cancelled.remaining(), 1_000_000);
    assert_eq!(state_snapshot(&state), original);
    let mut work = ample();
    let prepared = state
        .prepare_centered_transport(
            op.force(vec![0.0; 3 * g.n]).unwrap(),
            dt,
            policy(&op),
            &mut work,
        )
        .unwrap();
    drop(prepared);
    assert!(work.remaining() < 2_000_000_000);
    assert_eq!(state_snapshot(&state), original);
}

#[test]
fn centered_late_fft_scratch_refusal_retains_spent_work_and_complete_history() {
    let shape = [37, 3, 3];
    let op = operator(shape, [37.0, 3.0, 3.0], 0.25);
    let n = op.grid().cells();
    let mut planner = rustfft::FftPlanner::<f64>::new();
    let scratch = shape
        .into_iter()
        .map(|axis| {
            planner
                .plan_fft_forward(axis)
                .get_inplace_scratch_len()
                .max(planner.plan_fft_inverse(axis).get_inplace_scratch_len())
        })
        .max()
        .unwrap();
    assert!(
        scratch > 0,
        "locked provider's non-butterfly prime must exercise actual FFT scratch"
    );
    let mut state = op.state(vec![0.125; 3 * n], vec![0.0; n], 0.0).unwrap();
    let dt = 1.0 / 256.0;
    state
        .prepare_centered_transport(
            op.force(vec![0.0625; 3 * n]).unwrap(),
            dt,
            policy(&op),
            &mut ample(),
        )
        .unwrap()
        .commit();
    let original = state_snapshot(&state);
    let mut limits = policy(&op);
    let cost = op.centered_transport_cost(limits).unwrap();
    limits.endpoint.workspace_values = cost.minimum_workspace_values;
    let mut work = ample();
    let before = work.remaining();
    let error = state
        .prepare_centered_transport(op.force(vec![0.0; 3 * n]).unwrap(), dt, limits, &mut work)
        .unwrap_err();
    assert!(
        matches!(error,Error::Stokes(Stokes3Error::Storage{requested,limit}) if requested>cost.minimum_workspace_values && limit==cost.minimum_workspace_values)
    );
    assert!(work.remaining() < before);
    assert_eq!(state_snapshot(&state), original);
}

#[test]
fn centered_exact_cfl_equality_hidden_sum_and_candidate_guard_are_distinct() {
    let op = operator([3; 3], [3.0; 3], 0.25);
    let n = op.grid().cells();
    let mut u = vec![0.0; 3 * n];
    u[..n].fill(1.0);
    let mut state = op.state(u, vec![0.0; n], 0.0).unwrap();
    // Source equality passes exactly; the native FFT candidate rounds upward
    // and must independently refuse rather than weaken the closed CFL guard.
    assert!(matches!(
        state.prepare_centered_transport(
            op.force(vec![0.0; 3 * n]).unwrap(),
            0.25,
            policy(&op),
            &mut ample()
        ),
        Err(Error::Cfl { iteration: 1, .. })
    ));
    let mut p = policy(&op);
    p.outgoing_cfl = f64::from_bits(0.25_f64.to_bits() - 1);
    assert!(matches!(
        state.prepare_centered_transport(
            op.force(vec![0.0; 3 * n]).unwrap(),
            0.25,
            p,
            &mut ample()
        ),
        Err(Error::Cfl { iteration: 0, .. })
    ));
    let mut hidden = vec![0.0; 3 * n];
    hidden[..n].fill(0.25);
    hidden[n..2 * n].fill(2.0_f64.powi(-57));
    let mut state = op.state(hidden, vec![0.0; n], 0.0).unwrap();
    assert!(matches!(
        state.prepare_centered_transport(
            op.force(vec![0.0; 3 * n]).unwrap(),
            1.0,
            policy(&op),
            &mut ample()
        ),
        Err(Error::Cfl {
            iteration: 0,
            reading: 0.25,
            ..
        })
    ));
    let mut state = op.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    let original = state_snapshot(&state);
    let mut f = vec![0.0; 3 * n];
    f[..n].fill(0.5);
    assert!(matches!(
        state.prepare_centered_transport(op.force(f).unwrap(), 1.0, policy(&op), &mut ample()),
        Err(Error::Cfl { iteration: 1, .. })
    ));
    assert_eq!(state_snapshot(&state), original);
}

#[test]
fn centered_zero_tolerance_native_steady_control_refuses_observed_noncontraction() {
    let g = Coordinates::new([3, 4, 3], [1.5, 4.0, 6.0]);
    let op = operator(g.shape, [1.5, 4.0, 6.0], 0.2);
    let u = solenoidal(g);
    let c = convection(g, &u).0;
    let a = g.viscous(&u, op.viscosity());
    let f: Vec<_> = c.iter().zip(a).map(|(c, a)| c - a).collect();
    let mut state = op.state(u, vec![0.0; g.n], 0.0).unwrap();
    let original = state_snapshot(&state);
    let mut p = policy(&op);
    p.endpoint.momentum = 0.0;
    let mut work = ample();
    assert!(matches!(
        state.prepare_centered_transport(op.force(f).unwrap(), 1.0 / 128.0, p, &mut work),
        Err(Error::Noncontraction { .. })
    ));
    assert_eq!(state_snapshot(&state), original);
    assert!(work.remaining() < 2_000_000_000);
}

#[test]
fn centered_owner_policy_and_live_receipt_authority_are_explicit() {
    let shape = [3, 4, 5];
    let op = operator(shape, [3.0, 4.0, 5.0], 0.25);
    let other = operator(shape, [3.0, 4.0, 5.0], 0.25);
    let n = op.grid().cells();
    let mut state = op.state(vec![0.125; 3 * n], vec![0.0; n], 0.0).unwrap();
    let original = state_snapshot(&state);
    let mut work = ample();
    let before = work.remaining();
    assert!(matches!(
        state.prepare_centered_transport(
            other.force(vec![0.0; 3 * n]).unwrap(),
            0.125,
            policy(&op),
            &mut work
        ),
        Err(Error::Stokes(Stokes3Error::Owner))
    ));
    for iterations in [0, 13] {
        let mut limits = policy(&op);
        limits.max_iterations = iterations;
        assert!(matches!(
            state.prepare_centered_transport(
                op.force(vec![0.0; 3 * n]).unwrap(),
                0.125,
                limits,
                &mut work
            ),
            Err(Error::Limits)
        ));
    }
    for cfl in [0.0, 0.25001, f64::NAN] {
        let mut limits = policy(&op);
        limits.outgoing_cfl = cfl;
        assert!(matches!(
            state.prepare_centered_transport(
                op.force(vec![0.0; 3 * n]).unwrap(),
                0.125,
                limits,
                &mut work
            ),
            Err(Error::Limits)
        ));
    }
    assert_eq!(work.remaining(), before);
    assert_eq!(state_snapshot(&state), original);
    let foreign = other.velocity(vec![0.125; 3 * n]).unwrap();
    let p = op.pressure(vec![0.0; n]).unwrap();
    let f = op.force(vec![0.0; 3 * n]).unwrap();
    assert!(matches!(
        op.measure_centered_transport(
            state.current().velocity(),
            &foreign,
            &p,
            &f,
            0.125,
            &mut work
        ),
        Err(Error::Stokes(Stokes3Error::Owner))
    ));
    let token = Stokes3Cancellation::default();
    let mut budget = Stokes3Budget::with_cancellation(1_000_000, token.clone());
    let prepared = state
        .prepare_centered_transport(
            op.force(vec![0.0; 3 * n]).unwrap(),
            0.125,
            policy(&op),
            &mut budget,
        )
        .unwrap();
    let force_pointer = prepared.receipt().external_force().as_slice().as_ptr();
    let candidate = snapshot(prepared.candidate());
    let remaining = budget.remaining();
    token.cancel();
    let outcome = prepared.commit();
    assert_eq!(snapshot(outcome.committed()), candidate);
    assert_eq!(snapshot(outcome.previous()), original.0);
    assert_eq!(
        outcome.receipt().external_force().as_slice().as_ptr(),
        force_pointer
    );
    assert_eq!(budget.remaining(), remaining);
}
