use super::*;
use navier::cartesian::{
    MomentumTransport3Error as Error, MomentumTransport3Limits as Limits,
    MomentumTransport3Quantity as Quantity,
};

#[path = "transport/fixtures.rs"]
mod manufactured;

fn policy(op: &PeriodicStokes3) -> Limits {
    Limits {
        linear: Stokes3Limits {
            workspace_values: 64 * op.grid().cells() + 16384,
            ..limits(op)
        },
        cfl: 0.8,
        source_divergence: 100.0,
        divergence_inheritance: 1e-12,
        predictor_residual: 1e-10,
        momentum_drift: 1e-9,
        advection_energy_growth: 1e6,
        advection_energy_loss: 1e6,
    }
}

fn shift(g: Coordinates, mut p: [usize; 3], axis: usize, forward: bool) -> usize {
    p[axis] = (p[axis] + if forward { 1 } else { g.shape[axis] - 1 }) % g.shape[axis];
    g.index(p)
}

/// Coordinate-only gather oracle. It never traverses a production face table,
/// calls the production transport arithmetic, or reads predictor accumulators.
fn convection(g: Coordinates, u: &[f64]) -> (Vec<f64>, Vec<f64>, Vec<f64>, f64) {
    let mut c = vec![0.0; 3 * g.n];
    let mut dual_div = vec![0.0; 3 * g.n];
    let mut jump_loss = vec![0.0; 9];
    let mut outgoing = 0.0_f64;
    g.each(|k, p| {
        for alpha in 0..3 {
            let ka = shift(g, p, alpha, true);
            let mut rate = 0.0;
            for beta in 0..3 {
                let kb = shift(g, p, beta, true);
                let back = shift(g, p, beta, false);
                let mut back_point = p;
                back_point[beta] = (back_point[beta] + g.shape[beta] - 1) % g.shape[beta];
                let back_alpha = shift(g, back_point, alpha, true);
                let a = 0.5 * (u[beta * g.n + k] + u[beta * g.n + ka]);
                let b = 0.5 * (u[beta * g.n + back] + u[beta * g.n + back_alpha]);
                let outgoing_flux = a * u[alpha * g.n + if a >= 0.0 { k } else { kb }];
                let incoming_flux = b * u[alpha * g.n + if b >= 0.0 { back } else { k }];
                c[alpha * g.n + k] += (outgoing_flux - incoming_flux) / g.h[beta];
                dual_div[alpha * g.n + k] += (a - b) / g.h[beta];
                rate += (a.max(0.0) + (-b).max(0.0)) / g.h[beta];
                jump_loss[3 * alpha + beta] +=
                    a.abs() * (u[alpha * g.n + kb] - u[alpha * g.n + k]).powi(2) / g.h[beta];
            }
            outgoing = outgoing.max(rate);
        }
    });
    (c, dual_div, jump_loss, outgoing)
}

fn arbitrary(n: usize) -> Vec<f64> {
    (0..3 * n)
        .map(|i| ((i * 17 + 3) % 31) as f64 / 16.0 - 1.0)
        .collect()
}

#[test]
fn all_nine_component_direction_fluxes_match_coordinate_oracle_across_seams_and_signs() {
    let shape = [3, 4, 5];
    let lengths = [1.5, 4.0, 10.0];
    let g = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, 0.2);
    let dt = 1.0 / 128.0;
    for alpha in 0..3 {
        for beta in 0..3 {
            for sign in [-1.0, 1.0] {
                let mut u = vec![sign * 0.5; 3 * g.n];
                g.each(|k, p| u[alpha * g.n + k] = sign * ((p[beta] * 3 % 5) as f64 / 4.0 - 0.5));
                let (c, _, _, _) = convection(g, &u);
                let expected: Vec<_> = u.iter().zip(c).map(|(u, c)| u - dt * c).collect();
                let mut state = op.state(u, vec![0.0; g.n], 0.0).unwrap();
                let prepared = state
                    .prepare_momentum_transport(
                        op.force(vec![0.0; 3 * g.n]).unwrap(),
                        dt,
                        policy(&op),
                        &mut budget(),
                    )
                    .unwrap();
                assert_close(prepared.receipt().predictor().as_slice(), &expected, 2e-15);
                assert!(maximum(prepared.receipt().diagnostics().predictor_residual()) < 1e-12);
                assert!(maximum(prepared.receipt().diagnostics().momentum_residual()) < 1e-11);
            }
        }
    }
}

#[test]
fn exact_dyadic_dual_divergence_conservation_and_energy_identity_controls() {
    let g = Coordinates::new([3, 4, 5], [1.5, 4.0, 10.0]);
    let op = operator(g.shape, [1.5, 4.0, 10.0], 0.25);
    let u = arbitrary(g.n);
    let (c, dual, jump, _) = convection(g, &u);
    let primal = g.divergence(&u);
    g.each(|k, p| {
        for alpha in 0..3 {
            assert_eq!(
                dual[alpha * g.n + k],
                0.5 * (primal[k] + primal[shift(g, p, alpha, true)])
            );
        }
    });
    for alpha in 0..3 {
        assert_eq!(c[alpha * g.n..(alpha + 1) * g.n].iter().sum::<f64>(), 0.0);
    }
    assert_eq!(
        dot(&u, &c),
        0.5 * (jump.iter().sum::<f64>() + u.iter().zip(&dual).map(|(u, d)| u * u * d).sum::<f64>())
    );
    assert!(jump.iter().all(|j| *j > 0.0));
    let dt = 1.0 / 128.0;
    let mut state = op.state(u.clone(), vec![0.0; g.n], 0.0).unwrap();
    let prepared = state
        .prepare_momentum_transport(
            op.force(vec![0.0; 3 * g.n]).unwrap(),
            dt,
            policy(&op),
            &mut budget(),
        )
        .unwrap();
    let d = prepared.receipt().diagnostics();
    assert_eq!(d.divergence_inheritance(), 0.0);
    assert_eq!(maximum(d.predictor_residual()), 0.0);
    let w = d.work();
    let volume = g.h.into_iter().product::<f64>();
    assert!((w.upwind_dissipation - dt * volume * 0.5 * jump.iter().sum::<f64>()).abs() < 1e-12);
    assert!(
        (w.divergence_work
            - dt * volume * 0.5 * u.iter().zip(dual).map(|(u, d)| u * u * d).sum::<f64>())
        .abs()
            < 1e-12
    );
    assert!(w.advection_defect.abs() < 1e-12);
    assert_eq!(
        w.forward_euler_correction,
        dt * dt * volume * 0.5 * dot(&c, &c)
    );
    assert!(w.defect.abs() < 1e-11);
    assert!(maximum(&d.momentum_drift()) < 1e-12);
}

/// Independent reference-only conservative scalar kernel, with speeds frozen
/// from a solenoidal face field. There is deliberately no production scalar API.
#[test]
fn reference_scalar_is_positive_and_constant_preserving_at_valid_outgoing_cfl() {
    let g = Coordinates::new([3, 4, 5], [3.0, 4.0, 5.0]);
    let mut advector = vec![0.0; 3 * g.n];
    g.each(|k, p| {
        advector[k] = if p[1] % 2 == 0 { 0.5 } else { -0.5 };
        advector[g.n + k] = if p[2] % 2 == 0 { -0.25 } else { 0.25 };
        advector[2 * g.n + k] = if p[0] % 2 == 0 { 0.125 } else { -0.125 };
    });
    assert_eq!(maximum(&g.divergence(&advector)), 0.0);
    let dt = 0.5;
    for alpha in 0..3 {
        let scalar_step = |s: &[f64]| {
            let mut out = s.to_vec();
            let mut outgoing_max = 0.0_f64;
            g.each(|k, p| {
                let ka = shift(g, p, alpha, true);
                let mut outgoing = 0.0;
                for beta in 0..3 {
                    let kb = shift(g, p, beta, true);
                    let a = 0.5 * (advector[beta * g.n + k] + advector[beta * g.n + ka]);
                    let transfer = dt / g.h[beta] * a * s[if a >= 0.0 { k } else { kb }];
                    out[k] -= transfer;
                    out[kb] += transfer;
                    let back = shift(g, p, beta, false);
                    let mut bp = p;
                    bp[beta] = (bp[beta] + g.shape[beta] - 1) % g.shape[beta];
                    let ba = shift(g, bp, alpha, true);
                    let b = 0.5 * (advector[beta * g.n + back] + advector[beta * g.n + ba]);
                    outgoing += dt / g.h[beta] * (a.max(0.0) + (-b).max(0.0));
                }
                outgoing_max = outgoing_max.max(outgoing);
            });
            assert!(outgoing_max <= 1.0);
            out
        };
        let s: Vec<_> = (0..g.n).map(|k| (k % 7) as f64 / 8.0).collect();
        let out = scalar_step(&s);
        assert!(out.iter().all(|v| *v >= 0.0 && *v <= 0.75));
        assert_eq!(out.iter().sum::<f64>(), s.iter().sum::<f64>());
        assert_eq!(scalar_step(&vec![0.75; g.n]), vec![0.75; g.n]);
    }
}

#[test]
fn complete_imex_pair_matches_independent_dense_saddlepoint_and_original_force_ledger() {
    let g = Coordinates::new([3, 3, 3], [1.5, 3.0, 6.0]);
    let op = operator(g.shape, [1.5, 3.0, 6.0], 0.25);
    let u = arbitrary(g.n);
    let force: Vec<_> = (0..3 * g.n)
        .map(|i| ((i * 7) % 17) as f64 / 16.0 - 0.5)
        .collect();
    let dt = 1.0 / 128.0;
    let (c, _, _, outgoing) = convection(g, &u);
    let predictor: Vec<_> = u.iter().zip(&c).map(|(u, c)| u - dt * c).collect();
    let (expected, p) = dense_step(g, op.viscosity(), dt, &predictor, &force);
    let mut state = op.state(u.clone(), vec![0.0; g.n], 1.0).unwrap();
    let prepared = state
        .prepare_momentum_transport(
            op.force(force.clone()).unwrap(),
            dt,
            policy(&op),
            &mut budget(),
        )
        .unwrap();
    assert_close(prepared.candidate().velocity().as_slice(), &expected, 2e-13);
    assert_close(prepared.candidate().pressure().as_slice(), &p, 2e-12);
    assert_eq!(prepared.receipt().external_force().as_slice(), force);
    assert_eq!(prepared.receipt().limits().cfl, 0.8);
    assert!((prepared.receipt().maximum_cfl() - dt * outgoing).abs() < 1e-15);
    let actual = prepared.candidate().velocity().as_slice();
    let mut full = g.momentum(
        &u,
        actual,
        prepared.candidate().pressure().as_slice(),
        &force,
        op.viscosity(),
        dt,
    );
    for (r, c) in full.iter_mut().zip(c) {
        *r += c;
    }
    assert_close(
        prepared.receipt().diagnostics().momentum_residual(),
        &full,
        1e-13,
    );
    let work = prepared.receipt().diagnostics().work();
    let v = g.h.into_iter().product::<f64>();
    assert!((work.external_work - dt * v * dot(actual, &force)).abs() < 1e-14);
    assert!((work.viscous_dissipation - g.dissipation(actual, op.viscosity())).abs() < 1e-12);
    assert!(work.upwind_dissipation > 0.0);
    assert!(work.temporal_dissipation > 0.0);
    assert!(work.defect.abs() < 1e-12);
}

#[test]
fn independent_assessment_detects_a_wrong_predictor_despite_zero_linear_residual() {
    let op = operator([3, 4, 5], [3.0, 4.0, 5.0], 0.25);
    let n = op.grid().cells();
    let source = op.velocity(vec![1.0; 3 * n]).unwrap();
    let wrong = op.velocity(vec![1.25; 3 * n]).unwrap();
    let p = op.pressure(vec![0.0; n]).unwrap();
    let f = op.force(vec![0.0; 3 * n]).unwrap();
    let d = op
        .measure_momentum_transport(&source, &wrong, &wrong, &p, &f, 0.125, &mut budget())
        .unwrap();
    assert_eq!(d.linear().maximum_momentum(), 0.0);
    assert_eq!(maximum(d.predictor_residual()), 2.0);
    assert_eq!(maximum(d.momentum_residual()), 2.0);
    let w = d.work();
    assert_eq!(w.upwind_dissipation, 0.0);
    assert_eq!(
        w.forward_euler_correction,
        0.5 * (3 * n) as f64 * 0.25_f64.powi(2)
    );
    assert_eq!(w.predictor_residual_work, (3 * n) as f64 * 0.25);
    assert_eq!(w.advection_defect, 0.0);
    assert_eq!(w.defect, 0.0);
    assert_eq!(d.momentum_drift(), [15.0; 3]);
    let foreign = operator([3, 4, 5], [3.0, 4.0, 5.0], 0.25);
    let other = foreign.velocity(vec![1.0; 3 * n]).unwrap();
    assert!(matches!(
        op.measure_momentum_transport(&other, &wrong, &wrong, &p, &f, 0.125, &mut budget()),
        Err(Error::Stokes(Stokes3Error::Owner))
    ));
}

#[test]
fn constant_state_and_uniform_force_have_zero_transport_and_one_complete_commit() {
    let op = operator([3, 4, 5], [1.5, 4.0, 10.0], 0.25);
    let n = op.grid().cells();
    let u: Vec<_> = (0..3 * n).map(|i| [0.25, -0.5, 0.125][i / n]).collect();
    let force: Vec<_> = (0..3 * n).map(|i| [0.5, -0.25, 0.125][i / n]).collect();
    let mut state = op.state(u.clone(), vec![0.0; n], 0.25).unwrap();
    let original = snapshot(state.current());
    let cancellation = Stokes3Cancellation::default();
    let mut allowance = Stokes3Budget::with_cancellation(100_000_000, cancellation.clone());
    let prepared = state
        .prepare_momentum_transport(
            op.force(force.clone()).unwrap(),
            0.125,
            policy(&op),
            &mut allowance,
        )
        .unwrap();
    assert_eq!(snapshot(prepared.source()), original);
    assert_eq!(prepared.receipt().predictor().as_slice(), u);
    let candidate = snapshot(prepared.candidate());
    let predictor_pointer = prepared.receipt().predictor().as_slice().as_ptr();
    let external_pointer = prepared.receipt().external_force().as_slice().as_ptr();
    let remaining = allowance.remaining();
    cancellation.cancel();
    let outcome = prepared.commit();
    assert_eq!(allowance.remaining(), remaining);
    assert_eq!(snapshot(outcome.committed()), candidate);
    assert_eq!(snapshot(outcome.previous()), original);
    assert!(outcome.retired_history().is_none());
    assert_eq!(outcome.receipt().operations(), 100_000_000 - remaining);
    assert_eq!(
        outcome.receipt().predictor().as_slice().as_ptr(),
        predictor_pointer
    );
    assert_eq!(
        outcome.receipt().external_force().as_slice().as_ptr(),
        external_pointer
    );
    assert_eq!(
        outcome
            .receipt()
            .diagnostics()
            .work()
            .advection_energy_change,
        0.0
    );
    assert_eq!(outcome.receipt().source_time(), 0.25);
    assert_eq!(outcome.receipt().endpoint_time(), 0.375);
    let expected: Vec<_> = u.iter().zip(force).map(|(u, f)| u + 0.125 * f).collect();
    assert_close(outcome.committed().velocity().as_slice(), &expected, 1e-14);
    let first = snapshot(state.current());
    let second = state
        .prepare_momentum_transport(
            op.force(vec![0.0; 3 * n]).unwrap(),
            0.125,
            policy(&op),
            &mut budget(),
        )
        .unwrap()
        .commit();
    assert_eq!(snapshot(second.previous()), first);
    assert_eq!(snapshot(second.retired_history().unwrap()), original);
    assert_eq!(second.committed().step(), 2);
}

#[test]
fn refusal_drop_owner_and_phase_exhaustion_preserve_complete_history_and_spent_work() {
    let op = operator([3, 4, 5], [3.0, 4.0, 5.0], 0.25);
    let n = op.grid().cells();
    let mut state = op.state(vec![0.25; 3 * n], vec![0.0; n], 0.0).unwrap();
    state
        .prepare_momentum_transport(
            op.force(vec![0.125; 3 * n]).unwrap(),
            0.125,
            policy(&op),
            &mut budget(),
        )
        .unwrap()
        .commit();
    let retained = state_snapshot(&state);
    let mut allowance = budget();
    let dropped = state
        .prepare_momentum_transport(
            op.force(vec![0.25; 3 * n]).unwrap(),
            0.125,
            policy(&op),
            &mut allowance,
        )
        .unwrap();
    let workspace = dropped.receipt().workspace_values();
    let operations = dropped.receipt().operations();
    drop(dropped);
    assert_eq!(state_snapshot(&state), retained);
    assert_eq!(allowance.remaining(), 100_000_000 - operations);
    // Source scan, exact CFL, shared flux, predictor rounding, solver, and
    // independent final assessment are distinct charged refusal points.
    for credits in [
        0,
        n as u64,
        (4 * n) as u64,
        (13 * n) as u64,
        (16 * n) as u64,
        operations - 1,
    ] {
        let mut work = Stokes3Budget::new(credits);
        assert!(matches!(
            state.prepare_momentum_transport(
                op.force(vec![0.25; 3 * n]).unwrap(),
                0.125,
                policy(&op),
                &mut work
            ),
            Err(Error::Stokes(Stokes3Error::Work))
        ));
        assert_eq!(work.remaining(), 0);
        assert_eq!(state_snapshot(&state), retained);
    }
    let mut tight = policy(&op);
    tight.linear.workspace_values = workspace - 1;
    let mut work = budget();
    assert!(
        matches!(state.prepare_momentum_transport(op.force(vec![0.25;3*n]).unwrap(),0.125,tight,&mut work),Err(Error::Stokes(Stokes3Error::Storage{requested,limit})) if requested==workspace && limit==workspace-1)
    );
    assert_eq!(state_snapshot(&state), retained);
    let foreign = operator([3, 4, 5], [3.0, 4.0, 5.0], 0.25);
    let mut work = budget();
    assert!(matches!(
        state.prepare_momentum_transport(
            foreign.force(vec![0.0; 3 * n]).unwrap(),
            0.125,
            policy(&op),
            &mut work
        ),
        Err(Error::Stokes(Stokes3Error::Owner))
    ));
    assert_eq!(work.remaining(), 100_000_000);
    let token = Stokes3Cancellation::default();
    token.cancel();
    let mut work = Stokes3Budget::with_cancellation(100_000_000, token);
    assert!(matches!(
        state.prepare_momentum_transport(
            op.force(vec![0.0; 3 * n]).unwrap(),
            0.125,
            policy(&op),
            &mut work
        ),
        Err(Error::Stokes(Stokes3Error::Cancelled))
    ));
    assert_eq!(work.remaining(), 100_000_000);
    assert_eq!(state_snapshot(&state), retained);
}

#[test]
fn declared_source_divergence_cfl_growth_and_loss_are_actual_refusal_gates() {
    let op = operator([3, 4, 5], [3.0, 4.0, 5.0], 0.25);
    let n = op.grid().cells();
    let mut u = vec![0.0; 3 * n];
    for (k, v) in u[..n].iter_mut().enumerate() {
        *v = (k % 3) as f64 * 0.25;
    }
    let mut state = op.state(u, vec![0.0; n], 0.0).unwrap();
    let retained = state_snapshot(&state);
    let mut p = policy(&op);
    p.source_divergence = 0.0;
    assert!(matches!(
        state.prepare_momentum_transport(
            op.force(vec![0.0; 3 * n]).unwrap(),
            0.125,
            p,
            &mut budget()
        ),
        Err(Error::Diagnostic {
            quantity: Quantity::SourceDivergence,
            ..
        })
    ));
    assert_eq!(state_snapshot(&state), retained);
    let mut constant = op.state(vec![1.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    let mut p = policy(&op);
    p.cfl = 0.75;
    drop(
        constant
            .prepare_momentum_transport(op.force(vec![0.0; 3 * n]).unwrap(), 0.25, p, &mut budget())
            .unwrap(),
    );
    p.cfl = f64::from_bits(0.75_f64.to_bits() - 1);
    assert!(matches!(
        constant.prepare_momentum_transport(
            op.force(vec![0.0; 3 * n]).unwrap(),
            0.25,
            p,
            &mut budget()
        ),
        Err(Error::Cfl { face: 0, .. })
    ));
    for value in [0.0, -1.0, 1.0001, f64::INFINITY, f64::NAN] {
        let mut invalid = policy(&op);
        invalid.cfl = value;
        assert!(matches!(
            constant.prepare_momentum_transport(
                op.force(vec![0.0; 3 * n]).unwrap(),
                0.1,
                invalid,
                &mut budget()
            ),
            Err(Error::Limits)
        ));
    }
    // Solenoidal shear: transport loss is real and callers may refuse it.
    let g = Coordinates::new([3, 4, 5], [3.0, 4.0, 5.0]);
    let mut shear = vec![0.25; 3 * n];
    g.each(|k, p| shear[k] = (p[1] % 3) as f64 * 0.25);
    let mut state = op.state(shear, vec![0.0; n], 0.0).unwrap();
    let retained = state_snapshot(&state);
    let mut p = policy(&op);
    p.source_divergence = 0.0;
    p.advection_energy_loss = 0.0;
    assert!(
        matches!(state.prepare_momentum_transport(op.force(vec![0.0;3*n]).unwrap(),0.125,p,&mut budget()),Err(Error::Diagnostic{quantity:Quantity::AdvectionEnergyLoss,actual,..}) if actual>0.0)
    );
    assert_eq!(state_snapshot(&state), retained);
    // Compressible frozen sources need not contract energy even under outgoing
    // CFL. The source threshold and growth policy are distinct caller choices.
    let mut growing = vec![0.0; 3 * n];
    g.each(|k, p| {
        growing[k] = if p[0] == 0 { 1.0 } else { 0.0 };
        growing[n + k] = 4.0;
    });
    let mut state = op.state(growing, vec![0.0; n], 0.0).unwrap();
    let mut p = policy(&op);
    p.advection_energy_growth = 0.0;
    // The second component is compressed by the first; no divergence-free
    // stability premise is inferred from the finite native source threshold.
    assert!(
        matches!(state.prepare_momentum_transport(op.force(vec![0.0;3*n]).unwrap(),0.0625,p,&mut budget()),Err(Error::Diagnostic{quantity:Quantity::AdvectionEnergyGrowth,actual,..}) if actual>0.0)
    );
}

#[test]
fn unrepresentable_half_subnormal_dual_speed_refuses_without_installing_a_predictor() {
    let op = operator([3; 3], [3.0; 3], 0.25);
    let mut u = vec![0.0; 81];
    u[0] = f64::from_bits(1);
    let mut state = op.state(u, vec![0.0; 27], 0.0).unwrap();
    let original = state_snapshot(&state);
    let mut allowance = budget();
    // Exact products would be tiny enough that the rounded complete update
    // could retain its finite source words. This bounded native law nevertheless
    // requires representable nonzero dual-speed words and refuses half a minsub.
    assert!(matches!(
        state.prepare_momentum_transport(
            op.force(vec![0.0; 81]).unwrap(),
            0.125,
            policy(&op),
            &mut allowance
        ),
        Err(Error::Arithmetic(
            navier::cartesian::MomentumTransport3Stage::Speed
        ))
    ));
    assert_eq!(state_snapshot(&state), original);
    assert!(allowance.remaining() < 100_000_000);
}
