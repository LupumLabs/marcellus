use super::*;
use rustfft::num_complex::Complex64 as C;
fn transfer(z: C) -> C {
    (C::new(1.0, 0.0) + z / 3.0) / (C::new(1.0, 0.0) - 2.0 * z / 3.0 + z * z / 6.0)
}
#[test]
fn radau_all_axis_signed_shear_phase_nyquist_and_stiff_diffusion_match_stored_words() {
    let shape = [6, 8, 10];
    let lengths = [3.0, 4.0, 7.5];
    let g = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, 0.15);
    let (inverse, rates) = super::super::momentum::stored_coefficients(&op);
    let dt = 1.0 / 64.0;
    for alpha in 0..3 {
        let beta = (alpha + 1) % 3;
        for speed in [-0.5, 0.5] {
            for nyquist in [false, true] {
                let theta = if nyquist {
                    std::f64::consts::PI
                } else {
                    TAU / shape[beta] as f64
                };
                let mut u = vec![0.0; 3 * g.n];
                u[beta * g.n..(beta + 1) * g.n].fill(speed);
                g.each(|k, p| {
                    u[alpha * g.n + k] = 0.125
                        + if nyquist {
                            if p[beta] % 2 == 0 { 0.25 } else { -0.25 }
                        } else {
                            0.25 * (theta * (p[beta] as f64 + 0.5)).cos()
                        }
                });
                let coefficient = |u: &[f64]| {
                    let mut sum = C::new(0.0, 0.0);
                    g.each(|k, p| {
                        sum += (u[alpha * g.n + k] - 0.125)
                            * C::from_polar(1.0, -theta * p[beta] as f64)
                    });
                    sum / g.n as f64
                };
                let z0 = coefficient(&u);
                let lambda = 4.0 * rates[beta] * (theta / 2.0).sin().powi(2);
                let angular = if nyquist {
                    0.0
                } else {
                    speed * inverse[beta] * theta.sin()
                };
                let gamma = transfer(C::new(-dt * lambda, -dt * angular));
                let expected = z0 * gamma.powu(4);
                let mut state = op.state(u, vec![0.0; g.n], 0.0).unwrap();
                for _ in 0..4 {
                    state
                        .prepare_radau_transport(zero_forces(&op), dt, policy(&op), &mut ample())
                        .unwrap()
                        .commit();
                }
                let actual = coefficient(state.current().velocity().as_slice());
                assert!(
                    (actual - expected).norm() < 2e-10,
                    "a{alpha}b{beta} speed{speed} nyq{nyquist}: {actual:?} vs {expected:?}"
                );
                if !nyquist {
                    assert!((actual / z0).arg() * speed < 0.0);
                } else {
                    assert!((actual / z0).im.abs() < 1e-12);
                }
                assert!(maximum(state.current().pressure().as_slice()) < 1e-10);
            }
        }
    }
    for alpha in 0..3 {
        let beta = (alpha + 1) % 3;
        for stiffness in [0.1, 1.0, 10.0, 100.0] {
            let mut u = vec![0.0; 3 * g.n];
            g.each(|k, p| u[alpha * g.n + k] = if p[beta] % 2 == 0 { 1e-6 } else { -1e-6 });
            let dt = stiffness / (4.0 * rates[beta]);
            let gamma = transfer(C::new(-stiffness, 0.0)).re;
            let expected: Vec<_> = u.iter().map(|u| gamma * u).collect();
            let mut state = op.state(u, vec![0.0; g.n], 0.0).unwrap();
            let outcome = state
                .prepare_radau_transport(zero_forces(&op), dt, policy(&op), &mut ample())
                .unwrap()
                .commit();
            assert_close(outcome.committed().velocity().as_slice(), &expected, 1e-16);
            let w = outcome.receipt().diagnostics().work();
            assert!(
                w.energy <= w.source_energy && w.temporal_dissipation > 0.0 && w.viscous_loss > 0.0
            );
            if stiffness == 100.0 {
                assert!(gamma.abs() < 0.02);
            }
            if stiffness > 3.0 {
                assert!(gamma < 0.0, "stiff damping is not scalar positivity");
            }
        }
    }
}
#[test]
fn radau_distinct_stage_forces_preserve_means_and_quadratic_time_quadrature() {
    let op = operator([3, 4, 3], [3.0, 4.0, 3.0], 0.25);
    let n = op.grid().cells();
    let dt = 0.125;
    let mut initial = vec![0.0; 3 * n];
    for a in 0..3 {
        initial[a * n..(a + 1) * n].fill([0.125, -0.25, 0.375][a]);
    }
    let mut state = op.state(initial.clone(), vec![0.0; n], 0.0).unwrap();
    let t = state.radau_stage_times(dt).unwrap();
    let f = |time: f64| {
        (0..3 * n)
            .map(|i| [0.25, -0.125, 0.5][i / n] * (1.0 + time + time * time))
            .collect::<Vec<_>>()
    };
    let outcome = state
        .prepare_radau_transport(
            forces(&op, [f(t.one_third), f(t.endpoint)]),
            dt,
            policy(&op),
            &mut ample(),
        )
        .unwrap()
        .commit();
    let integral = dt + dt * dt / 2.0 + dt.powi(3) / 3.0;
    let expected: Vec<_> = initial
        .iter()
        .enumerate()
        .map(|(i, u)| u + [0.25, -0.125, 0.5][i / n] * integral)
        .collect();
    assert_close(outcome.committed().velocity().as_slice(), &expected, 1e-14);
    assert_ne!(
        words(outcome.receipt().forcing().at(Stage::OneThird).as_slice()),
        words(outcome.receipt().forcing().at(Stage::Endpoint).as_slice())
    );
    assert_eq!(outcome.receipt().one_third().time(), t.one_third);
    assert_eq!(outcome.committed().time(), t.endpoint);
}
