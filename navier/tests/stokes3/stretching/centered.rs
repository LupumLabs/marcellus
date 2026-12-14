use super::*;
use navier::cartesian::{
    CenteredTransport3Error, CenteredTransport3Limits, CenteredTransport3Outcome,
    CenteredTransport3Stage,
};

fn centered_policy(op: &PeriodicStokes3) -> CenteredTransport3Limits {
    CenteredTransport3Limits {
        endpoint: Stokes3Limits {
            workspace_values: 128 * op.grid().cells() + 32_768,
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
        temporal_loss: 0.025 * TAU.powi(3),
    }
}

fn centered_step<'s, 'a>(
    state: &'s mut StokesState3<'a>,
    force: Vec<f64>,
    timestep: f64,
    policy: CenteredTransport3Limits,
    work: &mut Stokes3Budget,
) -> CenteredTransport3Outcome<'s, 'a> {
    let op = state.current().velocity().operator();
    state
        .prepare_centered_transport(op.force(force).unwrap(), timestep, policy, work)
        .unwrap()
        .commit()
}

/// Assemble each conservative flux once and scatter it to its two face sites.
fn convection(g: Coordinates, faces: &[f64]) -> Vec<f64> {
    let face = |component, p| faces[component * g.n + g.index(p)];
    let mut result = vec![0.0; faces.len()];
    g.each(|cell, p| {
        for component in 0..3 {
            let head = shift(g, p, component, true);
            let offset = component * g.n;
            for direction in 0..3 {
                let next = shift(g, p, direction, true);
                let speed = (face(direction, p) + face(direction, head)) / 2.0;
                let advected = (face(component, p) + face(component, next)) / 2.0;
                let flux = speed * advected / g.h[direction];
                result[offset + cell] += flux;
                result[offset + g.index(next)] -= flux;
            }
        }
    });
    result
}

fn mean_enstrophy(g: Coordinates, faces: &[f64]) -> f64 {
    let w = curl(g, faces);
    0.5 * mean_inner(&w, &w)
}

#[test]
fn centered_ledger_matches_coordinate_stencils_and_original_timestep() {
    let shape = [5, 6, 7];
    let lengths = [TAU, 2.0 * TAU, 0.5 * TAU];
    let g = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, VISCOSITY);
    let source = sample(g, three_dimensional);
    let force = sample(g, |phase| three_dimensional(phase).map(|v| v / 4.0));
    // At this clock magnitude the stored timestamp difference is 1/64 s.
    let source_time = 2.0_f64.powi(45);
    let timestep = 3.0 / 256.0;
    let mut state = op
        .state(source.clone(), vec![0.0; g.n], source_time)
        .unwrap();
    let source_advection = state
        .current()
        .velocity()
        .mean_centered_enstrophy_advection()
        .unwrap();
    let mut policy = centered_policy(&op);
    // Keep a measurable accepted momentum residual to exercise its contribution.
    policy.endpoint.momentum = 0.05;
    policy.residual_work = 0.5;
    let outcome = centered_step(&mut state, force.clone(), timestep, policy, &mut budget());
    let receipt = outcome.receipt();
    let endpoint = outcome.committed();
    let u1 = endpoint.velocity().as_slice();
    assert_eq!(
        words(outcome.previous().velocity().as_slice()),
        words(&source)
    );
    assert_eq!(receipt.external_force().as_slice(), force);
    assert_eq!(receipt.timestep(), timestep);
    assert_eq!(receipt.source_time(), source_time);
    assert_eq!(receipt.endpoint_time(), endpoint.time());
    assert_eq!(endpoint.time() - source_time, 1.0 / 64.0);
    assert!(maximum(&g.gradient(endpoint.pressure().as_slice())) > 1e-3);

    let w0 = curl(g, &source);
    let w1 = curl(g, u1);
    let change = increment(&w0, &w1);
    let c = convection(g, u1);
    let mut residual = g.momentum(
        &source,
        u1,
        endpoint.pressure().as_slice(),
        &force,
        VISCOSITY,
        timestep,
    );
    for (r, c) in residual.iter_mut().zip(&c) {
        *r += c;
    }
    assert_close(receipt.diagnostics().momentum_residual(), &residual, 2e-12);
    let rates = outcome.enstrophy_rates().unwrap();
    assert_eq!(
        endpoint.velocity().mean_centered_enstrophy_advection(),
        Ok(rates.advection)
    );
    assert_close(
        &[source_advection],
        &[-mean_inner(&w0, &curl(g, &convection(g, &source)))],
        RATE_TOLERANCE,
    );
    assert!(rates.advection.abs() > 0.01);
    assert!(rates.diffusion < -0.02);
    assert!(rates.backward_euler < -1e-4);
    assert!(rates.force > 0.1);
    assert!(rates.residual.abs() > 1e-6);
    assert_close(
        &[
            rates.change,
            rates.advection,
            rates.diffusion,
            rates.backward_euler,
            rates.force,
            rates.residual,
            rates.defect,
        ],
        &[
            (mean_inner(&w1, &w1) - mean_inner(&w0, &w0)) / (2.0 * timestep),
            -mean_inner(&w1, &curl(g, &c)),
            -VISCOSITY * palinstrophy(g, &w1),
            -mean_inner(&change, &change) / (2.0 * timestep),
            mean_inner(&w1, &curl(g, &force)),
            mean_inner(&w1, &curl(g, &residual)),
            0.0,
        ],
        RATE_TOLERANCE,
    );
}

fn dyadic_triad(g: Coordinates, b: f64, amplitude: f64) -> Vec<f64> {
    const F: [f64; 6] = [1.0, -1.0, -2.0, -1.0, 1.0, 2.0];
    let mut velocity = vec![0.0; 3 * g.n];
    g.each(|cell, [x, y, z]| {
        let diagonal = F[(x + y + z) % F.len()];
        let planar = F[(x + y) % F.len()];
        let vertical = F[z % F.len()];
        let values = [
            (1.0 + b) * diagonal + planar + vertical,
            -diagonal - planar,
            -b * diagonal,
        ];
        for (component, value) in values.into_iter().enumerate() {
            velocity[component * g.n + cell] = amplitude * value;
        }
    });
    velocity
}

#[test]
fn centered_advection_can_have_either_sign_relative_to_stretching() {
    let g = Coordinates::new([6; 3], [6.0; 3]);
    let op = operator(g.shape, [6.0; 3], VISCOSITY);
    for (b, stretching, advection) in [
        (-3.0, -9.0 / 8.0, 27.0 / 32.0),
        (-7.0, -45.0 / 8.0, -9.0 / 32.0),
    ] {
        for sign in [1.0, -1.0] {
            let u = op.velocity(dyadic_triad(g, b, sign)).unwrap();
            assert_eq!(maximum(&op.divergence(&u).unwrap()), 0.0);
            assert_eq!(u.mean_vortex_stretching(), Ok(sign * stretching));
            assert_eq!(u.mean_centered_enstrophy_advection(), Ok(sign * advection));
            let c = convection(g, u.as_slice());
            assert_eq!(
                -mean_inner(&curl(g, u.as_slice()), &curl(g, &c)),
                sign * advection
            );
        }
    }
}

#[test]
fn centered_advection_normalizes_before_rounding_and_reports_range_loss() {
    let g = Coordinates::new([6; 3], [6.0; 3]);
    let op = operator(g.shape, [6.0; 3], VISCOSITY);
    let advection = |exponent| {
        op.velocity(dyadic_triad(g, -3.0, 2.0_f64.powi(exponent)))
            .unwrap()
            .mean_centered_enstrophy_advection()
    };
    // The unnormalized sum at exponent 341 exceeds binary64 range.
    assert_eq!(advection(341), Ok((27.0 / 32.0) * 2.0_f64.powi(1023)));
    assert_eq!(advection(-358), Ok(f64::from_bits(1)));
    for exponent in [342, -359] {
        assert_eq!(
            advection(exponent),
            Err(CenteredTransport3Error::Stokes(Stokes3Error::Arithmetic(
                Stokes3Stage::Work
            ))),
            "exponent {exponent}"
        );
    }
}

#[test]
fn centered_advection_reports_unrepresentable_face_average() {
    let op = operator([3; 3], [3.0; 3], VISCOSITY);
    let mut faces = vec![0.0; op.grid().face_count()];
    faces[0] = f64::from_bits(1);
    let u = op.velocity(faces).unwrap();
    assert_eq!(
        u.mean_centered_enstrophy_advection(),
        Err(CenteredTransport3Error::Arithmetic(
            CenteredTransport3Stage::Average
        ))
    );
}

#[test]
fn forced_shear_produces_the_analytic_backward_euler_enstrophy_rate() {
    let lengths = [TAU, 2.0 * TAU, 0.5 * TAU];
    let g = Coordinates::new([6, 8, 10], lengths);
    let op = operator(g.shape, lengths, VISCOSITY);
    let force = sample(g, |[_, y, _]| [y.sin(), 0.0, 0.0]);
    let mut state = op.state(vec![0.0; 3 * g.n], vec![0.0; g.n], 0.0).unwrap();
    let timestep = 1.0 / 8.0;
    let outcome = centered_step(
        &mut state,
        force.clone(),
        timestep,
        centered_policy(&op),
        &mut budget(),
    );

    let phase = TAU / g.shape[1] as f64;
    let laplacian = (2.0 * (phase / 2.0).sin() / g.h[1]).powi(2);
    let alpha = timestep / (1.0 + timestep * VISCOSITY * laplacian);
    let enstrophy = (alpha * phase.sin() / g.h[1]).powi(2) / 4.0;
    let velocity: Vec<_> = force.into_iter().map(|value| alpha * value).collect();
    assert_close(outcome.committed().velocity().as_slice(), &velocity, 2e-14);
    let rates = outcome.enstrophy_rates().unwrap();
    assert!(rates.force > 0.01);
    assert_close(
        &[
            rates.change,
            rates.advection,
            rates.diffusion,
            rates.backward_euler,
            rates.force,
            rates.residual,
            rates.defect,
        ],
        &[
            enstrophy / timestep,
            0.0,
            -2.0 * VISCOSITY * laplacian * enstrophy,
            -enstrophy / timestep,
            2.0 * enstrophy / alpha,
            0.0,
            0.0,
        ],
        RATE_TOLERANCE,
    );
}

fn centered_rate_at_horizon(
    op: &PeriodicStokes3,
    g: Coordinates,
    source: &[f64],
    steps: u32,
) -> f64 {
    let mut state = op.state(source.to_vec(), vec![0.0; g.n], 0.0).unwrap();
    let mut work = budget();
    let policy = centered_policy(op);
    let timestep = DT / f64::from(steps);
    let mut rate = 0.0;
    for index in 0..steps {
        let outcome = centered_step(&mut state, vec![0.0; 3 * g.n], timestep, policy, &mut work);
        assert_eq!(outcome.receipt().timestep(), timestep);
        assert_eq!(outcome.committed().time(), f64::from(index + 1) * timestep);
        if index == 0 {
            assert_eq!(
                words(outcome.previous().velocity().as_slice()),
                words(source)
            );
        }
        let rates = outcome.enstrophy_rates().unwrap();
        assert_eq!(rates.force, 0.0);
        assert!(rates.defect.abs() < RATE_TOLERANCE);
        rate += rates.change / f64::from(steps);
    }
    assert_eq!(state.current().time(), DT);
    let u1 = state.current().velocity().as_slice();
    let expected = (mean_enstrophy(g, u1) - mean_enstrophy(g, source)) / DT;
    assert_close(&[rate], &[expected], RATE_TOLERANCE);
    rate
}

#[test]
fn centered_recovers_the_reversed_sign_at_the_matched_coarse_horizon() {
    let g = Coordinates::new([8; 3], [TAU; 3]);
    let op = operator(g.shape, [TAU; 3], VISCOSITY);
    let original = sample(g, three_dimensional);
    let reversed: Vec<_> = original.iter().map(|u| -u).collect();
    let h = g.h[0];
    let centered_multiplier = h.sin() / h;
    let laplacian = (2.0 * (h / 2.0).sin() / h).powi(2);
    let source_diffusion = -2.5 * VISCOSITY * centered_multiplier.powi(2) * laplacian;
    for (sign, source) in [(1.0, original), (-1.0, reversed)] {
        let w0 = curl(g, &source);
        let stretch = sign * three_dimensional_mean(g);
        assert_close(
            &[
                -mean_inner(&w0, &curl(g, &convection(g, &source))),
                -VISCOSITY * palinstrophy(g, &w0),
            ],
            &[stretch, source_diffusion],
            RATE_TOLERANCE,
        );

        let mut state = op.state(source.clone(), vec![0.0; g.n], 0.0).unwrap();
        let donor = unforced(&mut state, DT);
        assert_eq!(
            words(donor.previous().velocity().as_slice()),
            words(&source)
        );
        assert_eq!(donor.receipt().timestep(), DT);
        assert_eq!(donor.committed().time(), DT);
        let u1 = donor.committed().velocity().as_slice();
        let rates = donor.enstrophy_rates().unwrap();
        assert_eq!(rates.force, 0.0);
        assert_close(
            &[
                rates.change,
                donor
                    .previous()
                    .velocity()
                    .mean_vortex_stretching()
                    .unwrap(),
            ],
            &[
                (mean_enstrophy(g, u1) - 0.5 * mean_inner(&w0, &w0)) / DT,
                stretch,
            ],
            RATE_TOLERANCE,
        );
        assert!(rates.change < -0.3);

        let full = centered_rate_at_horizon(&op, g, &source, 1);
        assert!(full * (stretch + source_diffusion) > 0.0);
        assert!(full * sign < -0.1);
        if sign < 0.0 {
            let halves = centered_rate_at_horizon(&op, g, &source, 2);
            let quarters = centered_rate_at_horizon(&op, g, &source, 4);
            assert!(halves > 0.1 && quarters > 0.1);
            assert!((1e-4..0.005).contains(&(halves - full)));
            assert!((1.8..2.2).contains(&((halves - full) / (quarters - halves))));
        }
    }
}
