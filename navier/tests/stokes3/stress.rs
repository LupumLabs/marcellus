use super::*;

#[allow(dead_code)]
#[path = "../../examples/periodic_stress3.rs"]
mod experiment;
use experiment::{observation, reference};

#[test]
fn stress_reference_face_fields_match_the_separate_continuum_fixture() {
    let shape = [5, 6, 7];
    let time = 0.17;
    let exact = reference::fields(shape, time).unwrap();
    assert_close(&exact.velocity, &fixtures::velocity(shape, time), 3e-15);
    assert_close(&exact.pressure, &fixtures::pressure(shape, time), 3e-15);
    assert_close(
        &exact.force,
        &fixtures::force(shape, reference::VISCOSITY, time),
        3e-15,
    );
}

#[test]
fn stress_constants_pressure_sign_and_gauge_are_explicit() {
    let op = operator([5, 6, 7], [TAU; 3], reference::VISCOSITY);
    let n = op.grid().cells();
    let mut u = Vec::new();
    for value in [2.0, -1.0, 0.5] {
        u.extend(std::iter::repeat_n(value, n));
    }
    let state = op.state(u, vec![0.0; n], 0.0).unwrap();
    for cell in 0..n {
        assert_eq!(
            observation::tensor(state.current(), cell, 0.0).unwrap(),
            [0.0; 6]
        );
    }
    let p = fixtures::pressure([5, 6, 7], 0.0);
    let mean = observation::mean(&p).unwrap();
    let shifted: Vec<_> = p.iter().map(|p| p + 3.0).collect();
    let shifted_mean = observation::mean(&shifted).unwrap();
    for i in 0..n {
        assert!(((p[i] - mean) - (shifted[i] - shifted_mean)).abs() < 1e-15);
    }
    let state = op.state(vec![0.0; 3 * n], p, 0.0).unwrap();
    for cell in 0..n {
        let pressure = state.current().pressure().as_slice()[cell] - mean;
        assert_eq!(
            observation::tensor(state.current(), cell, mean).unwrap(),
            [-pressure, -pressure, -pressure, 0.0, 0.0, 0.0]
        );
    }
    assert!(observation::tensor(state.current(), n, mean).is_err());
    assert!(observation::mean(&[]).is_err());
    assert!(observation::tensor(state.current(), 0, f64::NAN).is_err());
    let mut extreme = vec![0.0; 3 * n];
    extreme[0] = f64::MAX;
    extreme[4] = -f64::MAX;
    let extreme = op.state(extreme, vec![0.0; n], 0.0).unwrap();
    assert!(observation::tensor(extreme.current(), 0, 0.0).is_err());
    assert_eq!(
        observation::STRESS_NAMES,
        [
            "sigma_xx", "sigma_yy", "sigma_zz", "sigma_xy", "sigma_xz", "sigma_yz"
        ]
    );
}

#[test]
fn stress_all_cross_derivatives_cover_anisotropic_axes_and_periodic_seams() {
    let shape = [5, 6, 7];
    let g = Coordinates::new(shape, [TAU; 3]);
    let nu = 0.37;
    let op = operator(shape, [TAU; 3], nu);
    for a in 0..3 {
        for b in 0..3 {
            if a == b {
                continue;
            }
            let mut u = vec![0.0; 3 * g.n];
            g.each(|cell, coordinates| {
                let x = (coordinates[b] as f64 + 0.5) * g.h[b];
                u[a * g.n + cell] = x.sin() * fixtures::sinc(g.h[b] / 2.0);
            });
            let state = op.state(u, vec![0.0; g.n], 0.0).unwrap();
            g.each(|cell, coordinates| {
                let x = (coordinates[b] as f64 + 0.5) * g.h[b];
                // Independent Fourier symbol, including face averaging. This
                // checks the actual reconstruction, not continuum exactness.
                let derivative =
                    nu * x.cos() * fixtures::sinc(g.h[b] / 2.0) * fixtures::sinc(g.h[b]);
                let mut expected = [0.0; 6];
                let pair = (a.min(b), a.max(b));
                expected[match pair {
                    (0, 1) => 3,
                    (0, 2) => 4,
                    (1, 2) => 5,
                    _ => unreachable!(),
                }] = derivative;
                assert_close(
                    &observation::tensor(state.current(), cell, 0.0).unwrap(),
                    &expected,
                    4e-16,
                );
            });
        }
    }
}

#[test]
fn stress_trace_keeps_the_mac_divergence_on_arbitrary_fields() {
    let shape = [5, 6, 7];
    let g = Coordinates::new(shape, [TAU; 3]);
    let op = operator(shape, [TAU; 3], 0.37);
    let u: Vec<_> = (0..3 * g.n)
        .map(|i| ((i * 17 + 9) % 31) as f64 / 16.0 - 1.0)
        .collect();
    let divergence = g.divergence(&u);
    let state = op.state(u, fixtures::pressure(shape, 0.0), 0.0).unwrap();
    let p = state.current().pressure().as_slice();
    let mean = observation::mean(p).unwrap();
    for cell in 0..g.n {
        let sigma = observation::tensor(state.current(), cell, mean).unwrap();
        let trace = sigma[0] + sigma[1] + sigma[2];
        assert!(
            (trace + 3.0 * (p[cell] - mean) - 2.0 * op.viscosity() * divergence[cell]).abs()
                < 2e-15
        );
    }

    // Distinct normal modes catch diagonal swaps that a trace alone cannot.
    // They are constant across each transverse face, so the analytic normal
    // derivative below is its exact cell-volume integral.
    let amplitudes = [0.5, -0.75, 1.25];
    let mut u = vec![0.0; 3 * g.n];
    g.each(|cell, point| {
        for a in 0..3 {
            let wave = (a + 1) as f64;
            u[a * g.n + cell] = amplitudes[a] * (wave * (point[a] as f64 + 1.0) * g.h[a]).sin();
        }
    });
    let state = op.state(u, vec![0.0; g.n], 0.0).unwrap();
    g.each(|cell, point| {
        let mut expected = [0.0; 6];
        for a in 0..3 {
            let wave = (a + 1) as f64;
            expected[a] = 2.0
                * op.viscosity()
                * amplitudes[a]
                * wave
                * (wave * (point[a] as f64 + 0.5) * g.h[a]).cos()
                * fixtures::sinc(wave * g.h[a] / 2.0);
        }
        assert_close(
            &observation::tensor(state.current(), cell, 0.0).unwrap(),
            &expected,
            3e-15,
        );
    });
}

#[test]
fn stress_exact_face_inputs_have_exact_diagonals_and_second_order_cross_terms() {
    let mut errors = Vec::new();
    for size in experiment::SIZES {
        let op = operator([size; 3], [TAU; 3], reference::VISCOSITY);
        let state = op
            .state(
                fixtures::velocity([size; 3], 0.17),
                fixtures::pressure([size; 3], 0.17),
                0.17,
            )
            .unwrap();
        let mean = observation::mean(state.current().pressure().as_slice()).unwrap();
        let mut squares = [0.0; 3];
        for cell in 0..op.grid().cells() {
            let actual = observation::tensor(state.current(), cell, mean).unwrap();
            let exact = reference::stress([size; 3], cell, 0.17).unwrap();
            assert_close(&actual[..3], &exact[..3], 3e-15);
            for a in 0..3 {
                squares[a] += (actual[3 + a] - exact[3 + a]).powi(2);
            }
        }
        errors.push(squares.map(|e| (e / op.grid().cells() as f64).sqrt()));
    }
    eprintln!("stress exact-input cross RMS [xy,xz,yz]: {errors:?}");
    for (i, sizes) in [[12.0_f64, 16.0], [16.0, 24.0]].into_iter().enumerate() {
        for (q, &error) in errors[i].iter().enumerate() {
            let order = (error / errors[i + 1][q]).ln() / (sizes[1] / sizes[0]).ln();
            assert!(
                order >= experiment::MINIMUM_ORDER,
                "cross term {q}: order {order}"
            );
        }
    }
}

#[test]
fn stress_small_endpoint_exercises_stepping_and_all_ten_observations() {
    let mut work = Stokes3Budget::new(100_000_000);
    let row = experiment::run(8, 4, &mut work).unwrap();
    assert_eq!(row.time, reference::FINAL_TIME);
    assert_eq!(row.steps, 4);
    assert!(row.momentum < 1e-8 && row.divergence < 1e-10);
    assert!(row.operations > 0 && row.workspace <= 32 * 8_usize.pow(3) + 4096);
    assert_eq!(row.operations, 100_000_000 - work.remaining());
    for q in 0..10 {
        let error = row.errors[q];
        let solve = row.solve_errors[q];
        assert!(error.rms.is_finite() && error.rms > 0.0);
        assert!(error.maximum.is_finite() && error.maximum >= error.rms);
        assert!(solve.rms.is_finite() && solve.maximum.is_finite());
        assert!(solve.rms < 0.01 * error.rms, "quantity {q}");
    }
}

#[test]
#[ignore = "mandatory release trajectory qualification: cargo test --release --test stokes3 stress_joint_continuum_refinement_separates_solve_and_time_errors -- --ignored --test-threads=1 --nocapture"]
fn stress_joint_continuum_refinement_separates_solve_and_time_errors() {
    let mut work = Stokes3Budget::new(100_000_000);
    let rows: Vec<_> = experiment::SIZES
        .into_iter()
        .map(|n| experiment::run(n, experiment::BASE_STEPS, &mut work).unwrap())
        .collect();
    let half =
        experiment::run(experiment::SIZES[2], 2 * experiment::BASE_STEPS, &mut work).unwrap();
    let change = experiment::time_difference(&rows[2], &half).unwrap();
    for row in &rows {
        eprintln!(
            "stress joint n={} RMS {:?}; solve RMS {:?}; momentum {}; divergence {}; credits {}; workspace {}",
            row.size,
            row.errors.map(|e| e.rms),
            row.solve_errors.map(|e| e.rms),
            row.momentum,
            row.divergence,
            row.operations,
            row.workspace
        );
    }
    for pair in rows.windows(2) {
        eprintln!(
            "stress joint orders {}->{} {:?}",
            pair[0].size,
            pair[1].size,
            std::array::from_fn::<_, 10, _>(|q| experiment::order(&pair[0], &pair[1], q))
        );
    }
    eprintln!(
        "stress joint time fractions {:?}; total credits {}",
        std::array::from_fn::<_, 10, _>(|q| change[q].rms / rows[2].errors[q].rms),
        100_000_000 - work.remaining()
    );
    experiment::qualify(&rows, &half).unwrap();
}
