use super::*;

fn average_convection([x, y, z]: [f64; 3], h: [f64; 3], alpha: usize) -> f64 {
    let s2 = std::array::from_fn::<_, 3, _>(|b| {
        if b == alpha {
            1.0
        } else {
            fixtures::sinc(h[b])
        }
    });
    let s4y = if alpha == 1 {
        1.0
    } else {
        fixtures::sinc(2.0 * h[1])
    };
    let sx2 = 0.5 * (1.0 - (2.0 * x).cos() * s2[0]);
    let cx2 = 0.5 * (1.0 + (2.0 * x).cos() * s2[0]);
    let sz2 = 0.5 * (1.0 - (2.0 * z).cos() * s2[2]);
    let cz2 = 0.5 * (1.0 + (2.0 * z).cos() * s2[2]);
    let ysin2 = 0.5 * (1.0 - (4.0 * y).cos() * s4y);
    let ysc = 0.5 * (2.0 * y).cos() * s2[1] - 0.25 - 0.25 * (4.0 * y).cos() * s4y;
    match alpha {
        0 => 0.5 * (2.0 * x).sin() * s2[0] * ((-4.0 * ysin2 + 4.0 * ysc) * sz2 - 2.0 * ysin2 * cz2),
        1 => {
            (0.5 * (2.0 * y).sin() * s2[1] - 0.25 * (4.0 * y).sin() * s4y)
                * (2.0 * cx2 * sz2 + sx2 * (sz2 - cz2))
        }
        2 => 0.5 * (2.0 * z).sin() * s2[2] * (-2.0 * ysin2 * cx2 - 2.0 * ysc * sx2 - ysin2 * sx2),
        _ => unreachable!(),
    }
}
fn force(shape: [usize; 3], time: f64, continuum: bool) -> Vec<f64> {
    let g = Coordinates::new(shape, [TAU; 3]);
    let nu = 0.15;
    if !continuum {
        let u = fixtures::velocity(shape, time);
        let c = convection(g, &u).0;
        let a = g.viscous(&u, nu);
        let gp = g.gradient(&fixtures::pressure(shape, time));
        return (0..u.len()).map(|i| -u[i] + c[i] - a[i] + gp[i]).collect();
    }
    let mut f = fixtures::force(shape, nu, time);
    g.each(|k, p| {
        for a in 0..3 {
            let mut x = std::array::from_fn(|b| (p[b] as f64 + 0.5) * g.h[b]);
            x[a] = (p[a] as f64 + 1.0) * g.h[a];
            f[a * g.n + k] += (-2.0 * time).exp() * average_convection(x, g.h, a);
        }
    });
    f
}
struct ResultRow {
    error: f64,
    residual: f64,
    iterations: usize,
    operations: u64,
    seconds: f64,
    velocity: Vec<f64>,
}
impl std::fmt::Debug for ResultRow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("ResultRow")
            .field("error", &self.error)
            .field("residual", &self.residual)
            .field("iterations", &self.iterations)
            .field("operations", &self.operations)
            .field("seconds", &self.seconds)
            .field("retained_velocity_words", &self.velocity.len())
            .finish()
    }
}
fn run(n: usize, time: f64, steps: usize, continuum: bool) -> ResultRow {
    let op = operator([n; 3], [TAU; 3], 0.15);
    let cells = op.grid().cells();
    let mut state = op
        .state(fixtures::velocity([n; 3], 0.0), vec![0.0; cells], 0.0)
        .unwrap();
    let mut work = ample();
    let start = work.remaining();
    let clock = std::time::Instant::now();
    let dt = time / steps as f64;
    let mut residual = 0.0_f64;
    let mut iterations = 0;
    for step in 1..=steps {
        let outcome = state
            .prepare_centered_transport(
                op.force(force([n; 3], step as f64 * dt, continuum))
                    .unwrap(),
                dt,
                policy(&op),
                &mut work,
            )
            .unwrap()
            .commit();
        residual = residual.max(outcome.receipt().diagnostics().maximum_momentum());
        iterations = iterations.max(outcome.receipt().iterations().len());
    }
    let error = rms_error(
        state.current().velocity().as_slice(),
        &fixtures::velocity([n; 3], time),
    );
    assert!(time * residual < 1e-6 * error);
    let mut velocity = Vec::new();
    velocity
        .try_reserve_exact(state.current().velocity().as_slice().len())
        .expect("bounded qualification field allocation");
    velocity.extend_from_slice(state.current().velocity().as_slice());
    ResultRow {
        error,
        residual,
        iterations,
        operations: start - work.remaining(),
        seconds: clock.elapsed().as_secs_f64(),
        velocity,
    }
}

#[test]
fn centered_local_continuum_consistency_is_distinct_from_trajectory_qualification() {
    let coarse = run(6, 1.0 / 4096.0, 1, true);
    let fine = run(12, 1.0 / 4096.0, 1, true);
    assert!(fine.error < coarse.error);
    assert!(fine.residual < 1e-10);
    assert!(fine.iterations <= 12);
    assert!(fine.operations > 0 && fine.seconds >= 0.0);
}

#[test]
fn centered_temporal_refinement_uses_an_independent_semidiscrete_history() {
    let rows: Vec<_> = [4, 8, 16, 32]
        .into_iter()
        .map(|steps| run(8, 0.125, steps, false))
        .collect();
    eprintln!("centered3 temporal: {rows:?}");
    for pair in rows.windows(2) {
        let ratio = pair[0].error / pair[1].error;
        assert!((1.75..2.25).contains(&ratio), "time ratio {ratio}");
    }
}

#[test]
#[ignore = "mandatory centered qualification: run with --release --ignored; 16/24/32 finite-horizon nonlinear trajectories"]
fn centered_finite_horizon_spatial_qualification() {
    let rows: Vec<_> = [16, 24, 32]
        .into_iter()
        .map(|n| run(n, 1.0 / 32.0, 32, true))
        .collect();
    eprintln!("centered3 spatial T1/32 dt1/1024: {rows:?}");
    let orders = [
        (rows[0].error / rows[1].error).ln() / 1.5_f64.ln(),
        (rows[1].error / rows[2].error).ln() / (4.0_f64 / 3.0).ln(),
    ];
    eprintln!("centered3 spatial orders: {orders:?}");
    let half = run(32, 1.0 / 32.0, 64, true);
    eprintln!("centered3 spatial time-control dt1/2048: {half:?}");
    let scalar_change = (half.error - rows[2].error).abs() / rows[2].error;
    let field_difference = rms_error(&half.velocity, &rows[2].velocity);
    let contamination = field_difference / rows[2].error;
    eprintln!(
        "centered3 base timestep field RMS difference {field_difference}; trajectory contamination {contamination}; scalar error-norm change {scalar_change}"
    );
    if contamination >= 0.02 {
        let quarter = run(32, 1.0 / 32.0, 128, true);
        eprintln!(
            "centered3 further time-control dt1/4096: {quarter:?}; base1/1024 remains unqualified"
        );
        let refined_difference = rms_error(&quarter.velocity, &half.velocity);
        eprintln!(
            "centered3 half/quarter field RMS difference {refined_difference}; trajectory contamination {}",
            refined_difference / half.error
        );
        assert!(
            refined_difference / half.error < 0.02,
            "finest allowed timestep control failed"
        );
        // The already computed n32 half-step trajectory is the third member
        // of this new full spatial triplet, not a retroactive base qualification.
        let refined = [
            run(16, 1.0 / 32.0, 64, true),
            run(24, 1.0 / 32.0, 64, true),
            half,
        ];
        let refined_orders = [
            (refined[0].error / refined[1].error).ln() / 1.5_f64.ln(),
            (refined[1].error / refined[2].error).ln() / (4.0_f64 / 3.0).ln(),
        ];
        eprintln!(
            "centered3 newly qualified full spatial triplet dt1/2048: {refined:?}; orders {refined_orders:?}"
        );
        assert!(refined_orders[0] >= 1.8 && refined_orders[1] >= 1.9);
    } else {
        assert!(orders[0] >= 1.8 && orders[1] >= 1.9);
    }
}
