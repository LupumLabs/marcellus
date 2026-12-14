use super::*;

// Eight-point Gauss-Legendre averages are fixture-only: the production law
// consumes stored face words. The integrand contains trigonometric modes <=4.
const GAUSS: [(f64, f64); 8] = [
    (-0.9602898564975363, 0.1012285362903763),
    (-0.7966664774136267, 0.2223810344533745),
    (-0.525532409916329, 0.3137066458778873),
    (-0.1834346424956498, 0.362683783378362),
    (0.1834346424956498, 0.362683783378362),
    (0.525532409916329, 0.3137066458778873),
    (0.7966664774136267, 0.2223810344533745),
    (0.9602898564975363, 0.1012285362903763),
];

fn point_state([x, y, z]: [f64; 3]) -> ([f64; 3], [[f64; 3]; 3]) {
    let u = [
        2.0 * (2.0 * y).sin() * x.cos() * z.sin(),
        y.sin().powi(2) * x.sin() * z.sin(),
        -(2.0 * y).sin() * x.sin() * z.cos(),
    ];
    let derivatives = [
        [
            -2.0 * (2.0 * y).sin() * x.sin() * z.sin(),
            4.0 * (2.0 * y).cos() * x.cos() * z.sin(),
            2.0 * (2.0 * y).sin() * x.cos() * z.cos(),
        ],
        [
            y.sin().powi(2) * x.cos() * z.sin(),
            (2.0 * y).sin() * x.sin() * z.sin(),
            y.sin().powi(2) * x.sin() * z.cos(),
        ],
        [
            -(2.0 * y).sin() * x.cos() * z.cos(),
            -2.0 * (2.0 * y).cos() * x.sin() * z.cos(),
            (2.0 * y).sin() * x.sin() * z.sin(),
        ],
    ];
    (u, derivatives)
}

fn point_convection(x: [f64; 3]) -> [f64; 3] {
    let (u, derivatives) = point_state(x);
    std::array::from_fn(|alpha| (0..3).map(|beta| u[beta] * derivatives[alpha][beta]).sum())
}

pub fn continuum_force(shape: [usize; 3], viscosity: f64, time: f64) -> Vec<f64> {
    let g = Coordinates::new(shape, [TAU; 3]);
    let mut f = fixtures::force(shape, viscosity, time);
    g.each(|k, p| {
        for alpha in 0..3 {
            let mut x = std::array::from_fn(|b| (p[b] as f64 + 0.5) * g.h[b]);
            x[alpha] = (p[alpha] as f64 + 1.0) * g.h[alpha];
            let average = averaged_convection(x, g.h, alpha);
            f[alpha * g.n + k] += (-2.0 * time).exp() * average;
        }
    });
    f
}

/// Closed transverse integrals of the separable trigonometric products in
/// U_beta * partial_beta U_alpha. No numerical stencil enters this fixture.
fn averaged_convection([x, y, z]: [f64; 3], h: [f64; 3], alpha: usize) -> f64 {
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
    let y_sin2_squared = 0.5 * (1.0 - (4.0 * y).cos() * s4y);
    let y_sin_squared_cos2 = 0.5 * (2.0 * y).cos() * s2[1] - 0.25 - 0.25 * (4.0 * y).cos() * s4y;
    match alpha {
        0 => {
            0.5 * (2.0 * x).sin()
                * s2[0]
                * ((-4.0 * y_sin2_squared + 4.0 * y_sin_squared_cos2) * sz2
                    - 2.0 * y_sin2_squared * cz2)
        }
        1 => {
            (0.5 * (2.0 * y).sin() * s2[1] - 0.25 * (4.0 * y).sin() * s4y)
                * (2.0 * cx2 * sz2 + sx2 * (sz2 - cz2))
        }
        2 => {
            0.5 * (2.0 * z).sin()
                * s2[2]
                * (-2.0 * y_sin2_squared * cx2
                    - 2.0 * y_sin_squared_cos2 * sx2
                    - y_sin2_squared * sx2)
        }
        _ => unreachable!(),
    }
}

#[test]
fn analytic_nonlinear_face_average_matches_independent_pointwise_quadrature() {
    for alpha in 0..3 {
        let h = [0.375, 0.625, 0.5];
        let center = [0.3, 1.1, 2.2];
        let transverse: Vec<_> = (0..3).filter(|b| *b != alpha).collect();
        let mut integral = 0.0;
        for (a, wa) in GAUSS {
            for (b, wb) in GAUSS {
                let mut x = center;
                x[transverse[0]] += 0.5 * h[transverse[0]] * a;
                x[transverse[1]] += 0.5 * h[transverse[1]] * b;
                integral += 0.25 * wa * wb * point_convection(x)[alpha];
            }
        }
        assert!((integral - averaged_convection(center, h, alpha)).abs() < 1e-13);
    }
}

/// An independently manufactured *spatially discrete* nonlinear ODE, with
/// exact u(t)=exp(-t) U_face and p(t)=exp(-t) P_cell. This removes spatial error
/// from the temporal experiment; it is separate from continuum refinement.
pub fn semidiscrete_force(shape: [usize; 3], viscosity: f64, time: f64) -> Vec<f64> {
    let g = Coordinates::new(shape, [TAU; 3]);
    let u = fixtures::velocity(shape, time);
    let c = convection(g, &u).0;
    let a = g.viscous(&u, viscosity);
    let gp = g.gradient(&fixtures::pressure(shape, time));
    (0..u.len()).map(|i| -u[i] + c[i] - a[i] + gp[i]).collect()
}

pub fn run(shape: [usize; 3], time: f64, steps: usize, continuum: bool) -> (f64, f64, f64) {
    let viscosity = 0.15;
    let op = operator(shape, [TAU; 3], viscosity);
    let n = op.grid().cells();
    let mut state = op
        .state(fixtures::velocity(shape, 0.0), vec![0.0; n], 0.0)
        .unwrap();
    let dt = time / steps as f64;
    let mut residual = 0.0_f64;
    let mut loss = 0.0;
    for step in 1..=steps {
        let endpoint = step as f64 * dt;
        let f = if continuum {
            continuum_force(shape, viscosity, endpoint)
        } else {
            semidiscrete_force(shape, viscosity, endpoint)
        };
        let mut p = policy(&op);
        p.source_divergence = 1e-10;
        let outcome = state
            .prepare_momentum_transport(op.force(f).unwrap(), dt, p, &mut budget())
            .unwrap()
            .commit();
        residual = residual.max(maximum(outcome.receipt().diagnostics().momentum_residual()));
        loss += outcome.receipt().diagnostics().work().upwind_dissipation;
    }
    (
        rms_error(
            state.current().velocity().as_slice(),
            &fixtures::velocity(shape, time),
        ),
        residual,
        loss,
    )
}

#[test]
fn nonlinear_all_axis_manufactured_force_and_separate_first_order_refinements() {
    let (u, du) = point_state([0.3, 1.1, 2.2]);
    assert!(u.into_iter().all(|u| u.abs() > 0.01));
    assert!(du.iter().flatten().all(|d| d.abs() > 0.01));
    assert!((du[0][0] + du[1][1] + du[2][2]).abs() < 1e-14);
    let curl = [
        du[2][1] - du[1][2],
        du[0][2] - du[2][0],
        du[1][0] - du[0][1],
    ];
    let stretching: [f64; 3] =
        std::array::from_fn(|alpha| (0..3).map(|beta| curl[beta] * du[alpha][beta]).sum());
    assert!(dot(&stretching, &stretching) > 0.01);
    let shape = [6; 3];
    let linear = fixtures::force(shape, 0.15, 0.1);
    let nonlinear = continuum_force(shape, 0.15, 0.1);
    let n = shape.into_iter().product::<usize>();
    for alpha in 0..3 {
        assert!(
            rms_error(
                &linear[alpha * n..(alpha + 1) * n],
                &nonlinear[alpha * n..(alpha + 1) * n]
            ) > 0.05
        );
    }
    let temporal: Vec<_> = [4, 8, 16, 32]
        .into_iter()
        .map(|steps| run([6; 3], 0.125, steps, false))
        .collect();
    eprintln!("transport3 temporal (dt=1/32,1/64,1/128,1/256): {temporal:?}");
    for pair in temporal.windows(2) {
        let ratio = pair[0].0 / pair[1].0;
        assert!((1.75..2.25).contains(&ratio), "temporal ratio {ratio}");
        assert!(pair[0].1 < 1e-10 && pair[1].1 < 1e-10);
        for &(error, residual, _) in pair {
            assert!(0.125 * residual < 1e-6 * error);
        }
    }
    let spatial: Vec<_> = [16, 24, 32]
        .into_iter()
        .map(|n| run([n; 3], 0.03125, 8, true))
        .collect();
    eprintln!("transport3 continuum spatial (n=16,24,32; dt=1/256): {spatial:?}");
    for (i, pair) in spatial.windows(2).enumerate() {
        let ratio = pair[0].0 / pair[1].0;
        let refinement = if i == 0 { 1.5_f64 } else { 4.0 / 3.0 };
        let order = ratio.ln() / refinement.ln();
        assert!((0.65..1.5).contains(&order), "spatial order {order}");
        assert!(pair[0].1 < 1e-10 && pair[1].1 < 1e-10);
        for &(error, residual, _) in pair {
            assert!(0.03125 * residual < 1e-6 * error);
        }
        assert!(
            pair[0].2 > pair[1].2,
            "transport loss should decrease under refinement"
        );
    }
    let finer_time = run([32; 3], 0.03125, 32, true);
    eprintln!("transport3 continuum time-control (n=32; dt=1/1024): {finer_time:?}");
    assert!(finer_time.1 < 1e-10 && 0.03125 * finer_time.1 < 1e-6 * finer_time.0);
    assert!(
        (finer_time.0 - spatial[2].0).abs() < 0.02 * spatial[2].0,
        "spatial experiment contaminated by time error: {:?} vs {finer_time:?}",
        spatial[2]
    );
}
