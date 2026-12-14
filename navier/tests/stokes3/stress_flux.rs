use super::{Coordinates, assert_close, budget, limits, operator};
use navier::cartesian::{
    Axis3, Stokes3Budget, Stokes3Cancellation, Stokes3Error, Stress3Error, Stress3Stage,
};
use navier::reference::triple;
use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use std::f64::consts::TAU;

const AXES: [Axis3; 3] = [Axis3::X, Axis3::Y, Axis3::Z];
const PAIRS: [(usize, usize); 3] = [(0, 1), (0, 2), (1, 2)];

// Independent coordinate encoding; no Grid3 index, neighbor or face traversal.
fn shifted(g: Coordinates, cell: usize, axis: usize, forward: bool) -> usize {
    let mut point = [
        cell % g.shape[0],
        cell / g.shape[0] % g.shape[1],
        cell / (g.shape[0] * g.shape[1]),
    ];
    point[axis] = (point[axis] + if forward { 1 } else { g.shape[axis] - 1 }) % g.shape[axis];
    g.index(point)
}

fn exact_coefficient(terms: &[triple::Term]) -> BigRational {
    let row = triple::evaluate(terms).unwrap();
    let bytes: Vec<_> = row
        .numerator()
        .limbs()
        .iter()
        .flat_map(|limb| limb.to_le_bytes())
        .collect();
    let numerator = BigInt::from_bytes_le(
        if row.negative() {
            Sign::Minus
        } else {
            Sign::Plus
        },
        &bytes,
    );
    BigRational::new(numerator, BigInt::from(1_u8) << 3222)
}

fn rational(value: f64) -> BigRational {
    BigRational::from_float(value).unwrap()
}

fn absolute(value: BigRational) -> BigRational {
    if value < rational(0.0) { -value } else { value }
}

#[test]
fn stress_flux_directed_shears_have_edge_locations_on_anisotropic_seams() {
    let lengths = [2.3, 4.7, 7.1];
    let g = Coordinates::new([5, 6, 7], lengths);
    let op = operator(g.shape, lengths, 0.37);
    let (s, _) = super::momentum::stored_coefficients(&op);
    for a in 0..3 {
        for b in 0..3 {
            if a == b {
                continue;
            }
            let wave = TAU / lengths[b];
            let amplitude = 0.3 + 0.2 * a as f64;
            let average = super::fixtures::sinc(wave * g.h[b] / 2.0);
            let mut u = vec![0.0; 3 * g.n];
            g.each(|cell, point| {
                u[a * g.n + cell] =
                    amplitude * (wave * (point[b] as f64 + 0.5) * g.h[b]).sin() * average;
            });
            let state = op.state(u, vec![0.0; g.n], 0.0).unwrap();
            let stress = state.current().stress_flux();
            let mut work = Stokes3Budget::new((2 * g.n) as u64);
            g.each(|cell, point| {
                assert_eq!(stress.normal(cell, &mut work).unwrap(), [0.0; 3]);
                let mut expected = [0.0; 3];
                let pair = PAIRS
                    .iter()
                    .position(|&(x, y)| (x, y) == (a.min(b), a.max(b)))
                    .unwrap();
                // The phase is the positive b edge, including its seam at L_b.
                expected[pair] = op.viscosity()
                    * amplitude
                    * average
                    * 2.0
                    * (wave * g.h[b] / 2.0).sin()
                    * s[b]
                    * (wave * (point[b] as f64 + 1.0) * g.h[b]).cos();
                assert_close(&stress.shear(cell, &mut work).unwrap(), &expected, 2e-15);
            });
            assert_eq!(work.remaining(), 0);
        }
    }
}

#[test]
fn stress_flux_exact_dyadic_non_solenoidal_force_and_work_close_at_every_face() {
    let g = Coordinates::new([3, 4, 5], [1.5, 4.0, 10.0]);
    let nu = 0.125;
    let op = operator(g.shape, [1.5, 4.0, 10.0], nu);
    let u: Vec<_> = (0..3 * g.n)
        .map(|i| ((i * 17 + 3) % 31) as f64 / 16.0 - 1.0)
        .collect();
    let p: Vec<_> = (0..g.n).map(|i| ((i * 11) % 17) as f64 / 8.0).collect();
    let d = g.divergence(&u);
    let gd = g.gradient(&d);
    let lap = g.viscous(&u, nu);
    let gp = g.gradient(&p);
    let normals: Vec<_> = (0..g.n)
        .map(|cell| {
            std::array::from_fn::<_, 3, _>(|a| {
                2.0 * nu * (u[a * g.n + cell] - u[a * g.n + shifted(g, cell, a, false)]) / g.h[a]
                    - p[cell]
            })
        })
        .collect();
    let shears: Vec<_> = (0..g.n)
        .map(|cell| {
            PAIRS.map(|(a, b)| {
                nu * ((u[a * g.n + shifted(g, cell, b, true)] - u[a * g.n + cell]) / g.h[b]
                    + (u[b * g.n + shifted(g, cell, a, true)] - u[b * g.n + cell]) / g.h[a])
            })
        })
        .collect();
    let state = op.state(u.clone(), p.clone(), 0.0).unwrap();
    let stress = state.current().stress_flux();
    let mut work = Stokes3Budget::new((5 * g.n) as u64);
    let mut power = 0.0;
    let mut missing_grad_div = 0.0_f64;
    for cell in 0..g.n {
        assert_eq!(stress.normal(cell, &mut work).unwrap(), normals[cell]);
        assert_eq!(stress.shear(cell, &mut work).unwrap(), shears[cell]);
        for a in 0..3 {
            let face = a * g.n + cell;
            let row = stress.force(face, &mut work).unwrap();
            let mut expected = (normals[shifted(g, cell, a, true)][a] - normals[cell][a]) / g.h[a];
            for (pair, (x, y)) in PAIRS.into_iter().enumerate() {
                if a == x || a == y {
                    let b = if a == x { y } else { x };
                    expected +=
                        (shears[cell][pair] - shears[shifted(g, cell, b, false)][pair]) / g.h[b];
                }
            }
            assert_eq!(row.force(), expected);
            assert_eq!(row.solver_force(), lap[face] - gp[face]);
            assert_eq!(row.gradient_divergence(), nu * gd[face]);
            assert_eq!(row.coefficient_correction(), 0.0);
            assert_eq!(row.closure_defect(), 0.0);
            missing_grad_div = missing_grad_div.max((expected - row.solver_force()).abs());
            power += u[face] * expected;
        }
    }
    assert_eq!(work.remaining(), 0);
    assert!(
        missing_grad_div > 0.1,
        "omitting grad-div must fail this control"
    );
    let mut work = Stokes3Budget::new(g.n as u64);
    let measured = stress.measure(&mut work).unwrap();
    let volume = g.h.into_iter().product::<f64>();
    assert_eq!(work.remaining(), 0);
    assert_eq!(measured.stress_power(), volume * power);
    assert_eq!(measured.pressure_power(), volume * super::dot(&p, &d));
    assert_eq!(measured.solver_dissipation(), g.dissipation(&u, nu));
    assert_eq!(
        measured.divergence_dissipation(),
        volume * nu * super::dot(&d, &d)
    );
    assert!(measured.divergence_dissipation() > 0.0);
    assert_ne!(measured.pressure_power(), 0.0);
    assert_eq!(measured.coefficient_dissipation(), 0.0);
    assert_eq!(measured.integration_by_parts_defect(), 0.0);
    assert_eq!(measured.dissipation_decomposition_defect(), 0.0);
    assert_eq!(measured.maximum_force_closure_defect(), 0.0);
    assert_eq!(
        measured.symmetric_strain_dissipation(),
        measured.solver_dissipation() + measured.divergence_dissipation()
    );
    assert_eq!(
        measured.stress_power(),
        measured.pressure_power() - measured.symmetric_strain_dissipation()
    );
}

#[test]
fn stress_flux_coefficient_rows_retain_discrepancies_hidden_by_rounded_products() {
    let lengths = [1.3, 3.7, 8.9];
    let g = Coordinates::new([3, 4, 5], lengths);
    let mut hidden = 0;
    for nu in [0.1, 0.2, 0.37] {
        let op = operator(g.shape, lengths, nu);
        let (s, rates) = super::momentum::stored_coefficients(&op);
        for b in 0..3 {
            let a = (b + 1) % 3;
            let cell = g.n - 1;
            let mut u = vec![0.0; 3 * g.n];
            u[a * g.n + shifted(g, cell, b, true)] = 1.0;
            let state = op.state(u, vec![0.0; g.n], 0.0).unwrap();
            let stress = state.current().stress_flux();
            let terms = stress.coefficient_terms(AXES[b]);
            assert_eq!(
                terms[0].factors,
                [nu.to_bits(), s[b].to_bits(), s[b].to_bits()]
            );
            assert_eq!(terms[1].factors[0], rates[b].to_bits());
            let expected = rational(nu) * rational(s[b]) * rational(s[b]) - rational(rates[b]);
            assert_eq!(exact_coefficient(&terms), expected);
            assert_ne!(expected, rational(0.0));
            if nu * s[b] * s[b] - rates[b] == 0.0 {
                hidden += 1;
            }
            let row = stress
                .force(a * g.n + cell, &mut Stokes3Budget::new(1))
                .unwrap();
            // The impulse has second jump 1 in b and zero in the other axes.
            // Scaled's carried coefficient is a measurement, tested separately
            // from the exact two-term row. No full force/work exactness is claimed.
            let error = absolute(rational(row.coefficient_correction()) - expected.clone());
            assert!(error <= absolute(expected) / BigInt::from(1_u64 << 45));
        }
    }
    assert!(
        hidden > 0,
        "the fixture must falsify rounded-product equality"
    );
}

#[test]
fn stress_flux_signed_coefficient_work_is_retained_below_large_reported_dissipations() {
    let lengths = [1.3, 3.7, 8.9];
    let g = Coordinates::new([3, 4, 5], lengths);
    let op = operator(g.shape, lengths, 0.2);
    let scale = 1_073_741_824.0;
    let u: Vec<_> = (0..3 * g.n)
        .map(|i| scale * (((i * 17 + 3) % 31) as f64 / 16.0 - 1.0))
        .collect();
    let p: Vec<_> = (0..g.n)
        .map(|i| scale * ((i * 11) % 17) as f64 / 8.0)
        .collect();
    let state = op.state(u.clone(), p, 0.0).unwrap();
    let stress = state.current().stress_flux();
    let coefficients = AXES.map(|axis| exact_coefficient(&stress.coefficient_terms(axis)));
    let mut expected = rational(0.0);
    for a in 0..3 {
        for cell in 0..g.n {
            for (b, coefficient) in coefficients.iter().enumerate() {
                let jump =
                    rational(u[a * g.n + shifted(g, cell, b, true)]) - rational(u[a * g.n + cell]);
                expected += coefficient * &jump * jump;
            }
        }
    }
    expected *= rational(op.grid().cell_volume());
    let measured = stress.measure(&mut Stokes3Budget::new(g.n as u64)).unwrap();
    assert!(measured.coefficient_dissipation().abs() > 1.0);
    assert!(measured.divergence_dissipation() > 1e16);
    let error = absolute(rational(measured.coefficient_dissipation()) - expected.clone());
    assert!(error <= absolute(expected) / BigInt::from(1_u64 << 43));
    // The extended account retains the coefficient contribution even though
    // the much larger individually rounded dissipations cannot resolve it well.
    assert!(measured.dissipation_decomposition_defect().abs() < 1e-8);
    assert!(
        measured.integration_by_parts_defect().abs()
            < 1e-14 * measured.symmetric_strain_dissipation()
    );
    eprintln!(
        "stress coefficient work: signed {}, decomposition defect {}, symmetric {}",
        measured.coefficient_dissipation(),
        measured.dissipation_decomposition_defect(),
        measured.symmetric_strain_dissipation()
    );
}

#[test]
fn stress_flux_solenoidal_fields_reduce_to_solver_force_with_zero_coefficient_defect() {
    let g = Coordinates::new([5, 6, 7], [2.5, 6.0, 14.0]);
    let op = operator(g.shape, [2.5, 6.0, 14.0], 0.125);
    let mut u = vec![0.0; 3 * g.n];
    let mut p = vec![0.0; g.n];
    g.each(|cell, point| {
        let q = std::array::from_fn::<_, 3, _>(|a| TAU * point[a] as f64 / g.shape[a] as f64);
        u[cell] = q[1].sin() + 0.2 * q[2].cos();
        u[g.n + cell] = 0.7 * q[2].sin() + q[0].cos();
        u[2 * g.n + cell] = 0.4 * q[0].sin() - 0.5 * q[1].cos();
        p[cell] = q[0].sin() * q[1].cos() * q[2].sin();
    });
    let state = op.state(u, p, 0.0).unwrap();
    assert_eq!(
        op.divergence(state.current().velocity()).unwrap(),
        vec![0.0; g.n]
    );
    let viscous = op.viscous(state.current().velocity()).unwrap();
    let gradient = op.gradient(state.current().pressure()).unwrap();
    let stress = state.current().stress_flux();
    let mut work = Stokes3Budget::new((3 * g.n) as u64);
    for face in 0..3 * g.n {
        let row = stress.force(face, &mut work).unwrap();
        assert_eq!(row.gradient_divergence(), 0.0);
        assert_eq!(row.coefficient_correction(), 0.0);
        assert!((row.force() - (viscous[face] - gradient[face])).abs() < 2e-15);
    }
    let measured = stress.measure(&mut Stokes3Budget::new(g.n as u64)).unwrap();
    assert_eq!(measured.divergence_dissipation(), 0.0);
    assert_eq!(measured.coefficient_dissipation(), 0.0);
    assert!(measured.symmetric_strain_dissipation() > 0.0);
    assert!(measured.integration_by_parts_defect().abs() < 2e-13);
    assert!(measured.dissipation_decomposition_defect().abs() < 2e-13);
}

#[test]
fn stress_flux_refuses_invalid_indices_exhaustion_cancellation_and_unrepresentable_outputs() {
    let op = operator([3, 3, 3], [3.0; 3], 1.0);
    let n = op.grid().cells();
    let state = op.state(vec![0.0; 3 * n], vec![0.0; n], 0.0).unwrap();
    let stress = state.current().stress_flux();
    let mut work = Stokes3Budget::new(7);
    assert!(matches!(
        stress.normal(n, &mut work),
        Err(Stress3Error::Cell { .. })
    ));
    assert!(matches!(
        stress.shear(usize::MAX, &mut work),
        Err(Stress3Error::Cell { .. })
    ));
    assert!(matches!(
        stress.force(3 * n, &mut work),
        Err(Stress3Error::Face { .. })
    ));
    assert!(matches!(
        stress.force(usize::MAX, &mut work),
        Err(Stress3Error::Face { .. })
    ));
    assert_eq!(work.remaining(), 7);
    assert!(matches!(
        stress.normal(0, &mut Stokes3Budget::new(0)),
        Err(Stress3Error::Stokes(Stokes3Error::Work))
    ));
    let cancellation = Stokes3Cancellation::default();
    cancellation.cancel();
    let mut cancelled = Stokes3Budget::with_cancellation(7, cancellation);
    assert!(matches!(
        stress.force(0, &mut cancelled),
        Err(Stress3Error::Stokes(Stokes3Error::Cancelled))
    ));
    assert!(matches!(
        stress.measure(&mut cancelled),
        Err(Stress3Error::Stokes(Stokes3Error::Cancelled))
    ));
    assert_eq!(cancelled.remaining(), 7);
    let mut partial = Stokes3Budget::new(n as u64 - 1);
    assert!(matches!(
        stress.measure(&mut partial),
        Err(Stress3Error::Stokes(Stokes3Error::Work))
    ));
    assert_eq!(partial.remaining(), 0);
    assert!(
        state
            .current()
            .velocity()
            .as_slice()
            .iter()
            .all(|&v| v == 0.0)
    );
    let zero = stress.measure(&mut Stokes3Budget::new(n as u64)).unwrap();
    assert_eq!(zero.stress_power(), 0.0);
    assert_eq!(zero.symmetric_strain_dissipation(), 0.0);
    let mut u = vec![0.0; 3 * n];
    u[0] = f64::MAX;
    u[2] = -f64::MAX;
    let extreme = op.state(u.clone(), vec![0.0; n], 0.0).unwrap();
    assert!(matches!(
        extreme
            .current()
            .stress_flux()
            .normal(0, &mut Stokes3Budget::new(1)),
        Err(Stress3Error::Arithmetic(Stress3Stage::Normal))
    ));
    // Range-safe arithmetic admits a finite stress even if the unscaled velocity
    // difference overflows binary64. No intermediate derivative must be rounded.
    let small_viscosity = operator([3, 3, 3], [3.0; 3], 1e-200);
    let rescued = small_viscosity.state(u, vec![0.0; n], 0.0).unwrap();
    assert!(
        rescued
            .current()
            .stress_flux()
            .normal(0, &mut Stokes3Budget::new(1))
            .unwrap()[0]
            .is_finite()
    );
    let tiny = operator([3, 3, 3], [3.0; 3], f64::MIN_POSITIVE);
    let mut u = vec![0.0; 3 * n];
    u[0] = f64::MIN_POSITIVE;
    let tiny = tiny.state(u, vec![0.0; n], 0.0).unwrap();
    assert!(matches!(
        tiny.current()
            .stress_flux()
            .normal(0, &mut Stokes3Budget::new(1)),
        Err(Stress3Error::Arithmetic(Stress3Stage::Normal))
    ));
}

#[test]
fn stress_flux_committed_endpoint_uses_actual_owned_coefficients_and_fields() {
    let op = operator([5, 6, 7], [TAU, 1.4 * TAU, 0.8 * TAU], 0.2);
    let n = op.grid().cells();
    let initial: Vec<_> = (0..3 * n).map(|i| (0.17 * i as f64).sin()).collect();
    let force: Vec<_> = (0..3 * n).map(|i| 0.3 * (0.11 * i as f64).cos()).collect();
    let mut state = op.state(initial, vec![0.0; n], 0.0).unwrap();
    let outcome = state
        .prepare(op.force(force).unwrap(), 0.01, limits(&op), &mut budget())
        .unwrap()
        .commit();
    let stress = outcome.committed().stress_flux();
    assert!(std::ptr::eq(stress.frame(), outcome.committed()));
    assert_eq!(stress.frame().step(), 1);
    assert_eq!(stress.frame().time(), 0.01);
    let measured = stress.measure(&mut Stokes3Budget::new(n as u64)).unwrap();
    assert!(measured.maximum_force_closure_defect() < 2e-13);
    assert!(measured.maximum_gradient_divergence() < 2e-13);
    assert!(measured.maximum_coefficient_correction() > 0.0);
    assert!(measured.integration_by_parts_defect().abs() < 2e-12);
    assert!(measured.dissipation_decomposition_defect().abs() < 2e-12);
    assert!(
        (measured.solver_dissipation()
            - outcome.receipt().diagnostics().work().viscous_dissipation)
            .abs()
            < 2e-12
    );
}

#[test]
fn stress_flux_exact_face_averages_refine_to_continuum_edge_stress_and_face_force() {
    let lengths = [TAU, 1.3 * TAU, 1.7 * TAU];
    let nu = 0.2;
    let amplitudes = [[0.25, 0.7, 0.3], [0.4, -0.35, -0.6], [0.8, -0.5, 0.45]];
    let mut errors = Vec::new();
    for refinement in [1, 2, 4] {
        let shape = [6 * refinement, 8 * refinement, 10 * refinement];
        let g = Coordinates::new(shape, lengths);
        let op = operator(shape, lengths, nu);
        let wave = lengths.map(|length| TAU / length);
        let average =
            std::array::from_fn::<_, 3, _>(|a| super::fixtures::sinc(wave[a] * g.h[a] / 2.0));
        let mut u = vec![0.0; 3 * g.n];
        let mut p = vec![0.0; g.n];
        g.each(|cell, point| {
            let q = std::array::from_fn::<_, 3, _>(|a| wave[a] * (point[a] as f64 + 0.5) * g.h[a]);
            for a in 0..3 {
                for b in 0..3 {
                    if a == b {
                        // A component-normal mode is constant over each face;
                        // its full-cell-average derivative is analytic below.
                        u[a * g.n + cell] +=
                            amplitudes[a][a] * (wave[a] * (point[a] as f64 + 1.0) * g.h[a]).sin();
                        continue;
                    }
                    // Directed shears alternate sine/cosine, avoiding a shared
                    // phase or component permutation accidentally passing.
                    let value = if (a + b).is_multiple_of(2) {
                        q[b].cos()
                    } else {
                        q[b].sin()
                    };
                    u[a * g.n + cell] += amplitudes[a][b] * value * average[b];
                }
            }
            p[cell] = 0.4 * (0..3).map(|a| q[a].cos() * average[a]).product::<f64>();
        });
        let anchor = p[0];
        for value in &mut p {
            *value -= anchor;
        }
        let state = op.state(u.clone(), p, 0.0).unwrap();
        let stress = state.current().stress_flux();
        let mut work = Stokes3Budget::new((5 * g.n) as u64);
        let mut sums = [0.0; 6];
        let mut maximum_normal_error = [0.0_f64; 3];
        g.each(|cell, point| {
            let center =
                std::array::from_fn::<_, 3, _>(|a| wave[a] * (point[a] as f64 + 0.5) * g.h[a]);
            let edge =
                std::array::from_fn::<_, 3, _>(|a| wave[a] * (point[a] as f64 + 1.0) * g.h[a]);
            let pressure = 0.4
                * (0..3)
                    .map(|a| center[a].cos() * average[a])
                    .product::<f64>()
                - anchor;
            let normal = stress.normal(cell, &mut work).unwrap();
            let exact_normal = std::array::from_fn::<_, 3, _>(|a| {
                2.0 * nu * amplitudes[a][a] * wave[a] * center[a].cos() * average[a] - pressure
            });
            assert_close(&normal, &exact_normal, 4e-15);
            for a in 0..3 {
                maximum_normal_error[a] =
                    maximum_normal_error[a].max((normal[a] - exact_normal[a]).abs());
            }
            let shear = stress.shear(cell, &mut work).unwrap();
            for (pair, (a, b)) in PAIRS.into_iter().enumerate() {
                let derivative = |component: usize, axis: usize| {
                    amplitudes[component][axis]
                        * wave[axis]
                        * if (component + axis).is_multiple_of(2) {
                            -edge[axis].sin()
                        } else {
                            edge[axis].cos()
                        }
                };
                let exact = nu * (derivative(a, b) + derivative(b, a));
                sums[pair] += (shear[pair] - exact).powi(2);
            }
            for a in 0..3 {
                let mut laplacian = 0.0;
                for b in 0..3 {
                    if a == b {
                        // grad div doubles this independent longitudinal mode.
                        laplacian -= 2.0 * wave[a].powi(2) * amplitudes[a][a] * edge[a].sin();
                        continue;
                    }
                    let value = if (a + b).is_multiple_of(2) {
                        center[b].cos()
                    } else {
                        center[b].sin()
                    };
                    laplacian -= wave[b].powi(2) * amplitudes[a][b] * value * average[b];
                }
                let pressure_gradient = -0.4
                    * wave[a]
                    * edge[a].sin()
                    * (0..3)
                        .filter(|&b| b != a)
                        .map(|b| center[b].cos() * average[b])
                        .product::<f64>();
                let exact = nu * laplacian - pressure_gradient;
                let row = stress.force(a * g.n + cell, &mut work).unwrap();
                sums[3 + a] += (row.force() - exact).powi(2);
                assert!(row.closure_defect().abs() < 2e-14);
            }
        });
        assert_eq!(work.remaining(), 0);
        let rms = sums.map(|sum| (sum / g.n as f64).sqrt());
        eprintln!(
            "stress flux shape {shape:?}: normal max {maximum_normal_error:?}; shear/force RMS {rms:?}"
        );
        errors.push(rms);
    }
    for pair in errors.windows(2) {
        for quantity in 0..6 {
            let order = (pair[0][quantity] / pair[1][quantity]).log2();
            eprintln!("stress flux quantity {quantity}: order {order}");
            assert!(
                order > 1.85,
                "quantity {quantity}, order {order}, errors {pair:?}"
            );
        }
    }
}
