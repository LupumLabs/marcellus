use super::*;
use rustfft::num_complex::Complex64 as C;

#[test]
fn centered_advected_shear_matches_stored_word_amplitude_phase_and_nyquist_viscosity() {
    let shape = [6, 8, 10];
    let lengths = [3.0, 4.0, 7.5];
    let op = operator(shape, lengths, 0.15);
    let g = Coordinates::new(shape, lengths);
    let (inverse, rates) = super::super::momentum::stored_coefficients(&op);
    let dt = 1.0 / 64.0;
    let steps = 4;
    for alpha in 0..3 {
        let beta = (alpha + 1) % 3;
        for speed in [-0.5, 0.5] {
            for nyquist in [false, true] {
                let theta = if nyquist {
                    std::f64::consts::PI
                } else {
                    TAU / shape[beta] as f64
                };
                let mut initial = vec![0.0; 3 * g.n];
                initial[beta * g.n..(beta + 1) * g.n].fill(speed);
                g.each(|k, p| {
                    initial[alpha * g.n + k] = 0.125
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
                let z0 = coefficient(&initial);
                let lambda = 4.0 * rates[beta] * (theta / 2.0).sin().powi(2);
                let angular = if nyquist {
                    0.0
                } else {
                    speed * inverse[beta] * theta.sin()
                };
                let gamma = C::new(1.0, 0.0) / C::new(1.0 + dt * lambda, dt * angular);
                let predicted = z0 * gamma.powu(steps);
                let mut state = op.state(initial, vec![0.0; g.n], 0.0).unwrap();
                for _ in 0..steps {
                    state
                        .prepare_centered_transport(
                            op.force(vec![0.0; 3 * g.n]).unwrap(),
                            dt,
                            policy(&op),
                            &mut ample(),
                        )
                        .unwrap()
                        .commit();
                }
                let actual = coefficient(state.current().velocity().as_slice());
                assert!(
                    (actual - predicted).norm() < 2e-10,
                    "a{alpha} b{beta} c{speed} nyq{nyquist}: {actual:?} vs {predicted:?}"
                );
                if !nyquist {
                    assert!((actual / z0).arg() * speed < 0.0);
                } else {
                    assert!((actual / z0).im.abs() < 1e-12);
                }
                let mean = state.current().velocity().as_slice()[alpha * g.n..(alpha + 1) * g.n]
                    .iter()
                    .sum::<f64>()
                    / g.n as f64;
                assert!((mean - 0.125).abs() < 1e-13);
                assert!(maximum(state.current().pressure().as_slice()) < 1e-10);
            }
        }
    }
}
