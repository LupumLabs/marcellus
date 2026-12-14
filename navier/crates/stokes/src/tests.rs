use super::{Complex64, StokesError, solve_mode};

const ZERO: Complex64 = Complex64::new(0.0, 0.0);

fn power_of_two(exponent: i32) -> f64 {
    f64::from_bits(u64::try_from(exponent + 1023).unwrap() << 52)
}

#[test]
fn solves_pressure_and_velocity_and_preserves_conjugate_symmetry() {
    let k = [2.0, -2.0, 0.0];
    let force = [
        Complex64::new(5.0, 3.0),
        Complex64::new(3.0, -5.0),
        Complex64::new(8.0, 4.0),
    ];
    let positive = solve_mode(k, force, 0.5, [0.0; 3]).unwrap();
    assert_eq!(
        positive.velocity,
        [
            Complex64::new(1.0, -0.25),
            Complex64::new(1.0, -0.25),
            Complex64::new(2.0, 1.0),
        ]
    );
    assert_eq!(positive.pressure, Complex64::new(2.0, -0.5));

    let negative = solve_mode(k.map(|x| -x), force.map(|x| x.conj()), 0.5, [1.0; 3]).unwrap();
    assert_eq!(negative.velocity, positive.velocity.map(|x| x.conj()));
    assert_eq!(negative.pressure, positive.pressure.conj());
}

#[test]
fn mean_mode_uses_prescribed_velocity_and_zero_pressure() {
    let k = [-0.0, 0.0, 0.0];
    let mean = [0.5, -2.0, 8.0];
    let solution = solve_mode(k, [ZERO; 3], 1.0, mean).unwrap();
    assert_eq!(solution.velocity, mean.map(|x| Complex64::new(x, 0.0)));
    assert_eq!(solution.pressure, ZERO);
    assert_eq!(
        solve_mode(k, [ZERO, ZERO, Complex64::new(0.0, 1.0)], 1.0, mean).unwrap_err(),
        StokesError::MeanForce,
    );
}

#[test]
fn transverse_halfway_underflow_keeps_its_sign() {
    let tiny = f64::from_bits(1);
    let force = [ZERO, Complex64::new(-tiny, tiny), ZERO];
    let solution = solve_mode([1.0, 0.0, 0.0], force, 2.0, [0.0; 3]).unwrap();
    assert_eq!(solution.velocity[1].re.to_bits(), (-0.0_f64).to_bits());
    assert_eq!(solution.velocity[1].im.to_bits(), 0);
}

#[test]
fn longitudinal_projection_retains_a_pressure_after_dot_product_underflow() {
    let wave = [power_of_two(-500), 0.0, 0.0];
    let longitudinal = Complex64::new(power_of_two(-600), 0.0);
    let solution = solve_mode(wave, [longitudinal, ZERO, ZERO], 1.0, [0.0; 3]).unwrap();
    assert_eq!(solution.velocity, [ZERO; 3]);
    assert_eq!(solution.pressure, Complex64::new(0.0, -power_of_two(-100)));

    let minimum = f64::from_bits(1);
    let transverse = Complex64::new(minimum, -minimum);
    let solution = solve_mode(
        wave,
        [longitudinal, transverse, ZERO],
        power_of_two(-74),
        [0.0; 3],
    )
    .unwrap();
    assert_eq!(solution.velocity, [ZERO, Complex64::new(1.0, -1.0), ZERO]);
    assert_eq!(solution.pressure, Complex64::new(0.0, -power_of_two(-100)));
}

#[test]
fn complex_projection_retains_small_terms_after_cancellation() {
    for large_exponent in [0, 1000] {
        let large = power_of_two(large_exponent);
        let small = power_of_two(if large_exponent == 0 { -60 } else { -1000 });
        let force = [
            Complex64::new(small, large),
            Complex64::new(large, small),
            Complex64::new(-large, -large),
        ];
        let result = solve_mode([1.0; 3], force, 1.0, [0.0; 3]).unwrap();
        let pressure = small / 3.0;
        let projected_small = small * (2.0 / 9.0);
        let projected_large = large / 3.0;
        assert_eq!(result.pressure, Complex64::new(pressure, -pressure));
        assert_eq!(
            result.velocity,
            [
                Complex64::new(projected_small, projected_large),
                Complex64::new(projected_large, projected_small),
                Complex64::new(-projected_large, -projected_large),
            ]
        );
    }
}

#[test]
fn almost_longitudinal_forcing_retains_both_transverse_components() {
    let force = [
        Complex64::new(1.0, 3.0),
        Complex64::new(1.0 + f64::EPSILON, 3.0),
        ZERO,
    ];
    let result = solve_mode([1.0, 1.0, 0.0], force, 1.0, [0.0; 3]).unwrap();
    let transverse = f64::EPSILON / 4.0;
    assert_eq!(result.pressure, Complex64::new(3.0, -1.0));
    assert_eq!(
        result.velocity,
        [
            Complex64::new(-transverse, 0.0),
            Complex64::new(transverse, 0.0),
            ZERO
        ]
    );
}

#[test]
fn longitudinal_projection_retains_a_pressure_after_dot_product_overflow() {
    let force = [Complex64::new(f64::MAX, f64::MAX), ZERO, ZERO];
    let result = solve_mode([2.0, 0.0, 0.0], force, 1.0, [0.0; 3]).unwrap();
    assert_eq!(result.velocity, [ZERO; 3]);
    assert_eq!(
        result.pressure,
        Complex64::new(f64::MAX / 2.0, -f64::MAX / 2.0)
    );
}

#[test]
fn rejects_invalid_inputs_and_arithmetic_range_failures() {
    let zero = [ZERO; 3];
    let mean = [0.0; 3];
    assert_eq!(
        solve_mode(mean, zero, -1.0, mean).unwrap_err(),
        StokesError::Parameter("viscosity"),
    );
    assert_eq!(
        solve_mode([1.0, 0.0, 0.0], zero, 1.0, [f64::NAN; 3]).unwrap_err(),
        StokesError::Nonfinite,
    );
    for wave_number in [f64::MIN_POSITIVE, f64::MAX] {
        assert_eq!(
            solve_mode([wave_number, 0.0, 0.0], zero, 1.0, mean).unwrap_err(),
            StokesError::Parameter("squared wave number"),
        );
    }
    for (wave_number, viscosity) in [(0.5, f64::from_bits(1)), (2.0, f64::MAX)] {
        assert_eq!(
            solve_mode([wave_number, 0.0, 0.0], zero, viscosity, mean).unwrap_err(),
            StokesError::Parameter("Stokes denominator"),
        );
    }
    assert_eq!(
        solve_mode(
            [0.5, 0.0, 0.0],
            [ZERO, Complex64::new(f64::MAX, 0.0), ZERO],
            1.0,
            mean
        )
        .unwrap_err(),
        StokesError::Nonfinite,
    );
}
