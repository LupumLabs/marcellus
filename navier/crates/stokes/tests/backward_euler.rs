use num_rational::BigRational;
use num_traits::ToPrimitive;
use stokes::{
    BACKWARD_EULER_EXACT_WORKSPACE_VALUES, BackwardEulerError, Complex64, StaggeredMode,
    solve_backward_euler_mode, solve_backward_euler_mode_with_admission,
};

const ZERO: Complex64 = Complex64::new(0.0, 0.0);

fn real_mode(gradient: [f64; 3], viscous_rate: f64) -> StaggeredMode {
    StaggeredMode::NonMean {
        gradient: gradient.map(|value| Complex64::new(value, 0.0)),
        viscous_rate,
    }
}

#[test]
fn solves_a_complex_longitudinal_and_transverse_mode_and_its_conjugate() {
    let gradient = [
        Complex64::new(-1.0, 1.0),
        Complex64::new(-2.0, -1.0),
        Complex64::new(-3.0, 2.0),
    ];
    let a = Complex64::new(0.5, -1.0);
    let b = Complex64::new(-1.0, 0.25);
    let velocity = [
        gradient[1].conj() * a,
        gradient[2].conj() * b - gradient[0].conj() * a,
        -gradient[1].conj() * b,
    ];
    let pressure = Complex64::new(3.0, -2.0);
    let timestep = 0.25;
    let viscous_rate = 4.0;
    let rhs = core::array::from_fn(|i| {
        (1.0 + timestep * viscous_rate) * velocity[i] + timestep * gradient[i] * pressure
    });

    let endpoint = solve_backward_euler_mode(
        StaggeredMode::NonMean {
            gradient,
            viscous_rate,
        },
        rhs,
        timestep,
    )
    .unwrap();
    assert_eq!(endpoint.velocity, velocity);
    assert_eq!(endpoint.pressure, pressure);

    let endpoint = solve_backward_euler_mode(
        StaggeredMode::NonMean {
            gradient: gradient.map(|g| g.conj()),
            viscous_rate,
        },
        rhs.map(|coefficient| coefficient.conj()),
        timestep,
    )
    .unwrap();
    assert_eq!(endpoint.velocity, velocity.map(|u| u.conj()));
    assert_eq!(endpoint.pressure, pressure.conj());
}

#[test]
fn mean_copies_each_rhs_word_and_sets_the_pressure_gauge() {
    let rhs = [
        Complex64::new(-0.0, 4.0),
        Complex64::new(-1.0, -0.0),
        Complex64::new(2.0, -3.0),
    ];
    let solution = solve_backward_euler_mode(StaggeredMode::Mean, rhs, f64::from_bits(1)).unwrap();
    let bits = |coefficient: Complex64| [coefficient.re.to_bits(), coefficient.im.to_bits()];
    assert_eq!(solution.velocity.map(bits), rhs.map(bits));
    assert_eq!(bits(solution.pressure), bits(ZERO));
}

#[test]
fn axis_aligned_modes_zero_the_longitudinal_velocity_exactly() {
    let timestep = 1.9;
    let large = 2.0_f64.powi(100);
    for (symbol, longitudinal, transverse, viscous_rate) in [
        (
            Complex64::new(1.0, 0.0),
            Complex64::new(large, 0.0),
            [ZERO; 3],
            0.0,
        ),
        (
            Complex64::new(-1.0, 1.0),
            Complex64::new(large, -large / 2.0),
            [
                Complex64::new(3.0, -5.0),
                Complex64::new(-7.0, 11.0),
                Complex64::new(13.0, -17.0),
            ],
            0.75,
        ),
    ] {
        let pressure = symbol.conj() * longitudinal / (timestep * symbol.norm_sqr());
        let helmholtz = 1.0 + timestep * viscous_rate;
        for axis in 0..3 {
            let mut gradient = [ZERO; 3];
            gradient[axis] = symbol;
            let mut rhs = transverse;
            rhs[axis] = longitudinal;
            let mode = StaggeredMode::NonMean {
                gradient,
                viscous_rate,
            };
            let solution = solve_backward_euler_mode_with_admission::<BackwardEulerError>(
                mode,
                rhs,
                timestep,
                |_| panic!("ordinary axis-aligned mode requires no scratch"),
            )
            .unwrap();
            let mut expected = transverse.map(|coefficient| coefficient / helmholtz);
            expected[axis] = ZERO;
            let bits = |value: Complex64| [value.re.to_bits(), value.im.to_bits()];
            assert_eq!(solution.velocity.map(bits), expected.map(bits));
            assert_eq!(solution.pressure, pressure);
        }
    }
}

#[test]
fn preserves_a_subnormal_projected_velocity() {
    let smallest = f64::from_bits(1);
    let mode = StaggeredMode::NonMean {
        gradient: [
            Complex64::new(-1.0, 0.0),
            Complex64::new(-smallest, 0.0),
            ZERO,
        ],
        viscous_rate: 0.0,
    };
    let rhs = [Complex64::new(1.0, 0.0), Complex64::new(-0.0, 0.0), ZERO];
    let solution = solve_backward_euler_mode(mode, rhs, 0.5).unwrap();
    assert_eq!(solution.pressure, Complex64::new(-2.0, 0.0));
    assert_eq!(solution.velocity[1], Complex64::new(-smallest, 0.0));
}

#[test]
fn detects_cancellation_in_both_projected_velocity_components() {
    let epsilon = 2.0_f64.powi(-30);
    for (gradient_tail, amplitude, timestep, first_velocity, compact) in [
        (
            epsilon,
            2.0_f64.powi(-985),
            1.0,
            f64::from_bits(1 << 29),
            false,
        ),
        (epsilon, 1.0, 1.0, 2.0_f64.powi(-60), true),
        // The rounded correction leaves a normal residual while the exact one is subnormal.
        (2.0_f64.powi(-511), 0.5, 1.9, f64::from_bits(1 << 51), false),
    ] {
        let mode = real_mode([1.0, gradient_tail, 0.0], 0.0);
        for direction in [Complex64::new(1.0, 0.0), Complex64::new(0.0, -1.0)] {
            let rhs = [amplitude * direction, ZERO, ZERO];
            let mut admitted = None;
            let solution = solve_backward_euler_mode_with_admission(mode, rhs, timestep, |words| {
                assert!(admitted.replace(words).is_none());
                Ok::<(), BackwardEulerError>(())
            })
            .unwrap();
            assert_eq!(
                solution.velocity,
                [
                    first_velocity * direction,
                    (-amplitude * gradient_tail) * direction,
                    ZERO,
                ]
            );
            assert_eq!(solution.pressure, (amplitude / timestep) * direction);
            let words = admitted.expect("exact projection needs scratch");
            if compact {
                assert!(words < BACKWARD_EULER_EXACT_WORKSPACE_VALUES);
            } else {
                assert_eq!(words, BACKWARD_EULER_EXACT_WORKSPACE_VALUES);
            }
        }
    }
}

#[test]
fn subnormal_pressure_denominator_keeps_the_longitudinal_velocity_zero() {
    let mode = StaggeredMode::NonMean {
        gradient: [Complex64::new(2.0_f64.powi(-500), 0.0), ZERO, ZERO],
        viscous_rate: 0.0,
    };
    let rhs = [Complex64::new(1.0, 0.0), ZERO, ZERO];
    let solution = solve_backward_euler_mode(mode, rhs, 3.0 * 2.0_f64.powi(-76)).unwrap();
    assert_eq!(
        solution.pressure,
        Complex64::new(2.0_f64.powi(576) / 3.0, 0.0)
    );
    assert_eq!(solution.velocity, [ZERO; 3]);
}

#[test]
fn detects_longitudinal_cancellation_in_both_pressure_components() {
    let mode = real_mode([1.0; 3], 0.0);
    let large = 2.0_f64.powi(100);
    for (direction, expected) in [
        (Complex64::new(1.0, 0.0), Complex64::new(32.0 / 3.0, 0.0)),
        (Complex64::new(0.0, -1.0), Complex64::new(0.0, -32.0 / 3.0)),
    ] {
        let rhs = [large, 32.0, -large].map(|coefficient| coefficient * direction);
        assert_eq!(
            solve_backward_euler_mode(mode, rhs, f64::MIN_POSITIVE).unwrap_err(),
            BackwardEulerError::Solution,
        );
        assert_eq!(
            solve_backward_euler_mode(mode, rhs, 1.0).unwrap().pressure,
            expected
        );
    }
}

#[test]
fn carries_pressure_dot_cancellation_into_the_velocity_guard() {
    let real_rhs = [
        2.0_f64.powi(20) + 3.0 / 32.0 + 1.0 / 8192.0,
        2.0_f64.powi(40),
        -2.0_f64.powi(40) + 2.0_f64.powi(21),
    ];
    let exact_rhs = real_rhs.map(|word| BigRational::from_float(word).unwrap());
    let pressure =
        exact_rhs.iter().cloned().sum::<BigRational>() / BigRational::from_integer(3.into());
    let expected = exact_rhs.map(|value| (value - &pressure).to_f64().unwrap());
    assert_eq!(expected[0], 769.0 / 12288.0);
    let pressure = pressure.to_f64().unwrap();

    for symbol in [Complex64::new(1.0, 0.0), Complex64::new(0.0, 1.0)] {
        let mode = StaggeredMode::NonMean {
            gradient: [symbol; 3],
            viscous_rate: 0.0,
        };
        for direction in [
            Complex64::new(1.0, 0.0),
            Complex64::new(-1.0, 0.0),
            Complex64::new(0.0, 1.0),
            Complex64::new(0.0, -1.0),
        ] {
            let rhs = real_rhs.map(|value| value * direction);
            let mut admitted = None;
            let solution = solve_backward_euler_mode_with_admission(mode, rhs, 1.0, |words| {
                assert!(admitted.replace(words).is_none());
                Ok::<(), BackwardEulerError>(())
            })
            .unwrap();
            assert_eq!(admitted, Some(BACKWARD_EULER_EXACT_WORKSPACE_VALUES));
            assert_eq!(solution.velocity, expected.map(|value| value * direction));
            assert_eq!(solution.pressure, pressure * (symbol.conj() * direction));
        }
    }
}

#[test]
fn detects_cancellation_inside_a_complex_product() {
    let epsilon = 2.0_f64.powi(-27);
    let mode = StaggeredMode::NonMean {
        gradient: [Complex64::new(1.0 + epsilon, 1.0), ZERO, ZERO],
        viscous_rate: 0.0,
    };
    let coefficient = Complex64::new(1.0 - epsilon, -1.0);
    let epsilon = BigRational::from_float(epsilon).unwrap();
    let one = BigRational::from_integer(1.into());
    let shifted = &one + &epsilon;
    let norm = &shifted * &shifted + one;
    let pressure = Complex64::new(
        (-(&epsilon * &epsilon) / &norm).to_f64().unwrap(),
        (BigRational::from_integer((-2).into()) / norm)
            .to_f64()
            .unwrap(),
    );
    for rotation in [Complex64::new(1.0, 0.0), Complex64::new(0.0, 1.0)] {
        let solution =
            solve_backward_euler_mode(mode, [rotation * coefficient, ZERO, ZERO], 1.0).unwrap();
        assert_eq!(solution.pressure, rotation * pressure);
        assert_eq!(solution.velocity, [ZERO; 3]);
    }
}

#[test]
fn keeps_a_resolved_small_dot_on_the_ordinary_path() {
    let mode = real_mode([1.0; 3], 0.0);
    let small = 2.0_f64.powi(-14);
    let rhs = [1.0, small, -1.0].map(|coefficient| Complex64::new(coefficient, 0.0));
    let solved =
        solve_backward_euler_mode_with_admission::<BackwardEulerError>(mode, rhs, 1.0, |_| {
            panic!("well-resolved dot does not need exact scratch")
        })
        .unwrap();
    assert_eq!(solved.pressure, Complex64::new(small / 3.0, 0.0));
}

#[test]
fn admits_exact_pressure_at_the_lower_normal_boundary() {
    let mode = real_mode([1.5, 1.7, 0.0], 0.0);
    let rhs = [0x0160_c000_0000_0000, 0x815d_8f09_c484_8485, 0].map(f64::from_bits);
    // The ordinary dot product and division produce 0x0010_0000_0000_da94.
    // The exact pressure rounds to a subnormal in either component.
    let pressure = f64::from_bits(0x000f_ffff_ffff_32da);
    for (rhs, expected) in [
        (
            rhs.map(|value| Complex64::new(value, 0.0)),
            Complex64::new(pressure, 0.0),
        ),
        (
            rhs.map(|value| Complex64::new(0.0, -value)),
            Complex64::new(0.0, -pressure),
        ),
    ] {
        let mut admitted = None;
        let solution = solve_backward_euler_mode_with_admission(mode, rhs, 1.75, |words| {
            assert!(admitted.replace(words).is_none());
            Ok::<(), BackwardEulerError>(())
        })
        .unwrap();
        assert_eq!(solution.pressure.re.to_bits(), expected.re.to_bits());
        assert_eq!(solution.pressure.im.to_bits(), expected.im.to_bits());
        assert_eq!(admitted, Some(BACKWARD_EULER_EXACT_WORKSPACE_VALUES));
    }
}

#[test]
fn admits_exact_velocity_at_the_lower_normal_boundary() {
    let mode = real_mode([1.0, 0.0, 0.0], 17.0 / 16.0);
    // The rounded Helmholtz denominator is 33/16, but the exact one is
    // slightly larger. The ordinary division gives the minimum normal.
    let magnitude = (33.0 / 16.0) * f64::MIN_POSITIVE;
    let rhs = [ZERO, Complex64::new(magnitude, -magnitude), ZERO];
    let mut admitted = None;
    let solution =
        solve_backward_euler_mode_with_admission(mode, rhs, 1.0_f64.next_up(), |words| {
            assert!(admitted.replace(words).is_none());
            Ok::<(), BackwardEulerError>(())
        })
        .unwrap();
    let expected = f64::MIN_POSITIVE.next_down();
    assert_eq!(solution.velocity[1].re.to_bits(), expected.to_bits());
    assert_eq!(solution.velocity[1].im.to_bits(), (-expected).to_bits());
    assert_eq!(solution.pressure, ZERO);
    assert_eq!(admitted, Some(BACKWARD_EULER_EXACT_WORKSPACE_VALUES));
}

#[test]
fn keeps_quotients_in_the_second_normal_binade_on_the_ordinary_path() {
    let mode = real_mode([1.0, 0.0, 0.0], 0.0);
    let magnitude = 2.0 * f64::MIN_POSITIVE;
    let value = Complex64::new(magnitude, -magnitude);
    let solution = solve_backward_euler_mode_with_admission::<BackwardEulerError>(
        mode,
        [value, value, ZERO],
        1.0,
        |_| panic!("quotients in the second normal binade need no scratch here"),
    )
    .unwrap();
    assert_eq!(solution.pressure, value);
    assert_eq!(solution.velocity, [ZERO, value, ZERO]);
}

#[test]
fn checks_the_exact_pressure_denominator_at_rounding_boundaries() {
    let epsilon = 2.0_f64.powi(-27);
    let overflowing = real_mode([1.0, epsilon, epsilon], 0.0);
    assert_eq!(
        solve_backward_euler_mode(overflowing, [ZERO; 3], f64::MAX).unwrap_err(),
        BackwardEulerError::PressureDenominator,
    );
    // With one small square the exact result is just below the overflow midpoint.
    let rounds_to_max = real_mode([1.0, epsilon, 0.0], 0.0);
    for (mode, dt) in [
        (rounds_to_max, f64::MAX),
        (overflowing, f64::MAX.next_down()),
    ] {
        let solution = solve_backward_euler_mode(mode, [ZERO; 3], dt).unwrap();
        assert_eq!(solution.pressure, ZERO);
        assert_eq!(solution.velocity, [ZERO; 3]);
    }
    let smallest = f64::from_bits(1);
    let midpoint = real_mode([0.5, 0.5, 0.0], 0.0);
    assert_eq!(
        solve_backward_euler_mode(midpoint, [ZERO; 3], smallest).unwrap_err(),
        BackwardEulerError::PressureDenominator,
    );
    let above_midpoint = real_mode([0.5_f64.next_up(), 0.5, 0.0], 0.0);
    let solution = solve_backward_euler_mode(above_midpoint, [ZERO; 3], smallest).unwrap();
    assert_eq!(solution.pressure, ZERO);
    assert_eq!(solution.velocity, [ZERO; 3]);
}

#[test]
fn preserves_finite_coefficients_at_the_upper_rounding_boundary() {
    let epsilon = 2.0_f64.powi(-27);
    let mode = real_mode([1.0, epsilon, epsilon], 0.0);
    let large = Complex64::new(f64::MAX, 0.0);
    let mut admitted = None;
    let solution =
        solve_backward_euler_mode_with_admission(mode, [large, ZERO, ZERO], 1.0, |words| {
            assert!(admitted.replace(words).is_none());
            Ok::<(), BackwardEulerError>(())
        })
        .unwrap();
    assert_eq!(solution.pressure, Complex64::new(f64::MAX.next_down(), 0.0));
    assert_eq!(admitted, Some(BACKWARD_EULER_EXACT_WORKSPACE_VALUES));

    let mode = real_mode([0.5, 0.0, 0.0], 1.0);
    let solution = solve_backward_euler_mode(mode, [ZERO, large, ZERO], f64::MAX).unwrap();
    assert_eq!(solution.velocity[1], Complex64::new(1.0, 0.0));
    let mode = real_mode([0.5, 0.0, 0.0], 1.0_f64.next_up());
    assert_eq!(
        solve_backward_euler_mode(mode, [ZERO, large, ZERO], f64::MAX).unwrap_err(),
        BackwardEulerError::VelocityDenominator,
    );
}

#[test]
fn admits_scratch_only_on_the_exact_path() {
    #[derive(Debug, PartialEq, Eq)]
    enum AdmissionError {
        Numerical(BackwardEulerError),
        Storage,
    }
    impl From<BackwardEulerError> for AdmissionError {
        fn from(value: BackwardEulerError) -> Self {
            Self::Numerical(value)
        }
    }

    let mode = real_mode([1.0, 0.0, 0.0], 0.0);
    let rhs = [Complex64::new(1.0, 0.0), ZERO, ZERO];
    let mut count = 0;
    let ordinary = solve_backward_euler_mode_with_admission(mode, rhs, 1.0, |_| {
        count += 1;
        Err(AdmissionError::Storage)
    })
    .unwrap();
    assert_eq!(ordinary.pressure, rhs[0]);
    assert_eq!(count, 0);

    let exact_mode = real_mode([2.0_f64.powi(-500), 0.0, 0.0], 0.0);
    let dt = 3.0 * 2.0_f64.powi(-76);
    let refused = solve_backward_euler_mode_with_admission(exact_mode, rhs, dt, |words| {
        assert_eq!(words, BACKWARD_EULER_EXACT_WORKSPACE_VALUES);
        count += 1;
        Err(AdmissionError::Storage)
    });
    assert_eq!(refused.unwrap_err(), AdmissionError::Storage);
    assert_eq!(count, 1);
    let accepted = solve_backward_euler_mode_with_admission(exact_mode, rhs, dt, |words| {
        assert_eq!(words, BACKWARD_EULER_EXACT_WORKSPACE_VALUES);
        count += 1;
        Ok::<(), AdmissionError>(())
    })
    .unwrap();
    assert_eq!(accepted.velocity, [ZERO; 3]);
    assert_eq!(count, 2);

    let compact_mode = real_mode([-2.0, -2.0, 0.0], 2.0);
    let transverse = [Complex64::new(1.0, 0.0), Complex64::new(-1.0, 0.0), ZERO];
    let refused =
        solve_backward_euler_mode_with_admission(compact_mode, transverse, 0.25, |words| {
            assert!((1..BACKWARD_EULER_EXACT_WORKSPACE_VALUES).contains(&words));
            count += 1;
            Err(AdmissionError::Storage)
        });
    assert_eq!(refused.unwrap_err(), AdmissionError::Storage);
    assert_eq!(count, 3);
}

#[test]
fn projects_complex_modes_with_rescaled_norms_and_preserves_conjugation() {
    let direction = [Complex64::new(1.0, 1.0), Complex64::new(2.0, -1.0), ZERO];
    let velocity = [direction[1].conj(), -direction[0].conj(), ZERO];
    let longitudinal = Complex64::new(1.0, -2.0);
    for (scale, timestep, viscous_rate, helmholtz, pressure_scale) in [
        (
            2.0_f64.powi(-500),
            3.0 * 2.0_f64.powi(-76),
            2.0_f64.powi(76),
            4.0,
            2.0_f64.powi(576) / 3.0,
        ),
        (2.0_f64.powi(-600), 2.0_f64.powi(600), 0.0, 1.0, 1.0),
        (2.0_f64.powi(600), 2.0_f64.powi(-600), 0.0, 1.0, 1.0),
    ] {
        let gradient = direction.map(|g| scale * g);
        let rhs = core::array::from_fn(|i| helmholtz * velocity[i] + direction[i] * longitudinal);
        let pressure = pressure_scale * longitudinal;
        let solution = solve_backward_euler_mode(
            StaggeredMode::NonMean {
                gradient,
                viscous_rate,
            },
            rhs,
            timestep,
        )
        .unwrap();
        assert_eq!(solution.pressure, pressure);
        assert_eq!(solution.velocity, velocity);

        let conjugate = solve_backward_euler_mode(
            StaggeredMode::NonMean {
                gradient: gradient.map(|g| g.conj()),
                viscous_rate,
            },
            rhs.map(|b| b.conj()),
            timestep,
        )
        .unwrap();
        assert_eq!(conjugate.pressure, pressure.conj());
        assert_eq!(conjugate.velocity, velocity.map(|u| u.conj()));
    }
}

#[test]
fn projects_independently_of_extreme_longitudinal_products() {
    for (gradient, rhs, timestep, pressure) in [
        (2.0, f64::MAX, 1.0, f64::MAX / 2.0),
        (
            2.0_f64.powi(-300),
            2.0_f64.powi(-900),
            2.0_f64.powi(300),
            2.0_f64.powi(-900),
        ),
        (
            2.0_f64.powi(100),
            2.0_f64.powi(-500),
            2.0_f64.powi(600),
            0.0,
        ),
    ] {
        let mode = StaggeredMode::NonMean {
            gradient: [Complex64::new(gradient, 0.0), ZERO, ZERO],
            viscous_rate: 0.0,
        };
        let transverse = Complex64::new(0.0, 1.0);
        let solution =
            solve_backward_euler_mode(mode, [Complex64::new(rhs, 0.0), transverse, ZERO], timestep)
                .unwrap();
        assert_eq!(solution.pressure, Complex64::new(pressure, 0.0));
        assert_eq!(solution.velocity, [ZERO, transverse, ZERO]);
    }
}

#[test]
fn refuses_invalid_inputs_and_unrepresentable_coefficients() {
    let mode = |g, viscous_rate| StaggeredMode::NonMean {
        gradient: [Complex64::new(g, 0.0), ZERO, ZERO],
        viscous_rate,
    };
    for timestep in [0.0, -1.0, f64::NAN, f64::INFINITY] {
        assert_eq!(
            solve_backward_euler_mode(StaggeredMode::Mean, [ZERO; 3], timestep).unwrap_err(),
            BackwardEulerError::Timestep,
        );
    }
    assert_eq!(
        solve_backward_euler_mode(
            StaggeredMode::Mean,
            [ZERO, Complex64::new(0.0, f64::NAN), ZERO],
            1.0,
        )
        .unwrap_err(),
        BackwardEulerError::RightHandSide,
    );
    assert_eq!(
        solve_backward_euler_mode(mode(f64::INFINITY, 1.0), [ZERO; 3], 1.0).unwrap_err(),
        BackwardEulerError::Gradient,
    );
    for viscous_rate in [-1.0, f64::NAN, f64::INFINITY] {
        assert_eq!(
            solve_backward_euler_mode(mode(-1.0, viscous_rate), [ZERO; 3], 1.0).unwrap_err(),
            BackwardEulerError::ViscousRate,
        );
    }
    for (gradient, timestep) in [
        (-0.0, 1.0),
        (-f64::MIN_POSITIVE, 1.0),
        (-f64::MAX, 1.0),
        (-0.5, f64::from_bits(1)),
        (-2.0, f64::MAX),
    ] {
        assert_eq!(
            solve_backward_euler_mode(mode(gradient, 1.0), [ZERO; 3], timestep).unwrap_err(),
            BackwardEulerError::PressureDenominator,
        );
    }
    assert_eq!(
        solve_backward_euler_mode(mode(-1.0, f64::MAX), [ZERO; 3], 2.0).unwrap_err(),
        BackwardEulerError::VelocityDenominator,
    );

    let large = Complex64::new(f64::MAX, 0.0);
    assert_eq!(
        solve_backward_euler_mode(mode(-1.0, 1.0), [large, ZERO, ZERO], 0.5).unwrap_err(),
        BackwardEulerError::Solution,
    );
    let all_axes = StaggeredMode::NonMean {
        gradient: [Complex64::new(-1.0, 0.0); 3],
        viscous_rate: 0.0,
    };
    assert_eq!(
        solve_backward_euler_mode(all_axes, [large, -large, -large], 1.0).unwrap_err(),
        BackwardEulerError::Solution,
    );
}
