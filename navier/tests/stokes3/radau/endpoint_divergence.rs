use super::*;
use navier::cartesian::RadauEndpointDerivativeDivergence3;
use navier::reference::triple::Term;
use num_bigint::{BigInt, Sign};
use num_rational::BigRational;

fn q(value: f64) -> BigRational {
    BigRational::from_float(value).unwrap()
}

fn stored_numerator(row: &RadauEndpointDerivativeDivergence3<'_, '_, '_>) -> BigRational {
    let bytes: Vec<_> = row
        .numerator()
        .limbs()
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    let sign = if row.negative() {
        Sign::Minus
    } else {
        Sign::Plus
    };
    BigRational::new(
        BigInt::from_bytes_le(sign, &bytes),
        BigInt::from(1_u8) << 3222,
    )
}

#[test]
fn radau_exact_endpoint_divergence_keeps_signed_stage_terms_and_cancellation() {
    let shape = [4, 4, 8];
    let lengths = [4.0, 8.0, 8.0];
    let g = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, 0.25);
    let (reciprocals, _) = super::super::momentum::stored_coefficients(&op);
    assert_eq!(reciprocals, [1.0, 0.5, 1.0]);
    let dt = 0.125_f64;
    let epsilon = 2.0_f64.powi(-70);
    let amplitude = [2.0_f64.powi(-10), 2.0 * epsilon, -2.0_f64.powi(-10)];
    let mut initial = vec![0.0; 3 * g.n];
    g.each(|cell, coordinate| {
        let sigma = if coordinate.iter().sum::<usize>().is_multiple_of(2) {
            1.0
        } else {
            -1.0
        };
        for (axis, a) in amplitude.into_iter().enumerate() {
            initial[axis * g.n + cell] = sigma * a;
        }
    });

    // This checkerboard has zero centered convection. These two force pairs
    // prescribe distinct dyadic stage multipliers in the inverse tableau.
    for (f, endpoint_factor, exact_derivative) in [
        ([501.0 / 32.0, 153.0 / 32.0], 17.0 / 8.0, 0.0),
        ([533.0 / 32.0, 331.0 / 32.0], 19.0 / 8.0, 10.0 * epsilon),
    ] {
        let mut state = op.state(initial.clone(), vec![0.0; g.n], 0.0).unwrap();
        let original = state_snapshot(&state);
        let cancellation = Stokes3Cancellation::default();
        let mut work = Stokes3Budget::with_cancellation(1_500_000_000, cancellation.clone());
        let prepared = state
            .prepare_radau_transport(
                forces(
                    &op,
                    f.map(|factor| initial.iter().map(|u| factor * u).collect()),
                ),
                dt,
                policy(&op),
                &mut work,
            )
            .unwrap();
        let fields = [
            prepared.source().velocity().as_slice(),
            prepared.receipt().one_third().velocity().as_slice(),
            prepared.candidate().velocity().as_slice(),
        ];
        for (i, coefficient) in [1.0, 13.0 / 8.0, endpoint_factor].into_iter().enumerate() {
            let expected: Vec<_> = initial.iter().map(|u| coefficient * u).collect();
            assert_eq!(words(fields[i]), words(&expected));
        }
        for stage in STAGES {
            assert_eq!(
                prepared.receipt().diagnostics().maximum_divergence(stage),
                0.0
            );
        }
        cancellation.cancel();
        let remaining = work.remaining();
        assert!(
            prepared
                .endpoint_derivative_divergence_row(g.n)
                .unwrap()
                .is_none()
        );
        assert!(
            prepared
                .endpoint_derivative_divergence_row(usize::MAX)
                .unwrap()
                .is_none()
        );

        g.each(|cell, coordinate| {
            let row = prepared
                .endpoint_derivative_divergence_row(cell)
                .unwrap()
                .unwrap();
            assert!(std::ptr::eq(row.prepared(), &prepared));
            assert_eq!(row.cell(), cell);
            assert_eq!(row.timestep_word(), dt.to_bits());

            let divergence = fields.map(|u| {
                (0..3)
                    .map(|a| {
                        let back = shift(g, coordinate, a, false);
                        q(reciprocals[a]) * (q(u[a * g.n + cell]) - q(u[a * g.n + back]))
                    })
                    .sum::<BigRational>()
            });
            let sigma = if coordinate.iter().sum::<usize>().is_multiple_of(2) {
                1.0
            } else {
                -1.0
            };
            for (i, multiplier) in [1.0, 13.0 / 8.0, endpoint_factor].into_iter().enumerate() {
                assert_eq!(divergence[i], q(sigma * 2.0 * epsilon * multiplier));
            }
            let numerator =
                q(4.0) * &divergence[0] - q(9.0) * &divergence[1] + q(5.0) * &divergence[2];
            assert_eq!(stored_numerator(&row), numerator);
            assert_eq!(numerator / q(2.0 * dt), q(sigma * exact_derivative));
            assert_eq!(row.negative(), sigma < 0.0 && exact_derivative > 0.0);

            for (axis, reciprocal) in reciprocals.into_iter().enumerate() {
                let back = shift(g, coordinate, axis, false);
                for (field, (coefficient, subtract)) in [4.0_f64, 9.0, 5.0]
                    .into_iter()
                    .zip([false, true, false])
                    .enumerate()
                {
                    for (side, index) in [cell, back].into_iter().enumerate() {
                        assert_eq!(
                            row.terms()[6 * axis + 2 * field + side],
                            Term {
                                factors: [
                                    coefficient.to_bits(),
                                    reciprocal.to_bits(),
                                    fields[field][axis * g.n + index].to_bits(),
                                ],
                                subtract: subtract != (side == 1),
                            },
                        );
                    }
                }
            }

            assert!(row.within_absolute_limit(exact_derivative).unwrap());
            let min = f64::from_bits(1);
            assert_eq!(
                row.within_absolute_limit(min).unwrap(),
                exact_derivative == 0.0
            );
            assert_eq!(
                row.within_absolute_limit(-0.0).unwrap(),
                exact_derivative == 0.0
            );
            if exact_derivative > 0.0 {
                let below = f64::from_bits(exact_derivative.to_bits() - 1);
                assert!(!row.within_absolute_limit(below).unwrap());
            }
            if cell == 0 {
                for invalid in [-min, -1.0, f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
                    assert!(matches!(
                        row.within_absolute_limit(invalid),
                        Err(Stokes3Error::Limits)
                    ));
                }
            }
        });
        assert_eq!(work.remaining(), remaining);
        drop(prepared);
        assert_eq!(state_snapshot(&state), original);
    }
}

#[test]
fn radau_exact_endpoint_divergence_reads_stored_geometry_and_timestep() {
    let shape = [3, 4, 5];
    let lengths = [1.7, 3.1, 6.2];
    let g = Coordinates::new(shape, lengths);
    let op = operator(shape, lengths, 0.37);
    let (reciprocals, _) = super::super::momentum::stored_coefficients(&op);
    let mut initial = vec![0.0; 3 * g.n];
    g.each(|cell, coordinate| {
        for axis in 0..3 {
            initial[axis * g.n + cell] = coordinate[axis] as f64 * 2.0_f64.powi(-40);
        }
    });
    let mut state = op.state(initial, vec![0.0; g.n], 1024.0).unwrap();
    let original = state_snapshot(&state);
    for invalid in [0.0, -0.125, f64::NAN] {
        assert!(matches!(
            state.prepare_radau_transport(zero_forces(&op), invalid, policy(&op), &mut ample()),
            Err(Error::Stokes(Stokes3Error::Time))
        ));
        assert_eq!(state_snapshot(&state), original);
    }
    let dt = 0.13_f64;
    let prepared = state
        .prepare_radau_transport(zero_forces(&op), dt, policy(&op), &mut ample())
        .unwrap();
    let clock_step = prepared.candidate().time() - prepared.source().time();
    assert!(dt < clock_step);
    let row = prepared
        .endpoint_derivative_divergence_row(g.index([0; 3]))
        .unwrap()
        .unwrap();
    assert_eq!(row.timestep_word(), dt.to_bits());
    let debug = format!("{row:?}");
    assert!(debug.len() < 4096 && debug.contains("timestep_word") && !debug.contains("prepared:"));
    let fields = [
        prepared.source().velocity().as_slice(),
        prepared.receipt().one_third().velocity().as_slice(),
        prepared.candidate().velocity().as_slice(),
    ];
    let mut numerator = q(0.0);
    let mut approximate = 0.0;
    for (axis, reciprocal) in reciprocals.into_iter().enumerate() {
        assert_ne!(q(reciprocal) * q(op.grid().spacing()[axis]), q(1.0));
        let front = axis * g.n;
        let back = front + shift(g, [0; 3], axis, false);
        let forward = front + shift(g, [0; 3], axis, true);
        assert_ne!(fields[0][back].to_bits(), fields[0][forward].to_bits());
        for (stage, coefficient) in [4.0_f64, -9.0, 5.0].into_iter().enumerate() {
            let u = fields[stage];
            assert_eq!(
                row.terms()[6 * axis + 2 * stage + 1].factors,
                [
                    coefficient.abs().to_bits(),
                    reciprocal.to_bits(),
                    u[back].to_bits()
                ],
            );
            numerator += q(coefficient) * q(reciprocal) * (q(u[front]) - q(u[back]));
            approximate += coefficient * reciprocal * (u[front] - u[back]);
        }
    }
    assert_eq!(stored_numerator(&row), numerator);
    assert!(numerator < q(0.0));

    // Choose an interior cap, then certify both sides with exact decoded words.
    let limit = approximate.abs() / (dt + clock_step);
    let magnitude = -numerator;
    assert!(q(2.0) * q(dt) * q(limit) < magnitude);
    assert!(magnitude <= q(2.0) * q(clock_step) * q(limit));
    assert!(!row.within_absolute_limit(limit).unwrap());
}
