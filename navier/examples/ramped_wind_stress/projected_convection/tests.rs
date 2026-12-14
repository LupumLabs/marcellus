use super::*;
use crate::{DURATION, Options, WORK, parse, run};
use navier::free_surface::response::{
    Budget, CellLocalTime, Coefficients, Limits, MAX_VERTICAL, MODES, Method, ModeCoefficients,
    Operator, Parameters, Traction, VorticityDepth, WAVES,
};
use std::{
    array::from_fn,
    f64::consts::{SQRT_2, TAU},
    ffi::OsString,
};

fn q(numerator: i64, denominator: i64) -> Q {
    Q::new(numerator.into(), denominator.into())
}

pub(super) fn approximate(value: &Q) -> f64 {
    let leading = |n: &BigInt| {
        let shift = n.bits().saturating_sub(53);
        (
            u64::try_from(n.magnitude() >> shift).unwrap() as f64,
            shift as i32,
        )
    };
    let (numerator, a) = leading(value.numer());
    let (denominator, b) = leading(value.denom());
    let magnitude = (numerator / denominator) * 2.0_f64.powi(a - b);
    if value.numer().sign() == Sign::Minus {
        -magnitude
    } else {
        magnitude
    }
}

fn exact(values: &Coefficients, order: VerticalOrder) -> Velocity {
    values.each_ref().map(|mode| ModeVelocity {
        poloidal: mode.poloidal[..order.poloidal()]
            .iter()
            .map(|pair| pair.map(|value| word_ratio(value.to_bits())))
            .collect(),
        transverse: mode.transverse[..order.transverse()]
            .iter()
            .map(|pair| pair.map(|value| word_ratio(value.to_bits())))
            .collect(),
    })
}

fn endpoint<'r, 'o>(receipt: &'r Receipt<'o>) -> Vorticity<'r, 'o> {
    receipt
        .vorticity(
            VorticityDepth::new(TOP_DEPTH).unwrap(),
            CellLocalTime::new(1.0).unwrap(),
            &mut Budget::new(WORK),
        )
        .unwrap()
}

#[test]
fn a_single_wave_has_no_retained_convective_update_at_maximum_order() {
    let order = VerticalOrder::new(MAX_VERTICAL, MAX_VERTICAL).unwrap();
    let parameters = Parameters::new([1.5, 2.0, 0.125, 1.0, 0.125, 1.25]).unwrap();
    let operator = Operator::new(parameters, order).unwrap();
    let mut values = [ModeCoefficients::ZERO; MODES];
    values[2].poloidal[MAX_VERTICAL - 1] = [0.25, -0.5];
    values[2].transverse[MAX_VERTICAL - 1] = [0.75, 0.125];
    values[2].height = [0.25, -0.75];
    let mut state = operator.state(values, 0.0).unwrap();
    let cell = operator
        .traction_cell(
            0.0,
            DURATION,
            [Traction::ZERO; MODES],
            [Traction::ZERO; MODES],
        )
        .unwrap();
    let receipt = state
        .prepare(
            &cell,
            Method::BackwardEuler,
            Limits::default(),
            &mut Budget::new(WORK),
        )
        .unwrap()
        .commit();
    let split = SplitEndpoint::from_reading(&endpoint(&receipt)).unwrap();
    let balance = split.measure();
    assert_eq!(split.velocity.rational, exact(receipt.endpoint(), order));
    assert!(std::ptr::eq(split.linear, &receipt));
    assert_eq!(
        split.velocity.inverse_root_two,
        exact(&[ModeCoefficients::ZERO; MODES], order)
    );
    assert_eq!(balance.change.sign(), Sign::NoSign);
    assert_eq!(balance.tendency, Q::ZERO);
    assert!(balance.before > Q::ZERO);
}

#[test]
fn identical_velocity_can_have_opposite_finite_changes_in_two_projection_spaces() {
    let parameters = Parameters::new([1.0; 6]).unwrap();
    let mut values = [ModeCoefficients::ZERO; MODES];
    values[0].transverse[0][0] = 1.0;
    values[1].transverse[0][0] = 1.0;
    values[2].poloidal[0][0] = 1.0;
    values[2].poloidal[1][0] = 2.0;
    let duration = q(1, 64);
    let results = [1, 2].map(|transverse| {
        let order = VerticalOrder::new(2, transverse).unwrap();
        let galerkin = Galerkin::new(parameters, order);
        let corrected =
            SplitVelocity::advance(&galerkin, exact(&values, order), &duration).unwrap();
        let (norm_numerator, tendency, expected_sign) = if transverse == 1 {
            (
                2_707_982_358_008_968_912_691_u128,
                q(3628, 3325),
                Sign::Plus,
            )
        } else {
            (
                3_247_634_188_244_559_709_751_u128,
                q(-4352, 3325),
                Sign::Minus,
            )
        };
        let curl_square = Q::new(
            norm_numerator.into(),
            23_446_812_227_823_722_500_u128.into(),
        );
        let expected_coordinate = |n, d| &duration * q(n, d);
        let [a, b, c] = &corrected.inverse_root_two;
        assert_eq!(
            a.poloidal,
            vec![
                [Q::ZERO, expected_coordinate(10907, 11095)],
                [Q::ZERO, expected_coordinate(12709, 3170)]
            ]
        );
        assert_eq!(
            b.poloidal,
            vec![
                [Q::ZERO, expected_coordinate(75466, 80395)],
                [Q::ZERO, expected_coordinate(10282, 11485)]
            ]
        );
        assert_eq!(
            c.poloidal,
            vec![
                [expected_coordinate(12, 7), Q::ZERO],
                [expected_coordinate(84, 19), Q::ZERO]
            ]
        );
        let [a_t, b_t, c_t] = if transverse == 1 {
            [
                vec![[expected_coordinate(-42, 25), Q::ZERO]],
                vec![[expected_coordinate(-21, 50), Q::ZERO]],
                vec![[Q::ZERO, expected_coordinate(9, 10)]],
            ]
        } else {
            [
                vec![
                    [expected_coordinate(-72, 25), Q::ZERO],
                    [expected_coordinate(-24, 5), Q::ZERO],
                ],
                vec![
                    [expected_coordinate(-18, 25), Q::ZERO],
                    [expected_coordinate(-6, 5), Q::ZERO],
                ],
                vec![[Q::ZERO, expected_coordinate(6, 5)]; 2],
            ]
        };
        assert_eq!(a.transverse, a_t);
        assert_eq!(b.transverse, b_t);
        assert_eq!(c.transverse, c_t);
        let (before, change) = corrected.enstrophy(&galerkin);
        assert_eq!(
            change.rational,
            &duration * &duration * curl_square / BigInt::from(4)
        );
        assert_eq!(change.inverse_root_two, &duration * tendency);
        assert_eq!(change.sign(), expected_sign);
        before
    });
    assert_eq!(results[0], results[1]);
}

#[derive(Clone, Copy)]
struct Coordinate {
    mode: usize,
    poloidal: bool,
    index: usize,
    phase: usize,
}

impl Coordinate {
    fn original(self, values: &Coefficients) -> f64 {
        let mode = &values[self.mode];
        let profile = if self.poloidal {
            &mode.poloidal
        } else {
            &mode.transverse
        };
        profile[self.index][self.phase]
    }

    fn value(self, values: &Velocity) -> f64 {
        let mode = &values[self.mode];
        let profile = if self.poloidal {
            &mode.poloidal
        } else {
            &mode.transverse
        };
        approximate(&profile[self.index][self.phase])
    }

    fn at(self, turns: [f64; 2], r: f64, h: f64, k0: f64) -> ([f64; 3], [[f64; 3]; 3]) {
        // Explicit fixture basis for the 4/3 space. No shape descriptors or
        // Fourier product table from the Galerkin implementation enter here.
        let powers: &[f64] = match (self.poloidal, self.index) {
            (true, 0) => &[0.0, 0.0, 1.0],
            (true, 1) => &[0.0, 0.0, -1.0, 1.0],
            (true, 2) => &[0.0, 0.0, 0.5, -1.0, 0.5],
            (true, 3) => &[0.0, 0.0, -0.5, 2.0, -2.5, 1.0],
            (false, 0) => &[0.0, 1.0],
            (false, 1) => &[0.0, -1.0, 1.0],
            (false, 2) => &[0.0, 1.0, -3.0, 2.0],
            _ => unreachable!(),
        };
        let [f, df, ddf] = from_fn(|derivative| {
            powers
                .iter()
                .enumerate()
                .skip(derivative)
                .map(|(degree, size)| {
                    let multiplier = (0..derivative).map(|j| degree - j).product::<usize>();
                    size * multiplier as f64 * r.powi((degree - derivative) as i32)
                })
                .sum::<f64>()
        });
        let n = WAVES[self.mode].map(f64::from);
        let k = n.map(|n| k0 * n);
        let square = k.iter().map(|ki| ki * ki).sum::<f64>();
        let argument = TAU * (n[0] * turns[0] + n[1] * turns[1]);
        let (sine, cosine) = argument.sin_cos();
        let [phase, derivative] = if self.phase == 0 {
            [cosine, -sine]
        } else {
            [sine, cosine]
        }
        .map(|v| v * SQRT_2);
        if self.poloidal {
            let horizontal = k.map(|ki| ki / (square * h));
            let u = [
                horizontal[0] * df * derivative,
                horizontal[1] * df * derivative,
                f * phase,
            ];
            let g = from_fn(|direction| {
                if direction == 2 {
                    [
                        horizontal[0] * ddf * derivative / h,
                        horizontal[1] * ddf * derivative / h,
                        df * phase / h,
                    ]
                } else {
                    [
                        -k[direction] * horizontal[0] * df * phase,
                        -k[direction] * horizontal[1] * df * phase,
                        k[direction] * f * derivative,
                    ]
                }
            });
            (u, g)
        } else {
            let perpendicular = [-k[1], k[0], 0.0];
            let u = perpendicular.map(|ki| ki * f * phase);
            let g = from_fn(|direction| {
                let factor = if direction == 2 {
                    df * phase / h
                } else {
                    k[direction] * f * derivative
                };
                perpendicular.map(|ki| ki * factor)
            });
            (u, g)
        }
    }
}

fn oracle(receipt: &Receipt<'_>, corrected: &SplitVelocity) -> (f64, f64, f64) {
    let order = receipt.operator().order();
    quadrature(
        receipt.operator().parameters(),
        order,
        receipt.duration(),
        |c| c.original(receipt.endpoint()),
        |c| {
            let increment = c.value(&corrected.inverse_root_two) / SQRT_2;
            assert!(increment.abs() > 1.0e-12);
            increment
        },
    )
}

pub(super) fn verify_split_kick(
    parameters: Parameters,
    order: VerticalOrder,
    duration: f64,
    before: &SplitVelocity,
    after: &SplitVelocity,
) -> f64 {
    let value = |c: Coordinate, v: &SplitVelocity| {
        c.value(&v.rational) + c.value(&v.inverse_root_two) / SQRT_2
    };
    let (initial, _, change) = quadrature(
        parameters,
        order,
        duration,
        |c| value(c, before),
        |c| value(c, after) - value(c, before),
    );
    initial + change
}

fn quadrature(
    parameters: Parameters,
    order: VerticalOrder,
    duration: f64,
    initial: impl Fn(Coordinate) -> f64,
    kick: impl Fn(Coordinate) -> f64,
) -> (f64, f64, f64) {
    let [h, _, _, _, _, k0] = parameters.values();
    let mut coordinates = Vec::new();
    for mode in 0..MODES {
        for (poloidal, count) in [(true, order.poloidal()), (false, order.transverse())] {
            for index in 0..count {
                for phase in 0..2 {
                    coordinates.push(Coordinate {
                        mode,
                        poloidal,
                        index,
                        phase,
                    });
                }
            }
        }
    }
    let original: Vec<_> = coordinates.iter().copied().map(initial).collect();
    let increment: Vec<_> = coordinates.iter().copied().map(kick).collect();
    let mut weak_rows = vec![0.0; coordinates.len()];
    let mut linear_enstrophy = 0.0;
    let mut tendency = 0.0;
    let mut updated_enstrophy = 0.0;
    let dot = |a: [f64; 3], b: [f64; 3]| a.into_iter().zip(b).map(|(a, b)| a * b).sum::<f64>();
    let curl = |g: [[f64; 3]; 3]| [g[1][2] - g[2][1], g[2][0] - g[0][2], g[0][1] - g[1][0]];
    // 8x8 period sampling and 8-point Gauss-Legendre in depth integrate
    // all weak trigonometric/depth products in this oracle's 4/3 space.
    for (node, weight) in [
        (0.1834346424956498, 0.362683783378362),
        (0.525532409916329, 0.3137066458778873),
        (0.7966664774136267, 0.2223810344533745),
        (0.9602898564975363, 0.1012285362903763),
    ] {
        for r in [(1.0 - node) / 2.0, (1.0 + node) / 2.0] {
            let weight = weight / 128.0;
            for x in 0..8 {
                for y in 0..8 {
                    let turns = [f64::from(x) / 8.0, f64::from(y) / 8.0];
                    let field: Vec<_> = coordinates.iter().map(|c| c.at(turns, r, h, k0)).collect();
                    let mut u = [0.0; 3];
                    let mut delta = [0.0; 3];
                    let mut g = [[0.0; 3]; 3];
                    let mut delta_g = [[0.0; 3]; 3];
                    for ((test, gradient), (&a, &d)) in
                        field.iter().zip(original.iter().zip(&increment))
                    {
                        for i in 0..3 {
                            u[i] += a * test[i];
                            delta[i] += d * test[i];
                            for j in 0..3 {
                                g[j][i] += a * gradient[j][i];
                                delta_g[j][i] += d * gradient[j][i];
                            }
                        }
                    }
                    let weak_residual = from_fn(|i| {
                        delta[i] + duration * (0..3).map(|j| u[j] * g[j][i]).sum::<f64>()
                    });
                    for (row, (test, _)) in weak_rows.iter_mut().zip(field) {
                        *row += weight * dot(test, weak_residual);
                    }
                    let (w, delta_w) = (curl(g), curl(delta_g));
                    let updated = from_fn(|i| w[i] + delta_w[i]);
                    linear_enstrophy += weight * dot(w, w) / 2.0;
                    updated_enstrophy += weight * dot(updated, updated) / 2.0;
                    tendency += weight * dot(w, delta_w) / duration;
                }
            }
        }
    }
    for (index, row) in weak_rows.into_iter().enumerate() {
        assert!(row.abs() < 2.0e-12, "physical weak row {index} = {row}");
    }
    (
        linear_enstrophy,
        tendency,
        updated_enstrophy - linear_enstrophy,
    )
}

#[test]
fn original_endpoint_and_duration_satisfy_every_physical_weak_row() {
    let order = VerticalOrder::new(4, 3).unwrap();
    let parameters = Parameters::new([1.75, 1.5, 0.1875, 1.125, 0.125, 1.375]).unwrap();
    let operator = Operator::new(parameters, order).unwrap();
    let start = 8.0;
    let duration = 0.065_f64;
    let values = from_fn(|mode| {
        let amplitude = |index: usize, phase: usize| {
            let n = ((mode + 1) * (index + 3) * (phase + 5) * 7) % 29;
            (n as f64 - 14.0) / 32.0
        };
        let mut value = ModeCoefficients::ZERO;
        for (i, phase) in value.poloidal[..order.poloidal()].iter_mut().enumerate() {
            *phase = [amplitude(i, 0), amplitude(i, 1)];
        }
        for (i, phase) in value.transverse[..order.transverse()]
            .iter_mut()
            .enumerate()
        {
            *phase = [amplitude(i + 2, 2), amplitude(i + 2, 3)];
        }
        value.height = [0.25, -0.125];
        value
    });
    let start_load = [Traction {
        normal: [0.0; 2],
        shear: [[0.125, 0.25], [-0.125, 0.0625]],
    }; MODES];
    let end_load = [Traction {
        normal: [0.25, -0.5],
        shear: [[0.75, -0.25], [0.25, 0.5]],
    }; MODES];
    let cell = operator
        .traction_cell(start, duration, start_load, end_load)
        .unwrap();
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut state = operator.state(values, start).unwrap();
        let receipt = state
            .prepare(&cell, method, Limits::default(), &mut Budget::new(WORK))
            .unwrap()
            .commit();
        let reading = endpoint(&receipt);
        let split = SplitEndpoint::from_reading(&reading).unwrap();
        let balance = split.measure();
        assert_ne!(receipt.endpoint(), receipt.source());
        assert_eq!(split.velocity.rational, exact(receipt.endpoint(), order));
        assert_eq!(
            split.linear.endpoint().map(|mode| mode.height),
            receipt.endpoint().map(|mode| mode.height)
        );
        assert_eq!(split.linear.start_load(), &start_load);
        assert_eq!(split.linear.end_load(), &end_load);
        assert_eq!(balance.start, start.to_bits());
        assert_eq!(balance.end, state.time().to_bits());
        assert_eq!(balance.duration, duration.to_bits());
        assert_ne!(balance.duration, (state.time() - start).to_bits());
        let (linear_enstrophy, tendency, change) = oracle(&receipt, &split.velocity);
        assert!((linear_enstrophy - approximate(&balance.before)).abs() < 2.0e-12);
        assert!((tendency - approximate(&balance.tendency) / SQRT_2).abs() < 2.0e-12);
        let exact_change = approximate(&balance.change.rational)
            + approximate(&balance.change.inverse_root_two) / SQRT_2;
        assert!((change - exact_change).abs() < 2.0e-12);
    }
}

#[test]
fn the_opt_in_reports_both_matched_arms_without_altering_the_base_report() {
    let options = parse([OsString::from("--projected-convection")])
        .unwrap()
        .unwrap();
    let mut plain = Vec::new();
    run(Options::default()).unwrap().write(&mut plain).unwrap();
    let report = run(options).unwrap();
    let projected = report.projected_convection.as_ref().unwrap();
    assert_eq!(projected.rows.len(), CELLS - 1);
    for (index, row) in projected.rows.iter().enumerate() {
        assert_eq!(row.boundary, index + 1);
        let [candidate, hold] = &row.arms;
        assert_eq!(candidate.start, hold.start);
        assert_eq!(candidate.end, hold.end);
        assert_eq!(candidate.duration, DURATION.to_bits());
        assert_eq!(candidate.duration, hold.duration);
        assert!(candidate.change.rational > Q::ZERO && hold.change.rational > Q::ZERO);
        assert_ne!(candidate.change, hold.change);
    }
    let mut output = Vec::new();
    report.write(&mut output).unwrap();
    assert!(output.starts_with(&plain));
    assert!(
        std::str::from_utf8(&output[plain.len()..])
            .unwrap()
            .contains("quadratic_increment_s-2,linear_increment_exact_coefficient_s-2,change_sign")
    );
}
