use super::*;
use crate::{DURATION, WORK, parse, run};
use navier::free_surface::response::{
    Budget, Limits, MAX_VERTICAL, MODES, Method, ModeCoefficients, Operator, Traction,
};
use std::{
    f64::consts::{SQRT_2, TAU},
    ffi::OsString,
};

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn parameters(h: f64, k0: f64) -> Parameters {
    Parameters::new([h, 1.0, 0.125, 1.0, 0.125, k0]).unwrap()
}

const REST: Coefficients = [ModeCoefficients::ZERO; MODES];

#[test]
fn zero_height_gives_the_flat_rate() {
    let mut values = REST;
    values[0].poloidal[0] = [1.0, -0.25];
    values[1].poloidal[1] = [-0.125, 0.25];
    values[2].transverse[0] = [1.0, 0.5];
    let rates = GraphRates::new(parameters(1.25, 0.75), VerticalOrder::STARTING, &values);
    assert!(
        rates
            .full()
            .unwrap()
            .subtract(rates.flat.clone())
            .first_wave()
            .is_none()
    );
    assert_eq!(rates.clearance, Clearance::Proved);
    assert!(rates.first_variation.first_wave().is_none());
    assert_eq!(
        rates.mean_squares().unwrap().map(|value| value.parts()),
        [const { [Q::ZERO, Q::ZERO] }; 3]
    );
}

#[test]
fn along_contour_transverse_velocity_gives_zero_correction_on_a_nonflat_graph() {
    let mut values = REST;
    values[0].height = [0.125, 0.25];
    values[0].transverse[0] = [1.0, 0.5];
    let rates = GraphRates::new(parameters(1.0, 1.0), VerticalOrder::STARTING, &values);
    assert_eq!(
        rates.mean_squares().unwrap().map(|value| value.parts()),
        [const { [Q::ZERO, Q::ZERO] }; 3]
    );
}

#[test]
fn bed_clearance_bound_can_be_unresolved() {
    let mut values = REST;
    values[0].height = [0.375, 0.375];
    let rates = GraphRates::new(parameters(1.0, 1.0), VerticalOrder::STARTING, &values);
    // The actual height amplitude is 3/4. The six-phase L1 bound exceeds 1.
    assert_eq!(rates.clearance, Clearance::Unresolved);
}

#[test]
fn one_mode_above_lid_has_exact_harmonics_dc_cancellation_and_powers() {
    let mut values = REST;
    values[0].height[0] = 1.0 / 8.0;
    values[0].poloidal[0][0] = 1.0;
    let rates = GraphRates::new(parameters(1.0, 1.0), VerticalOrder::STARTING, &values);
    let full = rates.full().unwrap();
    assert_eq!(rates.clearance, Clearance::Proved);

    // At +n the normalized real phase amplitudes 129/128, sqrt(2)/4, 3/128
    // contribute half their ordinary cosine amplitudes.
    let first = [[Q::ZERO, Q::ZERO], [q(129, 256), Q::ZERO]];
    let second = [[q(1, 4), Q::ZERO], [Q::ZERO, Q::ZERO]];
    let third = [[Q::ZERO, Q::ZERO], [q(3, 256), Q::ZERO]];
    for sign in [-1, 1] {
        assert_eq!(full.coefficient([sign, 0]), first);
        assert_eq!(full.coefficient([sign * 2, 0]), second);
        assert_eq!(full.coefficient([sign * 3, 0]), third);
    }
    let dc = [[q(1, 4), Q::ZERO], [Q::ZERO, Q::ZERO]];
    assert_eq!(rates.vertical.coefficient([0, 0]), dc);
    assert_eq!(rates.advection.coefficient([0, 0]), dc);
    assert!(!full.has_dc());

    // At 1/8 turn, r=9/8 and the normalized first and third cosines are ±1.
    let phase_value = (&first[1][0] - &third[1][0]) * BigInt::from(2);
    let direct = q(9, 8) * q(9, 8) - q(9, 4) * q(1, 8);
    assert_eq!(phase_value, q(63, 64));
    assert_eq!(phase_value, direct);

    for (power, analytic) in
        rates
            .mean_squares()
            .unwrap()
            .into_iter()
            .zip([q(1029, 8192), q(2057, 16384), q(5, 8192)])
    {
        assert_eq!(power.parts(), [analytic.clone(), Q::ZERO]);
        let word = (analytic * (BigInt::from(1) << spectrum::FRACTIONAL_BITS)).to_integer();
        assert_eq!(power.outward_words(), [word.clone(), word]);
    }
}

#[test]
fn opposite_transverse_signs_move_the_first_variation_between_waves() {
    let mut values = REST;
    values[0].poloidal[1][0] = 1.0;
    values[1].height[1] = 0.125;
    for (transverse, wave, amplitude) in [(0.5, [1, -2], q(1, 8)), (-0.5, [1, 2], q(-1, 8))] {
        values[0].transverse[0][1] = transverse;
        let rates = GraphRates::new(parameters(1.0, 1.0), VerticalOrder::STARTING, &values);
        assert!(rates.full().is_ok());
        assert_eq!(
            rates.first_variation.coefficient(wave),
            [[Q::ZERO, amplitude], [Q::ZERO, Q::ZERO]]
        );
        assert_eq!(
            rates.first_variation.coefficient([1, -wave[1]]),
            [[Q::ZERO, Q::ZERO], [Q::ZERO, Q::ZERO]]
        );
        assert_eq!(
            rates.first_variation.mean_square(outside_catalogue).parts(),
            [if transverse > 0.0 { q(1, 32) } else { Q::ZERO }, Q::ZERO]
        );
    }
}

fn approximate(value: &Q) -> f64 {
    let leading = |n: &BigInt| {
        let shift = n.bits().saturating_sub(53);
        (
            u64::try_from(n.magnitude() >> shift).unwrap() as f64,
            shift as i32,
        )
    };
    let (a, a_shift) = leading(value.numer());
    let (b, b_shift) = leading(value.denom());
    let magnitude = a / b * 2.0_f64.powi(a_shift - b_shift);
    if value.numer().sign() == Sign::Minus {
        -magnitude
    } else {
        magnitude
    }
}

fn close(actual: f64, expected: f64, tolerance: f64) {
    assert!(
        (actual - expected).abs() <= tolerance,
        "{actual:e} vs {expected:e}"
    );
}

fn phase(n: Wave, turns: [f64; 2]) -> [f64; 2] {
    let (sine, cosine) =
        (TAU * (f64::from(n[0]) * turns[0] + f64::from(n[1]) * turns[1])).sin_cos();
    [cosine, sine]
}

fn spectrum_value(spectrum: &Spectrum, turns: [f64; 2]) -> f64 {
    // The 4/3 fixture has at most six wave factors from the catalogue.
    (-6..=6)
        .flat_map(|x| (-12..=12).map(move |y| [x, y]))
        .map(|wave| {
            let [a, b] = spectrum
                .coefficient(wave)
                .map(|part| part.each_ref().map(approximate));
            let [cosine, sine] = phase(wave, turns);
            (a[0] + SQRT_2 * b[0]) * cosine - (a[1] + SQRT_2 * b[1]) * sine
        })
        .sum()
}

fn pointwise(values: &Coefficients, h: f64, k0: f64, turns: [f64; 2]) -> [f64; 3] {
    let phases = WAVES.map(|n| phase(n, turns).map(|value| value * SQRT_2));
    let wave_vectors = WAVES.map(|n| n.map(|axis| k0 * f64::from(axis)));
    let dot = |[x, y]: [f64; 2], [u, v]: [f64; 2]| x * u + y * v;
    let turn = |[cosine, sine]: [f64; 2]| [sine, -cosine];
    let height: f64 = values
        .iter()
        .zip(phases)
        .map(|(mode, phase)| dot(mode.height, phase))
        .sum();
    let slope = from_fn(|axis| {
        values
            .iter()
            .zip(phases)
            .zip(wave_vectors)
            .map(|((mode, phase), k)| k[axis] * dot(turn(mode.height), phase))
            .sum()
    });
    let velocity = |r: f64| {
        // Explicit low-order shape formulas and derivatives for the 4/3 fixture.
        let p2 = r * r * (r - 1.0) * (r - 1.0);
        let d2 = r * (r - 1.0) * (2.0 * r - 1.0);
        let beta = [r * r, r * r * (r - 1.0), 0.5 * p2, (r - 0.5) * p2];
        let dz = [2.0 * r, r * (3.0 * r - 2.0), d2, p2 + (2.0 * r - 1.0) * d2];
        let chi = [r, r * (r - 1.0), r * (r - 1.0) * (2.0 * r - 1.0)];
        let mut vertical = 0.0;
        let mut vertical_slope = 0.0;
        let mut horizontal = [0.0, 0.0];
        for ((mode, phase), [kx, ky]) in values.iter().zip(phases).zip(wave_vectors) {
            let mut longitudinal = 0.0;
            let mut transverse = 0.0;
            for i in 0..beta.len() {
                vertical += beta[i] * dot(mode.poloidal[i], phase);
                vertical_slope += dz[i] * dot(mode.poloidal[i], phase) / h;
                longitudinal +=
                    dz[i] * dot(turn(mode.poloidal[i]), phase) / (h * (kx * kx + ky * ky));
            }
            for (coefficient, weight) in mode.transverse.iter().zip(chi) {
                transverse += weight * dot(*coefficient, phase);
            }
            horizontal[0] += kx * longitudinal - ky * transverse;
            horizontal[1] += ky * longitudinal + kx * transverse;
        }
        (vertical, vertical_slope, horizontal)
    };
    let (w, _, u) = velocity(1.0 + height / h);
    let (w_flat, w_z_flat, u_flat) = velocity(1.0);
    [
        w - dot(u, slope),
        w_flat,
        height * w_z_flat - dot(u_flat, slope),
    ]
}

fn periodic_powers(values: &Coefficients, h: f64, k0: f64) -> [f64; 3] {
    // 32 nodes per axis integrate all squared rates in the 4/3 fixture.
    const N: u32 = 32;
    let point = |i, j| [f64::from(i) / f64::from(N), f64::from(j) / f64::from(N)];
    let mut projection = [[0.0; 2]; MODES];
    let mut samples = Vec::new();
    for i in 0..N {
        for j in 0..N {
            let turns = point(i, j);
            let [full, flat, first] = pointwise(values, h, k0, turns);
            let basis = WAVES.map(|n| phase(n, turns).map(|value| value * SQRT_2));
            for (coefficients, phases) in projection.iter_mut().zip(basis) {
                for (coefficient, value) in coefficients.iter_mut().zip(phases) {
                    *coefficient += full * value / f64::from(N * N);
                }
            }
            samples.push(([full, flat, first], basis));
        }
    }
    let mut powers = [0.0, 0.0, 0.0];
    for ([full, flat, first], basis) in samples {
        let in_catalogue: f64 = projection
            .iter()
            .flatten()
            .zip(basis.into_iter().flatten())
            .map(|(coefficient, value)| coefficient * value)
            .sum();
        for (power, rate) in
            powers
                .iter_mut()
                .zip([full - flat, full - in_catalogue, full - flat - first])
        {
            *power += rate * rate / f64::from(N * N);
        }
    }
    powers
}

#[test]
fn both_methods_use_actual_multimode_endpoint_at_nonunit_depth_and_wave_scale() {
    let (h, k0) = (1.375, 1.625);
    let parameters = parameters(h, k0);
    let order = VerticalOrder::new(4, 3).unwrap();
    let op = Operator::new(parameters, order).unwrap();
    let loads = [
        Traction {
            normal: [1.25, 0.75],
            shear: [[0.5, -1.25], [2.0, 0.5]],
        },
        Traction {
            normal: [-0.75, 1.0],
            shear: [[1.0, 0.75], [-0.75, 0.25]],
        },
        Traction {
            normal: [0.5, -1.0],
            shear: [[0.25, -0.5], [-0.5, 1.0]],
        },
    ];
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut state = op.rest(0.125).unwrap();
        let mut budget = Budget::new(WORK);
        let load = op
            .traction_cell(state.time(), DURATION, [Traction::ZERO; MODES], loads)
            .unwrap();
        state
            .prepare(&load, method, Limits::default(), &mut budget)
            .unwrap()
            .commit();
        let load = op
            .traction_cell(state.time(), DURATION, loads, loads)
            .unwrap();
        let receipt = state
            .prepare(&load, method, Limits::default(), &mut budget)
            .unwrap()
            .commit();
        let values = receipt.stages().last().unwrap();
        assert_ne!(values, receipt.source());
        assert!(
            values
                .iter()
                .all(|mode| mode.height.iter().all(|&height| height != 0.0))
        );
        assert!(
            values
                .iter()
                .all(|mode| mode.transverse.iter().flatten().any(|&u| u != 0.0))
        );
        let rates = GraphRates::new(parameters, order, values);
        let full = rates.full().unwrap();
        for turns in [[0.079, 0.27], [0.23, 0.98], [0.67, 0.31], [0.81, 0.55]] {
            let reference = pointwise(values, h, k0, turns);
            for (spectrum, value) in [&full, &rates.flat, &rates.first_variation]
                .into_iter()
                .zip(reference)
            {
                close(spectrum_value(spectrum, turns), value, 2e-14);
            }
        }
        let endpoint = GraphEndpoint::measure(&receipt).unwrap();
        assert_eq!(endpoint.time, 0.25_f64.to_bits());
        assert_eq!(endpoint.clearance, Clearance::Proved);
        for ([lower, upper], expected) in endpoint
            .powers
            .into_iter()
            .zip(periodic_powers(values, h, k0))
        {
            assert!(lower > BigInt::ZERO && upper == &lower + 1);
            let value = approximate(&Q::new(lower, BigInt::from(1) << spectrum::FRACTIONAL_BITS));
            close(value, expected, 1e-10 * expected.abs() + 1e-24);
        }
    }
}

#[test]
fn maximum_vertical_order_keeps_the_tenth_harmonic() {
    let mut values = REST;
    for (mode, index) in values.iter_mut().zip(1..=MODES) {
        let a = index as f64 / 32.0;
        mode.height = [a, -a / 2.0];
        mode.poloidal = from_fn(|i| [a / (i + 1) as f64, -a]);
        mode.transverse = from_fn(|i| [a, a / (i + 1) as f64]);
    }
    let order = VerticalOrder::new(MAX_VERTICAL, MAX_VERTICAL).unwrap();
    let rates = GraphRates::new(parameters(1.25, 0.875), order, &values);
    let full = rates.full().unwrap();
    assert_ne!(
        full.coefficient([10, 0]),
        [[Q::ZERO, Q::ZERO], [Q::ZERO, Q::ZERO]]
    );
    assert_eq!(
        full.mean_square(|[x, y]| x.abs() > 10 || y.abs() > 20)
            .parts(),
        [Q::ZERO, Q::ZERO]
    );
}

#[test]
fn report_is_opt_in_and_same_order_arms_are_mask_independent() {
    let options = |args: &[&str]| parse(args.iter().map(OsString::from)).unwrap().unwrap();
    let plain = run(options(&["--vertical", "hold"])).unwrap();
    assert!(plain.moving_graph_kinematics.is_none());
    let extended = run(options(&[
        "--vertical",
        "hold",
        "--moving-graph-kinematics",
    ]))
    .unwrap();
    let with_scan = run(options(&[
        "--vertical",
        "hold",
        "--moving-graph-kinematics",
        "--handoff-scan",
        "--mask-before",
        "0",
        "--mask-after",
        "5",
    ]))
    .unwrap();
    assert_eq!(
        extended.moving_graph_kinematics,
        with_scan.moving_graph_kinematics
    );
    let mut base = Vec::new();
    plain.write(&mut base).unwrap();
    let mut output = Vec::new();
    extended.write(&mut output).unwrap();
    assert!(output.starts_with(&base));
    let suffix = std::str::from_utf8(&output[base.len()..]).unwrap();
    assert!(suffix.starts_with("\nMatched moving-graph kinematics\n"));
    assert!(suffix.contains("boundary,handoff_time_s,endpoint_time_s,arm,bed_clearance,"));
    let report = extended.moving_graph_kinematics.unwrap();
    assert_eq!(report.rows.len(), CELLS - 1);
    for (boundary, row) in (1..CELLS).zip(report.rows) {
        assert_eq!(row.boundary, boundary);
        assert_eq!(row.arms[0], row.arms[1]);
        let [candidate, control] = row.arms;
        for (arm, endpoint) in ARMS.into_iter().zip([candidate, control]) {
            assert_eq!(endpoint.time, boundary_time(boundary + 1).to_bits());
            assert_eq!(endpoint.clearance, Clearance::Proved);
            assert!(
                endpoint
                    .powers
                    .iter()
                    .all(|[lower, _]| *lower > BigInt::ZERO)
            );
            assert!(suffix.contains(&format!(
                "{boundary},{},{},{arm},proved,",
                boundary_time(boundary),
                boundary_time(boundary + 1)
            )));
        }
    }
}
