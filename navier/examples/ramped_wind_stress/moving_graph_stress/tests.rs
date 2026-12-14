use super::*;
use crate::handoff_scan::MatchedTrials;
use crate::{DURATION, JOIN_CELL, WORK, parse, run};
use navier::free_surface::response::{
    Budget, Limits, MAX_VERTICAL, MODES, ModeCoefficients, Operator, Traction,
};
use std::{
    f64::consts::{SQRT_2, TAU},
    ffi::OsString,
};

const REST: Coefficients = [ModeCoefficients::ZERO; MODES];
const UNLOADED: Loads = [Traction::ZERO; MODES];
const ZERO_COEFFICIENT: [[Q; 2]; 2] = [[Q::ZERO, Q::ZERO], [Q::ZERO, Q::ZERO]];

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn fixture(
    values: &Coefficients,
    parameters: [f64; 6],
    order: VerticalOrder,
    loads: &Loads,
) -> StressFields {
    StressFields::new(
        Parameters::new(parameters).unwrap(),
        order,
        values,
        &stored_poloidal(&REST, order),
        loads,
    )
}

#[test]
fn flat_graph_preserves_the_nonzero_stored_stress_residual() {
    let order = VerticalOrder::STARTING;
    let mut values = REST;
    values[0].poloidal[0] = [0.5, -0.25];
    values[0].transverse[0] = [0.5, 0.25];
    let mut loads = UNLOADED;
    loads[0] = Traction {
        normal: [0.25, -0.125],
        shear: [[0.0, 0.0], [0.03125, 0.0]],
    };
    let fields = fixture(&values, [1.0, 1.0, 0.125, 1.0, 0.125, 1.0], order, &loads);
    for (field, expected) in [
        (&fields.flat.normal, [q(1, 16), q(1, 32)]),
        (&fields.flat.tangent[0], [q(-1, 64), q(1, 64)]),
        (&fields.flat.tangent[1], [q(-3, 64), q(3, 32)]),
    ] {
        assert_eq!(field.coefficient([1, 0]), [[Q::ZERO, Q::ZERO], expected]);
    }
    let [flat_r, full_r, diff_r, flat_t, full_t, diff_t] = fields.rms_bounds();
    assert!(flat_r[0] > BigInt::ZERO && flat_t[0] > BigInt::ZERO);
    assert_eq!(flat_r, full_r);
    assert_eq!(flat_t, full_t);
    assert_eq!(diff_r, [BigInt::ZERO, BigInt::ZERO]);
    assert_eq!(diff_t, diff_r);
    assert_eq!(fields.remainder_upper, diff_r);
}

#[test]
fn the_same_endpoint_with_a_distinct_rate_changes_pressure_and_its_graph_dc() {
    let order = VerticalOrder::STARTING;
    let parameters = Parameters::new([2.0, 3.0, 0.5, 1.25, 0.25, 2.0]).unwrap();
    let mut values = REST;
    values[0].height[0] = 0.125;
    let mut rate = REST;
    rate[0].poloidal[0][0] = 1.0;
    let [quiet, changing] = [&REST, &rate].map(|rate| {
        StressFields::new(
            parameters,
            order,
            &values,
            &stored_poloidal(rate, order),
            &UNLOADED,
        )
    });
    let pressure_signal = changing.proxy.normal.subtract(quiet.proxy.normal);
    // The pressure contribution to the stress rises by (3/4)(1 + eta/2) phi.
    assert_eq!(
        pressure_signal.coefficient([1, 0]),
        [[Q::ZERO, Q::ZERO], [q(3, 8), Q::ZERO]]
    );
    assert_eq!(
        pressure_signal.coefficient([0, 0]),
        [[q(3, 64), Q::ZERO], [Q::ZERO, Q::ZERO]]
    );
    assert_eq!(
        pressure_signal.coefficient([2, 0]),
        [[q(3, 128), Q::ZERO], [Q::ZERO, Q::ZERO]]
    );
    assert_eq!(
        changing
            .flat
            .normal
            .subtract(quiet.flat.normal)
            .coefficient([0, 0]),
        ZERO_COEFFICIENT,
    );
    assert_eq!(changing.remainder_upper, quiet.remainder_upper);
}

#[test]
fn fixed_cartesian_shear_creates_signed_normal_and_transverse_rotation_dc() {
    let mut values = REST;
    values[0].height[0] = 0.25;
    let order = VerticalOrder::STARTING;
    let parameters = [2.0, 1.5, 0.5, 1.25, 0.5, 0.75];
    let mut loads = UNLOADED;
    loads[0].shear = [[0.0, 0.5], [0.0, -0.25]];
    let still = fixture(&values, parameters, order, &UNLOADED);
    let loaded = fixture(&values, parameters, order, &loads);
    let [normal, vertical_tangent] = [
        loaded.proxy.normal.subtract(still.proxy.normal),
        loaded.proxy.tangent[2]
            .clone()
            .subtract(still.proxy.tangent[2].clone()),
    ];
    let slope = q(3, 16);
    // Mean powers of the normalized sine are 1, 3/2, and 5/2.
    let moment = Q::ONE - q(3, 4) * slope.pow(2) + q(15, 16) * slope.pow(4);
    for (projection, shear) in [(normal, q(1, 2)), (vertical_tangent, q(-1, 4))] {
        assert_eq!(
            projection.coefficient([0, 0]),
            [[-&slope * shear * &moment, Q::ZERO], [Q::ZERO, Q::ZERO]],
        );
    }
}

#[test]
fn maximum_order_keeps_the_generated_sixteenth_harmonic_in_the_tangent() {
    let order = VerticalOrder::new(MAX_VERTICAL, MAX_VERTICAL).unwrap();
    let mut values = REST;
    values[0].height = [0.125, -0.0625];
    values[0].poloidal[MAX_VERTICAL - 1] = [0.25, 0.5];
    let fields = fixture(
        &values,
        [1.125, 3.0, 0.25, 1.5, 0.125, 0.875],
        order,
        &UNLOADED,
    );
    assert_ne!(
        fields.proxy.tangent[1].coefficient([16, 0]),
        ZERO_COEFFICIENT
    );
    assert!(
        fields.proxy.tangent[1]
            .mean_square(|[x, _]| x.abs() >= 16)
            .rms_words()[1]
            > BigInt::ZERO
    );
    assert_eq!(
        fields.proxy.tangent[1]
            .mean_square(|[x, _]| x.abs() > 16)
            .rms_words(),
        [BigInt::ZERO, BigInt::ZERO]
    );
}

fn product<const N: usize>(a: [f64; N], b: [f64; N]) -> f64 {
    a.into_iter().zip(b).map(|(a, b)| a * b).sum()
}

fn phase(k: [i32; 2], [x, y]: [f64; 2]) -> [f64; 2] {
    let (sin, cos) = (TAU * (f64::from(k[0]) * x + f64::from(k[1]) * y)).sin_cos();
    [SQRT_2 * cos, SQRT_2 * sin]
}

// The quadrature evaluates explicit 4/3 shapes, including their continuation
// above the lid.
fn shape_derivative(coefficients: &[f64], r: f64, derivative: usize) -> f64 {
    (derivative..coefficients.len())
        .rev()
        .fold(0.0, |v, power| {
            let factor = (0..derivative).fold(1.0, |f, j| f * (power - j) as f64);
            v * r + factor * coefficients[power]
        })
}

fn gradient_and_pressure(
    values: &Coefficients,
    rates: &Coefficients,
    [h, rho, mu, _, _, k0]: [f64; 6],
    phases: [[f64; 2]; MODES],
    r: f64,
) -> ([[f64; 3]; 3], f64) {
    const BETA: [[f64; 6]; 4] = [
        [0.0, 0.0, 1.0, 0.0, 0.0, 0.0],
        [0.0, 0.0, -1.0, 1.0, 0.0, 0.0],
        [0.0, 0.0, 0.5, -1.0, 0.5, 0.0],
        [0.0, 0.0, -0.5, 2.0, -2.5, 1.0],
    ];
    const CHI: [[f64; 4]; 3] = [
        [0.0, 1.0, 0.0, 0.0],
        [0.0, -1.0, 1.0, 0.0],
        [0.0, 1.0, -3.0, 2.0],
    ];
    let mut gradient = [[0.0; 3]; 3];
    let mut pressure = 0.0;
    for mode in 0..MODES {
        let k = WAVES[mode].map(|n| f64::from(n) * k0);
        let kp = [-k[1], k[0]];
        let k2 = product(k, k);
        let p = phases[mode];
        let pd = [-p[1], p[0]];
        let mode_jet = |phase, derivative: usize| {
            BETA.iter()
                .zip(values[mode].poloidal)
                .map(|(shape, word)| shape_derivative(shape, r, derivative) * product(word, phase))
                .sum::<f64>()
        };
        let transverse_jet = |phase, derivative: usize| {
            CHI.iter()
                .zip(values[mode].transverse)
                .map(|(shape, word)| shape_derivative(shape, r, derivative) * product(word, phase))
                .sum::<f64>()
        };
        let wr = mode_jet(p, 1);
        for i in 0..2 {
            for j in 0..2 {
                gradient[i][j] +=
                    -k[i] * k[j] * wr / (h * k2) + kp[i] * k[j] * transverse_jet(pd, 0);
            }
            gradient[i][2] +=
                k[i] * mode_jet(pd, 2) / (h * h * k2) + kp[i] * transverse_jet(p, 1) / h;
            gradient[2][i] += k[i] * mode_jet(pd, 0);
        }
        gradient[2][2] += wr / h;
        let wtr: f64 = BETA
            .iter()
            .zip(rates[mode].poloidal)
            .map(|(shape, word)| shape_derivative(shape, r, 1) * product(word, p))
            .sum();
        pressure += (mu * (mode_jet(p, 3) / (h * h) - k2 * wr) - rho * wtr) / (h * k2);
    }
    (gradient, pressure)
}

fn pointwise(
    values: &Coefficients,
    rates: &Coefficients,
    parameters: [f64; 6],
    loads: &Loads,
    turns: [f64; 2],
) -> [(f64, [f64; 3]); 2] {
    let [h, rho, mu, g, gamma, k0] = parameters;
    let phases = WAVES.map(|k| phase(k, turns));
    let mut eta = 0.0;
    let mut slope = [0.0; 2];
    let mut hessian = [[0.0; 2]; 2];
    let mut tau = [0.0; 3];
    for mode in 0..MODES {
        let [cos, sin] = phases[mode];
        let k = WAVES[mode].map(|n| f64::from(n) * k0);
        let height = product(values[mode].height, phases[mode]);
        eta += height;
        for i in 0..2 {
            slope[i] += k[i] * product(values[mode].height, [-sin, cos]);
            for j in 0..2 {
                hessian[i][j] -= k[i] * k[j] * height;
            }
            tau[i] += product(loads[mode].shear[i], phases[mode]);
        }
        tau[2] += product(loads[mode].normal, phases[mode]);
    }
    let d = 1.0 + product(slope, slope);
    let n = [-slope[0], -slope[1], 1.0].map(|x| x / d.sqrt());
    let nh = [n[0], n[1]];
    let lap = hessian[0][0] + hessian[1][1];
    let curvature = (lap - product(nh, hessian.map(|row| product(row, nh)))) / d.sqrt();
    [(1.0, [0.0, 0.0, 1.0], lap), (1.0 + eta / h, n, curvature)].map(|(r, normal, curvature)| {
        let (gradient, pressure) = gradient_and_pressure(values, rates, parameters, phases, r);
        let residual: [f64; 3] = from_fn(|i| {
            let row: [f64; 3] = from_fn(|j| mu * (gradient[i][j] + gradient[j][i]));
            product(row, normal) - tau[i]
        });
        let tangent = [(1, 2), (2, 0), (0, 1)]
            .map(|(i, j)| normal[i] * residual[j] - normal[j] * residual[i]);
        (
            product(normal, residual) - pressure + rho * g * eta - gamma * curvature,
            tangent,
        )
    })
}

fn periodic_rms(
    values: &Coefficients,
    rates: &Coefficients,
    parameters: [f64; 6],
    loads: &Loads,
) -> [f64; 6] {
    const N: u32 = 64;
    let mut powers = [0.0; 6];
    for i in 0..N {
        for j in 0..N {
            let turns = [i, j].map(|index| f64::from(index) / f64::from(N));
            let [(rf, tf), (rg, tg)] = pointwise(values, rates, parameters, loads, turns);
            let d: [f64; 3] = from_fn(|i| tg[i] - tf[i]);
            for (power, sample) in powers.iter_mut().zip([
                rf * rf,
                rg * rg,
                (rg - rf).powi(2),
                product(tf, tf),
                product(tg, tg),
                product(d, d),
            ]) {
                *power += sample / f64::from(N * N);
            }
        }
    }
    powers.map(f64::sqrt)
}

fn words_pa(words: &RmsWords) -> [f64; 2] {
    words
        .each_ref()
        .map(|n| n.to_string().parse::<f64>().unwrap() * 2.0_f64.powi(-(FRACTIONAL_BITS as i32)))
}

fn check_quadrature(bounds: &[RmsWords; 6], expected: [f64; 6]) {
    for (i, (bounds, expected)) in bounds.iter().zip(expected).enumerate() {
        let [lower, upper] = words_pa(bounds);
        let t = 1e-12 * (1.0 + expected);
        assert!(
            lower - t <= expected && expected <= upper + t,
            "{i}: {expected:e} outside [{lower:e}, {upper:e}]"
        );
    }
}

#[test]
fn large_squared_slope_still_encloses_the_true_curvature_and_hydrostatic_head() {
    let mut values = REST;
    values[1].height = [0.25, 0.0];
    let parameters = [2.0, 3.0, 0.125, 1.5, 0.5, 8.0];
    let fields = fixture(&values, parameters, VerticalOrder::STARTING, &UNLOADED);
    assert_eq!(fields.clearance, Clearance::Proved);
    assert_eq!(
        slope_square_cap(&height_phases(&values), &q(8, 1)),
        q(32, 1)
    );
    let bounds = fields.rms_bounds();
    let expected = periodic_rms(&values, &REST, parameters, &UNLOADED);
    check_quadrature(&bounds, expected);
    assert!((expected[0] - 33.125).abs() < 1e-12);
    assert!(expected[1] < expected[0] / 2.0 && expected[2] > expected[0] / 2.0);
    assert_eq!(bounds[1][0], BigInt::ZERO);
    assert_eq!(bounds[2][0], BigInt::ZERO);
    assert!(words_pa(&bounds[2])[1] > expected[0] * 100.0);
    assert_eq!(fields.remainder_upper[1], BigInt::ZERO);
    assert_eq!(
        fixture(
            &values,
            [0.25, 3.0, 0.125, 1.5, 0.5, 8.0],
            VerticalOrder::STARTING,
            &UNLOADED
        )
        .clearance,
        Clearance::Unresolved
    );
}

fn quadrature_rates(receipt: &Receipt<'_>) -> Coefficients {
    let [y0, y1, yend] = [receipt.source(), &receipt.stages()[0], receipt.endpoint()];
    let duration = receipt.duration();
    let mut rates = REST;
    for (mode, rate) in rates.iter_mut().enumerate() {
        for (basis, phases) in rate.poloidal.iter_mut().enumerate() {
            for (phase, value) in phases.iter_mut().enumerate() {
                let [a, b, c] = [y0, y1, yend].map(|vertex| vertex[mode].poloidal[basis][phase]);
                // Endpoint derivative of the Lagrange interpolant in divided differences.
                *value = match receipt.method() {
                    Method::BackwardEuler => (c - a) / duration,
                    Method::RadauIIA => (2.0 * (a - b) + 2.5 * (c - b)) / duration,
                };
            }
        }
    }
    rates
}

#[test]
fn committed_be_and_radau_use_the_original_clock_and_match_direct_full_stress() {
    let parameters = [1.375, 2.25, 0.3125, 1.125, 0.3125, 1.625];
    let op = Operator::new(
        Parameters::new(parameters).unwrap(),
        VerticalOrder::new(4, 3).unwrap(),
    )
    .unwrap();
    let loads = [
        Traction {
            normal: [0.125, -0.03125],
            shear: [[0.0625, -0.125], [0.25, 0.0625]],
        },
        Traction {
            normal: [-0.09375, 0.125],
            shear: [[0.125, 0.0625], [-0.09375, 0.03125]],
        },
        Traction {
            normal: [0.0625, -0.125],
            shear: [[0.03125, -0.0625], [-0.0625, 0.125]],
        },
    ];
    let duration = DURATION + 2.0_f64.powi(-34);
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let mut state = op.rest(1_048_576.0).unwrap();
        let mut budget = Budget::new(WORK);
        let start_load = op
            .traction_cell(state.time(), DURATION, UNLOADED, loads)
            .unwrap();
        state
            .prepare(&start_load, method, Limits::default(), &mut budget)
            .unwrap()
            .commit();
        let end_load = op
            .traction_cell(state.time(), duration, loads, loads)
            .unwrap();
        let receipt = state
            .prepare(&end_load, method, Limits::default(), &mut budget)
            .unwrap()
            .commit();
        let rounded_duration = receipt.stage_times()[method.stages() - 1] - receipt.start();
        assert_ne!(rounded_duration.to_bits(), receipt.duration().to_bits());

        let [y0, y1, yend] = [receipt.source(), &receipt.stages()[0], receipt.endpoint()];
        // At r=1, only the first two shape slopes contribute, with weights 2 and 1.
        let [ar, br, cr] = [y0, y1, yend].map(|vertex| {
            word_ratio(vertex[0].poloidal[0][0].to_bits()) * BigInt::from(2)
                + word_ratio(vertex[0].poloidal[1][0].to_bits())
        });
        let numerator = match method {
            Method::BackwardEuler => cr - ar,
            Method::RadauIIA => q(2, 1) * (ar - &br) + q(5, 2) * (cr - br),
        };
        let wr_at_lid: Q = EndLeftRate::new(&receipt)
            .poloidal()
            .into_iter()
            .enumerate()
            .map(|(power, column)| &column[0][0] * BigInt::from(power))
            .sum();
        assert_eq!(wr_at_lid, &numerator / word_ratio(duration.to_bits()));
        assert_ne!(
            wr_at_lid,
            numerator / word_ratio(rounded_duration.to_bits())
        );

        let endpoint = StressEndpoint::measure(&receipt);
        assert_eq!(endpoint.duration, duration.to_bits());
        assert_eq!(endpoint.time, state.time().to_bits());
        assert_eq!(endpoint.method, method);
        assert_eq!(endpoint.clearance, Clearance::Proved);
        let expected = periodic_rms(
            receipt.endpoint(),
            &quadrature_rates(&receipt),
            parameters,
            &loads,
        );
        check_quadrature(&endpoint.rms, expected);
        for (bounds, expected) in endpoint.rms.iter().zip(expected) {
            let [lower, upper] = words_pa(bounds);
            assert!(expected > 1e-6 && upper - lower < 1e-5 * expected);
        }
    }
}

#[test]
fn both_committed_coarsening_arms_match_the_direct_periodic_quadrature() {
    let parameters = Parameters::new([1.0, 1.0, 0.125, 1.0, 0.125, 1.0]).unwrap();
    let fine = Operator::new(parameters, VerticalOrder::new(4, 3).unwrap()).unwrap();
    let coarse = Operator::new(parameters, VerticalOrder::STARTING).unwrap();
    let boundary = JOIN_CELL;
    let trials = MatchedTrials::new(&fine, &coarse, boundary, None).unwrap();
    let options = parse(["--vertical", "coarsen", "--moving-graph-stress"].map(OsString::from))
        .unwrap()
        .unwrap();
    let report = run(options).unwrap().moving_graph_stress.unwrap();
    let row = &report.rows[boundary - 1];
    assert_eq!(row.boundary, boundary);
    let [candidate, control] = &row.arms;
    for (component, full, correction) in [("normal", 1, 2), ("tangent", 4, 5)] {
        assert!(
            candidate.rms[correction][1] < control.rms[correction][0],
            "{component} graph correction is smaller after coarsening"
        );
        assert!(
            candidate.rms[full][0] > control.rms[full][1],
            "{component} full graph residual is larger after coarsening"
        );
    }
    for (receipt, endpoint) in trials.successors().into_iter().zip(&row.arms) {
        assert!(
            receipt
                .endpoint()
                .iter()
                .all(|mode| mode.height != [0.0; 2])
        );
        check_quadrature(
            &endpoint.rms,
            periodic_rms(
                receipt.endpoint(),
                &quadrature_rates(receipt),
                parameters.values(),
                receipt.end_load(),
            ),
        );
    }
}

#[test]
fn report_is_opt_in_and_uses_all_matched_handoffs_independently_of_masks() {
    let options = |args: &[&str]| parse(args.iter().map(OsString::from)).unwrap().unwrap();
    let render = |report: &crate::Report| {
        let mut output = Vec::new();
        report.write(&mut output).unwrap();
        String::from_utf8(output).unwrap()
    };
    let plain = run(options(&[
        "--vertical",
        "hold",
        "--moving-graph-kinematics",
    ]))
    .unwrap();
    assert!(plain.moving_graph_stress.is_none());
    let extended = run(options(&[
        "--vertical",
        "hold",
        "--moving-graph-kinematics",
        "--moving-graph-stress",
    ]))
    .unwrap();
    let narrow_masks = run(options(&[
        "--vertical",
        "hold",
        "--moving-graph-stress",
        "--handoff-scan",
        "--mask-before",
        "2",
        "--mask-after",
        "0",
    ]))
    .unwrap();
    let old = render(&plain);
    let new = render(&extended);
    assert!(new.starts_with(&old));
    let suffix = &new[old.len()..];
    assert!(suffix.starts_with("\nMatched moving-graph stress\n"));
    let csv: Vec<_> = suffix
        .lines()
        .filter(|line| {
            line.starts_with("boundary,") || line.starts_with(|c: char| c.is_ascii_digit())
        })
        .collect();
    assert_eq!(csv.len(), 1 + 2 * (CELLS - 1));
    let mut columns = vec![
        "boundary",
        "handoff_time_s",
        "endpoint_time_s",
        "duration_s",
        "method",
        "arm",
        "bed_clearance",
    ]
    .into_iter()
    .map(str::to_owned)
    .collect::<Vec<_>>();
    columns.extend(
        METRICS.into_iter().flat_map(|metric| {
            ["lower", "upper"].map(|edge| format!("{metric}_rms_{edge}_q96_Pa"))
        }),
    );
    columns.extend([
        "normal_remainder_upper_q96_Pa".into(),
        "tangent_remainder_upper_q96_Pa".into(),
    ]);
    assert_eq!(csv[0], columns.join(","));
    assert_eq!(
        extended.moving_graph_stress,
        narrow_masks.moving_graph_stress
    );
    let report = extended.moving_graph_stress.unwrap();
    for (boundary, row) in (1..CELLS).zip(report.rows) {
        assert_eq!(row.boundary, boundary);
        assert_eq!(row.arms[0], row.arms[1]);
        for (offset, (arm, endpoint)) in ARMS.into_iter().zip(row.arms).enumerate() {
            assert_eq!(endpoint.time, boundary_time(boundary + 1).to_bits());
            assert_eq!(endpoint.clearance, Clearance::Proved);
            let record = csv[2 * boundary - 1 + offset];
            assert!(record.starts_with(&format!(
                "{boundary},{},{},{DURATION},radau-iia,{arm},proved,",
                boundary_time(boundary),
                boundary_time(boundary + 1)
            )));
            assert_eq!(record.split(',').count(), columns.len());
        }
    }
    for vertical in ["refine", "coarsen"] {
        let tested = run(options(&["--vertical", vertical, "--moving-graph-stress"])).unwrap();
        let report = tested.moving_graph_stress.unwrap();
        assert_eq!(report.rows.len(), CELLS - 1);
        for row in report.rows {
            assert_ne!(row.arms[0].rms, row.arms[1].rms);
        }
    }
}
