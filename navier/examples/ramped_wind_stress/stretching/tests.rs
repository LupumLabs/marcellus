use super::*;
use crate::{DURATION, Options, Vertical, decimal, parse, run};
use navier::free_surface::{
    phase::TurnCoordinate,
    response::{
        Budget, Coefficients, Limits, Loads, ModeCoefficients, Operator, Parameters, Receipt,
        Traction, VORTICITY_WORK_BOUND, VorticityDepth,
    },
};
use std::{f64::consts::SQRT_2, ffi::OsString};

const ZERO_LOAD: Loads = [Traction::ZERO; MODES];

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn operator(h: f64, k0: f64, order: VerticalOrder) -> Operator {
    let parameters = Parameters::new([h, 1.0, 0.125, 1.0, 0.25, k0]).unwrap();
    Operator::new(parameters, order).unwrap()
}

fn commit(
    operator: &Operator,
    source: Coefficients,
    method: Method,
    start: f64,
    duration: f64,
    end_load: Loads,
) -> Receipt<'_> {
    let mut state = operator.state(source, start).unwrap();
    let load = operator
        .traction_cell(start, duration, ZERO_LOAD, end_load)
        .unwrap();
    state
        .prepare(
            &load,
            method,
            Limits::default(),
            &mut Budget::new(crate::WORK),
        )
        .unwrap()
        .commit()
}

fn observe<'r, 'o>(receipt: &'r Receipt<'o>, r: f64, theta: f64) -> Vorticity<'r, 'o> {
    receipt
        .vorticity(
            VorticityDepth::new(r).unwrap(),
            CellLocalTime::new(theta).unwrap(),
            &mut Budget::new(VORTICITY_WORK_BOUND),
        )
        .unwrap()
}

// This grid integrates every product of three catalogue phases: the largest
// possible wave indices are 3 and 6, so neither axis aliases to its mean.
fn quarter_grid() -> impl Iterator<Item = ([TurnCoordinate; 2], [[i64; 2]; MODES])> {
    const PHASE: [[i64; 2]; 4] = [[1, 0], [0, 1], [-1, 0], [0, -1]];
    (0_u64..4).flat_map(|x| {
        (0_u64..8).map(move |y| {
            (
                [x << 62, y << 61].map(TurnCoordinate::from_word),
                [x, y, x + y].map(|quarter| PHASE[(quarter % 4) as usize]),
            )
        })
    })
}

#[test]
fn all_eight_normalized_triad_phase_products_agree_with_exact_quadrature() {
    let unit_phases = [[Q::ONE, Q::ZERO], [Q::ZERO, Q::ONE]];
    for a in 0..2 {
        for b in 0..2 {
            for c in 0..2 {
                let sum = quarter_grid()
                    .map(|(_, [p, q, r])| p[a] * q[b] * r[c])
                    .sum::<i64>();
                // The grid average is sum/32 times (sqrt(2))^3.
                assert_eq!(
                    triad_coefficient(&unit_phases[a], &unit_phases[b], &unit_phases[c]),
                    q(sum, 8),
                    "phases {a}, {b}, {c}"
                );
            }
        }
    }
}

#[test]
fn identical_signed_curl_at_mid_depth_has_opposite_stretching() {
    let operator = operator(1.0, 1.0, VerticalOrder::new(3, 1).unwrap());
    let receipts = [1.0, -1.0].map(|sign| {
        let mut source = [ModeCoefficients::ZERO; MODES];
        source[0].transverse[0][0] = 1.0;
        source[1].transverse[0][0] = 1.0;
        for (i, amplitude) in [-2.0, -12.0, -32.0].into_iter().enumerate() {
            source[2].poloidal[i][0] = sign * amplitude;
        }
        commit(
            &operator,
            source,
            Method::BackwardEuler,
            0.0,
            DURATION,
            ZERO_LOAD,
        )
    });
    let [plus, minus] = receipts
        .each_ref()
        .map(|receipt| observe(receipt, 0.5, 0.0));
    let shared_curl = curl_coefficients(&plus);
    // Equality of all signed modal coefficients implies equality on the whole plane.
    assert_eq!(shared_curl, curl_coefficients(&minus));
    assert_eq!(
        shared_curl
            .iter()
            .flatten()
            .flatten()
            .map(|v| v * v)
            .sum::<Q>(),
        q(37, 4)
    );
    // The third wave has W = W'' = 0 but W' = ±1 at r=1/2.
    assert_eq!(gradients(&plus)[2][2][2], [Q::ONE, Q::ZERO]);
    assert_eq!(gradients(&minus)[2][2][2], [-Q::ONE, Q::ZERO]);
    assert_eq!(mean_coefficient(&plus), q(-18, 5));
    assert_eq!(mean_coefficient(&minus), q(18, 5));
    let equal_curl_readings = [&plus, &minus];
    let row = StretchingRow::compare(1, equal_curl_readings);
    let mut output = Vec::new();
    row.write(&mut output).unwrap();
    assert_eq!(
        String::from_utf8(output).unwrap(),
        "1,0.0625,0.125,-18/5,18/5,-36/5,negative,positive,negative\n"
    );
}

#[test]
fn transverse_triad_changes_sign_and_needs_each_wave() {
    let operator = operator(1.0, 1.0, VerticalOrder::new(2, 2).unwrap());
    let mut source = [ModeCoefficients::ZERO; MODES];
    source[0].transverse[0][0] = 1.0;
    source[1].transverse[0][0] = 1.0;
    source[2].transverse[1][1] = 1.0;
    let mean = |source| {
        let receipt = commit(
            &operator,
            source,
            Method::RadauIIA,
            0.0,
            DURATION,
            ZERO_LOAD,
        );
        mean_coefficient(&observe(&receipt, 0.5, 0.0))
    };
    assert_eq!(mean(source), q(3, 2));
    for mode in 0..MODES {
        let mut incomplete = source;
        incomplete[mode] = ModeCoefficients::ZERO;
        assert_eq!(mean(incomplete), Q::ZERO);
    }
    source[2].transverse[1][1] = -1.0;
    assert_eq!(mean(source), q(-3, 2));
}

fn close(actual: f64, expected: f64) {
    assert!(
        (actual - expected).abs() <= 5.0e-11 * (1.0 + expected.abs()),
        "{actual:.17e} vs {expected:.17e}"
    );
}

fn depth_derivative_weights<const N: usize>(nodes: [f64; N], r: f64) -> [f64; N] {
    from_fn(|i| {
        (0..N)
            .filter(|&j| j != i)
            .map(|j| {
                (0..N)
                    .filter(|&k| k != i && k != j)
                    .map(|k| (r - nodes[k]) / (nodes[i] - nodes[k]))
                    .product::<f64>()
                    / (nodes[i] - nodes[j])
            })
            .sum()
    })
}

fn sampled_gradient(
    velocity: impl Fn([TurnCoordinate; 2], f64) -> [f64; 3],
    point: [TurnCoordinate; 2],
    r: f64,
    h: f64,
    k0: f64,
) -> [[f64; 3]; 3] {
    let mut gradient = [[0.0; 3]; 3];
    for j in 0..2 {
        // The only nonzero frequency along axis j is j+1 cycles per turn.
        let shift = 1_u64 << (62 - j);
        let mut before = point;
        let mut after = point;
        before[j] = TurnCoordinate::from_word(point[j].word().wrapping_sub(shift));
        after[j] = TurnCoordinate::from_word(point[j].word().wrapping_add(shift));
        let before = velocity(before, r);
        let after = velocity(after, r);
        for (row, (after, before)) in gradient.iter_mut().zip(after.into_iter().zip(before)) {
            row[j] = (after - before) * (j + 1) as f64 * k0 / 2.0;
        }
    }
    // Ten depth samples differentiate any supported velocity polynomial.
    let nodes = [0., 1., 4., 8., 13., 19., 24., 28., 31., 32.].map(|n| n / 32.);
    for (node, weight) in nodes.into_iter().zip(depth_derivative_weights(nodes, r)) {
        for (row, value) in gradient.iter_mut().zip(velocity(point, node)) {
            row[2] += weight * value / h;
        }
    }
    gradient
}

#[test]
fn mixed_phases_match_public_velocity_derivatives_and_cubic_quadrature() {
    let h = 1.75;
    let k0 = 0.75;
    let operator = operator(
        h,
        k0,
        VerticalOrder::new(MAX_VERTICAL, MAX_VERTICAL).unwrap(),
    );
    let source = from_fn(|m| {
        let mut values = ModeCoefficients::ZERO;
        for i in 0..MAX_VERTICAL {
            let scale = ((m + 1) * (i + 1)) as f64 / 512.0;
            values.poloidal[i] = [scale * [-3.0, 4.0, 1.0][m], scale * [2.0, -1.0, 3.0][m]];
            values.transverse[i] = [scale * [2.0, -2.0, -3.0][m], scale * [-3.0, 2.0, 4.0][m]];
        }
        values
    });
    let end_load = from_fn(|m| Traction {
        normal: [0.03 * (m + 1) as f64, -0.01],
        shear: [[-0.01, 0.02], [0.03, -0.01 * (m + 1) as f64]],
    });
    let r = 0.375;
    let theta = 0.625;
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let receipt = commit(&operator, source, method, 2.0_f64.powi(52), 4.5, end_load);
        assert_ne!(
            receipt.stage_times().last().unwrap() - receipt.start(),
            receipt.duration()
        );
        let sample = receipt.sample(theta).unwrap();
        let velocity = |point, r| operator.readout(&sample, point, r).unwrap().velocity;
        let reading = observe(&receipt, r, theta);
        let modal = gradients(&reading);
        let mut mean = 0.0;
        for (point, phases) in quarter_grid() {
            let gradient = sampled_gradient(velocity, point, r, h, k0);
            let curl = [
                gradient[2][1] - gradient[1][2],
                gradient[0][2] - gradient[2][0],
                gradient[1][0] - gradient[0][1],
            ];
            for (i, row) in gradient.iter().enumerate() {
                for (j, value) in row.iter().enumerate() {
                    let modal_sum: Q = modal
                        .iter()
                        .zip(phases)
                        .map(|(g, [c, s])| {
                            &g[i][j][0] * BigInt::from(c) + &g[i][j][1] * BigInt::from(s)
                        })
                        .sum();
                    close(
                        decimal(&modal_sum, false).parse::<f64>().unwrap() * SQRT_2,
                        *value,
                    );
                    mean += curl[i] * value * curl[j] / 32.0;
                }
            }
        }
        assert!(mean.abs() > 1.0e-8);
        let actual = decimal(&mean_coefficient(&reading), false)
            .parse::<f64>()
            .unwrap()
            / SQRT_2;
        close(actual, mean);
    }
}

#[test]
fn ramp_report_has_seven_signed_end_rows_and_zero_hold_difference() {
    assert!(!Options::default().stretching);
    for (order, vertical, difference_sign) in [
        ("refine", Vertical::Refine, Sign::Plus),
        ("coarsen", Vertical::Coarsen, Sign::Minus),
        ("hold", Vertical::Hold, Sign::NoSign),
    ] {
        let options = parse(["--vertical", order, "--stretching"].map(OsString::from))
            .unwrap()
            .unwrap();
        assert!(options.stretching);
        assert_eq!(options.vertical, vertical);
        let report = run(options).unwrap().stretching.unwrap();
        assert_eq!(report.rows.len(), CELLS - 1);
        for (index, row) in report.rows.iter().enumerate() {
            assert_eq!(row.boundary, index + 1);
            let [candidate, control, difference] = &row.coefficients;
            assert_eq!(candidate.numer().sign(), Sign::Minus);
            let control_sign = if vertical == Vertical::Coarsen && row.boundary == 4 {
                Sign::Plus
            } else {
                Sign::Minus
            };
            assert_eq!(control.numer().sign(), control_sign);
            assert_eq!(*difference, candidate - control);
            assert_eq!(difference.numer().sign(), difference_sign);
        }
    }
}
