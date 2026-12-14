use super::polynomial::{TIME_TERMS, TimePolynomial};
use super::*;
use crate::comparison::modal_curl_difference;
use crate::stretching::mean_coefficient;
use crate::{DURATION, JOIN_CELL, Options, Vertical, WORK, parse, run};
use navier::free_surface::response::{
    Budget, CellLocalTime, Coefficients, Limits, MAX_VERTICAL, MODES, Method, ModeCoefficients,
    Operator, Parameters, Receipt, Traction, VORTICITY_WORK_BOUND, VorticityDepth,
};
use num_bigint::BigInt;
use std::{array::from_fn, ffi::OsString};

fn q(n: i64, d: i64) -> Q {
    Q::new(n.into(), d.into())
}

fn operator(h: f64, k0: f64, order: VerticalOrder) -> Operator {
    let parameters = Parameters::new([h, 1.0, 0.125, 1.0, 0.125, k0]).unwrap();
    Operator::new(parameters, order).unwrap()
}

fn commit(operator: &Operator, source: Coefficients, method: Method) -> Receipt<'_> {
    let mut state = operator.state(source, 0.0).unwrap();
    let zero = [Traction::ZERO; MODES];
    let loads = operator.traction_cell(0.0, DURATION, zero, zero).unwrap();
    state
        .prepare(&loads, method, Limits::default(), &mut Budget::new(WORK))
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

fn at_time(polynomial: &TimePolynomial, theta: &Q) -> Q {
    polynomial
        .iter()
        .rev()
        .fold(Q::ZERO, |value, coefficient| value * theta + coefficient)
}

#[test]
fn reconstructed_polynomials_match_independent_point_curl_reads_off_grid() {
    let operator = operator(
        1.625,
        0.8125,
        VerticalOrder::new(MAX_VERTICAL, MAX_VERTICAL).unwrap(),
    );
    let source = from_fn(|mode| {
        let mut source = ModeCoefficients::ZERO;
        for i in 0..MAX_VERTICAL {
            let scale = ((mode + 1) * (i + 1)) as f64 / 1024.0;
            source.poloidal[i] = [-scale * (i + 1) as f64, scale * [3.0, -2.0, 4.0][mode]];
            source.transverse[i] = [scale * [4.0, 1.0, -1.0][mode], -scale * (mode + 2) as f64];
        }
        source
    });
    for method in [Method::BackwardEuler, Method::RadauIIA] {
        let receipt = commit(&operator, source, method);
        let end = observe(&receipt, 0.5, 1.0);
        let polynomial = StretchingPolynomial::from_capture(&end);
        for (r, theta) in [(0.375, 0.625), (0.9375, 0.0625), (0.1875, 0.5625)] {
            let independent = mean_coefficient(&observe(&receipt, r, theta));
            assert_ne!(independent, Q::ZERO);
            assert_eq!(
                at_time(
                    &polynomial.at_depth(&Q::from_float(r).unwrap()),
                    &Q::from_float(theta).unwrap()
                ),
                independent,
                "{method:?}, r={r}, theta={theta}"
            );
        }
    }
}

#[test]
fn column_and_time_moments_include_top_degree_and_cross_terms() {
    let mut polynomial = StretchingPolynomial {
        numerators: vec![from_fn(|_| BigInt::ZERO); 28],
        denominator: 13.into(),
    };
    polynomial.numerators[0][0] = (-1).into();
    polynomial.numerators[5][2] = 3.into();
    polynomial.numerators[0][4] = 5.into();
    polynomial.numerators[12][0] = (-13).into();
    polynomial.numerators[27][6] = 7.into();
    let column = polynomial.column();
    assert_eq!(
        column,
        [
            q(-2, 13),
            Q::ZERO,
            q(1, 26),
            Q::ZERO,
            q(5, 13),
            Q::ZERO,
            q(1, 52)
        ]
    );
    assert_eq!(time_mean(&column), q(-67, 1092));
}

#[test]
fn identical_transverse_mid_depth_jet_hides_opposite_column_signs() {
    let operator = operator(1.0, 1.0, VerticalOrder::new(2, 3).unwrap());
    let receipts = [[1.0, 3.0, 2.0], [-1.0, -1.0, -2.0]].map(|amplitudes| {
        let mut source = [ModeCoefficients::ZERO; MODES];
        source[0].transverse[0][0] = 1.0;
        source[1].transverse[0][0] = 1.0;
        // Mode 2 sine profiles K±=(r²-r) ± 4r(r-1/2)² have identical
        // value and slope at r=1/2, hence the same full gradient and curl.
        for (i, amplitude) in amplitudes.into_iter().enumerate() {
            source[2].transverse[i][1] = amplitude;
        }
        commit(&operator, source, Method::BackwardEuler)
    });
    let [plus, minus] = receipts
        .each_ref()
        .map(|receipt| observe(receipt, 0.5, 0.0));
    assert!(
        modal_curl_difference(&plus, &minus)
            .unwrap()
            .iter()
            .flatten()
            .all(|coefficient| *coefficient == Q::ZERO)
    );
    let [plus, minus] = [&plus, &minus].map(StretchingPolynomial::from_capture);
    assert_eq!(plus.at_depth(&q(1, 2))[0], q(3, 2));
    assert_eq!(minus.at_depth(&q(1, 2))[0], q(3, 2));
    // The area mean is 3√2(rK'−K), and its depth integral is
    // 3√2(K(1)−2∫K). The stored coefficients multiply 1/√2.
    assert_eq!(plus.column()[0], q(6, 1));
    assert_eq!(minus.column()[0], q(-2, 1));
}

fn from_coefficients(values: [Q; 3]) -> TimePolynomial {
    let mut polynomial = from_fn::<_, TIME_TERMS, _>(|_| Q::ZERO);
    for (slot, value) in polynomial.iter_mut().zip(values) {
        *slot = value;
    }
    polynomial
}

fn with_roots(a: &Q, b: &Q) -> TimePolynomial {
    from_coefficients([a * b, -a - b, Q::ONE])
}

#[test]
fn endpoint_zeros_do_not_consume_duration_and_zero_arms_are_never_opposite() {
    let positive = from_coefficients([Q::ONE, Q::ZERO, Q::ZERO]);
    let zero = from_fn(|_| Q::ZERO);
    let negative_inside = with_roots(&Q::ZERO, &Q::ONE);
    assert_eq!(
        OppositeDuration::bound(&negative_inside, &positive),
        OppositeDuration {
            lower: TIME_BINS,
            upper: TIME_BINS
        }
    );
    for against in [&zero, &negative_inside] {
        assert_eq!(
            OppositeDuration::bound(&negative_inside, against),
            OppositeDuration { lower: 0, upper: 0 }
        );
    }
}

#[test]
fn two_roots_between_sampling_nodes_enclose_a_hidden_opposite_sign_interval() {
    let positive = from_coefficients([Q::ONE, Q::ZERO, Q::ZERO]);
    let changes_sign = with_roots(&q(1, 8), &q(1, 4));
    for theta in [Q::ZERO, q(1, 2), Q::ONE] {
        assert!(at_time(&changes_sign, &theta) > Q::ZERO);
    }
    let width = TIME_BINS / 8;
    assert_eq!(
        OppositeDuration::bound(&changes_sign, &positive),
        OppositeDuration {
            lower: width,
            upper: width
        }
    );
    let close_roots = with_roots(&q(129, 1024), &q(130, 1024));
    assert_eq!(
        OppositeDuration::bound(&close_roots, &positive),
        OppositeDuration { lower: 0, upper: 1 }
    );
}

#[test]
fn coarsening_end_signs_miss_mid_depth_disagreement_for_most_of_boundary_five() {
    let options = parse(["--vertical", "coarsen", "--cell-stretching"].map(OsString::from))
        .unwrap()
        .unwrap();
    assert_eq!(options.vertical, Vertical::Coarsen);
    assert!(options.cell_stretching);
    let report = run(options).unwrap();
    assert!(report.stretching.is_none());
    let rows = report.cell_stretching.unwrap().rows;
    assert_eq!(rows.len(), CELLS - 1);
    for (index, row) in rows.iter().enumerate() {
        assert_eq!(row.boundary, index + 1);
        let [candidate, control, difference] = &row.coefficients;
        assert!(candidate > &Q::ZERO);
        assert!(control > candidate);
        assert_eq!(*difference, candidate - control);
        assert_eq!(row.column_opposite, OppositeDuration { lower: 0, upper: 0 });
    }
    let fourth = &rows[JOIN_CELL - 1];
    assert_eq!(fourth.end_mid_depth_sign, [Sign::Minus, Sign::Plus]);
    assert!(fourth.end_column.iter().all(|value| value > &Q::ZERO));
    assert!(fourth.mid_depth_opposite.lower > 0);

    let fifth = &rows[JOIN_CELL];
    assert_eq!(fifth.end_mid_depth_sign, [Sign::Minus, Sign::Minus]);
    assert!(fifth.mid_depth_opposite.lower > TIME_BINS / 2);
    assert!(fifth.mid_depth_opposite.upper < TIME_BINS);
}

#[test]
fn hold_has_exact_zero_cell_difference_and_opposite_duration_everywhere() {
    assert!(!Options::default().cell_stretching);
    let report = run(Options {
        vertical: Vertical::Hold,
        cell_stretching: true,
        ..Options::default()
    })
    .unwrap()
    .cell_stretching
    .unwrap();
    assert_eq!(report.rows.len(), CELLS - 1);
    for row in report.rows {
        assert_eq!(row.coefficients[2], Q::ZERO);
        assert_eq!(
            row.mid_depth_opposite,
            OppositeDuration { lower: 0, upper: 0 }
        );
        assert_eq!(row.column_opposite, OppositeDuration { lower: 0, upper: 0 });
    }
}
