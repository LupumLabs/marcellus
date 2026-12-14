use super::*;
use crate::cartesian::{Axis3, TurnSpan3};
use num_bigint::BigInt;
use num_rational::BigRational;

fn q(n: i128, d: i128) -> ExactRational3 {
    ExactRational3::new(n, d).unwrap()
}
fn phase(n: u32, d: u32) -> RationalTurn3 {
    RationalTurn3::new(n, d).unwrap()
}
fn fixture() -> ([ExactRational3; 3], [InitialSineMode3; 3]) {
    (
        [q(2, 1), q(3, 1), q(5, 1)],
        [
            InitialSineMode3::new([1, 1, 1], [q(1, 10), q(-3, 10), q(1, 4)], phase(1, 7)),
            InitialSineMode3::new([1, -1, 2], [q(1, 20), q(9, 40), q(1, 8)], phase(2, 9)),
            InitialSineMode3::new([2, 1, -1], [q(1, 25), q(-3, 50), q(1, 10)], phase(3, 11)),
        ],
    )
}
fn patch(axis: Axis3, orientation: PatchOrientation3) -> PeriodicPatch3 {
    PeriodicPatch3::new(
        axis,
        orientation,
        phase(7, 20),
        [phase(9, 10), phase(22, 25)],
        [
            TurnSpan3::new(4, 15).unwrap(),
            TurnSpan3::new(6, 25).unwrap(),
        ],
    )
}
fn decimal(value: &str) -> BigRational {
    let (whole, fraction) = value.split_once('.').unwrap();
    BigRational::new(
        BigInt::parse_bytes(format!("{whole}{fraction}").as_bytes(), 10).unwrap(),
        BigInt::from(10).pow(fraction.len() as u32),
    )
}
fn endpoint(value: i128) -> BigRational {
    BigRational::new(BigInt::from(value), BigInt::from(1) << 48)
}
fn oracle(value: InitialPressureInterval3, lower: &str, upper: &str) {
    assert!(endpoint(value.lower_q48()) <= decimal(lower));
    assert!(endpoint(value.upper_q48()) >= decimal(upper));
    assert!(value.upper_q48() - value.lower_q48() < 300_000);
}

#[test]
fn raw_poisson_builder_recovers_all_original_pair_operands_and_phases() {
    let (lengths, modes) = fixture();
    let result = initial_pressure3(lengths, modes).unwrap();
    assert_eq!(result.lengths(), lengths);
    assert_eq!(result.modes(), &modes);
    assert_eq!(result.row_count(), 6);
    // Only the oracle uses the independently derived pressure polynomial.
    // The `4*pi^2` Poisson factors have canceled.
    for (frequency, coefficient, phase_n, phase_d) in [
        ([2, 0, 3], q(25, 1088), 23, 63),
        ([0, 2, -1], q(225, 3488), 58, 63),
        ([3, 2, 0], q(-9, 24250), 32, 77),
        ([1, 0, -2], q(-1, 410), 10, 77),
        ([3, 0, 1], q(4, 1145), 49, 99),
        ([1, 2, -3], q(36, 4745), 5, 99),
    ] {
        let row = result
            .rows()
            .iter()
            .find(|row| row.frequency() == frequency)
            .unwrap();
        assert_eq!(row.coefficient(), coefficient);
        assert_eq!(
            (row.phase_numerator(), row.phase_denominator()),
            (phase_n, phase_d)
        );
        eprintln!(
            "PATCH_POISSON_ROW frequency={:?} coefficient={}/{} phase={}/{}",
            row.frequency(),
            row.coefficient().numerator(),
            row.coefficient().denominator(),
            row.phase_numerator(),
            row.phase_denominator()
        );
        let [i, j] = row.input_pair();
        assert!(i < j && j < 3);
        assert!(row.combination() == 1 || row.combination() == -1);
    }
}

#[test]
fn signed_sharp_integrals_enclose_independent_six_mode_results() {
    let (lengths, modes) = fixture();
    let source = initial_pressure3(lengths, modes).unwrap();
    // Decimal outward endpoints from the independently signed 512-bit initial
    // certificate (b03ff0d2...), not values produced by this implementation.
    for (axis, lower, upper) in [
        (
            Axis3::X,
            "0.037539495406374093509956756861",
            "0.037539495406374093509956756862",
        ),
        (
            Axis3::Y,
            "-0.035575382520032202195856220137",
            "-0.035575382520032202195856220136",
        ),
        (
            Axis3::Z,
            "-0.017211062507601101581372194812",
            "-0.017211062507601101581372194811",
        ),
    ] {
        let plus = source
            .traction(patch(axis, PatchOrientation3::Positive))
            .unwrap();
        let minus = source
            .traction(patch(axis, PatchOrientation3::Negative))
            .unwrap();
        oracle(plus.pressure_integral(), lower, upper);
        assert_eq!(plus.source().modes(), &modes);
        assert_eq!(plus.patch(), patch(axis, PatchOrientation3::Positive));
        assert_eq!(plus.pressure_integral(), minus.pressure_integral());
        assert_eq!(
            plus.vector()[axis.index()],
            plus.pressure_integral().negate().unwrap()
        );
        assert!(std::ptr::eq(plus.source(), &source));
        eprintln!(
            "PATCH_INITIAL_PRESSURE axis={axis:?} integral=[{},{}]/2^48 norm=[{},{}]/2^48",
            plus.pressure_integral().lower_q48(),
            plus.pressure_integral().upper_q48(),
            plus.norm().lower_q48(),
            plus.norm().upper_q48()
        );
        eprintln!(
            "PATCH_INITIAL_TRACTION axis={axis:?} plus={:?} minus={:?}",
            plus.vector(),
            minus.vector()
        );
        assert_eq!(plus.norm(), minus.norm());
        for j in 0..3 {
            assert_eq!(plus.vector()[j].negate().unwrap(), minus.vector()[j]);
            if j != axis.index() {
                assert_eq!(plus.vector()[j], InitialPressureInterval3::ZERO);
            }
        }
        assert!(plus.norm().lower_q48() > weights::SCALE / 500);
    }
}

#[test]
fn wrapped_four_piece_integral_agrees_with_the_unwrapped_periodic_row() {
    let (lengths, modes) = fixture();
    let source = initial_pressure3(lengths, modes).unwrap();
    for axis in [Axis3::X, Axis3::Y, Axis3::Z] {
        let whole = source
            .traction(patch(axis, PatchOrientation3::Positive))
            .unwrap()
            .pressure_integral();
        let mut sum = InitialPressureInterval3::ZERO;
        for (start_b, span_b) in [
            (phase(9, 10), TurnSpan3::new(1, 10).unwrap()),
            (phase(0, 1), TurnSpan3::new(1, 6).unwrap()),
        ] {
            for start_c in [phase(22, 25), phase(0, 1)] {
                let piece = PeriodicPatch3::new(
                    axis,
                    PatchOrientation3::Positive,
                    phase(7, 20),
                    [start_b, start_c],
                    [span_b, TurnSpan3::new(3, 25).unwrap()],
                );
                sum = sum
                    .add(source.traction(piece).unwrap().pressure_integral())
                    .unwrap();
            }
        }
        assert!(sum.lower_q48() <= whole.upper_q48() && whole.lower_q48() <= sum.upper_q48());
        assert!(sum.upper_q48() - sum.lower_q48() < 300_000);
    }
}

#[test]
fn full_span_harmonic_zeros_do_not_erase_a_normal_only_pressure_mode() {
    let lengths = [q(2, 1), q(3, 1), q(5, 1)];
    let modes = [
        InitialSineMode3::new([1, 1, 0], [q(1, 1), q(-3, 2), q(0, 1)], phase(0, 1)),
        InitialSineMode3::new([1, -1, 0], [q(1, 1), q(3, 2), q(0, 1)], phase(0, 1)),
        InitialSineMode3::new([0, 0, 1], [q(0, 1); 3], phase(0, 1)),
    ];
    let source = initial_pressure3(lengths, modes).unwrap();
    let patch = PeriodicPatch3::new(
        Axis3::X,
        PatchOrientation3::Positive,
        phase(0, 1),
        [phase(0, 1); 2],
        [TurnSpan3::full(); 2],
    );
    let returned = source.traction(patch).unwrap();
    assert_eq!(
        returned.pressure_integral(),
        InitialPressureInterval3 {
            lower: 15 * weights::SCALE,
            upper: 15 * weights::SCALE,
        }
    );
    assert_eq!(
        returned.vector()[0],
        returned.pressure_integral().negate().unwrap()
    );
}

#[test]
fn equivalent_signed_input_modes_keep_canonical_cosine_rows() {
    let (lengths, modes) = fixture();
    let original = initial_pressure3(lengths, modes).unwrap();
    let mut changed = modes;
    changed[0] = InitialSineMode3::new(
        [-1, -1, -1],
        modes[0].velocity().map(ExactRational3::negate),
        phase(6, 7),
    );
    let transformed = initial_pressure3(lengths, changed).unwrap();
    for row in original.rows().iter() {
        let same = transformed
            .rows()
            .iter()
            .find(|x| x.frequency() == row.frequency())
            .unwrap();
        assert_eq!(same.coefficient(), row.coefficient());
        assert_eq!(
            (same.phase_numerator(), same.phase_denominator()),
            (row.phase_numerator(), row.phase_denominator())
        );
    }
}

#[test]
fn parallel_degeneracy_is_zero_and_invalid_or_oversized_operands_refuse() {
    let (lengths, modes) = fixture();
    let parallel = [1, 2, 3]
        .map(|m| InitialSineMode3::new([m, 0, 0], [q(0, 1), q(1, 1), q(0, 1)], phase(1, 7)));
    assert_eq!(initial_pressure3(lengths, parallel).unwrap().row_count(), 0);
    let mut invalid = modes;
    invalid[0].velocity[0] = q(1, 1);
    invalid[1].frequency = [0; 3];
    assert_eq!(
        initial_pressure3(lengths, invalid).unwrap_err(),
        InitialPressure3Error::Divergence
    );
    assert_eq!(
        initial_pressure3([lengths[0], lengths[1], q(0, 1)], invalid).unwrap_err(),
        InitialPressure3Error::Geometry
    );
    invalid = modes;
    invalid[0].frequency = [0; 3];
    assert_eq!(
        initial_pressure3(lengths, invalid).unwrap_err(),
        InitialPressure3Error::Geometry
    );
    assert_eq!(
        initial_pressure3([q(0, 1), lengths[1], lengths[2]], modes).unwrap_err(),
        InitialPressure3Error::Geometry
    );
    assert_eq!(
        ExactRational3::new(1, 0),
        Err(InitialPressure3Error::Geometry)
    );
    assert_eq!(
        ExactRational3::new(i128::MIN, 1),
        Err(InitialPressure3Error::Capacity)
    );
    assert_eq!(
        q(i128::MAX, 1).multiply(q(2, 1)),
        Err(InitialPressure3Error::Capacity)
    );
    assert_eq!(
        InitialPressureInterval3::exact(q(i128::MAX, 1)),
        Err(InitialPressure3Error::Capacity)
    );
    let mut invalid_count = initial_pressure3(lengths, modes).unwrap();
    invalid_count.count = 7;
    assert_eq!(
        invalid_count
            .traction(patch(Axis3::X, PatchOrientation3::Positive))
            .unwrap_err(),
        InitialPressure3Error::Capacity
    );
}

#[test]
fn checked_rationals_and_directed_products_match_independent_big_rationals() {
    for a in -17..=17 {
        for d in [1, 3, 10, 31] {
            for b in [-19, -1, 0, 7, 29] {
                for e in [1, 7, 11] {
                    let x = q(a, d);
                    let y = q(b, e);
                    let bx = BigRational::new(BigInt::from(a), BigInt::from(d));
                    let by = BigRational::new(BigInt::from(b), BigInt::from(e));
                    for (actual, expected) in [
                        (x.add(y).unwrap(), &bx + &by),
                        (x.multiply(y).unwrap(), &bx * &by),
                    ] {
                        assert_eq!(
                            BigRational::new(
                                BigInt::from(actual.numerator()),
                                BigInt::from(actual.denominator())
                            ),
                            expected
                        );
                    }
                    if b != 0 {
                        let actual = x.divide(y).unwrap();
                        assert_eq!(
                            BigRational::new(
                                BigInt::from(actual.numerator()),
                                BigInt::from(actual.denominator())
                            ),
                            &bx / &by
                        );
                    }
                    let product = InitialPressureInterval3::exact(x)
                        .unwrap()
                        .multiply(InitialPressureInterval3::exact(y).unwrap())
                        .unwrap();
                    let expected = bx * by;
                    assert!(endpoint(product.lower_q48()) <= expected);
                    assert!(endpoint(product.upper_q48()) >= expected);
                }
            }
        }
    }
    assert_eq!(q(i128::MAX, 3).multiply(q(3, i128::MAX)).unwrap(), q(1, 1));
}
