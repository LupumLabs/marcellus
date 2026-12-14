use super::*;

fn fixture() -> TriadCellInput {
    TriadCellInput {
        start_time: RawRatio {
            numerator: 0,
            denominator: 1,
        },
        duration: RawRatio {
            numerator: 1,
            denominator: 10,
        },
        initial: [
            RawSignedRatio {
                negative: false,
                magnitude: 1,
                denominator: 10,
            },
            RawSignedRatio {
                negative: false,
                magnitude: 1,
                denominator: 10,
            },
            RawSignedRatio {
                negative: false,
                magnitude: 0,
                denominator: 1,
            },
        ],
        work_tolerance: RawRatio {
            numerator: 96,
            denominator: 10_000,
        },
    }
}
fn ratio_eq(a: &Natural, b: &Positive, n: u64, d: u64) -> bool {
    let left = times(a, d, Stage::Budget).unwrap();
    let right = times(b.register(), n, Stage::Budget).unwrap();
    arithmetic::compare(&left, &right) == Ordering::Equal
}
fn signed_eq(a: &SignedRational, n: i64, d: u64) -> bool {
    a.negative() == (n < 0) && ratio_eq(a.magnitude(), a.denominator(), n.unsigned_abs(), d)
}

#[test]
fn nonlinear_euler_fixture_and_exact_complete_budget() {
    let input = fixture();
    let cell = check_triad_cell(&input).unwrap();
    assert!(std::ptr::eq(cell.input(), &input));
    assert_eq!(
        cell.end_time(),
        RawRatio {
            numerator: 1,
            denominator: 10
        }
    );
    assert!(signed_eq(&cell.rate()[0], -2, 5));
    assert!(signed_eq(&cell.rate()[1], -7, 10));
    assert!(signed_eq(&cell.rate()[2], -9, 2000));
    assert!(signed_eq(&cell.endpoint()[0], 3, 50));
    assert!(signed_eq(&cell.endpoint()[1], 3, 100));
    assert!(signed_eq(&cell.endpoint()[2], -9, 20_000));
    assert!(ratio_eq(
        cell.budget().numerator(),
        cell.budget().denominator(),
        1_088_555_910_938_063,
        113_400_000_000_000_000
    ));
    assert_eq!(cell.accuracy(), WorkAccuracy::BelowTolerance);
    assert_eq!(cell.generated_wavevectors(), WAVES);
}

#[test]
fn exact_tolerance_equality_is_inconclusive() {
    let mut input = fixture();
    input.work_tolerance = RawRatio {
        numerator: 1_088_555_910_938_063,
        denominator: 113_400_000_000_000_000,
    };
    assert_eq!(
        check_triad_cell(&input).unwrap().accuracy(),
        WorkAccuracy::Inconclusive
    );
    input.work_tolerance = RawRatio {
        numerator: 0,
        denominator: 1,
    };
    assert_eq!(
        check_triad_cell(&input).unwrap().accuracy(),
        WorkAccuracy::Inconclusive
    );
}

#[test]
fn absolute_interval_is_preserved_and_budget_translates() {
    let first = fixture();
    let mut shifted = fixture();
    shifted.start_time = RawRatio {
        numerator: 7,
        denominator: 3,
    };
    let a = check_triad_cell(&first).unwrap();
    let b = check_triad_cell(&shifted).unwrap();
    assert_eq!(
        b.end_time(),
        RawRatio {
            numerator: 73,
            denominator: 30
        }
    );
    assert_eq!(a.budget().numerator(), b.budget().numerator());
    assert_eq!(a.budget().denominator(), b.budget().denominator());
    assert_eq!(b.input().start_time, shifted.start_time);
}

#[test]
fn zero_and_raw_negative_zero_are_canonical() {
    let mut input = fixture();
    input.initial = [RawSignedRatio {
        negative: true,
        magnitude: 0,
        denominator: 10_000,
    }; 3];
    input.start_time = RawRatio {
        numerator: 0,
        denominator: 10_000,
    };
    let cell = check_triad_cell(&input).unwrap();
    for value in cell.rate().iter().chain(cell.endpoint()) {
        assert!(!value.negative());
        assert!(ratio_eq(value.magnitude(), value.denominator(), 0, 1));
        assert_eq!(value.denominator().register(), &natural(1));
    }
    assert!(cell.budget().numerator().is_zero());
    assert_eq!(cell.budget().denominator().register(), &natural(1));
    assert_eq!(cell.input().initial[0].denominator, 10_000);
}

#[test]
fn invalid_words_and_unrepresentable_absolute_end_refuse() {
    let mut input = fixture();
    input.duration.numerator = 0;
    assert!(matches!(
        check_triad_cell(&input),
        Err(Refusal::ZeroDuration)
    ));
    input = fixture();
    input.duration.denominator = 0;
    assert!(matches!(
        check_triad_cell(&input),
        Err(Refusal::ZeroDenominator(Field::Duration))
    ));
    input = fixture();
    input.initial[1].denominator = 0;
    assert!(matches!(
        check_triad_cell(&input),
        Err(Refusal::ZeroDenominator(Field::Initial(1)))
    ));
    input = fixture();
    input.start_time = RawRatio {
        numerator: u64::MAX,
        denominator: 1,
    };
    input.duration = RawRatio {
        numerator: 1,
        denominator: 1,
    };
    assert!(matches!(
        check_triad_cell(&input),
        Err(Refusal::ArithmeticCapacity(Stage::EndTime))
    ));
}

#[test]
fn full_generated_bandwidth_retains_cross_modes() {
    let a: [Affine; 3] = [
        [Signed::positive(natural(1)), Signed::ZERO],
        [Signed::positive(natural(1)), Signed::positive(natural(1))],
        [Signed::ZERO, Signed::positive(natural(1))],
    ];
    let mode5 = convection(&a, 5).unwrap();
    let mode4 = convection(&a, 4).unwrap();
    assert_eq!(WAVES[5], [1, 4]);
    assert_eq!(WAVES[4], [2, 2]);
    assert!(!mode5[1][1].magnitude().is_zero());
    assert!(!mode5[1][2].magnitude().is_zero());
    assert!(!mode4[0][1].magnitude().is_zero());
}

#[test]
fn full_tensor_square_retains_highest_depth_and_time_powers() {
    let mut p = TensorPolynomial::zero();
    p.insert(2, 4, &Signed::positive(natural(1))).unwrap();
    let moment = p.square_moment().unwrap();
    assert_eq!(moment.magnitude(), &natural(MOMENT_LCM / 45));
    assert_eq!(
        p.insert(3, 0, &Signed::ZERO),
        Err(Refusal::PolynomialBandwidth)
    );
    assert_eq!(
        p.insert(0, 5, &Signed::ZERO),
        Err(Refusal::PolynomialBandwidth)
    );
}

#[test]
fn wide_overflow_is_a_refusal() {
    let huge = Natural::from_limbs([u64::MAX; 64]);
    assert!(matches!(
        times(&huge, 2, Stage::Moment),
        Err(Refusal::ArithmeticCapacity(Stage::Moment))
    ));
}

#[test]
fn phase_y_derivative_factor_two_and_self_convection_cancellation() {
    let a: [Affine; 3] = [
        [Signed::positive(natural(1)), Signed::ZERO],
        [Signed::ZERO, Signed::ZERO],
        [Signed::positive(natural(1)), Signed::ZERO],
    ];
    let n = convection(&a, 1).unwrap();
    assert!(n[1][0].is_negative());
    assert_eq!(n[1][0].magnitude(), &natural(4));
    assert!(convection(&a, 4).unwrap()[1][0].magnitude().is_zero());
    let single: [Affine; 3] = [
        [Signed::ZERO, Signed::ZERO],
        [Signed::ZERO, Signed::ZERO],
        [Signed::positive(natural(1)), Signed::positive(natural(1))],
    ];
    for mode in 0..6 {
        for component in convection(&single, mode).unwrap() {
            for coefficient in component {
                assert!(coefficient.magnitude().is_zero());
                assert!(!coefficient.is_negative());
            }
        }
    }
}
