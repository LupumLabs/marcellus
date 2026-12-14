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

fn ratio_is(value: &WorkBudget, numerator: u64, denominator: u64) -> bool {
    arithmetic::compare(
        &times(value.numerator(), denominator, Stage::Budget).unwrap(),
        &times(value.denominator().register(), numerator, Stage::Budget).unwrap(),
    ) == Ordering::Equal
}

fn exact_budget(value: &WorkBudget) -> num_rational::BigRational {
    fn integer(value: &Natural) -> num_bigint::BigInt {
        let mut out = num_bigint::BigInt::from(0);
        for word in value.limbs().iter().rev() {
            out = (out << 64) + num_bigint::BigInt::from(*word);
        }
        out
    }
    num_rational::BigRational::new(
        integer(value.numerator()),
        integer(value.denominator().register()),
    )
}

#[test]
fn trace_removal_improves_actual_nonlinear_cell_without_changing_raw_contract() {
    let input = fixture();
    let base = check_triad_cell(&input).unwrap();
    let witness = construct_paired_witness(&base, LowerTestQ48::ZERO).unwrap();
    assert!(std::ptr::eq(witness.base(), &base));
    assert!(std::ptr::eq(witness.base().input(), &input));
    assert_eq!(*witness.test(), LowerTestQ48::ZERO);
    assert!(ratio_is(
        witness.upper(),
        3_265_616_527_478_917,
        340_200_000_000_000_000
    ));
    assert!(ratio_is(
        base.budget(),
        1_088_555_910_938_063,
        113_400_000_000_000_000
    ));
    assert!(witness.lower().numerator().is_zero());
    assert_eq!(witness.lower().denominator().register(), &natural(1));
    assert_eq!(base.accuracy(), WorkAccuracy::BelowTolerance);
}

#[test]
fn actual_euler_cell_has_strictly_positive_finite_test_lower_endpoint() {
    let mut input = fixture();
    input.duration = RawRatio {
        numerator: 1,
        denominator: 8,
    };
    input.initial = [
        RawSignedRatio {
            negative: false,
            magnitude: 1,
            denominator: 1,
        },
        RawSignedRatio {
            negative: false,
            magnitude: 0,
            denominator: 1,
        },
        RawSignedRatio {
            negative: false,
            magnitude: 0,
            denominator: 1,
        },
    ];
    let base = check_triad_cell(&input).unwrap();
    let mut test = LowerTestQ48::ZERO;
    test.modes[0].transverse.slope = 1_i64 << 47;
    let witness = construct_paired_witness(&base, test).unwrap();
    assert_eq!(
        exact_budget(base.budget()),
        num_rational::BigRational::new(41.into(), 720.into())
    );
    assert!(ratio_is(base.budget(), 41, 720));
    assert!(ratio_is(witness.upper(), 41, 720));
    assert!(ratio_is(witness.lower(), 1, 144));
    // The signed work charge is half the raw squared-dual endpoint: 1/288.
    assert_eq!(*witness.test(), test);
}

#[test]
fn normalized_time_tests_translate_with_the_actual_absolute_cell() {
    let first = fixture();
    let mut shifted = fixture();
    shifted.start_time = RawRatio {
        numerator: 7,
        denominator: 3,
    };
    let mut test = LowerTestQ48::ZERO;
    test.modes[3].poloidal = AffineQ48 {
        constant: -(1_i64 << 46),
        slope: 1_i64 << 45,
    };
    test.modes[5].transverse = AffineQ48 {
        constant: 1_i64 << 47,
        slope: -(1_i64 << 46),
    };
    let base_a = check_triad_cell(&first).unwrap();
    let base_b = check_triad_cell(&shifted).unwrap();
    let a = construct_paired_witness(&base_a, test).unwrap();
    let b = construct_paired_witness(&base_b, test).unwrap();
    assert_eq!(a.lower().numerator(), b.lower().numerator());
    assert_eq!(a.lower().denominator(), b.lower().denominator());
    assert_eq!(a.upper().numerator(), b.upper().numerator());
    assert_eq!(a.upper().denominator(), b.upper().denominator());
    assert_eq!(
        b.base().end_time(),
        RawRatio {
            numerator: 73,
            denominator: 30
        }
    );
    assert_eq!(b.base().input().start_time, shifted.start_time);
}

#[test]
fn signed_word_admits_min_minus_one_zero_and_max_exactly() {
    for value in [i64::MIN, -1, 0, i64::MAX] {
        let signed = signed_word(value);
        assert_eq!(signed.magnitude(), &natural(value.unsigned_abs()));
        assert_eq!(signed.is_negative(), value < 0);
    }
}

#[test]
fn fixed_strain_factor_catalog_is_bounded_symmetric_and_trace_free() {
    for mode in 0..6 {
        for depth in 0..5 {
            let mut transverse_trace = 0;
            let mut poloidal_trace = 0;
            for i in 0..3 {
                for j in 0..3 {
                    let factors = test_factors(mode, i, j, depth);
                    assert!(factors.transverse.abs() + factors.poloidal.abs() <= 72);
                    assert_eq!(factors, test_factors(mode, j, i, depth));
                    if depth >= 3 {
                        assert_eq!(factors.transverse, 0);
                        assert_eq!(factors.poloidal, 0);
                    }
                }
                let diagonal = test_factors(mode, i, i, depth);
                transverse_trace += diagonal.transverse;
                poloidal_trace += diagonal.poloidal;
            }
            assert_eq!(transverse_trace, 0);
            assert_eq!(poloidal_trace, 0);
        }
    }
}

#[test]
fn poloidal_sector_retains_normal_strain_and_is_trace_free() {
    let mut test = LowerTestQ48::ZERO;
    test.modes[5].poloidal.constant = 1;
    let xx = test_component(&test, 5, 0, 0).unwrap();
    let yy = test_component(&test, 5, 1, 1).unwrap();
    let zz = test_component(&test, 5, 2, 2).unwrap();
    let xz = test_component(&test, 5, 0, 2).unwrap();
    let yz = test_component(&test, 5, 1, 2).unwrap();
    assert_eq!(zz.coefficients[0][1], Signed::positive(natural(68)));
    assert_eq!(xz.coefficients[0][2], signed_word(-17));
    assert_eq!(yz.coefficients[0][2], signed_word(-68));
    for time in 0..3 {
        for depth in 0..5 {
            let trace = add(
                &add(
                    &xx.coefficients[time][depth],
                    &yy.coefficients[time][depth],
                    Stage::Tensor,
                )
                .unwrap(),
                &zz.coefficients[time][depth],
                Stage::Tensor,
            )
            .unwrap();
            assert_eq!(trace, Signed::ZERO);
        }
    }
}

#[test]
fn signed_bilinear_moment_keeps_cross_terms_and_highest_powers() {
    let mut left = TensorPolynomial::zero();
    let mut right = TensorPolynomial::zero();
    left.insert(2, 4, &signed_word(-3)).unwrap();
    right.insert(1, 2, &signed_word(2)).unwrap();
    let got = bilinear_moment(&left, &right).unwrap();
    assert_eq!(got, signed_word(-6 * (MOMENT_LCM / 28) as i64));
    assert_eq!(bilinear_moment(&right, &left).unwrap(), got);
    right.insert(0, 0, &signed_word(-1)).unwrap();
    assert_eq!(
        bilinear_moment(&left, &right).unwrap(),
        signed_word(-6 * (MOMENT_LCM / 28) as i64 + 3 * (MOMENT_LCM / 15) as i64)
    );
}

#[test]
fn zero_candidate_and_poor_test_have_canonical_zero_lower_endpoints() {
    let mut input = fixture();
    input.initial = [RawSignedRatio {
        negative: true,
        magnitude: 0,
        denominator: u64::MAX,
    }; 3];
    let base = check_triad_cell(&input).unwrap();
    let mut test = LowerTestQ48::ZERO;
    test.modes[2].poloidal.constant = i64::MIN;
    test.modes[5].transverse.slope = i64::MAX;
    let witness = construct_paired_witness(&base, test).unwrap();
    for endpoint in [witness.lower(), witness.upper()] {
        assert!(endpoint.numerator().is_zero());
        assert_eq!(endpoint.denominator().register(), &natural(1));
    }
    assert!(base.budget().numerator().is_zero());
    assert_eq!(base.input().initial[0].denominator, u64::MAX);
}

#[test]
fn full_word_extremes_fit_and_leave_incumbent_tolerance_unchanged() {
    let mut input = fixture();
    input.duration = RawRatio {
        numerator: u64::MAX,
        denominator: u64::MAX,
    };
    input.initial = [RawSignedRatio {
        negative: false,
        magnitude: u64::MAX,
        denominator: u64::MAX,
    }; 3];
    let base = check_triad_cell(&input).unwrap();
    let old_num = base.budget().numerator().clone();
    let old_den = base.budget().denominator().clone();
    let mut test = LowerTestQ48::ZERO;
    for mode in &mut test.modes {
        mode.transverse = AffineQ48 {
            constant: i64::MIN,
            slope: i64::MAX,
        };
        mode.poloidal = AffineQ48 {
            constant: i64::MAX,
            slope: i64::MIN,
        };
    }
    let witness = construct_paired_witness(&base, test).unwrap();
    assert_eq!(base.budget().numerator(), &old_num);
    assert_eq!(base.budget().denominator(), &old_den);
    assert_eq!(base.accuracy(), WorkAccuracy::Inconclusive);
    assert!(std::ptr::eq(witness.base(), &base));
}

#[test]
fn repeated_optional_witnesses_leave_the_incumbent_usable() {
    let input = fixture();
    let base = check_triad_cell(&input).unwrap();
    let old_num = base.budget().numerator().clone();
    let first = construct_paired_witness(&base, LowerTestQ48::ZERO).unwrap();
    let mut test = LowerTestQ48::ZERO;
    test.modes[4].poloidal.constant = i64::MIN;
    let second = construct_paired_witness(&base, test).unwrap();
    assert_eq!(first.upper().numerator(), second.upper().numerator());
    assert_eq!(first.upper().denominator(), second.upper().denominator());
    assert_eq!(base.budget().numerator(), &old_num);
    assert!(construct_paired_witness(&base, LowerTestQ48::ZERO).is_ok());
}
