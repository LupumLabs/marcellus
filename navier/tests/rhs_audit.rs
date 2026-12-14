use navier::{
    NumericalError,
    periodic::{AuditedRhsError, PeriodicTransport},
    reference::{
        Register,
        rhs::{AuditBudget, AuditError, Component, Words, evaluate},
    },
};
use num_bigint::{BigInt, BigUint};
use proptest::prelude::*;

fn integer<const N: usize>(value: &Register<N>) -> BigUint {
    BigUint::from_bytes_le(
        &value
            .limbs()
            .iter()
            .flat_map(|x| x.to_le_bytes())
            .collect::<Vec<_>>(),
    )
}

fn scaled(word: u64) -> BigInt {
    let exponent = (word >> 52) & 0x7ff;
    assert_ne!(exponent, 0x7ff);
    let fraction = word & ((1 << 52) - 1);
    let value = if exponent == 0 {
        BigInt::from(fraction)
    } else {
        BigInt::from((1 << 52) | fraction) << (exponent - 1) as usize
    };
    if word >> 63 == 0 { value } else { -value }
}

fn expected(words: Words<'_>) -> BigUint {
    let a = scaled(words.right_rate);
    let b = scaled(words.left_rate);
    let n = words.source.len();
    (0..n)
        .map(|j| {
            let current = scaled(words.source[j]);
            let previous = scaled(words.source[(j + n - 1) % n]);
            let next = scaled(words.source[(j + 1) % n]);
            let discrepancy: BigInt = &a * previous + &b * next
                - (&a + &b) * current
                - (scaled(words.derivative[j]) << 1074_usize);
            discrepancy.magnitude().clone()
        })
        .sum()
}

fn check(words: Words<'_>) -> BigUint {
    let mut budget = AuditBudget::new(2);
    let residual = evaluate(words, &mut budget).unwrap();
    assert_eq!(budget.remaining(), 1);
    assert!(std::ptr::eq(residual.words().source, words.source));
    assert!(std::ptr::eq(residual.words().derivative, words.derivative));
    assert_eq!(residual.words().right_rate, words.right_rate);
    assert_eq!(residual.words().left_rate, words.left_rate);
    let actual = integer(residual.numerator());
    assert_eq!(actual, expected(words));
    assert!(actual.bits() <= 4205);
    actual
}

#[test]
fn oriented_ring_and_signed_fields() {
    let one = 1.0_f64.to_bits();
    let source = [1.0_f64, 0.0, 0.0].map(f64::to_bits);
    let right = [-1.0_f64, 1.0, 0.0].map(f64::to_bits);
    let left = [-1.0_f64, 0.0, 1.0].map(f64::to_bits);
    assert_eq!(
        check(Words {
            source: &source,
            derivative: &right,
            right_rate: one,
            left_rate: 0
        }),
        BigUint::ZERO
    );
    assert_eq!(
        check(Words {
            source: &source,
            derivative: &left,
            right_rate: 0,
            left_rate: one
        }),
        BigUint::ZERO
    );
    assert_ne!(
        check(Words {
            source: &source,
            derivative: &left,
            right_rate: one,
            left_rate: 0
        }),
        BigUint::ZERO
    );
    let source = [-1.0_f64, -2.0, -3.0].map(f64::to_bits);
    let derivative = [-2.0_f64, 1.0, 1.0].map(f64::to_bits);
    assert_eq!(
        check(Words {
            source: &source,
            derivative: &derivative,
            right_rate: one,
            left_rate: 0
        }),
        BigUint::ZERO
    );
}

#[test]
fn subnormal_products_and_signed_zero_retain_exact_words() {
    let source = [1, 0, (-0.0_f64).to_bits()];
    let derivative = [0, (-0.0_f64).to_bits(), 0];
    assert_eq!(
        check(Words {
            source: &source,
            derivative: &derivative,
            right_rate: 1,
            left_rate: 0
        }),
        BigUint::from(2_u8)
    );
    assert_eq!(
        check(Words {
            source: &source,
            derivative: &derivative,
            right_rate: 0,
            left_rate: (-0.0_f64).to_bits()
        }),
        BigUint::ZERO
    );
}

#[test]
fn maximal_signed_fields_fit_without_cancellation_assumptions() {
    let source: [u64; 64] =
        std::array::from_fn(|j| if j % 2 == 0 { f64::MAX } else { -f64::MAX }.to_bits());
    let derivative = source;
    let numerator = check(Words {
        source: &source,
        derivative: &derivative,
        right_rate: f64::MAX.to_bits(),
        left_rate: f64::MAX.to_bits(),
    });
    assert_eq!(numerator.bits(), 4204);
}

#[test]
fn refusal_order_and_credit_are_deterministic() {
    let zeros = [0; 3];
    let nan = f64::NAN.to_bits();
    let mut words = Words {
        source: &zeros,
        derivative: &zeros,
        right_rate: 0,
        left_rate: 0,
    };
    let mut budget = AuditBudget::new(0);
    words.source = &[];
    assert_eq!(
        evaluate(words, &mut budget).unwrap_err(),
        AuditError::Exhausted
    );
    assert_eq!(budget.remaining(), 0);
    let mut budget = AuditBudget::new(8);
    assert_eq!(
        evaluate(words, &mut budget).unwrap_err(),
        AuditError::Dimension { actual: 0 }
    );
    words.source = &zeros;
    words.derivative = &[];
    words.right_rate = nan;
    assert_eq!(
        evaluate(words, &mut budget).unwrap_err(),
        AuditError::Shape {
            source_cells: 3,
            derivative_cells: 0
        }
    );
    words.derivative = &zeros;
    words.left_rate = (-1.0_f64).to_bits();
    assert_eq!(
        evaluate(words, &mut budget).unwrap_err(),
        AuditError::Nonfinite {
            component: Component::RightRate
        }
    );
    words.right_rate = 0;
    assert_eq!(
        evaluate(words, &mut budget).unwrap_err(),
        AuditError::Negative {
            component: Component::LeftRate
        }
    );
    words.left_rate = 0;
    let source = [nan, 0, 0];
    let derivative = [nan, 0, 0];
    words.source = &source;
    words.derivative = &derivative;
    assert_eq!(
        evaluate(words, &mut budget).unwrap_err(),
        AuditError::Nonfinite {
            component: Component::Source { cell: 0 }
        }
    );
    words.source = &zeros;
    assert_eq!(
        evaluate(words, &mut budget).unwrap_err(),
        AuditError::Nonfinite {
            component: Component::Derivative { cell: 0 }
        }
    );
    words.source = &[0; 65];
    assert_eq!(
        evaluate(words, &mut budget).unwrap_err(),
        AuditError::Dimension { actual: 65 }
    );
    words.source = &zeros;
    words.derivative = &zeros;
    assert!(evaluate(words, &mut budget).is_ok());
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn native_call_retains_actual_words_and_separates_its_report() {
    let model = PeriodicTransport::new(7, 3.25, 0.37, -0.81).unwrap();
    let source = [0.1, -1.7, 9.3, 0.0, -0.0, f64::from_bits(1), 1.0e-14];
    let expected_values = model.rhs(&source).unwrap();
    let mut budget = AuditBudget::new(1);
    let result = model.rhs_audited(&source, &mut budget).unwrap();
    let words = result.audit().words();
    assert_eq!(words.source, source.map(f64::to_bits));
    assert_eq!(
        words.derivative,
        expected_values
            .iter()
            .map(|x| x.to_bits())
            .collect::<Vec<_>>()
    );
    let h = model.length() / model.cells() as f64;
    let diffusion = (0.37 / h) / h;
    assert_eq!(words.right_rate, (diffusion + 0.0 / h).to_bits());
    assert_eq!(words.left_rate, (diffusion + 0.81 / h).to_bits());
    assert_eq!(integer(result.audit().numerator()), expected(words));
    assert!(!result.audit().numerator().is_zero());
    assert_eq!(result.values(), expected_values);
    let (mut values, audit) = result.into_parts();
    values.fill(42.0);
    assert_eq!(
        audit.words().derivative,
        expected_values
            .iter()
            .map(|x| x.to_bits())
            .collect::<Vec<_>>()
    );
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn native_refusals_spend_reserved_credit_and_exhaustion_precedes_validation() {
    let model = PeriodicTransport::new(3, 3.0, 0.0, 1.0).unwrap();
    let mut budget = AuditBudget::new(2);
    assert!(matches!(
        model.rhs_audited(&[], &mut budget),
        Err(AuditedRhsError::Numerical(NumericalError::Shape { .. }))
    ));
    assert_eq!(budget.remaining(), 1);
    assert!(matches!(
        model.rhs_audited(&[f64::NAN; 3], &mut budget),
        Err(AuditedRhsError::Numerical(NumericalError::Nonfinite))
    ));
    assert_eq!(budget.remaining(), 0);
    assert!(matches!(
        model.rhs_audited(&[], &mut budget),
        Err(AuditedRhsError::Audit(AuditError::Exhausted))
    ));
    let model = PeriodicTransport::new(65, 1.0, 0.0, 0.0).unwrap();
    let mut budget = AuditBudget::new(1);
    assert!(matches!(
        model.rhs_audited(&[], &mut budget),
        Err(AuditedRhsError::Audit(AuditError::Dimension { actual: 65 }))
    ));
    assert_eq!(budget.remaining(), 0);

    let model = PeriodicTransport::new(3, 3.0, 0.0, 2.0).unwrap();
    let mut budget = AuditBudget::new(1);
    assert!(matches!(
        model.rhs_audited(&[f64::MAX, 0.0, 0.0], &mut budget),
        Err(AuditedRhsError::Numerical(NumericalError::Nonfinite))
    ));
    assert_eq!(budget.remaining(), 0);
}

fn finite_word() -> impl Strategy<Value = u64> {
    any::<u64>().prop_filter("finite binary64", |word| (word >> 52) & 0x7ff != 0x7ff)
}

proptest! {
    #[test]
    fn every_cell_matches_independent_signed_integers(
        pairs in prop::collection::vec((finite_word(), finite_word()), 3..=64),
        right in finite_word().prop_map(|x| x & !(1 << 63)),
        left in finite_word().prop_map(|x| x & !(1 << 63)),
    ) {
        let (source, derivative): (Vec<_>, Vec<_>) = pairs.into_iter().unzip();
        check(Words { source: &source, derivative: &derivative, right_rate: right, left_rate: left });
    }
}

fn finite(word: u64) -> navier::reference::operations::FiniteBinary64 {
    navier::reference::operations::FiniteBinary64::from_bits(word).unwrap()
}

#[test]
fn rounded_reference_exact_case_has_zero_discrepancy() {
    use navier::reference::transport::periodic::Periodic;
    let source = [1.0_f64, 0.0, 0.0].map(|v| finite(v.to_bits()));
    let model = Periodic::new(
        &source,
        finite(1.0_f64.to_bits()),
        finite(1.0_f64.to_bits()),
    )
    .unwrap();
    let mut budget = AuditBudget::new(2);
    let result = model.evaluate_audited(&mut budget).unwrap();
    assert_eq!(budget.remaining(), 1);
    let words = result.audit().words();
    assert_eq!(words.derivative, [-2.0_f64, 1.0, 1.0].map(f64::to_bits));
    assert_eq!(integer(result.audit().numerator()), BigUint::ZERO);
    assert_eq!(integer(result.audit().numerator()), expected(words));
    assert_eq!(
        result
            .values()
            .iter()
            .map(|v| v.to_bits())
            .collect::<Vec<_>>(),
        words.derivative
    );
}

#[test]
fn rounded_reference_subnormal_error_is_reported_without_rejection() {
    use navier::reference::transport::periodic::Periodic;
    let source = [1, 1_u64 << 63, 0].map(finite);
    let result = Periodic::new(&source, finite(1), finite(1_u64 << 63))
        .unwrap()
        .evaluate_audited(&mut AuditBudget::new(1))
        .unwrap();
    let words = result.audit().words();
    assert_eq!(words.source, [1, 1_u64 << 63, 0]);
    assert_eq!(words.left_rate, 1_u64 << 63);
    assert_eq!(words.derivative, [0; 3]);
    assert_eq!(integer(result.audit().numerator()), BigUint::from(2_u8));
    assert_eq!(integer(result.audit().numerator()), expected(words));
}

#[test]
fn reference_audit_owns_words_after_input_and_derivative_are_dropped() {
    use navier::reference::transport::periodic::Periodic;
    let result = {
        let source = [1_u64 << 63, 1, 1.0_f64.to_bits()].map(finite);
        Periodic::new(&source, finite(0), finite(1_u64 << 63))
            .unwrap()
            .evaluate_audited(&mut AuditBudget::new(1))
            .unwrap()
    };
    let audit = {
        let (values, audit) = result.into_parts();
        assert_eq!(audit.words().source, [1_u64 << 63, 1, 1.0_f64.to_bits()]);
        assert_eq!(audit.words().right_rate, 0);
        assert_eq!(audit.words().left_rate, 1_u64 << 63);
        assert_eq!(
            values
                .values()
                .iter()
                .map(|v| v.to_bits())
                .collect::<Vec<_>>(),
            audit.words().derivative
        );
        audit
    };
    assert_eq!(integer(audit.numerator()), expected(audit.words()));
}

#[test]
fn reference_audit_reserves_before_assembly_and_never_refunds() {
    use navier::reference::transport::{
        FaceOverflow,
        periodic::{Overflow, Periodic, audit::AuditedError},
    };
    let mut source = [finite(0); 64];
    source[63] = finite(f64::MAX.to_bits());
    let model = Periodic::new(&source, finite(2.0_f64.to_bits()), finite(0)).unwrap();
    let mut budget = AuditBudget::new(0);
    assert_eq!(
        model.evaluate_audited(&mut budget).unwrap_err(),
        AuditedError::Audit(AuditError::Exhausted)
    );
    assert_eq!(budget.remaining(), 0);
    let mut budget = AuditBudget::new(1);
    assert_eq!(
        model.evaluate_audited(&mut budget).unwrap_err(),
        AuditedError::Overflow(Overflow {
            face: 63,
            stage: FaceOverflow::RightProduct,
        })
    );
    assert_eq!(budget.remaining(), 0);
    assert_eq!(
        model.evaluate_audited(&mut budget).unwrap_err(),
        AuditedError::Audit(AuditError::Exhausted)
    );
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn affine_report_retains_the_audited_path_and_spends_one_more_credit() {
    use navier::reference::transport::periodic::Periodic;
    let source = [1.0_f64, 0.0, 0.0].map(|v| finite(v.to_bits()));
    let one = finite(1.0_f64.to_bits());
    let mut budget = AuditBudget::new(2);
    let result = Periodic::new(&source, one, one)
        .unwrap()
        .evaluate_audited(&mut budget)
        .unwrap();
    assert_eq!(budget.remaining(), 1);
    let affine = result.audit().affine(&mut budget).unwrap();
    assert_eq!(budget.remaining(), 0);
    assert!(affine.audit().numerator().is_zero());
    assert_eq!(affine.audit().words().source, source.map(|v| v.to_bits()));
    assert_eq!(
        affine.audit().words().derivative,
        [-2.0_f64, 1.0, 1.0].map(f64::to_bits)
    );
    assert_eq!(
        integer(affine.slope_numerator()),
        BigUint::from(12_u8) << 2148
    );
    assert_eq!(
        result.audit().affine(&mut budget).unwrap_err(),
        AuditError::Exhausted
    );
    assert_eq!(budget.remaining(), 0);
    assert_eq!(integer(result.audit().numerator()), BigUint::ZERO);
}

#[test]
fn affine_report_keeps_exact_curvature_beyond_floating_range() {
    use navier::reference::transport::periodic::Periodic;
    let source = [1.0_f64, 0.0, 0.0].map(|v| finite(v.to_bits()));
    let rate = finite((f64::MAX / 4.0).to_bits());
    let mut budget = AuditBudget::new(2);
    let result = Periodic::new(&source, rate, finite(0))
        .unwrap()
        .evaluate_audited(&mut budget)
        .unwrap();
    assert!(
        Periodic::new(result.values(), rate, finite(0))
            .unwrap()
            .evaluate()
            .is_err()
    );
    let affine = result.audit().affine(&mut budget).unwrap();
    let words = affine.audit().words();
    assert_eq!(
        integer(affine.slope_numerator()),
        expected(Words {
            source: words.derivative,
            derivative: &[0; 3],
            right_rate: words.right_rate,
            left_rate: words.left_rate,
        })
    );
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn affine_report_keeps_subnormal_intercept_when_its_slope_is_zero() {
    use navier::reference::transport::periodic::Periodic;
    let source = [1, 1_u64 << 63, 0].map(finite);
    let mut budget = AuditBudget::new(2);
    let result = Periodic::new(&source, finite(1), finite(1_u64 << 63))
        .unwrap()
        .evaluate_audited(&mut budget)
        .unwrap();
    let affine = result.audit().affine(&mut budget).unwrap();
    assert_eq!(integer(affine.audit().numerator()), BigUint::from(2_u8));
    assert!(affine.slope_numerator().is_zero());
    assert_eq!(affine.audit().words().left_rate, 1_u64 << 63);
    assert_eq!(budget.remaining(), 0);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(16))]

    #[test]
    fn rounded_reference_audit_matches_exact_integer_oracle(
        source in prop::collection::vec((any::<u64>(), 1000_u64..1040), 3..=64),
        right in (any::<u64>(), 1000_u64..1040),
        left in (any::<u64>(), 1000_u64..1040),
    ) {
        use navier::reference::transport::periodic::Periodic;
        let source: Vec<_> = source.into_iter().map(|(bits, exponent)| finite(
            (bits & ((1_u64 << 63) | ((1_u64 << 52) - 1))) | (exponent << 52)
        )).collect();
        let rate = |(bits, exponent): (u64, u64)| finite((bits & ((1_u64 << 52) - 1)) | (exponent << 52));
        let mut budget = AuditBudget::new(2);
        let result = Periodic::new(&source, rate(right), rate(left)).unwrap()
            .evaluate_audited(&mut budget).unwrap();
        let words = result.audit().words();
        prop_assert_eq!(integer(result.audit().numerator()), expected(words));
        prop_assert_eq!(words.source, source.iter().map(|v| v.to_bits()).collect::<Vec<_>>());
        prop_assert_eq!(words.derivative, result.values().iter().map(|v| v.to_bits()).collect::<Vec<_>>());
        prop_assert_eq!(budget.remaining(), 1);
        let affine = result.audit().affine(&mut budget).unwrap();
        prop_assert_eq!(integer(affine.slope_numerator()), expected(Words {
            source: words.derivative,
            derivative: &vec![0; source.len()],
            right_rate: words.right_rate,
            left_rate: words.left_rate,
        }));
        prop_assert_eq!(budget.remaining(), 0);
    }
}
