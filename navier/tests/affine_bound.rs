use navier::reference::{
    Register,
    duration::{Duration, DurationError},
    operations::FiniteBinary64,
    rhs::AuditBudget,
    transport::periodic::Periodic,
};
use num_bigint::BigUint;
use proptest::prelude::*;

fn integer<const N: usize>(value: &Register<N>) -> BigUint {
    BigUint::from_bytes_le(
        &value
            .limbs()
            .iter()
            .flat_map(|limb| limb.to_le_bytes())
            .collect::<Vec<_>>(),
    )
}

fn magnitude(word: u64) -> BigUint {
    let exponent = (word >> 52) & 0x7ff;
    let fraction = word & ((1 << 52) - 1);
    if exponent == 0 {
        BigUint::from(fraction)
    } else {
        BigUint::from((1 << 52) | fraction) << (exponent - 1) as usize
    }
}

fn finite(value: f64) -> FiniteBinary64 {
    FiniteBinary64::from_bits(value.to_bits()).unwrap()
}

#[test]
fn duration_preserves_words_and_refuses_nonfinite_before_negative() {
    for word in [
        0,
        1_u64 << 63,
        1,
        (1_u64 << 52) - 1,
        1_u64 << 52,
        f64::MAX.to_bits(),
    ] {
        assert_eq!(Duration::from_bits(word).unwrap().to_bits(), word);
    }
    for word in [
        f64::INFINITY.to_bits(),
        f64::NEG_INFINITY.to_bits(),
        f64::NAN.to_bits(),
        u64::MAX,
    ] {
        assert_eq!(Duration::from_bits(word), Err(DurationError::Nonfinite));
    }
    for word in [(-1.0_f64).to_bits(), (1_u64 << 63) | 1] {
        assert_eq!(Duration::from_bits(word), Err(DurationError::Negative));
    }
}

#[test]
fn exact_time_bound_retains_provenance_without_more_audit_credit() {
    let source = [finite(1.0), finite(0.0), finite(0.0)];
    let model = Periodic::new(&source, finite(1.0), finite(1.0)).unwrap();
    let mut budget = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut budget).unwrap();
    let residual = derivative.audit().affine(&mut budget).unwrap();
    for (word, expected) in [
        (0, BigUint::ZERO),
        (1_u64 << 63, BigUint::ZERO),
        (1, BigUint::from(12_u8) << 2148),
        (0.5_f64.to_bits(), BigUint::from(3_u8) << 4296),
        (1.0_f64.to_bits(), BigUint::from(6_u8) << 4297),
    ] {
        let bound = residual.bound(Duration::from_bits(word).unwrap());
        assert!(std::ptr::eq(bound.audit(), derivative.audit()));
        assert_eq!(bound.duration().to_bits(), word);
        assert_eq!(integer(bound.numerator()), expected);
    }
    assert_eq!(budget.remaining(), 0);
}

#[test]
fn maximal_duration_scales_a_coefficient_beyond_float_range() {
    let rate = f64::MAX / 4.0;
    let source = [finite(1.0), finite(0.0), finite(0.0)];
    let model = Periodic::new(&source, finite(rate), finite(0.0)).unwrap();
    let mut budget = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut budget).unwrap();
    assert!(
        Periodic::new(derivative.values(), finite(rate), finite(0.0))
            .unwrap()
            .evaluate()
            .is_err()
    );
    let residual = derivative.audit().affine(&mut budget).unwrap();
    let word = f64::MAX.to_bits();
    let bound = residual.bound(Duration::from_bits(word).unwrap());
    let time = magnitude(word);
    let expected = ((&time * integer(residual.audit().numerator())) << 1075)
        + &time * &time * integer(residual.slope_numerator());
    assert_eq!(integer(bound.numerator()), expected);
    assert!(expected.bits() > 8000);
    assert!(expected.bits() <= 8402);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn duration_admission_matches_the_stored_value(word in any::<u64>()) {
        let value = f64::from_bits(word);
        match Duration::from_bits(word) {
            Ok(duration) => {
                prop_assert!(value.is_finite() && value >= 0.0);
                prop_assert_eq!(duration.to_bits(), word);
            }
            Err(DurationError::Nonfinite) => prop_assert!(!value.is_finite()),
            Err(DurationError::Negative) => prop_assert!(value.is_finite() && value < 0.0),
        }
    }

    #[test]
    fn scaled_bound_matches_independent_integer_polynomial(
        source in prop::collection::vec(-1000.0_f64..1000.0, 3..65),
        right in 0.0_f64..100.0,
        left in 0.0_f64..100.0,
        word in 0_u64..0x7ff0_0000_0000_0000,
    ) {
        let source: Vec<_> = source.into_iter().map(finite).collect();
        let model = Periodic::new(&source, finite(right), finite(left)).unwrap();
        let mut budget = AuditBudget::new(2);
        let derivative = model.evaluate_audited(&mut budget).unwrap();
        let residual = derivative.audit().affine(&mut budget).unwrap();
        let bound = residual.bound(Duration::from_bits(word).unwrap());
        let time = magnitude(word);
        let expected = ((&time * integer(residual.audit().numerator())) << 1075)
            + &time * &time * integer(residual.slope_numerator());
        prop_assert_eq!(integer(bound.numerator()), expected);
        prop_assert_eq!(bound.duration().to_bits(), word);
        prop_assert_eq!(budget.remaining(), 0);
    }
}

#[test]
fn smallest_duration_retains_a_subnormal_intercept() {
    let source = [
        FiniteBinary64::from_bits(1).unwrap(),
        finite(0.0),
        finite(-0.0),
    ];
    let model = Periodic::new(&source, FiniteBinary64::from_bits(1).unwrap(), finite(0.0)).unwrap();
    let mut budget = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut budget).unwrap();
    let residual = derivative.audit().affine(&mut budget).unwrap();
    assert!(residual.slope_numerator().is_zero());
    let bound = residual.bound(Duration::from_bits(1).unwrap());
    assert_eq!(integer(bound.numerator()), BigUint::from(1_u8) << 1076);
}
