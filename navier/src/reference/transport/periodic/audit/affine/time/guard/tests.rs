use super::*;
use crate::reference::{
    operations::FiniteBinary64, rhs::AuditBudget, transport::periodic::Periodic,
};
use num_bigint::{BigInt, BigUint};
use proptest::prelude::*;

const SIGN: u64 = 1_u64 << 63;
const INFINITY: u64 = 0x7ff0_0000_0000_0000;

// Independent IEEE decoder onto the 2^-1074 lattice.
fn decoded(word: u64) -> BigInt {
    let exponent = (word >> 52) & 0x7ff;
    assert_ne!(exponent, 0x7ff);
    let fraction = word & ((1_u64 << 52) - 1);
    let magnitude = if exponent == 0 {
        BigInt::from(fraction)
    } else {
        BigInt::from((1_u64 << 52) | fraction) << (exponent - 1) as usize
    };
    if word & SIGN == 0 {
        magnitude
    } else {
        -magnitude
    }
}

fn integer(register: &Register<132>) -> BigInt {
    let bytes: Vec<_> = register
        .limbs()
        .iter()
        .flat_map(|word| word.to_le_bytes())
        .collect();
    BigInt::from(BigUint::from_bytes_le(&bytes))
}

fn oracle(
    source: u64,
    derivative: u64,
    duration: u64,
    radius: &Register<132>,
    threshold: u64,
) -> bool {
    let slope = decoded(derivative).max(BigInt::from(0));
    let gap = ((decoded(threshold) - decoded(source)) << 1074) - decoded(duration) * slope;
    integer(radius) < gap << 2149
}

fn check(
    source: u64,
    derivative: u64,
    duration: u64,
    radius: &Register<132>,
    threshold: u64,
) -> bool {
    let retained = radius.clone();
    let result = below(
        Finite::from_bits(source).unwrap(),
        Finite::from_bits(derivative).unwrap(),
        Nonnegative::from_bits(duration).unwrap(),
        radius,
        Finite::from_bits(threshold).unwrap(),
    )
    .unwrap();
    assert_eq!(
        result,
        oracle(source, derivative, duration, radius, threshold)
    );
    assert_eq!(*radius, retained);
    result
}

fn finite(value: f64) -> FiniteBinary64 {
    FiniteBinary64::from_bits(value.to_bits()).unwrap()
}

fn duration(value: f64) -> Duration {
    Duration::from_bits(value.to_bits()).unwrap()
}

fn threshold(value: f64) -> Threshold {
    Threshold::from_bits(value.to_bits()).unwrap()
}

fn admitted_value(value: Finite) -> BigInt {
    let (significand, shift) = value.magnitude().parts();
    let magnitude = BigInt::from(significand) << shift;
    if value.is_negative() {
        -magnitude
    } else {
        magnitude
    }
}

#[test]
fn guard_word_admission_covers_ieee_boundaries() {
    for field in [
        CellGuardField::Source,
        CellGuardField::Derivative,
        CellGuardField::Threshold,
    ] {
        for magnitude in [0, 1, (1_u64 << 52) - 1, 1_u64 << 52, INFINITY - 1] {
            for word in [magnitude, SIGN | magnitude] {
                let value = super::finite(word, field, usize::MAX).unwrap();
                assert_eq!(admitted_value(value), decoded(word));
                assert_eq!(value.is_negative(), magnitude != 0 && word & SIGN != 0);
            }
        }
    }
}

#[test]
fn nonfinite_guard_word_preserves_field_and_cell() {
    for field in [
        CellGuardField::Source,
        CellGuardField::Derivative,
        CellGuardField::Threshold,
    ] {
        for cell in [0, 65, usize::MAX] {
            for magnitude in [INFINITY, INFINITY | 1, INFINITY | (1_u64 << 51), SIGN - 1] {
                for word in [magnitude, SIGN | magnitude] {
                    assert_eq!(
                        super::finite(word, field, cell),
                        Err(CellGuardError::Nonfinite { field, cell })
                    );
                }
            }
        }
    }
}

#[test]
fn strict_equality_and_next_quantum() {
    let zero = Register::ZERO;
    assert!(!check(1.0_f64.to_bits(), 0, 0, &zero, 1.0_f64.to_bits()));
    let one = super::place(
        &Register::from_limbs({
            let mut limbs = [0; 66];
            limbs[33] = 1_u64 << 36;
            limbs
        }),
        2149,
    );
    assert!(!check(0, 0, 0, &one, 1.0_f64.to_bits()));
    let mut below_one = one;
    below_one.subtract(&Register::from_limbs({
        let mut limbs = [0; 132];
        limbs[0] = 1;
        limbs
    }));
    assert!(check(0, 0, 0, &below_one, 1.0_f64.to_bits()));
}

#[test]
fn negative_slope_uses_initial_maximum_and_signed_zeros() {
    for slope in [(-1.0_f64).to_bits(), SIGN, 0] {
        for time in [SIGN, 0, f64::MAX.to_bits()] {
            assert!(!check(
                1.0_f64.to_bits(),
                slope,
                time,
                &Register::ZERO,
                1.0_f64.to_bits()
            ));
            assert!(check(
                (-1.0_f64).to_bits(),
                slope,
                time,
                &Register::ZERO,
                SIGN
            ));
        }
    }
}

#[test]
fn exact_products_cover_subnormals_and_values_beyond_float_range() {
    assert!(check(SIGN | 1, 1, 1, &Register::ZERO, 0));
    assert!(!check(
        0,
        f64::MAX.to_bits(),
        f64::MAX.to_bits(),
        &Register::ZERO,
        f64::MAX.to_bits()
    ));
    assert!(check(
        f64::MIN.to_bits(),
        f64::MIN.to_bits(),
        f64::MAX.to_bits(),
        &Register::ZERO,
        f64::MAX.to_bits()
    ));
    assert!(!check(
        f64::MIN.to_bits(),
        0,
        0,
        &Register::from_limbs([u64::MAX; 132]),
        f64::MAX.to_bits()
    ));
}

#[test]
fn directed_euler_segment_retains_audit_and_inherited_radius() {
    let source = [finite(1.0), finite(0.0), finite(0.0)];
    let model = Periodic::new(&source, finite(1.0), finite(0.0)).unwrap();
    let mut rhs = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut rhs).unwrap();
    let affine = derivative.audit().affine(&mut rhs).unwrap();
    let bound = affine.bound(duration(1.0 / 8.0));
    let inherited = AmountRadius::ZERO;
    let mut work = CellGuardBudget::new(2);
    let reading = bound
        .check_cell_guard(1, &inherited, threshold(3.0 / 16.0), &mut work)
        .unwrap();
    assert_eq!(reading.conclusion(), CellGuardConclusion::StrictlyBelow);
    assert!(std::ptr::eq(reading.audit(), derivative.audit()));
    assert!(std::ptr::eq(reading.inherited(), &inherited));
    assert_eq!(reading.local_numerator(), bound.numerator());
    assert_eq!(reading.total_radius().numerator(), bound.numerator());
    assert_eq!(reading.duration(), duration(1.0 / 8.0));
    assert_eq!(reading.cell(), 1);
    assert_eq!(reading.threshold(), threshold(3.0 / 16.0));
    // Source 0, positive slope 1, radius 1/32: the exact upper bound is 5/32.
    let equality = bound
        .check_cell_guard(1, &inherited, threshold(5.0 / 32.0), &mut work)
        .unwrap();
    assert_eq!(equality.conclusion(), CellGuardConclusion::Unresolved);
    assert_eq!(work.remaining(), 0);
    assert_eq!(rhs.remaining(), 0);
}

#[test]
fn inherited_uncertainty_cannot_be_erased_by_zero_duration() {
    let source = [finite(1.0); 3];
    let model = Periodic::new(&source, finite(1.0), finite(1.0)).unwrap();
    let mut rhs = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut rhs).unwrap();
    let affine = derivative.audit().affine(&mut rhs).unwrap();
    let inherited = AmountRadius::ZERO
        .after_delay(&Register::from_limbs([u64::MAX; 132]))
        .unwrap();
    let retained = inherited.clone();
    for h in [0.0, -0.0, 1.0] {
        let bound = affine.bound(duration(h));
        let reading = bound
            .check_cell_guard(0, &inherited, threshold(2.0), &mut CellGuardBudget::new(1))
            .unwrap();
        assert_eq!(reading.conclusion(), CellGuardConclusion::Unresolved);
        assert_eq!(reading.total_radius(), &inherited);
    }
    assert_eq!(inherited, retained);
}

#[test]
fn refusal_retains_work_debits_and_shared_inputs() {
    let source = [finite(1.0), finite(0.0), finite(0.0)];
    let model = Periodic::new(&source, finite(1.0), finite(0.0)).unwrap();
    let mut rhs = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut rhs).unwrap();
    let affine = derivative.audit().affine(&mut rhs).unwrap();
    let bound = affine.bound(duration(1.0));
    let inherited = AmountRadius::ZERO
        .after_delay(&Register::from_limbs([u64::MAX; 132]))
        .unwrap();
    let retained = inherited.clone();
    let local = bound.numerator().clone();
    let mut work = CellGuardBudget::new(2);
    assert!(matches!(
        bound.check_cell_guard(3, &inherited, threshold(2.0), &mut work),
        Err(CellGuardError::Cell { cell: 3, cells: 3 })
    ));
    assert_eq!(work.remaining(), 1);
    assert!(matches!(
        bound.check_cell_guard(1, &inherited, threshold(2.0), &mut work),
        Err(CellGuardError::History(HistoryError::Capacity { .. }))
    ));
    assert_eq!(work.remaining(), 0);
    assert!(matches!(
        bound.check_cell_guard(usize::MAX, &inherited, threshold(2.0), &mut work),
        Err(CellGuardError::Exhausted)
    ));
    assert_eq!(inherited, retained);
    assert_eq!(bound.numerator(), &local);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(48))]

    #[test]
    fn guard_word_admission_matches_independent_ieee_classification(
        word in any::<u64>(),
        selector in 0_u8..3,
        cell in any::<usize>(),
    ) {
        let field = match selector {
            0 => CellGuardField::Source,
            1 => CellGuardField::Derivative,
            _ => CellGuardField::Threshold,
        };
        let result = super::finite(word, field, cell);
        if (word >> 52) & 0x7ff == 0x7ff {
            prop_assert_eq!(result, Err(CellGuardError::Nonfinite { field, cell }));
        } else {
            let value = result.unwrap();
            prop_assert_eq!(admitted_value(value), decoded(word));
        }
    }

    #[test]
    fn exact_comparison_matches_independent_signed_integer_oracle(
        source in (0_u64..INFINITY, any::<bool>()),
        slope in (0_u64..INFINITY, any::<bool>()),
        time in 0_u64..INFINITY,
        threshold in (0_u64..INFINITY, any::<bool>()),
        limbs in prop::collection::vec(any::<u64>(), 132),
    ) {
        let word = |(magnitude, negative): (u64, bool)| magnitude | if negative { SIGN } else { 0 };
        let radius = Register::from_limbs(limbs.try_into().unwrap());
        check(word(source), word(slope), time, &radius, word(threshold));
        // Also exercise small radii rather than only full-width unresolved cases.
        check(word(source), word(slope), time, &Register::ZERO, word(threshold));
    }
}
