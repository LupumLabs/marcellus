use navier::reference::{
    Register,
    duration::Duration,
    operations::FiniteBinary64,
    rhs::AuditBudget,
    transport::periodic::{
        Periodic,
        audit::{EndpointBudget, EndpointError, EndpointField},
    },
};
use num_bigint::{BigInt, BigUint};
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

fn finite(value: f64) -> FiniteBinary64 {
    FiniteBinary64::from_bits(value.to_bits()).unwrap()
}

fn expected(source: &[u64], derivative: &[u64], candidate: &[u64], duration: u64) -> BigUint {
    let h = scaled(duration);
    source
        .iter()
        .zip(derivative)
        .zip(candidate)
        .map(|((&x, &d), &c)| {
            let error: BigInt = ((scaled(c) - scaled(x)) << 1074_usize) - &h * scaled(d);
            error.magnitude().clone()
        })
        .sum()
}

#[test]
fn exact_euler_candidate_keeps_only_the_affine_error() {
    let source = [finite(1.0), finite(0.0), finite(0.0)];
    let model = Periodic::new(&source, finite(1.0), finite(1.0)).unwrap();
    let mut budget = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut budget).unwrap();
    let candidate = [0.5_f64, 0.25, 0.25].map(f64::to_bits);
    let duration = Duration::from_bits(0.25_f64.to_bits()).unwrap();
    let mut endpoint_budget = EndpointBudget::new(1);
    let endpoint = {
        let residual = derivative.audit().affine(&mut budget).unwrap();
        let bound = residual.bound(duration);
        bound
            .audit_endpoint(&candidate, &mut endpoint_budget)
            .unwrap()
    };
    assert!(endpoint.jump_numerator().is_zero());
    assert_eq!(integer(endpoint.numerator()), BigUint::from(3_u8) << 4294);
    assert!(std::ptr::eq(endpoint.audit(), derivative.audit()));
    assert!(std::ptr::eq(
        endpoint.candidate().as_ptr(),
        candidate.as_ptr()
    ));
    assert_eq!(endpoint.duration(), duration);
    assert_eq!(endpoint_budget.remaining(), 0);
    assert_eq!(endpoint.candidate(), candidate);
}

#[test]
fn refusal_order_and_debit_are_stable() {
    let source = [finite(0.0); 3];
    let model = Periodic::new(&source, finite(0.0), finite(0.0)).unwrap();
    let mut audit_budget = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut audit_budget).unwrap();
    let residual = derivative.audit().affine(&mut audit_budget).unwrap();
    let bound = residual.bound(Duration::from_bits(0).unwrap());
    let mut budget = EndpointBudget::new(0);
    assert!(matches!(
        bound.audit_endpoint(&[], &mut budget),
        Err(EndpointError::Exhausted)
    ));
    let mut budget = EndpointBudget::new(1);
    assert!(matches!(
        bound.audit_endpoint(&[f64::NAN.to_bits()], &mut budget),
        Err(EndpointError::Shape {
            expected: 3,
            actual: 1
        })
    ));
    assert_eq!(budget.remaining(), 0);
    let mut budget = EndpointBudget::new(1);
    assert!(matches!(
        bound.audit_endpoint(
            &[0, f64::INFINITY.to_bits(), f64::NAN.to_bits()],
            &mut budget
        ),
        Err(EndpointError::Nonfinite {
            field: EndpointField::Candidate,
            cell: 1
        })
    ));
    assert_eq!(budget.remaining(), 0);
    assert!(bound.numerator().is_zero());
}

#[test]
fn subnormal_jump_is_aligned_without_rounding() {
    let source = [
        FiniteBinary64::from_bits(1).unwrap(),
        finite(-0.0),
        finite(0.0),
    ];
    let model = Periodic::new(&source, FiniteBinary64::from_bits(1).unwrap(), finite(0.0)).unwrap();
    let mut budget = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut budget).unwrap();
    let residual = derivative.audit().affine(&mut budget).unwrap();
    let bound = residual.bound(Duration::from_bits(1).unwrap());
    let candidate = [0, (-0.0_f64).to_bits(), 0];
    let endpoint = bound
        .audit_endpoint(&candidate, &mut EndpointBudget::new(1))
        .unwrap();
    assert_eq!(
        integer(endpoint.jump_numerator()),
        BigUint::from(1_u8) << 1074
    );
    assert_eq!(
        integer(endpoint.numerator()),
        (BigUint::from(1_u8) << 3223) + (BigUint::from(1_u8) << 1076)
    );
}

#[test]
fn jump_remains_exact_when_affine_values_exceed_float_range() {
    let source = [finite(1.0), finite(0.0), finite(0.0)];
    let model = Periodic::new(&source, finite(1.0), finite(1.0)).unwrap();
    let mut budget = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut budget).unwrap();
    let residual = derivative.audit().affine(&mut budget).unwrap();
    let bound = residual.bound(Duration::from_bits(f64::MAX.to_bits()).unwrap());
    let candidate = [(-f64::MAX).to_bits(), f64::MAX.to_bits(), 0];
    let endpoint = bound
        .audit_endpoint(&candidate, &mut EndpointBudget::new(1))
        .unwrap();
    let words = derivative.audit().words();
    let jump = expected(
        words.source,
        words.derivative,
        &candidate,
        f64::MAX.to_bits(),
    );
    assert_eq!(integer(endpoint.jump_numerator()), jump);
    assert_eq!(
        integer(endpoint.numerator()),
        integer(bound.numerator()) + (jump << 2149)
    );
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(24))]

    #[test]
    fn combined_bound_matches_independent_signed_integer_oracle(
        cells in prop::collection::vec((-1000.0_f64..1000.0, any::<u64>()), 3..65),
        right in 0.0_f64..100.0,
        left in 0.0_f64..100.0,
        duration in 0_u64..0x7ff0_0000_0000_0000,
    ) {
        let source: Vec<_> = cells.iter().map(|&(value, _)| finite(value)).collect();
        let candidate: Vec<_> = cells.iter().map(|&(_, word)| {
            if (word >> 52) & 0x7ff == 0x7ff { word - (1_u64 << 52) } else { word }
        }).collect();
        let model = Periodic::new(&source, finite(right), finite(left)).unwrap();
        let mut budget = AuditBudget::new(2);
        let derivative = model.evaluate_audited(&mut budget).unwrap();
        let residual = derivative.audit().affine(&mut budget).unwrap();
        let bound = residual.bound(Duration::from_bits(duration).unwrap());
        let mut budget = EndpointBudget::new(1);
        let endpoint = bound.audit_endpoint(&candidate, &mut budget).unwrap();
        let words = derivative.audit().words();
        let jump = expected(words.source, words.derivative, &candidate, duration);
        prop_assert_eq!(integer(endpoint.jump_numerator()), jump.clone());
        prop_assert_eq!(integer(endpoint.numerator()), integer(bound.numerator()) + (jump << 2149));
        prop_assert_eq!(endpoint.candidate(), candidate.as_slice());
        prop_assert_eq!(budget.remaining(), 0);
    }
}
