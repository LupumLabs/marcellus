use navier::reference::{
    Register,
    duration::Duration,
    operations::FiniteBinary64,
    rhs::AuditBudget,
    transport::periodic::{
        Periodic,
        audit::{EndpointBudget, EndpointConclusion, EndpointLimit, EndpointLimitError},
    },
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
fn limit_admission_retains_zeros_and_classifies_refusals() {
    for word in [0, 1 << 63, 1, (1 << 52) - 1, 1 << 52, f64::MAX.to_bits()] {
        assert_eq!(EndpointLimit::from_bits(word).unwrap().to_bits(), word);
    }
    for word in [0x7ff0_0000_0000_0000, 0xfff0_0000_0000_0000, u64::MAX] {
        assert_eq!(
            EndpointLimit::from_bits(word),
            Err(EndpointLimitError::Nonfinite)
        );
    }
    for word in [(1 << 63) | 1, (-1.0_f64).to_bits(), (-f64::MAX).to_bits()] {
        assert_eq!(
            EndpointLimit::from_bits(word),
            Err(EndpointLimitError::Negative)
        );
    }
}

#[test]
fn exact_equality_and_subnormal_excess_do_not_round_together() {
    let source = [finite(0.0); 3];
    let model = Periodic::new(&source, finite(0.0), finite(0.0)).unwrap();
    let mut budget = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut budget).unwrap();
    let residual = derivative.audit().affine(&mut budget).unwrap();
    let bound = residual.bound(Duration::from_bits(0).unwrap());
    let limit = EndpointLimit::from_bits(1.0_f64.to_bits()).unwrap();
    for (candidate, expected) in [
        (
            [1.0_f64.to_bits() - 1, 0, 0],
            EndpointConclusion::WithinLimit,
        ),
        ([1.0_f64.to_bits(), 0, 0], EndpointConclusion::WithinLimit),
        ([1.0_f64.to_bits(), 1, 0], EndpointConclusion::Inconclusive),
    ] {
        let mut endpoint_budget = EndpointBudget::new(1);
        let assessment = bound
            .audit_endpoint(&candidate, &mut endpoint_budget)
            .unwrap()
            .assess(limit);
        assert_eq!(assessment.conclusion(), expected);
        assert_eq!(assessment.limit(), limit);
        assert_eq!(assessment.bound().candidate(), candidate);
        assert!(std::ptr::eq(assessment.bound().audit(), derivative.audit()));
        assert_eq!(endpoint_budget.remaining(), 0);
    }
}

#[test]
fn threshold_placement_crosses_limbs_and_reaches_maximum_finite_limit() {
    let source = [finite(0.0); 3];
    let model = Periodic::new(&source, finite(0.0), finite(0.0)).unwrap();
    let mut budget = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut budget).unwrap();
    let residual = derivative.audit().affine(&mut budget).unwrap();
    let bound = residual.bound(Duration::from_bits(0).unwrap());
    let words = std::iter::once(1)
        .chain([0, 1, 40, 41, 42, 2045].map(|shift| ((shift + 1) << 52) | ((1 << 52) - 1)));
    for word in words {
        let limit = EndpointLimit::from_bits(word).unwrap();
        for extra in [0, 1] {
            let candidate = [word, extra, 0];
            let assessment = bound
                .audit_endpoint(&candidate, &mut EndpointBudget::new(1))
                .unwrap()
                .assess(limit);
            assert_eq!(
                assessment.conclusion(),
                if extra == 0 {
                    EndpointConclusion::WithinLimit
                } else {
                    EndpointConclusion::Inconclusive
                }
            );
        }
    }
}

#[test]
fn zero_limit_requires_an_exact_zero_bound() {
    let source = [finite(0.0); 3];
    let model = Periodic::new(&source, finite(0.0), finite(0.0)).unwrap();
    let mut budget = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut budget).unwrap();
    let residual = derivative.audit().affine(&mut budget).unwrap();
    let bound = residual.bound(Duration::from_bits(0).unwrap());
    for limit_word in [0, 1 << 63] {
        for candidate in [[0, 1 << 63, 0], [1, 0, 0]] {
            let assessment = bound
                .audit_endpoint(&candidate, &mut EndpointBudget::new(1))
                .unwrap()
                .assess(EndpointLimit::from_bits(limit_word).unwrap());
            assert_eq!(assessment.limit().to_bits(), limit_word);
            assert_eq!(
                assessment.conclusion(),
                if candidate[0] == 0 {
                    EndpointConclusion::WithinLimit
                } else {
                    EndpointConclusion::Inconclusive
                }
            );
        }
    }
}

#[test]
fn conservative_upper_bound_can_be_inconclusive_for_an_accurate_candidate() {
    let source = [finite(1.0), finite(0.0), finite(0.0)];
    let model = Periodic::new(&source, finite(1.0), finite(1.0)).unwrap();
    let mut budget = AuditBudget::new(2);
    let derivative = model.evaluate_audited(&mut budget).unwrap();
    let candidate = [1.0_f64.to_bits(), 0, 0];
    let assessment = {
        let residual = derivative.audit().affine(&mut budget).unwrap();
        let bound = residual.bound(Duration::from_bits(1.0_f64.to_bits()).unwrap());
        bound
            .audit_endpoint(&candidate, &mut EndpointBudget::new(1))
            .unwrap()
            .assess(EndpointLimit::from_bits(2.0_f64.to_bits()).unwrap())
    };
    assert_eq!(assessment.conclusion(), EndpointConclusion::Inconclusive);
    assert_eq!(
        integer(assessment.bound().numerator()),
        BigUint::from(10_u8) << 4297
    );
    // This three-cell ring has exact error 4/3 * (1 - exp(-3)), below the limit.
    let exact_error = (4.0 / 3.0) * (1.0 - (-3.0_f64).exp());
    assert!(exact_error < 2.0);
}

proptest! {
    #[test]
    fn limit_admission_matches_binary64(word in any::<u64>()) {
        let value = f64::from_bits(word);
        match EndpointLimit::from_bits(word) {
            Ok(limit) => {
                prop_assert!(value.is_finite() && value >= 0.0);
                prop_assert_eq!(limit.to_bits(), word);
            }
            Err(EndpointLimitError::Nonfinite) => prop_assert!(!value.is_finite()),
            Err(EndpointLimitError::Negative) => prop_assert!(value.is_finite() && value < 0.0),
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn comparison_matches_independent_integer_units(
        candidates in prop::collection::vec(0_u64..0x7ff0_0000_0000_0000, 3..65),
        duration in 0_u64..0x7ff0_0000_0000_0000,
        limit in 0_u64..0x7ff0_0000_0000_0000,
    ) {
        let mut source = vec![finite(0.0); candidates.len()];
        source[0] = finite(1.0);
        let model = Periodic::new(&source, finite(1.0), finite(1.0)).unwrap();
        let mut budget = AuditBudget::new(2);
        let derivative = model.evaluate_audited(&mut budget).unwrap();
        let residual = derivative.audit().affine(&mut budget).unwrap();
        let bound = residual.bound(Duration::from_bits(duration).unwrap());
        let endpoint = bound.audit_endpoint(&candidates, &mut EndpointBudget::new(1)).unwrap();
        let within = integer(endpoint.numerator()) <= magnitude(limit) << 3223;
        let assessment = endpoint.assess(EndpointLimit::from_bits(limit).unwrap());
        prop_assert_eq!(assessment.conclusion(), if within {
            EndpointConclusion::WithinLimit
        } else {
            EndpointConclusion::Inconclusive
        });
        prop_assert_eq!(assessment.bound().duration().to_bits(), duration);
        prop_assert_eq!(assessment.limit().to_bits(), limit);
    }
}
