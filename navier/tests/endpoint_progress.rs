use navier::{
    NumericalError,
    periodic::{EndpointAssessmentError, PeriodicTransport},
    reference::{
        Register,
        duration::Duration,
        rhs::{AuditBudget, AuditError},
        transport::periodic::{
            InputError,
            audit::{
                AuditedError, EndpointAuditError, EndpointBudget, EndpointConclusion,
                EndpointError, EndpointField, EndpointLimit,
            },
        },
    },
};
use num_bigint::{BigInt, BigUint};
use proptest::prelude::*;

fn units(word: u64) -> BigInt {
    let exponent = (word >> 52) & 0x7ff;
    let fraction = word & ((1 << 52) - 1);
    let magnitude = if exponent == 0 {
        BigInt::from(fraction)
    } else {
        BigInt::from((1 << 52) | fraction) << (exponent - 1) as usize
    };
    if word >> 63 == 0 {
        magnitude
    } else {
        -magnitude
    }
}

fn integer<const N: usize>(value: &Register<N>) -> BigUint {
    BigUint::from_bytes_le(
        &value
            .limbs()
            .iter()
            .flat_map(|limb| limb.to_le_bytes())
            .collect::<Vec<_>>(),
    )
}

fn check_assessment(
    cells: usize,
    source_words: &[u64],
    candidate_words: &[u64],
    duration: Duration,
    limit: EndpointLimit,
    credits: (usize, usize),
) {
    let model = PeriodicTransport::new(cells, cells as f64, 0.0, 0.0).unwrap();
    let source: Vec<_> = source_words.iter().copied().map(f64::from_bits).collect();
    let candidate: Vec<_> = candidate_words
        .iter()
        .copied()
        .map(f64::from_bits)
        .collect();
    let mut rhs = AuditBudget::new(credits.0);
    let mut endpoint = EndpointBudget::new(credits.1);
    let result = model.assess_endpoint(
        &source,
        &candidate,
        duration,
        limit,
        &mut rhs,
        &mut endpoint,
    );
    let preflight = if cells > 64 {
        Some(EndpointAssessmentError::Input(InputError::Dimension {
            actual: cells,
        }))
    } else if source.len() != cells || candidate.len() != cells {
        Some(EndpointAssessmentError::Numerical(NumericalError::Shape {
            expected: cells,
            actual: if source.len() != cells {
                source.len()
            } else {
                candidate.len()
            },
        }))
    } else if source.iter().any(|value| !value.is_finite()) {
        Some(EndpointAssessmentError::Numerical(
            NumericalError::Nonfinite,
        ))
    } else {
        None
    };
    if let Some(expected) = preflight {
        match (result, expected) {
            (
                Err(EndpointAssessmentError::Input(actual)),
                EndpointAssessmentError::Input(expected),
            ) => {
                assert_eq!(actual, expected);
            }
            (
                Err(EndpointAssessmentError::Numerical(actual)),
                EndpointAssessmentError::Numerical(expected),
            ) => assert_eq!(actual, expected),
            (actual, expected) => panic!("expected {expected:?}, received {actual:?}"),
        }
        assert_eq!((rhs.remaining(), endpoint.remaining()), credits);
        return;
    }

    assert_eq!(rhs.remaining(), credits.0.saturating_sub(2));
    assert_eq!(
        endpoint.remaining(),
        credits.1.saturating_sub(usize::from(credits.0 >= 2))
    );
    let refused = if credits.0 == 0 {
        Some(EndpointAuditError::Derivative(AuditedError::Audit(
            AuditError::Exhausted,
        )))
    } else if credits.0 == 1 {
        Some(EndpointAuditError::Affine(AuditError::Exhausted))
    } else if credits.1 == 0 {
        Some(EndpointAuditError::Endpoint(EndpointError::Exhausted))
    } else {
        candidate
            .iter()
            .position(|value| !value.is_finite())
            .map(|cell| {
                EndpointAuditError::Endpoint(EndpointError::Nonfinite {
                    field: EndpointField::Candidate,
                    cell,
                })
            })
    };
    if let Some(expected) = refused {
        match result {
            Err(EndpointAssessmentError::Audit(actual)) => assert_eq!(actual, expected),
            actual => panic!("expected {expected:?}, received {actual:?}"),
        }
        return;
    }

    // A zero generator leaves the exact endpoint equal to the source at every duration.
    let distance: BigUint = source_words
        .iter()
        .zip(candidate_words)
        .map(|(&source, &candidate)| (units(candidate) - units(source)).magnitude().clone())
        .sum();
    let expected = distance << 3223;
    let report = result.unwrap();
    assert_eq!(integer(report.numerator()), expected);
    assert_eq!(
        report.conclusion(),
        if expected <= units(limit.to_bits()).magnitude() << 3223 {
            EndpointConclusion::WithinLimit
        } else {
            EndpointConclusion::Inconclusive
        }
    );
    assert_eq!(report.audit().words().source, source_words);
    assert_eq!(report.candidate(), candidate_words);
    assert_eq!(report.duration(), duration);
    assert_eq!(report.limit(), limit);
}

#[test]
fn maximal_signed_distance_and_refusal_priority_preserve_spent_credit() {
    for cells in [3, 64, 65] {
        for credits in [
            (0, 0),
            (0, 1),
            (1, 1),
            (2, 0),
            (2, 1),
            (usize::MAX, usize::MAX),
        ] {
            let source = vec![(-f64::MAX).to_bits(); cells];
            let candidate = vec![f64::MAX.to_bits(); cells];
            let duration = Duration::from_bits(f64::MAX.to_bits()).unwrap();
            let limit = EndpointLimit::from_bits(f64::MAX.to_bits()).unwrap();
            check_assessment(cells, &source, &candidate, duration, limit, credits);
            let mut invalid = candidate.clone();
            invalid[0] = f64::INFINITY.to_bits();
            invalid[cells - 1] = f64::NAN.to_bits();
            check_assessment(cells, &source, &invalid, duration, limit, credits);
            check_assessment(cells, &invalid, &candidate, duration, limit, credits);
            check_assessment(
                cells,
                &invalid[..cells - 1],
                &invalid,
                duration,
                limit,
                credits,
            );
            check_assessment(
                cells,
                &invalid,
                &invalid[..cells - 1],
                duration,
                limit,
                credits,
            );
        }
    }
}

fn admitted_word() -> impl Strategy<Value = u64> {
    prop_oneof![0_u64..0x7ff0_0000_0000_0000, Just(1 << 63)]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(32))]

    #[test]
    fn arbitrary_words_shapes_and_credits_return_an_ordinary_decision(
        pairs in prop::collection::vec((any::<u64>(), any::<u64>()), 3..66),
        shorten_source in any::<bool>(),
        shorten_candidate in any::<bool>(),
        duration in admitted_word(),
        limit in admitted_word(),
        rhs in prop_oneof![0usize..3, Just(usize::MAX)],
        endpoint in prop_oneof![0usize..2, Just(usize::MAX)],
    ) {
        let (mut source, mut candidate): (Vec<_>, Vec<_>) = pairs.iter().copied().unzip();
        source.truncate(pairs.len() - usize::from(shorten_source));
        candidate.truncate(pairs.len() - usize::from(shorten_candidate));
        check_assessment(pairs.len(), &source, &candidate,
            Duration::from_bits(duration).unwrap(), EndpointLimit::from_bits(limit).unwrap(),
            (rhs, endpoint));
    }

    #[test]
    fn finite_signed_fields_match_independent_exact_endpoints(
        pairs in prop::collection::vec(
            (0_u64..0x7ff0_0000_0000_0000, any::<bool>(),
             0_u64..0x7ff0_0000_0000_0000, any::<bool>()), 3..65),
        duration in admitted_word(),
        limit in admitted_word(),
    ) {
        let source: Vec<_> = pairs.iter().map(|&(word, negative, _, _)| word | (u64::from(negative) << 63)).collect();
        let candidate: Vec<_> = pairs.iter().map(|&(_, _, word, negative)| word | (u64::from(negative) << 63)).collect();
        check_assessment(pairs.len(), &source, &candidate,
            Duration::from_bits(duration).unwrap(), EndpointLimit::from_bits(limit).unwrap(),
            (usize::MAX, usize::MAX));
    }
}
