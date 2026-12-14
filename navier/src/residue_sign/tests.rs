use super::{Limits, MAX_MODULI, MAX_TERMS, Modulus, Refusal, Scale, Sign, Term, certify_sign};
use core::{cmp::Ordering, num::NonZeroU64};
use num_bigint::BigUint;
use num_rational::BigRational;
use proptest::prelude::*;

const LARGE_LIMITS: Limits = Limits {
    read_words: 100_000,
    rounds: 512,
};

const WRAP_SCHEDULE: [Modulus; 4] = [lane(3, 1), lane(5, 1), lane(7, 2), lane(11, 2)];

const WIDE_SCHEDULE: [Modulus; 4] = [
    lane(u64::MAX, 13_505_651_911_108_778_861),
    lane(u64::MAX - 2, 8_564_559_748_508_006_106),
    lane(u64::MAX - 4, 1_647_030_720_866_924_251),
    lane(7, 5),
];

const fn lane(modulus: u64, cofactor_inverse: u64) -> Modulus {
    Modulus {
        modulus,
        cofactor_inverse,
    }
}

fn nonzero(value: u64) -> NonZeroU64 {
    NonZeroU64::new(value).unwrap()
}

fn term(numerator: i64, denominator: u64) -> Term {
    Term {
        numerator,
        denominator: nonzero(denominator),
    }
}

#[test]
fn coverage_follows_the_selected_scale() {
    let terms = [term(1, 15), term(-1, 15)];
    let candidate = term(1, 15);
    let schedule = [lane(3, 2), lane(5, 2)];

    // On the raw product scale, -225 vanishes in both lanes and the bound is 675.
    // On the common scale, the same source has discrepancy -1 and bound 3.
    assert!(matches!(
        certify_sign(&terms, candidate, Scale::Product, &schedule, LARGE_LIMITS),
        Err(Refusal::InsufficientCoverage)
    ));
    let certificate = certify_sign(
        &terms,
        candidate,
        Scale::Common(nonzero(15)),
        &schedule,
        LARGE_LIMITS,
    )
    .unwrap();
    assert_eq!(certificate.sign(), Sign::Negative);
}

#[test]
fn common_scale_checks_every_denominator_even_at_zero() {
    let scale = Scale::Common(nonzero(2));
    assert!(matches!(
        certify_sign(
            &[term(0, 3)],
            term(0, 2),
            scale,
            &WRAP_SCHEDULE,
            LARGE_LIMITS
        ),
        Err(Refusal::IncompatibleScale { index: 0 })
    ));
    assert!(matches!(
        certify_sign(
            &[term(1, 2)],
            term(0, 3),
            scale,
            &WRAP_SCHEDULE,
            LARGE_LIMITS
        ),
        Err(Refusal::IncompatibleScale { index: 1 })
    ));
}

#[test]
fn signed_coverage_is_strict() {
    let candidate = term(-3, 1);
    assert!(matches!(
        certify_sign(
            &[],
            candidate,
            Scale::Product,
            &[lane(2, 1), lane(3, 2)],
            LARGE_LIMITS
        ),
        Err(Refusal::InsufficientCoverage)
    ));
    let certificate =
        certify_sign(&[], candidate, Scale::Product, &[lane(7, 1)], LARGE_LIMITS).unwrap();
    assert_eq!(certificate.sign(), Sign::Positive);
}

#[test]
fn schedule_is_checked_before_certifying_zero() {
    let check = |schedule: &[Modulus]| {
        certify_sign(&[], term(0, 1), Scale::Product, schedule, LARGE_LIMITS)
    };
    assert!(check(&[]).is_err());
    for modulus in [0, 1] {
        assert!(matches!(
            check(&[lane(modulus, 1)]),
            Err(Refusal::InvalidModulus { index: 0 })
        ));
    }
    for invalid_schedule in [[lane(5, 1), lane(5, 1)], [lane(6, 1), lane(9, 1)]] {
        assert!(matches!(
            check(&invalid_schedule),
            Err(Refusal::InvalidInverse { .. })
        ));
    }
    assert!(matches!(
        check(&[lane(3, 2), lane(5, 1)]),
        Err(Refusal::InvalidInverse { index: 1 })
    ));
    assert_eq!(check(&[lane(4, 1), lane(9, 7)]).unwrap().sign(), Sign::Zero);
}

#[test]
fn smallest_signed_word_can_be_a_term_or_candidate() {
    let schedule = [lane(2, 1), lane(u64::MAX, 1 << 63)];
    let smallest = term(i64::MIN, 1);
    let candidate = certify_sign(&[], smallest, Scale::Product, &schedule, LARGE_LIMITS).unwrap();
    assert_eq!(candidate.sign(), Sign::Positive);
    let source = certify_sign(
        &[smallest],
        term(0, 1),
        Scale::Product,
        &schedule,
        LARGE_LIMITS,
    )
    .unwrap();
    assert_eq!(source.sign(), Sign::Negative);
}

#[test]
fn raw_bound_and_schedule_product_can_both_exceed_128_bits() {
    let denominator = u64::MAX;
    let terms = [term(i64::MAX, denominator), term(i64::MIN, denominator)];
    let candidate = term(i64::MAX, denominator);
    let bound = BigUint::from(denominator).pow(2)
        * (BigUint::from(i64::MAX.unsigned_abs()) * 2_u8 + BigUint::from(i64::MIN.unsigned_abs()));
    let short_schedule = [
        lane(denominator, 2_305_843_009_213_693_952),
        lane(denominator - 2, 4_611_686_018_427_387_903),
        lane(denominator - 4, 11_529_215_046_068_469_757),
    ];
    let short_product: BigUint = short_schedule
        .iter()
        .map(|lane| BigUint::from(lane.modulus))
        .product();
    assert!(bound.bits() > 128 && short_product.bits() > 128);
    assert!(short_product < &bound * 2_u8);
    assert!(&bound * 2_u8 < short_product * 7_u8);

    assert!(matches!(
        certify_sign(
            &terms,
            candidate,
            Scale::Product,
            &short_schedule,
            LARGE_LIMITS
        ),
        Err(Refusal::InsufficientCoverage)
    ));
    let certificate = certify_sign(
        &terms,
        candidate,
        Scale::Product,
        &WIDE_SCHEDULE,
        LARGE_LIMITS,
    )
    .unwrap();
    assert_eq!(certificate.sign(), Sign::Negative);
}

#[test]
fn coverage_fallback_charges_each_modulus_read() {
    let schedule = [lane(5, 1), lane(11, 9)];
    let check = |numerator, read_words| {
        let terms = [term(numerator, 1), term(-numerator, 1)];
        certify_sign(
            &terms,
            term(0, 1),
            Scale::Product,
            &schedule,
            Limits {
                read_words,
                rounds: 0,
            },
        )
    };
    // Twice the bounds are 28 and 32. The floor-log bound certifies M >= 32,
    // so the second case needs to read both moduli to prove strict coverage.
    let floor = check(7, LARGE_LIMITS.read_words).unwrap();
    let fallback = check(8, LARGE_LIMITS.read_words).unwrap();
    assert_eq!(floor.sign(), Sign::Zero);
    assert_eq!(fallback.sign(), Sign::Zero);
    let fallback_cost = fallback.usage().read_words;
    assert_eq!(fallback_cost, floor.usage().read_words + 2);
    assert!(matches!(
        check(8, fallback_cost - 1),
        Err(Refusal::ReadLimit { .. })
    ));
}

#[test]
fn input_lengths_and_raw_magnitude_capacity_are_checked() {
    let candidate = term(0, 1);
    let schedule = [lane(131, 1)];
    let oversized_terms = vec![term(0, 1); MAX_TERMS + 1];
    let oversized_schedule = [lane(3, 1); MAX_MODULI + 1];
    let no_reads = Limits {
        read_words: 0,
        rounds: 0,
    };
    assert_eq!(
        certify_sign(
            &oversized_terms,
            candidate,
            Scale::Product,
            &schedule,
            no_reads
        ),
        Err(Refusal::TooManyTerms)
    );
    assert_eq!(
        certify_sign(
            &[],
            candidate,
            Scale::Product,
            &oversized_schedule,
            no_reads
        ),
        Err(Refusal::ScheduleSize)
    );

    let wide_terms = [term(1, u64::MAX); 65];
    assert_eq!(
        certify_sign(
            &wide_terms,
            candidate,
            Scale::Product,
            &schedule,
            LARGE_LIMITS
        ),
        Err(Refusal::MagnitudeCapacity)
    );
    let common = Scale::Common(nonzero(u64::MAX));
    let certificate =
        certify_sign(&wide_terms, candidate, common, &schedule, LARGE_LIMITS).unwrap();
    assert_eq!(certificate.sign(), Sign::Positive);
}

#[test]
fn zero_uses_no_fraction_rounds_but_requires_read_budget() {
    let terms = [term(1, 15), term(-1, 15)];
    let schedule = [lane(3, 2), lane(5, 2)];
    let limits = Limits {
        rounds: 0,
        ..LARGE_LIMITS
    };
    let scale = Scale::Common(nonzero(15));
    let certificate = certify_sign(&terms, term(0, 15), scale, &schedule, limits).unwrap();
    assert_eq!(certificate.sign(), Sign::Zero);
    assert_eq!(certificate.usage().rounds, 0);
    assert!(certificate.usage().read_words > 0);
    assert!(matches!(
        certify_sign(
            &terms,
            term(0, 15),
            scale,
            &schedule,
            Limits {
                read_words: 0,
                rounds: 0
            },
        ),
        Err(Refusal::ReadLimit { .. })
    ));
    assert!(matches!(
        certify_sign(&terms, term(1, 15), scale, &schedule, limits),
        Err(Refusal::RoundLimit { .. })
    ));
}

#[test]
fn reads_and_rounds_can_use_the_exact_budget() {
    let schedule = [lane(3, 2), lane(7, 6), lane(2, 1)];
    let check = |limits| certify_sign(&[], term(-10, 1), Scale::Product, &schedule, limits);

    // Admission reads 2 source words, 6 for ranges, 12 for cofactors, 2 for
    // fallback coverage, and 12 for residue initialization. Fallback stops
    // at 3 * 7 > 2 * 10. The positive round reads 6 more retained words.
    let exact = Limits {
        read_words: 40,
        rounds: 1,
    };
    let certificate = check(exact).unwrap();
    assert_eq!(certificate.sign(), Sign::Positive);
    assert_eq!(certificate.usage().read_words, 40);
    assert_eq!(certificate.usage().rounds, 1);
    assert_eq!(
        check(Limits {
            read_words: 21,
            ..exact
        }),
        Err(Refusal::ReadLimit {
            limit: 21,
            used: 21,
            needed: 1
        })
    );
    assert_eq!(
        check(Limits {
            read_words: 39,
            ..exact
        }),
        Err(Refusal::ReadLimit {
            limit: 39,
            used: 34,
            needed: 6
        })
    );
    assert_eq!(
        check(Limits { rounds: 0, ..exact }),
        Err(Refusal::RoundLimit { used: 0 })
    );
}

#[test]
fn strict_crossings_preserve_sign_at_the_seam_and_flip_at_the_midpoint() {
    // The modulus product is 1155. Values ±1 start near the seam, and doubling
    // ±577 across the midpoint produces the class of ∓1.
    for (value, sign) in [
        (1, Sign::Positive),
        (-1, Sign::Negative),
        (577, Sign::Positive),
        (-577, Sign::Negative),
    ] {
        let check =
            |limits| certify_sign(&[], term(-value, 1), Scale::Product, &WRAP_SCHEDULE, limits);
        assert!(matches!(
            check(Limits {
                rounds: 1,
                ..LARGE_LIMITS
            }),
            Err(Refusal::RoundLimit { .. })
        ));
        assert_eq!(check(LARGE_LIMITS).unwrap().sign(), sign);
    }
}

#[test]
fn a_half_open_enclosure_can_touch_the_seam_or_midpoint() {
    let schedule = [lane(3, 2), lane(5, 1), lane(7, 1)];
    let limits = Limits {
        rounds: 1,
        ..LARGE_LIMITS
    };
    // On the 32-point grid, the four enclosures are [0,3), [29,32), [16,19), and [13,16).
    for (value, sign) in [
        (3, Sign::Positive),
        (-7, Sign::Negative),
        (-50, Sign::Negative),
        (45, Sign::Positive),
    ] {
        let certificate =
            certify_sign(&[], term(-value, 1), Scale::Product, &schedule, limits).unwrap();
        assert_eq!(certificate.sign(), sign);
        assert_eq!(certificate.usage().rounds, 1);
    }
}

fn rational(term: Term) -> BigRational {
    BigRational::new(term.numerator.into(), term.denominator.get().into())
}

fn divisor_of_sixty() -> impl Strategy<Value = u64> {
    prop::sample::select(vec![1, 2, 3, 4, 5, 6, 10, 12, 15, 20, 30, 60])
}

proptest! {
    #![proptest_config(ProptestConfig {
        failure_persistence: None,
        ..ProptestConfig::with_cases(64)
    })]

    #[test]
    fn both_scales_agree_with_exact_rational_subtraction(
        source in prop::collection::vec((any::<i64>(), divisor_of_sixty()), 0..10),
        numerator in any::<i64>(),
        denominator in divisor_of_sixty(),
    ) {
        let terms: Vec<_> = source.into_iter().map(|(num, den)| term(num, den)).collect();
        let candidate = term(numerator, denominator);
        let discrepancy = terms.iter().copied().map(rational).sum::<BigRational>() - rational(candidate);
        let expected = match discrepancy.cmp(&BigRational::default()) {
            Ordering::Less => Sign::Negative,
            Ordering::Equal => Sign::Zero,
            Ordering::Greater => Sign::Positive,
        };
        for scale in [Scale::Product, Scale::Common(nonzero(60))] {
            let certificate = certify_sign(&terms, candidate, scale, &WIDE_SCHEDULE, LARGE_LIMITS)
                .unwrap();
            prop_assert_eq!(certificate.sign(), expected);
        }
    }
}
