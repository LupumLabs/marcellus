use super::*;
use navier::free_surface::response::piecewise_flow::charge::radius::{
    DimensionalRadius, RADIUS_MAX_EXPONENT, RadiusCandidates, RadiusRefusal, RadiusWordsV1,
    kernel::evaluate_radius, propose_radius,
};

fn exact(words: RadiusWordsV1) -> Q {
    if words.exponent >= 0 {
        Q::from_integer(BigInt::from(words.significand) << words.exponent as usize)
    } else {
        Q::new(
            BigInt::from(words.significand),
            BigInt::from(1) << (-words.exponent) as usize,
        )
    }
}

fn radius(significand: u64, exponent: i32) -> DimensionalRadius {
    DimensionalRadius::admit(RadiusWordsV1 {
        significand,
        exponent,
    })
    .unwrap()
}

fn varying(duration: f64) -> ExactCellCharge {
    let mut packet = empty([1.0; 6], duration);
    packet.stages[0][0].height[0] = 1.0_f64.to_bits();
    packet.stages[1][0].height[0] = 3.0_f64.to_bits();
    evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap()
}

#[test]
fn actual_radius_roots_and_sum_enclose_independent_rational_targets() {
    let cases = [
        (DimensionalRadius::ZERO, 0.1),
        (radius(3_u64 << 62, -63), 1.0 / 256.0),
        (radius(1_u64 << 63, -263), 1.0),
        (radius(1_u64 << 63, 137), 0.1),
    ];
    for (prior, duration) in cases {
        let charge = varying(duration);
        let before = (ratio(charge.momentum()), ratio(charge.kinematic()));
        let candidates = propose_radius(&prior, duration.to_bits(), &charge).unwrap();
        let assessed = evaluate_radius(&prior, duration.to_bits(), &charge, &candidates).unwrap();
        let a = exact(candidates.combined_root);
        let b = exact(candidates.kinematic_root);
        let next = exact(assessed.radius().words());
        let x = exact(prior.words());
        let first = &x * &x + &before.0 / q(4);
        let second = word(duration.to_bits()) * &before.1 / q(2);
        assert!(&a * &a >= first);
        assert!(&b * &b >= second);
        assert!(next >= &a + &b);
        for (upper, target) in [
            (candidates.combined_root, first),
            (candidates.kinematic_root, second),
        ] {
            let previous = RadiusWordsV1 {
                significand: upper.significand - 1,
                exponent: upper.exponent,
            };
            let value = exact(previous);
            assert!(&value * &value < target);
        }
        let previous = RadiusWordsV1 {
            significand: candidates.next.significand - 1,
            exponent: candidates.next.exponent,
        };
        assert!(exact(previous) < &a + &b);
        assert_eq!(
            before,
            (ratio(charge.momentum()), ratio(charge.kinematic()))
        );
        eprintln!(
            "actual radius {:?}; stats {:?}",
            assessed.radius().words(),
            assessed.statistics()
        );
    }
}

#[test]
fn exact_zero_and_no_charge_steps_preserve_radius_words_without_inflation() {
    let packet = empty([1.0; 6], 0.1);
    let charge = evaluate_cell(&packet, &DualNodeWords::ZERO).unwrap();
    for prior in [DimensionalRadius::ZERO, radius(3_u64 << 62, -63)] {
        let words = propose_radius(&prior, packet.duration, &charge).unwrap();
        let result = evaluate_radius(&prior, packet.duration, &charge, &words).unwrap();
        assert_eq!(result.radius().words(), prior.words());
    }
    let one = radius(1_u64 << 63, -63).words();
    let inflated = RadiusCandidates {
        combined_root: one,
        kinematic_root: RadiusWordsV1::ZERO,
        next: one,
    };
    assert!(matches!(
        evaluate_radius(
            &DimensionalRadius::ZERO,
            packet.duration,
            &charge,
            &inflated
        ),
        Err(RadiusRefusal::NonzeroForZero)
    ));
    let inflated_sum = RadiusCandidates {
        combined_root: RadiusWordsV1::ZERO,
        ..inflated
    };
    assert!(matches!(
        evaluate_radius(
            &DimensionalRadius::ZERO,
            packet.duration,
            &charge,
            &inflated_sum
        ),
        Err(RadiusRefusal::NonzeroForZero)
    ));
}

#[test]
fn wrong_radius_candidates_durations_and_range_overflow_are_refused() {
    let charge = varying(0.1);
    let prior = DimensionalRadius::ZERO;
    let good = propose_radius(&prior, 0.1_f64.to_bits(), &charge).unwrap();
    let mut bad = good;
    bad.combined_root = RadiusWordsV1::ZERO;
    assert!(matches!(
        evaluate_radius(&prior, 0.1_f64.to_bits(), &charge, &bad),
        Err(RadiusRefusal::InsufficientRoot)
    ));
    bad = good;
    bad.kinematic_root = RadiusWordsV1::ZERO;
    assert!(matches!(
        evaluate_radius(&prior, 0.1_f64.to_bits(), &charge, &bad),
        Err(RadiusRefusal::InsufficientRoot)
    ));
    bad = good;
    bad.next = RadiusWordsV1::ZERO;
    assert!(matches!(
        evaluate_radius(&prior, 0.1_f64.to_bits(), &charge, &bad),
        Err(RadiusRefusal::InsufficientSum)
    ));
    bad = good;
    bad.next.significand = 1;
    assert!(matches!(
        evaluate_radius(&prior, 0.1_f64.to_bits(), &charge, &bad),
        Err(RadiusRefusal::Noncanonical)
    ));
    bad = good;
    bad.next.exponent = RADIUS_MAX_EXPONENT + 1;
    assert!(matches!(
        evaluate_radius(&prior, 0.1_f64.to_bits(), &charge, &bad),
        Err(RadiusRefusal::Range)
    ));
    assert!(matches!(
        evaluate_radius(&prior, f64::INFINITY.to_bits(), &charge, &good),
        Err(RadiusRefusal::NonfiniteDuration)
    ));
    for duration in [0.0_f64, -1.0] {
        assert!(matches!(
            evaluate_radius(&prior, duration.to_bits(), &charge, &good),
            Err(RadiusRefusal::NonpositiveDuration)
        ));
    }
    let maximum = radius(u64::MAX, RADIUS_MAX_EXPONENT);
    assert_eq!(DimensionalRadius::ZERO.approximate(), Some(0.0));
    assert!(maximum.approximate().is_none());
    assert!(matches!(
        propose_radius(&maximum, 0.1_f64.to_bits(), &charge),
        Err(RadiusRefusal::Range)
    ));
}
