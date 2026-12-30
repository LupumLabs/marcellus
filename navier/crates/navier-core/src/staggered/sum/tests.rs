use alloc::vec::Vec;
use num_bigint::BigInt;
use num_rational::BigRational;
use proptest::prelude::*;

use super::kulisch::ZERO_WORD;
use super::{EXACT_WORDS, ExactSum, Weight};

mod rounding;

/// Decode signed bytes without using the implementation's shift, magnitude,
/// scaling or rounding operations.
fn stored(sum: &ExactSum) -> BigInt {
    assert!(sum.is_finite());
    let top = usize::from(sum.window.hi);
    let mut bytes = Vec::with_capacity(8 * (top + 2));
    for word in &sum.words[..=top] {
        bytes.extend_from_slice(&word.to_le_bytes());
    }
    bytes.extend_from_slice(&sum.window.sign_ext.to_le_bytes());
    BigInt::from_signed_bytes_le(&bytes)
}

fn finite() -> impl Strategy<Value = f64> {
    (0..=f64::MAX.to_bits(), any::<bool>())
        .prop_map(|(bits, negative)| f64::from_bits(bits | (u64::from(negative) << 63)))
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn raw_four_factor_units_are_exact([a, b, c, d] in prop::array::uniform4(finite())) {
        let mut pair = ExactSum::ZERO;
        pair.add_scaled_product(a, b, 1.0);
        let mut result = ExactSum::ZERO;
        result.add_scaled_exact(c, &pair, d);
        let expected = [a, b, c, d].map(|x| BigRational::from_float(x).unwrap())
            .into_iter().product::<BigRational>() * (BigInt::from(1u8) << 4352usize);
        prop_assert_eq!(BigRational::from_integer(stored(&result)), expected);
    }
}

#[test]
fn half_a_pair_at_the_bottom_keeps_the_low_bit() {
    let tiny = f64::from_bits(1);
    let mut sum = ExactSum::ZERO;
    sum.add_pair(-tiny, tiny, Weight::Half);
    assert_eq!(stored(&sum), -(BigInt::from(1u8) << 2203usize));
    sum.add_pair(tiny, tiny, Weight::Full);
    assert_eq!(stored(&sum), BigInt::from(1u8) << 2203usize);
    sum.add_pair(tiny, -tiny, Weight::Half);
    assert_eq!(sum.words, [0; EXACT_WORDS]);
    assert!(sum.window.is_empty());
}

#[test]
fn scaled_face_ledger_recovers_the_low_bit_after_huge_workers_cancel() {
    let tiny = f64::from_bits(1);
    let mut positive = ExactSum::ZERO;
    positive.add_pair(f64::MAX, f64::MAX, Weight::Full);
    positive.add(f64::MAX);
    let mut negative = ExactSum::ZERO;
    negative.merge_negated(&positive);
    negative.add_pair(-tiny, tiny, Weight::Half);

    let mut result = ExactSum::ZERO;
    result.add_scaled_exact(tiny, &negative, tiny);
    result.add_scaled_exact(tiny, &positive, tiny);
    assert_eq!(stored(&result), -(BigInt::from(1u8) << 55usize));
    assert_eq!(result.window.lo, 0);

    let mut restored = ExactSum::ZERO;
    restored.add_pair(tiny, tiny, Weight::Half);
    result.add_scaled_exact(tiny, &restored, tiny);
    assert!(result.is_finite() && result.window.is_empty());
    assert_eq!(result.words, [0; EXACT_WORDS]);
}

#[test]
fn triple_with_two_carries_cancels_the_scaled_pair() {
    let mut sum = ExactSum::ZERO;
    sum.add_scaled_product(f64::MAX, -f64::MAX, f64::MAX);
    assert!(sum.is_finite());
    assert_eq!(sum.total(), f64::NEG_INFINITY);
    let mut pair = ExactSum::ZERO;
    pair.add_pair(f64::MAX, f64::MAX, Weight::Full);
    sum.add_scaled_exact(f64::MAX, &pair, 1.0);
    assert!(sum.is_finite());
    assert_eq!(sum.words, [0; EXACT_WORDS]);
    assert!(sum.window.is_empty());
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn weighted_pairs_and_triples_match_signed_rationals(
        [a, b, c] in prop::array::uniform3(finite()),
    ) {
        let mut sum = ExactSum::ZERO;
        sum.add_pair(a, b, Weight::Half);
        let [x, y, z] = [a, b, c].map(|v| BigRational::from_float(v).unwrap());
        let pair = x * y * (BigInt::from(1u8) << 4352usize);
        let half = &pair / BigInt::from(2u8);
        prop_assert_eq!(BigRational::from_integer(stored(&sum)), half.clone());
        sum.add_scaled_product(a, b, c);
        prop_assert_eq!(BigRational::from_integer(stored(&sum)), half + pair * z);
        sum.add_pair(a, b, Weight::Half);
        sum.add_pair(-a, b, Weight::Full);
        sum.add_scaled_product(-b, c, a);
        prop_assert!(sum.is_finite());
        prop_assert!(sum.window.is_empty());
        prop_assert_eq!(sum.words, [0; EXACT_WORDS]);
    }
}

#[test]
fn shifting_across_the_floor_discards_only_zero_bits() {
    for negative in [false, true] {
        let sign = if negative { -1 } else { 1 };
        let mut sum = ExactSum::ZERO;
        sum.add_limbs_shifted(&[0, 2], -4352 - 65, negative);
        assert_eq!(stored(&sum), BigInt::from(sign));
        sum.add_limbs_shifted(&[0, 3], -4352 - 65, negative);
        assert!(sum.total().is_nan());

        let mut high = ExactSum::ZERO;
        high.add_limbs_shifted(&[1], i32::MAX, negative);
        assert!(!high.is_finite());
        assert!(high.total().is_infinite());
        assert_eq!(high.total().is_sign_negative(), negative);
        let mut low = ExactSum::ZERO;
        low.add_limbs_shifted(&[1], i32::MIN, negative);
        assert!(low.total().is_nan());

        let mut zero = ExactSum::ZERO;
        zero.add_limbs_shifted(&[0; 4], i32::MIN, negative);
        zero.add_limbs_shifted(&[0; 4], i32::MAX, negative);
        assert_eq!(stored(&zero), BigInt::from(0));
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(128))]
    #[test]
    fn shifted_digits_are_exact_or_fail_closed(
        words in any::<[u64; 4]>(),
        length in 1..=4usize,
        exponent in prop_oneof![-4608..-4288i32, -4352..4288i32, 4000..4352i32],
        negative in any::<bool>(),
    ) {
        let words = &words[..length];
        let magnitude = words.iter().rev().fold(BigInt::from(0), |acc, word| {
            (acc << 64usize) + BigInt::from(*word)
        });
        let bit = 4352 + exponent;
        let units = if bit >= 0 {
            magnitude.clone() << bit as usize
        } else {
            &magnitude >> (-bit) as usize
        };
        let mut sum = ExactSum::ZERO;
        sum.add_limbs_shifted(words, exponent, negative);
        if bit < 0 && (&units << (-bit) as usize) != magnitude {
            prop_assert!(sum.total().is_nan());
        } else if units.bits() > 8640 {
            prop_assert!(!sum.is_finite());
            prop_assert!(sum.total().is_infinite());
            prop_assert_eq!(sum.total().is_sign_negative(), negative);
        } else {
            prop_assert_eq!(stored(&sum), if negative { -units } else { units });
        }
    }
}

#[test]
fn negating_a_sparse_sum_consumes_the_carry_at_the_first_digit() {
    let tiny = f64::from_bits(1);
    let mut negative = ExactSum::ZERO;
    negative.add_scaled_product(-tiny, tiny, tiny);
    negative.add(-f64::MAX);
    assert_eq!(negative.total(), -f64::MAX);

    // Reversing the sign preserves the bit thousands of places below the leading one.
    let mut tail = ExactSum::ZERO;
    tail.add_scaled_exact(-1.0, &negative, 1.0);
    tail.add(-f64::MAX);
    assert_eq!(stored(&tail), BigInt::from(1u8) << (4352 - 3 * 1074));
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn magnitude_and_scaled_worker_sums_match_their_signed_bytes(
        pairs in prop::collection::vec((finite(), finite(), any::<bool>()), 1..9),
        left in finite(),
        right in finite(),
    ) {
        let mut sum = ExactSum::ZERO;
        for (x, y, half) in pairs {
            sum.add_pair(x, y, if half { Weight::Half } else { Weight::Full });
        }
        let units = stored(&sum);
        let mut scratch = [u64::MAX; EXACT_WORDS];
        let mag = super::kulisch::magnitude(&sum.words, sum.window, &mut scratch);
        prop_assert_eq!(mag.negative, sum.sign() < 0);
        prop_assert_eq!(mag.words.is_empty(), sum.window.is_empty());
        prop_assert_ne!(mag.words.first(), Some(&0));
        prop_assert_ne!(mag.words.last(), Some(&0));
        let unsigned = mag.words.iter().rev().fold(BigInt::from(0), |acc, word| {
            (acc << 64usize) + BigInt::from(*word)
        });
        let signed = if mag.negative { -unsigned } else { unsigned };
        prop_assert_eq!(signed << (mag.base + 4352) as usize, units.clone());

        let mut result = ExactSum::ZERO;
        result.add_scaled_exact(left, &sum, right);
        let expected = BigRational::from_integer(units)
            * BigRational::from_float(left).unwrap()
            * BigRational::from_float(right).unwrap();
        prop_assert_eq!(BigRational::from_integer(stored(&result)), expected);
    }
}

#[test]
fn cancellation_uses_an_empty_positive_magnitude_even_with_dirty_scratch() {
    let mut sum = ExactSum::ZERO;
    sum.add_terms([-f64::MAX, f64::MAX]);
    let mut scratch = [u64::MAX; EXACT_WORDS];
    let mag = super::kulisch::magnitude(&sum.words, sum.window, &mut scratch);
    assert!(mag.words.is_empty());
    assert!(!mag.negative);
    assert_eq!(sum.total().to_bits(), 0);
}

#[test]
fn negative_radix_powers_have_one_representation() {
    let mut direct = ExactSum::ZERO;
    direct.add(-1.0);
    let mut cancelled = ExactSum::ZERO;
    cancelled.add_terms([-f64::from_bits(1), -1.0, f64::from_bits(1)]);
    assert_eq!(stored(&cancelled), -(BigInt::from(1u8) << 4352usize));
    let mut one = ExactSum::ZERO;
    one.add(1.0);
    let mut negated = ExactSum::ZERO;
    negated.merge_negated(&one);
    for sum in [direct, cancelled, negated] {
        assert_eq!(usize::from(sum.window.lo), ZERO_WORD);
        assert_eq!(sum.window.lo, sum.window.hi);
        assert_eq!(sum.words[ZERO_WORD], u64::MAX);
        assert_eq!(sum.window.sign_ext, u64::MAX);
        assert_eq!(sum.words, direct.words);
    }
}

#[test]
fn the_guard_rejects_both_signed_endpoints_and_clear_reuses_the_window() {
    for negative in [false, true] {
        let mut edge = ExactSum::ZERO;
        edge.add_limbs_shifted(&[1], 4287, negative);
        assert!(edge.is_finite());
        let same = edge;
        edge.merge(&same);
        assert!(!edge.is_finite());
        assert_eq!(edge.total().is_sign_negative(), negative);
        assert!(edge.total().is_infinite());
        edge.clear();
        assert_eq!(edge.words, [0; EXACT_WORDS]);
        edge.add(1.0);
        assert_eq!(edge.total(), 1.0);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn spatial_work_matches_rationals_across_workers(
        faces in prop::collection::vec((prop::array::uniform8(finite()), 0..4usize), 0..12),
    ) {
        let mut serial = ExactSum::ZERO;
        let mut workers = [ExactSum::ZERO; 4];
        let mut expected = BigRational::from_integer(0.into());
        for ([b, lo, hi, k, target, u, weight, neutral], slot) in faces {
            let mut push = ExactSum::ZERO;
            push.add_pair(b, lo, Weight::Half);
            push.add_pair(b, hi, Weight::Half);
            let mut drag = ExactSum::ZERO;
            drag.add_pair(k, target, Weight::Full);
            drag.add_pair(k, -u, Weight::Full);
            push.merge(&drag);
            let mut reference = ExactSum::ZERO;
            reference.add_pair(b, neutral, Weight::Full);
            push.merge_negated(&reference);
            serial.add_scaled_exact(weight, &push, u);
            workers[slot].add_scaled_exact(weight, &push, u);

            let [b, lo, hi, k, target, u, weight, neutral] =
                [b, lo, hi, k, target, u, weight, neutral].map(|x| BigRational::from_float(x).unwrap());
            let lift = b * ((lo + hi) / BigInt::from(2u8) - neutral);
            expected += weight * (lift + k * (target - &u)) * u;
        }
        let mut pooled = ExactSum::ZERO;
        for worker in workers.iter().rev() {
            pooled.merge(worker);
        }
        prop_assert_eq!(BigRational::from_integer(stored(&pooled)),
            expected * (BigInt::from(1u8) << 4352usize));
        prop_assert!(serial.is_finite());
        prop_assert_eq!(serial.words, pooled.words);
        prop_assert_eq!(serial.window.lo, pooled.window.lo);
        prop_assert_eq!(serial.window.hi, pooled.window.hi);
        prop_assert_eq!(serial.window.sign_ext, pooled.window.sign_ext);
    }

    #[test]
    fn partitioned_product_ledgers_reproduce_the_serial_storage(
        terms in prop::collection::vec((prop::array::uniform3(finite()), 0..4usize), 0..24),
    ) {
        let mut serial = ExactSum::ZERO;
        let mut workers = [ExactSum::ZERO; 4];
        for ([a, b, c], i) in terms {
            serial.add(c);
            serial.add_pair(a, b, Weight::Full);
            serial.add_scaled_product(a, b, c);

            // Two adjacent faces can give half of the same product to different workers.
            workers[i].add_pair(a, b, Weight::Half);
            workers[(i + 1) % 4].add_pair(b, a, Weight::Half);
            workers[(i + 2) % 4].add_scaled_product(c, a, b);
            workers[(i + 3) % 4].add(c);
        }
        let [mut left, mut right, third, fourth] = workers;
        left.merge(&fourth);
        right.merge(&third);
        right.merge(&left);
        prop_assert!(serial.is_finite() && right.is_finite());
        prop_assert_eq!(serial.words, right.words);
        prop_assert_eq!(serial.window.lo, right.window.lo);
        prop_assert_eq!(serial.window.hi, right.window.hi);
        prop_assert_eq!(serial.window.sign_ext, right.window.sign_ext);
        prop_assert_eq!(serial.total().to_bits(), right.total().to_bits());
    }

    #[test]
    fn scaling_before_or_after_the_worker_merge_is_bit_exact(
        terms in prop::collection::vec((finite(), finite(), 0..3usize, any::<bool>()), 0..24),
        scale in prop::array::uniform2(finite()),
        initial in finite(),
    ) {
        let [a, b] = scale;
        let mut serial = ExactSum::ZERO;
        let mut workers = [ExactSum::ZERO; 3];
        for (x, y, slot, half) in terms {
            let weight = || if half { Weight::Half } else { Weight::Full };
            serial.add_pair(x, y, weight());
            serial.add(x);
            workers[slot].add_pair(y, x, weight());
            workers[(slot + 1) % 3].add(x);
        }
        let mut all = ExactSum::ZERO;
        all.add(initial);
        let mut parts = all;
        all.add_scaled_exact(a, &serial, b);
        for worker in workers.iter().rev() {
            parts.add_scaled_exact(b, worker, a);
        }
        prop_assert!(parts.is_finite() && all.is_finite());
        prop_assert_eq!(parts.words, all.words);
        prop_assert_eq!(parts.window.lo, all.window.lo);
        prop_assert_eq!(parts.window.hi, all.window.hi);
        prop_assert_eq!(parts.window.sign_ext, all.window.sign_ext);
        prop_assert_eq!(parts.total().to_bits(), all.total().to_bits());
    }

    #[test]
    fn arbitrary_merge_trees_reproduce_every_stored_word(
        inputs in prop::collection::vec((finite(), any::<u8>()), 0..48),
    ) {
        let mut serial = ExactSum::ZERO;
        let mut partials = Vec::new();
        for &(x, _) in &inputs {
            serial.add(x);
            let mut leaf = ExactSum::ZERO;
            leaf.add(x);
            partials.push(leaf);
        }
        partials.push(ExactSum::ZERO);
        for (_, index) in inputs {
            let part = partials.swap_remove(usize::from(index) % partials.len());
            let dest = usize::from(index.rotate_left(3)) % partials.len();
            partials[dest].merge(&part);
        }
        let merged = &partials[0];
        prop_assert!(merged.is_finite());
        prop_assert_eq!(serial.words, merged.words);
        prop_assert_eq!(serial.window.lo, merged.window.lo);
        prop_assert_eq!(serial.window.hi, merged.window.hi);
        prop_assert_eq!(serial.window.sign_ext, merged.window.sign_ext);
        prop_assert_eq!(serial.total().to_bits(), merged.total().to_bits());
    }
}

#[test]
fn spatial_extrema_compare_sign_extensions_and_unrounded_tails() {
    let tiny = f64::from_bits(1);
    let mut previous = None;
    for (head, tail) in [
        (-f64::MAX, -tiny),
        (-f64::MAX, 0.0),
        (-1.0, -tiny),
        (-1.0, 0.0),
        (-1.0, tiny),
        (0.0, -tiny),
        (0.0, 0.0),
        (0.0, tiny),
        (1.0, -tiny),
        (1.0, 0.0),
        (1.0, tiny),
        (f64::MAX, 0.0),
        (f64::MAX, tiny),
    ] {
        let mut x = ExactSum::ZERO;
        x.add(head);
        x.add_scaled_product(tiny, tiny, tail);
        assert!(!super::exact_less(&x, &x));
        if let Some(y) = previous {
            assert!(super::exact_less(&y, &x));
            assert!(!super::exact_less(&x, &y));
        }
        previous = Some(x);
    }
}

proptest! {
    #[test]
    fn signed_window_order_matches_the_full_integer(
        prefix in finite(),
        left in prop::collection::vec(prop::array::uniform3(finite()), 0..8),
        right in prop::collection::vec(prop::array::uniform3(finite()), 0..8),
        cancel in any::<bool>(),
    ) {
        let make = |terms: Vec<[f64; 3]>| {
            let mut sum = ExactSum::ZERO;
            sum.add(prefix);
            for [a, b, c] in terms {
                sum.add_scaled_product(a, b, c);
            }
            if cancel {
                sum.add(-prefix);
            }
            sum
        };
        let (x, y) = (make(left), make(right));
        let (a, b) = (stored(&x), stored(&y));
        prop_assert_eq!(super::exact_less(&x, &y), a < b);
        prop_assert_eq!(super::exact_less(&y, &x), b < a);
        prop_assert_eq!(x.sign(), i8::from(a > BigInt::ZERO) - i8::from(a < BigInt::ZERO));
    }
}
