//! Check every bit of the accumulated value, including bits hidden by the final rounding.
use navier_core::staggered::ExactSum;
use num_bigint::{BigInt, Sign};
use num_rational::BigRational;
use proptest::prelude::*;

fn finite() -> impl Strategy<Value = f64> {
    (0..=f64::MAX.to_bits(), any::<bool>())
        .prop_map(|(bits, negative)| f64::from_bits(bits | (u64::from(negative) << 63)))
}

fn sum(terms: &[f64]) -> ExactSum {
    let mut result = ExactSum::ZERO;
    for &term in terms {
        result.add(term);
    }
    result
}

/// Expand an independent rational sum in units of the least subnormal. Each
/// base-2^32 digit is exactly representable. Split its weight to avoid overflow.
fn check_exact(mut result: ExactSum, terms: &[f64]) {
    let units = terms
        .iter()
        .map(|&term| BigRational::from_float(term).unwrap())
        .sum::<BigRational>()
        * (BigInt::from(1u8) << 1074usize);
    assert!(units.is_integer());
    let (sign, digits) = units.to_integer().to_u32_digits();
    let direction = match sign {
        Sign::Minus => -1,
        Sign::NoSign => 0,
        Sign::Plus => 1,
    };
    assert!(result.is_finite());
    assert_eq!(result.sign(), direction);
    for (i, digit) in digits.into_iter().enumerate() {
        let exp = 32 * i as i32 - 1074;
        result.add_scaled_product(
            -f64::from(direction) * f64::from(digit),
            2.0_f64.powi(exp / 2),
            2.0_f64.powi(exp - exp / 2),
        );
    }
    assert!(result.is_finite());
    assert_eq!(result.sign(), 0);
    assert_eq!(result.total().to_bits(), 0);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]
    #[test]
    fn signed_partitions_agree_with_the_exact_dyadic_sum(
        terms in prop::collection::vec(finite(), 0..48), width in 1usize..12,
    ) {
        let serial = sum(&terms);
        let mut merged = ExactSum::ZERO;
        let mut negative = ExactSum::ZERO;
        for chunk in terms.chunks(width).rev() {
            let part = sum(chunk);
            merged.merge(&part);
            negative.merge_negated(&part);
        }
        prop_assert_eq!(serial.total().to_bits(), merged.total().to_bits());
        check_exact(merged, &terms);
        check_exact(serial, &terms);
        negative.merge(&serial);
        prop_assert!(negative.is_finite());
        prop_assert_eq!(negative.sign(), 0);
    }
}

#[test]
fn a_carry_across_the_entire_gap_preserves_the_lowest_bit() {
    let tiny = f64::from_bits(1);
    for sign in [-1.0, 1.0] {
        // Subtract at the low end, then ripple a carry back over the full gap.
        let power = sign * 2.0_f64.powi(1023);
        let mut across = sum(&[power]);
        let bit = sum(&[sign * tiny]);
        across.merge_negated(&bit);
        check_exact(across, &[power, -sign * tiny]);
        across.merge(&bit);
        assert_eq!(across.total().to_bits(), power.to_bits());
        across.add(-power);
        assert!(across.is_finite());
        assert_eq!(across.sign(), 0);

        let mut low = sum(&[-sign * tiny]);
        let high = sum(&[sign * f64::MAX, sign * f64::MAX]);
        low.merge(&high);
        assert!(low.is_finite());
        assert!(low.total().is_infinite());
        low.merge_negated(&high);
        assert_eq!(low.total().to_bits(), (-sign * tiny).to_bits());
        low.clear();
        low.merge_negated(&sum(&[sign * tiny]));
        assert_eq!(low.total().to_bits(), (-sign * tiny).to_bits());
    }
}

fn check_product([a, b, c, d]: [f64; 4]) {
    let mut pair = ExactSum::ZERO;
    pair.add_scaled_product(a, b, 1.0);
    let mut result = ExactSum::ZERO;
    result.add_scaled_exact(c, &pair, d);

    let exact = [a, b, c, d]
        .map(|x| BigRational::from_float(x).unwrap())
        .into_iter()
        .product::<BigRational>();
    let units = exact * (BigInt::from(1u8) << 4296usize);
    assert!(units.is_integer());
    let (sign, digits) = units.to_integer().to_u32_digits();
    let direction = match sign {
        Sign::Minus => -1,
        Sign::NoSign => 0,
        Sign::Plus => 1,
    };
    assert!(result.is_finite());
    assert_eq!(result.sign(), direction);
    // Each digit has weight 2^(32 i - 4296), an exact fourth power. Split
    // each power in two to construct even subnormal factors without overflow.
    for (i, digit) in digits.into_iter().enumerate().filter(|&(_, d)| d != 0) {
        let e = 8 * i as i32 - 1074;
        let power = 2.0_f64.powi(e / 2) * 2.0_f64.powi(e - e / 2);
        let mut part = ExactSum::ZERO;
        part.add_scaled_product(-f64::from(direction) * f64::from(digit), power, power);
        result.add_scaled_exact(power, &part, power);
    }
    assert!(result.is_finite());
    assert_eq!(result.sign(), 0);
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(64))]
    #[test]
    fn products_keep_all_four_significands(xs in prop::array::uniform4(finite())) {
        check_product(xs);
    }
}

#[test]
fn both_ends_of_the_four_factor_range_fit_with_either_sign() {
    let tiny = f64::from_bits(1);
    let big = f64::MAX;
    for sign in [-1.0, 1.0] {
        check_product([sign * tiny, tiny, tiny, tiny]);
        check_product([sign * big, big, big, big]);
        check_product([sign * tiny, big, tiny, big]);
    }
}

#[test]
fn every_binary64_exponent_round_trips_across_word_boundaries() {
    for exponent in 0..2047_u64 {
        for fraction in [0, 1, (1 << 52) - 1] {
            for sign in [0, 1 << 63] {
                let x = f64::from_bits(sign | (exponent << 52) | fraction);
                let exact = sum(&[x]);
                assert!(exact.is_finite());
                let canonical = if x == 0.0 { 0 } else { x.to_bits() };
                assert_eq!(exact.total().to_bits(), canonical);
            }
        }
    }
}

#[test]
fn compact_sum_checks_the_window_before_copying() {
    let unit = f64::from_bits(1);
    let value = sum(&[f64::MAX, -unit]);
    assert!(value.compact::<0>().is_none());
    assert!(value.compact::<32>().is_none());
    let saved = value.compact::<33>().unwrap();
    let mut restored = saved.expand();
    restored.add(-f64::MAX);
    assert_eq!(restored.total(), -unit);
    restored.add(unit);
    assert_eq!(restored.compact::<0>().unwrap().expand().sign(), 0);
    for bad in [f64::NAN, f64::INFINITY, f64::NEG_INFINITY] {
        let snapshot = sum(&[bad]).compact::<0>().unwrap();
        assert_eq!(snapshot.expand().total().to_bits(), bad.to_bits());
    }
}

proptest! {
    #[test]
    fn compact_sum_round_trip_preserves_hidden_terms(
        xs in prop::collection::vec(finite(), 0..50),
    ) {
        let restored = sum(&xs).compact::<35>().unwrap().expand();
        check_exact(restored, &xs);
    }
}

#[test]
fn factored_counts_keep_subnormal_ties_and_signs() {
    use core::num::NonZeroU64;

    let unit = f64::from_bits(1);
    let six = [2, 3].map(|n| NonZeroU64::new(n).unwrap());
    for sign in [-1.0, 1.0] {
        let mut value = sum(&[sign * 3.0 * unit]);
        assert_eq!(value.divided_total(&six).to_bits(), (sign * 0.0).to_bits());
        value.add_scaled_product(sign, unit, unit);
        assert_eq!(value.divided_total(&six), sign * unit);
        assert_eq!(value.divided_total(&[]), value.total());
        assert_eq!(
            sum(&[sign * f64::MAX; 6]).divided_total(&six),
            sign * f64::MAX
        );
    }
    let counts = [NonZeroU64::MAX; 3];
    let mut cube = ExactSum::ZERO;
    for x in [2.0f64.powi(64), -1.0] {
        for y in [2.0f64.powi(64), -1.0] {
            for z in [2.0f64.powi(64), -1.0] {
                cube.add_scaled_product(x, y, z);
            }
        }
    }
    assert_eq!(cube.divided_total(&counts), 1.0);
    assert_eq!(
        sum(&[-unit])
            .divided_total(&[NonZeroU64::MAX; 70])
            .to_bits(),
        (-0.0f64).to_bits()
    );
}

proptest! {
    #[test]
    fn three_counts_round_to_the_nearest_binary64(
        x in finite(),
        counts in prop::array::uniform3(1..=u64::MAX),
    ) {
        use core::num::NonZeroU64;

        let factors = counts.map(|n| NonZeroU64::new(n).unwrap());
        let rounded = sum(&[x]).divided_total(&factors);
        let exact = BigRational::from_float(x).unwrap()
            / counts.into_iter().map(BigInt::from).product::<BigInt>();
        let r = BigRational::from_float(rounded).unwrap();
        if x != 0.0 {
            prop_assert_eq!(rounded.is_sign_negative(), x.is_sign_negative());
        }
        for neighbor in [rounded.next_down(), rounded.next_up()] {
            if let Some(other) = BigRational::from_float(neighbor) {
                let midpoint = (&r + &other) / BigInt::from(2);
                if exact == midpoint {
                    prop_assert_eq!(rounded.to_bits() & 1, 0);
                } else {
                    prop_assert_eq!(exact < midpoint, r < other);
                }
            }
        }
    }
}

#[test]
fn divided_total_keeps_an_early_remainder_when_the_last_division_is_exact() {
    use core::num::NonZeroU64;

    let tiny = f64::from_bits(1);
    let mut cube = ExactSum::ZERO;
    cube.add_scaled_product(tiny, tiny, tiny);
    let counts = [2, 3].map(|n| NonZeroU64::new(n).unwrap());
    for sign in [-1.0_f64, 1.0] {
        let mut value = sum(&[sign * 3.0 * tiny]);
        assert_eq!(
            value.divided_total(&counts).to_bits(),
            (sign * 0.0).to_bits()
        );
        // The least accumulator bit (2^-4352) drops out at division by
        // two. Division by three leaves exactly half a subnormal unit.
        value.add_scaled_exact(sign * tiny, &cube, 2.0f64.powi(-56));
        assert_eq!(value.divided_total(&counts), sign * tiny);
    }
}
