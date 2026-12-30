use proptest::array::uniform5;
use proptest::prelude::*;

use super::normalize::MAX_POWER;
use super::*;

/// Any `f64` at all: subnormal, infinite and NaN too.
fn anything() -> impl Strategy<Value = f64> {
    any::<u64>().prop_map(f64::from_bits)
}

fn same(a: f64, b: f64) -> bool {
    a.to_bits() == b.to_bits() || a.is_nan() && b.is_nan()
}

/// `2^exponent`, rounded as `f64` rounds.
fn power(exponent: i32) -> f64 {
    match exponent {
        1024.. => f64::INFINITY,
        -1022..1024 => two_to(exponent),
        -1074..-1022 => f64::from_bits(1 << (exponent + 1074)),
        _ => 0.0,
    }
}

fn sum(terms: impl IntoIterator<Item = Wide>) -> f64 {
    let mut sum = Wide::ZERO;
    terms.into_iter().for_each(|term| sum += term);
    sum.to_f64()
}

proptest! {
    #[test]
    fn one_step_is_that_of_f64(x in anything(), y in anything(), near in 0.1_f64..10.0) {
        prop_assert!(same(Wide::from(x).to_f64(), x));
        // Few pairs of any numbers are close enough for both to matter.
        for y in [y, x * near, -x * near, -x] {
            prop_assert!(same(sum([x, y].map(Wide::from)), 0.0 + x + y), "{x:e} + {y:e}");
            let (wide, product) = ((Wide::from(x) * y).to_f64(), x * y);
            // A subnormal product rounds twice.
            let slack = if product.abs() < f64::MIN_POSITIVE { power(-1074) } else { 0.0 };
            let close = (wide - product).abs() <= slack;
            prop_assert!(same(wide, product) || close, "{x:e} * {y:e}");
        }
    }

    /// Powers of two have no digits to lose, so only the range can.
    #[test]
    fn a_product_loses_nothing_on_the_way(factors in uniform5(-1074_i32..1024)) {
        let product = factors.iter().fold(Wide::from(1.0), |product, &f| product * power(f));
        prop_assert_eq!(product.to_f64(), power(factors.iter().sum()));
    }

    /// Both huge terms are far out of range.
    #[test]
    fn what_cancels_leaves_no_trace(
        huge in 1.0_f64..2.0,
        factor in 900_i32..1024,
        rest in any::<f64>(),
    ) {
        let term = |sign: f64| Wide::from(sign * huge) * two_to(factor) * two_to(factor);
        prop_assert_eq!(sum([term(1.0), term(-1.0), Wide::from(rest)]), rest);
        prop_assert_eq!(sum([Wide::from(rest), term(1.0)]), f64::INFINITY);
    }
}

fn check_addition(x: Wide, y: Wide, expected: Wide) {
    for (mut sum, term) in [(x, y), (y, x)] {
        sum += term;
        assert_eq!(sum.digits.to_bits(), expected.digits.to_bits());
        assert_eq!(sum.power, expected.power);
    }
}

#[test]
fn cancellation_and_products_at_the_extended_exponent_limits() {
    let end = i64::from(MAX_POWER);
    for sign in [-1.0, 1.0] {
        let least = Wide::new(sign, -end);
        let next = Wide::new(sign * 1.0_f64.next_up(), -end);
        let zero = Wide::from(0.0_f64.copysign(sign));
        check_addition(next, least * -1.0, zero);
        check_addition(least, Wide::ZERO, least);
        for tiny in [least * 0.5, zero * Wide::new(1.0, end)] {
            assert_eq!(tiny.digits.to_bits(), zero.digits.to_bits());
            assert_eq!(tiny.power, POWER_OF_ZERO);
        }
        let huge = Wide::new(sign, end);
        assert_eq!((huge * 2.0).digits, sign * f64::INFINITY);
        assert!((huge * f64::INFINITY * 0.0).digits.is_nan());
    }
}

#[test]
fn the_predecessor_at_one_still_matters_at_a_gap_of_54() {
    for sign in [-1.0, 1.0] {
        let one = Wide::new(sign, 4000);
        let below = Wide::new(sign * 1.0_f64.next_down(), 4000);
        let tail = |x: f64, gap: i64| Wide::new(-sign * x, 4000 - gap);
        check_addition(one, tail(1.0, 54), one);
        check_addition(one, tail(1.0_f64.next_up(), 54), below);
        check_addition(one, tail(2.0_f64.next_down(), 55), one);
        check_addition(one, tail(1.0, 0), Wide::ZERO);
    }
}

proptest! {
    #[test]
    fn alignment_matches_exact_power_of_two_scaling(
        a in 1.0_f64..2.0,
        b in 1.0_f64..2.0,
        high in -MAX_POWER..=MAX_POWER,
        gap in prop_oneof![0..=56_i32, 57..=2*MAX_POWER],
    ) {
        let low = (high - gap).max(-MAX_POWER);
        // Keep the reference product normal. Beyond this point the
        // addition rounds back to a regardless of the sign of b.
        let scale = two_to((low - high).max(-1022));
        for (x, y) in [(a, b), (a, -b), (-a, b), (-a, -b)] {
            check_addition(
                Wide::new(x, high.into()),
                Wide::new(y, low.into()),
                Wide::new(x + y * scale, high.into()),
            );
        }
    }
}

// The reference uses an exact binary64 product to lift subnormals,
// then divides by a normal power of two. No significand bit is lost.
fn check_normalization(x: f64, shift: i64) {
    let got = Wide::new(x, shift);
    let check = |digits: f64, power| {
        assert_eq!(got.digits.to_bits(), digits.to_bits(), "{x:e} * 2^{shift}");
        assert_eq!(got.power, power, "{x:e} * 2^{shift}");
    };
    if x == 0.0 {
        return check(x, POWER_OF_ZERO);
    }
    if !x.is_finite() {
        return check(x, 0);
    }
    let lift = if x.is_subnormal() { 64 } else { 0 };
    let y = x * two_to(lift);
    let e = exponent(y);
    let total = i128::from(shift) + i128::from(e - lift);
    if total.abs() <= i128::from(MAX_POWER) {
        check(y / two_to(e), total as i32);
    } else if total > 0 {
        check(f64::INFINITY.copysign(x), 0);
    } else {
        check(0.0_f64.copysign(x), POWER_OF_ZERO);
    }
}

proptest! {
    #[test]
    fn normalization_handles_the_full_shift_domain(
        x in anything(),
        shift in prop_oneof![any::<i64>(), -1_050_000_i64..=1_050_000],
    ) {
        check_normalization(x, shift);
    }
}

#[test]
fn subnormal_leading_bits_and_inclusive_exponent_limits() {
    for sign in [1.0_f64, -1.0] {
        for k in 0..52 {
            let top = 1_u64 << k;
            for m in [top, 2 * top - 1] {
                let x = f64::from_bits(m).copysign(sign);
                for limit in [-MAX_POWER, MAX_POWER] {
                    let shift = i64::from(limit + 1074 - k);
                    for adjacent in [shift - 1, shift, shift + 1] {
                        check_normalization(x, adjacent);
                    }
                }
            }
        }
        for x in [
            0.0,
            f64::from_bits(1),
            f64::MIN_POSITIVE,
            f64::MAX,
            f64::INFINITY,
            f64::from_bits(0x7ff0_0000_0000_0123),
        ] {
            for shift in [i64::MIN, i64::MAX] {
                check_normalization(x.copysign(sign), shift);
            }
        }
    }
}

#[test]
fn repeated_scaling_saturates_exponent_without_overflow_panic() {
    let mut big = Wide::from(1.0);
    for _ in 0..1200 {
        big = big * two_to(1023);
    }
    assert_eq!(big.to_f64(), f64::INFINITY);
    let mut big_plus = big;
    big_plus += Wide::from(1.0);
    assert_eq!(big_plus.to_f64(), f64::INFINITY);
    let mut cancel = big;
    cancel += Wide::from(-1.0) * f64::INFINITY;
    assert!(cancel.to_f64().is_nan());

    let mut tiny = Wide::from(-1.0);
    for _ in 0..1200 {
        tiny = tiny * two_to(-1022);
    }
    assert_eq!(tiny.to_f64().to_bits(), (-0.0_f64).to_bits());
    let mut tiny_plus = tiny;
    tiny_plus += Wide::from(2.0);
    assert_eq!(tiny_plus.to_f64(), 2.0);
}

#[test]
fn weighted_total_3_rounds_once_at_subnormal_max_and_tail_boundaries() {
    let six = NonZeroU32::new(6).unwrap();
    let one = NonZeroU32::new(1).unwrap();

    // Subnormal half-ulp above midpoint rounds up to `f64::from_bits(1)` instead of 0.
    let r = Wide::from(64.0 * 0.001_116_071_428_571_428_7);
    let sub = Wide::weighted_total_3([r, r, r], [1, 1, 4], f64::from_bits(7), six);
    assert_eq!(sub.to_bits(), 1);

    // Opposite boundary: `1.6 * 2^1024 * 0.6249999999999999 < f64::MAX + 0.5 ulp` stays finite.
    let huge = Wide::from(1.6) * two_to(1023) * 2.0;
    let max_ok =
        Wide::weighted_total_3([huge, huge, huge], [1, 1, 4], 0.624_999_999_999_999_9, six);
    assert_eq!(max_ok, f64::MAX);

    // Exact halfway tie broken up vs down by a distant third term > 200 bits below.
    let exact_tie = Wide::from(1.0) * two_to(0);
    let half_ulp = Wide::from(two_to(-53));
    let tiny_pos = Wide::from(1.0) * two_to(-400);
    let tiny_neg = Wide::from(-1.0) * two_to(-400);
    // `1 + 2^-53` is an exact tie with even neighbor `1.0`.
    assert_eq!(
        Wide::weighted_total_3([exact_tie, half_ulp, Wide::ZERO], [1, 1, 0], 1.0, one),
        1.0
    );
    // Distant `+2^-400` breaks the tie upward to `1.0 + 2^-52`.
    assert_eq!(
        Wide::weighted_total_3([exact_tie, half_ulp, tiny_pos], [1, 1, 1], 1.0, one),
        1.0 + f64::EPSILON
    );
    // `1 + 3*2^-53` is an exact tie with odd neighbor `1 + 2^-52`, rounding up to `1 + 2^-51`.
    let three_half = Wide::from(3.0 * two_to(-53));
    assert_eq!(
        Wide::weighted_total_3([exact_tie, three_half, Wide::ZERO], [1, 1, 0], 1.0, one),
        1.0 + 2.0 * f64::EPSILON
    );
    // Distant `-2^-400` breaks that tie downward to `1.0 + 2^-52`.
    assert_eq!(
        Wide::weighted_total_3([exact_tie, three_half, tiny_neg], [1, 1, 1], 1.0, one),
        1.0 + f64::EPSILON
    );

    // Exact cancellation of huge out-of-range terms exposes a tiny third term.
    let giant = Wide::from(1.5) * two_to(1023) * two_to(1023);
    let neg_giant = Wide::from(-1.5) * two_to(1023) * two_to(1023);
    assert_eq!(
        Wide::weighted_total_3([giant, neg_giant, Wide::from(6.0)], [1, 1, 1], 1.0, six),
        1.0
    );

    // Non-finite and signed-zero handling.
    assert!(Wide::weighted_total_3([Wide::ZERO; 3], [1, 1, 4], f64::INFINITY, six).is_nan());
    assert_eq!(
        Wide::weighted_total_3(
            [Wide::from(-1.0), Wide::ZERO, Wide::ZERO],
            [1, 1, 4],
            f64::INFINITY,
            six
        ),
        f64::NEG_INFINITY
    );
}

#[test]
fn a_remote_tail_decides_the_zero_and_overflow_midpoints() {
    for (head, scale) in [(1.0, 1.0), (1.0, -1.0), (-1.0, 1.0), (-1.0, -1.0)] {
        let sign = head * scale;
        for d in [1, 6, u32::MAX] {
            let divisor = NonZeroU32::new(d).unwrap();
            let tiny = Wide::new(head, -i64::from(MAX_POWER));
            let half = Wide::new(head, -1075);
            let rate = |a, b, tail| Wide::weighted_total_3([a, b, tail], [d; 3], scale, divisor);
            assert_eq!(rate(half, Wide::ZERO, tiny), sign * f64::from_bits(1));
            assert!(same(rate(half, tiny, tiny * -1.0), sign * 0.0));
            assert!(same(rate(half, tiny, tiny * -2.0), sign * 0.0));
            let top = Wide::from(head * f64::MAX);
            let edge = Wide::from(head * two_to(970));
            assert_eq!(rate(top, edge, tiny * -1.0), sign * f64::MAX);
            assert_eq!(rate(top, edge, tiny), sign * f64::INFINITY);
        }
    }
}

#[test]
fn remote_cancellation_recovers_the_remaining_term_at_its_own_exponent() {
    let huge = Wide::new(1.0, i64::from(MAX_POWER));
    let d = NonZeroU32::new(u32::MAX).unwrap();
    for x in [1.0, -1.0, f64::from_bits(1), -f64::MAX] {
        let terms = [huge, Wide::from(x), huge * -1.0];
        assert_eq!(Wide::weighted_total_3(terms, [u32::MAX; 3], 1.0, d), x);
    }
}

#[test]
fn unequal_weights_reverse_the_remote_pair_at_a_midpoint() {
    let one = NonZeroU32::new(1).unwrap();
    for sign in [-1.0, 1.0] {
        let half = Wide::new(sign, -1075);
        let larger = Wide::new(-sign, -1600);
        let smaller = Wide::new(sign, -1601);
        // The last term is half as large but has four times the weight.
        for mut terms in [[half, larger, smaller], [larger, half, smaller]] {
            let mut weights = [1, 1, 4];
            for _ in 0..3 {
                let result = Wide::weighted_total_3(terms, weights, 1.0, one);
                assert_eq!(result, sign * f64::from_bits(1));
                terms.rotate_left(1);
                weights.rotate_left(1);
            }
        }
        // At 1.5 subnormal units the lower neighbor is odd. Exact tail
        // cancellation rounds up, while a negative relative tail rounds down.
        let odd = Wide::new(sign * 1.5, -1074);
        for (weight, units) in [(1, 1), (2, 2)] {
            let rate =
                |head| Wide::weighted_total_3([head, larger, smaller], [1, 1, weight], 1.0, one);
            assert!(same(rate(half), sign * 0.0));
            assert_eq!(rate(odd), sign * f64::from_bits(units));
        }
    }
}

#[test]
fn grouping_or_separating_a_tail_preserves_the_last_bit() {
    let d = NonZeroU32::new(u32::MAX).unwrap();
    for gap in [319, 320, 321, 322] {
        for sign in [-1.0, 1.0] {
            let head = Wide::new(sign, -1075);
            let next = Wide::new(sign, -1075 - gap);
            let last = Wide::new(-sign, -1075 - 2 * gap);
            for mut terms in [[head, next, last], [last, next, head]] {
                for _ in 0..3 {
                    let value = Wide::weighted_total_3(terms, [u32::MAX; 3], 1.0, d);
                    assert_eq!(value, sign * f64::from_bits(1));
                    terms.rotate_left(1);
                }
            }
        }
    }
}

#[test]
fn zero_sign_uses_only_terms_with_nonzero_weight() {
    let d = NonZeroU32::new(6).unwrap();
    let minus = Wide::from(-0.0);
    let plus = Wide::ZERO;
    for s in [1.0, -1.0, 0.0, -0.0] {
        let rate = |terms, weights| Wide::weighted_total_3(terms, weights, s, d);
        assert!(same(rate([minus; 3], [0; 3]), 0.0 * s));
        assert!(same(rate([minus, plus, minus], [1, 0, 4]), -0.0 * s));
        assert!(same(rate([minus, plus, minus], [1, 1, 4]), 0.0 * s));
        let cancelled = [Wide::from(1.0), Wide::from(-1.0), minus];
        assert!(same(rate(cancelled, [1, 1, 4]), 0.0 * s));
        assert!(same(rate([Wide::from(-1.0); 3], [1, 1, 4]), -s));
    }
}

#[test]
fn nonfinite_scales_use_the_sign_after_cancellation() {
    let d = NonZeroU32::new(6).unwrap();
    let giant = Wide::new(1.0, i64::from(MAX_POWER));
    let tiny = Wide::new(-1.0, -i64::from(MAX_POWER));
    for scale in [f64::INFINITY, f64::NEG_INFINITY, f64::NAN] {
        let total = |tail| Wide::weighted_total_3([giant, giant * -1.0, tail], [1, 1, 4], scale, d);
        assert!(total(Wide::ZERO).is_nan());
        assert!(same(total(tiny), -scale));
        assert!(same(total(tiny * -1.0), scale));
    }
}
