//! Compare against exact distances to adjacent representable numbers.
use core::num::NonZeroU32;

use super::*;
use crate::staggered::sum::{kulisch, rounding::binary64};

fn rational(x: f64) -> BigRational {
    BigRational::from_float(x).unwrap()
}

fn check_nearest(got: f64, exact: BigRational, negative: bool) {
    assert_eq!(got.is_sign_negative(), negative);
    let x = if negative { -exact } else { exact };
    assert!(x >= BigRational::from_integer(0.into()));
    let overflow = (BigInt::from(1u8) << 1024usize) - (BigInt::from(1u8) << 970usize);
    if x >= BigRational::from_integer(overflow) {
        assert!(got.is_infinite());
        return;
    }
    assert!(got.is_finite());
    let y = got.abs();
    let even = y.to_bits() & 1 == 0;
    let twice = x * BigInt::from(2);
    let low = rational(y.next_down()) + rational(y);
    assert!(
        twice > low || (twice == low && even),
        "rounded too high to {got:?}"
    );
    if y != f64::MAX {
        let high = rational(y) + rational(y.next_up());
        assert!(
            twice < high || (twice == high && even),
            "rounded too low to {got:?}"
        );
    }
}

#[test]
fn the_guard_can_cross_a_limb_at_any_alignment() {
    for high in 0..64 {
        let weight = -128 - high;
        for odd in [0_u64, 1] {
            let kept = (1 << 52) + odd;
            let pair = u128::from(2 * kept + 1) << (11 + high);
            let mut words = [0, pair as u64, (pair >> 64) as u64];
            let lower = 1.0_f64.to_bits() + odd;
            assert_eq!(binary64(&words, weight, false, false), lower + odd);
            assert_eq!(binary64(&words, weight, false, true), lower + 1);
            words[0] = 1;
            assert_eq!(binary64(&words, weight, false, false), lower + 1);
        }
    }
}

#[test]
fn all_subnormal_halfway_alignments_preserve_the_sign_of_zero() {
    for high in 0..64 {
        let weight = -1075 - 128 - high;
        let words = [0, 0, 1_u64 << high];
        for negative in [false, true] {
            let sign = u64::from(negative) << 63;
            assert_eq!(binary64(&words, weight, negative, false), sign);
            assert_eq!(binary64(&words, weight, negative, true), sign + 1);
        }
    }
}

#[test]
fn the_last_finite_midpoint_looks_all_the_way_down_to_the_least_subnormal() {
    for sign in [-1.0_f64, 1.0] {
        let mut sum = ExactSum::ZERO;
        sum.add(sign * f64::MAX);
        sum.add(sign * f64::from_bits((970 + 1023) << 52));
        assert_eq!(sum.total(), sign * f64::INFINITY);
        sum.add(-sign * f64::from_bits(1));
        assert_eq!(sum.total(), sign * f64::MAX);
    }
}

fn unsigned(words: &[u64]) -> BigInt {
    words.iter().rev().fold(BigInt::from(0), |n, word| {
        (n << 64usize) + BigInt::from(*word)
    })
}

// Observe the quotient before conversion. A rounded-word comparison alone
// cannot detect a lost remainder when a lower quotient bit is already set.
fn check_quotient(
    sum: &ExactSum,
    a: f64,
    b: f64,
    divisor: NonZeroU32,
    exact: &BigRational,
    negative: bool,
) {
    let mut scratch = [u64::MAX; kulisch::REPORT_WORDS];
    let q = kulisch::scaled(
        &sum.words,
        sum.window,
        a.to_bits(),
        b.to_bits(),
        divisor.get(),
        &mut scratch,
    );
    check_fraction(q, exact, negative);
}

fn check_fraction(q: kulisch::Quotient<'_>, exact: &BigRational, negative: bool) {
    assert_eq!(q.negative, negative);
    let whole = unsigned(q.words);
    let unit = BigInt::from(1u8) << q.base.unsigned_abs() as usize;
    let magnitude = if negative { -exact } else { exact.clone() };
    let scaled = if q.base < 0 {
        magnitude * unit
    } else {
        magnitude / unit
    };
    assert_eq!(whole, scaled.to_integer());
    assert_eq!(q.remainder, !scaled.is_integer());
    if whole != BigInt::from(0) {
        assert!(whole >= BigInt::from(1u8) << 96usize);
    }
}

#[test]
fn a_sixth_recovers_halfway_ties_and_far_below_guard_perturbations() {
    let six = NonZeroU32::new(6).unwrap();
    let tiny = f64::from_bits(1);
    for sign in [-1.0_f64, 1.0] {
        let mut sum = ExactSum::ZERO;
        sum.add_terms([6.0, 6.0 * f64::EPSILON * 0.5]);
        for (term, expected) in [(0.0, 1.0), (tiny, 1.0_f64.next_up()), (-2.0 * tiny, 1.0)] {
            sum.add(term);
            assert_eq!(sum.scaled_total_div(sign, 1.0, six), sign * expected);
        }
        let mut half = ExactSum::ZERO;
        half.add(3.0 * tiny);
        assert_eq!(
            half.scaled_total_div(sign, 1.0, six).to_bits(),
            (sign * 0.0).to_bits()
        );
        half.add_scaled_product(tiny, tiny, tiny);
        assert_eq!(half.scaled_total_div(sign, 1.0, six), sign * tiny);
    }
}

#[test]
fn minimum_quotient_keeps_a_remainder_even_when_the_report_is_zero() {
    let mut sum = ExactSum::ZERO;
    sum.add(1.0);
    let tiny = f64::from_bits(1);
    let d = NonZeroU32::new(u32::MAX).unwrap();
    let mut scratch = [u64::MAX; kulisch::REPORT_WORDS];
    let q = kulisch::scaled(
        &sum.words,
        sum.window,
        tiny.to_bits(),
        tiny.to_bits(),
        d.get(),
        &mut scratch,
    );
    let whole = unsigned(q.words);
    // 2^128 = (2^32 - 1) * (2^96 + 2^64 + 2^32 + 1) + 1.
    assert_eq!(whole.bits(), 97);
    assert_eq!(whole * d.get() + 1u8, BigInt::from(1u8) << 128usize);
    assert!(q.remainder);
    assert_eq!(sum.scaled_total_div(tiny, tiny, d).to_bits(), 0);
}

#[test]
fn empty_windows_and_zero_factors_preserve_all_three_signs() {
    for value in [0.0, -1.0, 1.0] {
        let mut sum = ExactSum::ZERO;
        sum.add(value);
        for a in [0.0_f64, -0.0, f64::MAX, -f64::MAX] {
            for b in [0.0, -0.0, f64::MAX, -f64::MAX] {
                if value != 0.0 && a != 0.0 && b != 0.0 {
                    continue;
                }
                let negative = (value < 0.0) ^ a.is_sign_negative() ^ b.is_sign_negative();
                let d = NonZeroU32::new(u32::MAX).unwrap();
                let result = sum.scaled_total_div(a, b, d);
                assert_eq!(result.to_bits(), u64::from(negative) << 63);
                check_quotient(&sum, a, b, d, &rational(0.0), negative);
            }
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(256))]

    #[test]
    fn direct_and_scaled_totals_are_nearest_to_the_exact_rational(
        [a, b, c, d, e, f] in prop::array::uniform6(finite()),
        divisor in prop_oneof![Just(1u32), Just(6), Just(u32::MAX), 1..=u32::MAX],
    ) {
        let mut sum = ExactSum::ZERO;
        sum.add_scaled_product(a, b, c);
        sum.add(d);
        let x = rational(a) * rational(b) * rational(c) + rational(d);
        let negative = x < BigRational::from_integer(0.into());
        check_nearest(sum.total(), x.clone(), negative);
        let quotient = x * rational(e) * rational(f) / BigInt::from(divisor);
        let sign = negative ^ e.is_sign_negative() ^ f.is_sign_negative();
        let d = NonZeroU32::new(divisor).unwrap();
        check_quotient(&sum, e, f, d, &quotient, sign);
        check_nearest(sum.scaled_total_div(e, f, d), quotient, sign);
    }
}

// Multiplication by a power of two changes only the Wide exponent.
// Read the oracle inputs before that shift can overflow or underflow f64.
proptest! {
    #![proptest_config(ProptestConfig::with_cases(192))]

    #[test]
    fn weighted_stage_totals_are_nearest_to_the_exact_rational(
        samples in prop::array::uniform3((finite(), 1_u64..2047)),
        weights in prop_oneof![Just([1_u32, 1, 4]), prop::array::uniform3(any::<u32>())],
        scale in finite(),
        divisor in prop_oneof![Just(1u32), Just(6), Just(u32::MAX), 1..=u32::MAX],
    ) {
        use crate::staggered::wide::Wide;
        let inputs = samples.map(|(digits, exponent)| (digits, f64::from_bits(exponent << 52)));
        let mut terms = inputs.map(|(digits, base)| Wide::from(digits) * base);
        let mut total = rational(0.0);
        let mut only_negative_zeros = weights != [0; 3];
        for ((digits, base), weight) in inputs.into_iter().zip(weights) {
            if weight != 0 {
                only_negative_zeros &= digits.to_bits() == (-0.0_f64).to_bits();
            }
            total += rational(digits) * rational(base) * BigInt::from(weight);
        }
        let sign = (only_negative_zeros || total < rational(0.0)) ^ scale.is_sign_negative();
        let d = NonZeroU32::new(divisor).unwrap();
        let mut permuted = weights;
        let bits = Wide::weighted_total_3(terms, weights, scale, d);
        check_nearest(bits, total * rational(scale) / BigInt::from(divisor), sign);
        for _ in 0..2 {
            terms.rotate_left(1);
            permuted.rotate_left(1);
            let actual = Wide::weighted_total_3(terms, permuted, scale, d);
            prop_assert_eq!(actual.to_bits(), bits.to_bits());
        }
    }
}

fn extended(digits: f64, power: i32) -> BigRational {
    let unit = BigInt::from(1u8) << power.unsigned_abs() as usize;
    if power < 0 {
        rational(digits) / unit
    } else {
        rational(digits) * unit
    }
}

fn normalized() -> impl Strategy<Value = f64> {
    prop_oneof![
        1 => Just(0.0),
        1 => Just(-0.0),
        8 => (any::<bool>(), 0..(1u64 << 52)).prop_map(|(neg, bits)| {
            f64::from_bits((u64::from(neg) << 63) | 1.0_f64.to_bits() | bits)
        }),
    ]
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(192))]

    // Check the full retained integer and sticky bit, including when the
    // final rounding is insensitive to a distant term or a dirty word.
    #[test]
    fn weighted_quotient_has_the_exact_floor_and_fraction_flag(
        inputs in prop::array::uniform3((normalized(), -4096i32..=4096)),
        weights in prop_oneof![Just([1_u32, 1, 4]), Just([0; 3]), prop::array::uniform3(any::<u32>())],
        scale in prop_oneof![1 => Just(-0.0), 1 => Just(0.0), 8 => finite()],
        divisor in prop_oneof![Just(1u32), Just(6), Just(u32::MAX), 1..=u32::MAX],
    ) {
        let [x, y, z] = core::array::from_fn(|i| kulisch::Rate {
            digits: inputs[i].0.to_bits(),
            power: inputs[i].1,
            weight: weights[i],
        });
        let mut scratch = [u64::MAX; kulisch::REPORT_WORDS];
        let q = kulisch::scaled_rates(x, y, z, scale.to_bits(), divisor, &mut scratch);
        let mut total = rational(0.0);
        let mut negative_zero = weights != [0; 3];
        for ((digits, power), weight) in inputs.into_iter().zip(weights) {
            if weight != 0 {
                negative_zero &= digits.to_bits() == (-0.0_f64).to_bits();
                total += extended(digits, power) * BigInt::from(weight);
            }
        }
        let negative = (negative_zero || total < rational(0.0)) ^ scale.is_sign_negative();
        let exact = total * rational(scale) / BigInt::from(divisor);
        check_fraction(q, &exact, negative);
    }
}

#[test]
fn a_nan_face_survives_an_infinite_square_in_either_order() {
    use crate::staggered::{Ends, Faces, Layout, kinetic_energy};
    let layout = Layout::new([3; 2], [1.0; 2], [Ends::Periodic; 2]).unwrap();
    for bad in [f64::INFINITY, f64::NEG_INFINITY] {
        let mut faces = Faces::zeros(&layout).unwrap();
        faces.rows_mut().next().unwrap().1[1] = bad;
        assert_eq!(kinetic_energy(&faces.close()), f64::INFINITY);
        for pair in [[bad, f64::NAN], [f64::NAN, bad]] {
            let mut faces = Faces::zeros(&layout).unwrap();
            faces.rows_mut().next().unwrap().1[..2].copy_from_slice(&pair);
            assert!(kinetic_energy(&faces.close()).is_nan());
        }
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    #[test]
    fn kinetic_energy_rounds_the_volume_times_every_exact_square_once(
        entries in prop::collection::vec(finite(), 1..=32),
        exponent in -490_i32..=490,
    ) {
        use crate::staggered::{Ends, Faces, Layout, kinetic_energy, velocity_squares_in};
        let side = 2.0_f64.powi(exponent);
        let layout = Layout::new([4; 2], [side; 2], [Ends::Periodic; 2]).unwrap();
        let mut faces = Faces::zeros(&layout).unwrap();
        for (out, x) in faces.rows_mut().flat_map(|(_, row)| row).zip(&entries) {
            *out = *x;
        }
        let velocity = faces.close();
        let squares = entries.iter().map(|&x| rational(x) * rational(x)).sum::<BigRational>();
        let total = velocity_squares_in(&velocity, 0..4);
        let units = &squares * (BigInt::from(1u8) << 4352usize);
        prop_assert!(units.is_integer());
        prop_assert_eq!(stored(&total), units.to_integer());
        let exact = squares * rational(layout.cell_volume()) / BigInt::from(2);
        check_nearest(kinetic_energy(&velocity), exact, false);
    }
}

proptest! {
    #![proptest_config(ProptestConfig::with_cases(96))]

    #[test]
    fn extreme_jump_rows_round_once_in_the_extended_range(
        pairs in prop::collection::vec((finite(), finite()), 0..8),
        tiny in any::<bool>(),
    ) {
        use crate::staggered::sum::jumps;
        let sample = |x: f64| {
            if tiny {
                let exponent = (x.to_bits() >> 52) % 462;
                f64::from_bits((x.to_bits() & !(0x7ff << 52)) | (exponent << 52))
            } else {
                x
            }
        };
        let (mut from, mut to): (Vec<_>, Vec<_>) =
            pairs.into_iter().map(|(u, v)| (sample(u), sample(v))).unzip();
        let mut rise = rational(0.0);
        let mut squares = rational(0.0);
        for (&u, &v) in from.iter().zip(&to) {
            let d = rational(v) - rational(u);
            rise += &d;
            squares += &d * &d;
        }
        let negative = rise < rational(0.0);
        check_nearest(jumps::total(&from, &to).to_f64(), rise, negative);

        // Force the extended path. The scaled answer is normal, so the
        // power of two introduces no additional rounding.
        let (anchor, factor) = if tiny {
            (2.0_f64.powi(-560), 2.0_f64.powi(1023))
        } else {
            (f64::MAX, f64::from_bits(1))
        };
        from.push(anchor);
        to.push(0.0);
        squares += rational(anchor) * rational(anchor);
        let got = (jumps::squares(&from, &to) * factor).to_f64();
        check_nearest(got, squares * rational(factor), false);
    }
}

#[test]
fn a_positive_subnormal_square_row_recovers_a_smaller_jump() {
    use crate::staggered::sum::jumps;
    let a = 2.0_f64.powi(-537);
    let b = 2.0_f64.powi(-538);
    assert_eq!((a * a + b * b).to_bits(), 1);
    let row = jumps::squares(&[a, b], &[0.0, 0.0]);
    assert_eq!(
        (row * 2.0_f64.powi(1023)).to_f64(),
        1.25 * 2.0_f64.powi(-51)
    );
}
