use std::cmp::Ordering;

use num_bigint::{BigInt, BigUint, Sign};

mod dyadic;
mod limbs;

/// Split a finite word into `mantissa * 2^(exponent - 1074)`.
pub(crate) fn split(value: f64) -> (i64, u32) {
    debug_assert!(value.is_finite());
    dyadic::split_bits(value.to_bits())
}

/// Every finite binary64 word is an integer multiple of 2^-1074.
pub(crate) fn units(value: f64) -> BigInt {
    let (mantissa, exponent) = split(value);
    BigInt::from(mantissa) << exponent
}

/// Exact signed accumulator over the full finite binary64 exponent range, in units of 2^-1074.
///
/// Thirty-six 64-bit two's-complement limbs provide 2098 value bits plus 206 guard/sign bits
/// above `f64::MAX`, avoiding per-term `BigInt` heap allocations on large meshes.
#[derive(Clone)]
pub(crate) struct ExactWordSum {
    limbs: [u64; 36],
}

impl ExactWordSum {
    pub(crate) const fn new() -> Self {
        Self { limbs: [0; 36] }
    }

    pub(crate) fn add(&mut self, value: f64) {
        let (mantissa, exponent) = split(value);
        limbs::add(&mut self.limbs, mantissa, exponent);
    }

    pub(crate) fn into_bigint(mut self) -> BigInt {
        let negative = (self.limbs[35] >> 63) != 0;
        if negative {
            let mut carry = true;
            for limb in &mut self.limbs {
                let (v, c) = (!*limb).overflowing_add(u64::from(carry));
                *limb = v;
                carry = c;
            }
        }
        let mut digits = [0_u32; 72];
        for (i, &limb) in self.limbs.iter().enumerate() {
            digits[2 * i] = limb as u32;
            digits[2 * i + 1] = (limb >> 32) as u32;
        }
        let Some(top) = digits.iter().rposition(|&d| d != 0) else {
            return BigInt::default();
        };
        let sign = if negative { Sign::Minus } else { Sign::Plus };
        BigInt::from_slice(sign, &digits[..=top])
    }
}

/// Exact sum of up to `N` binary64 words with small integer weights, in units of 2^-1074.
pub(crate) struct WeightedSum<const N: usize> {
    terms: [(i64, u32); N],
    len: usize,
}

impl<const N: usize> WeightedSum<N> {
    /// Largest weight magnitude, so that a weighted mantissa stays below 2^60.
    const MAX_WEIGHT: i32 = 64;
    /// Largest exponent span whose aligned terms cannot overflow `i128`.
    const WINDOW: u32 = 56;

    pub(crate) const fn new() -> Self {
        const { assert!(N <= 1 << 10) };
        Self {
            terms: [(0, 0); N],
            len: 0,
        }
    }

    pub(crate) fn add(&mut self, value: f64, weight: i32) {
        debug_assert!(weight.abs() <= Self::MAX_WEIGHT);
        let (mantissa, exponent) = split(value);
        if mantissa != 0 && weight != 0 {
            self.terms[self.len] = (mantissa * i64::from(weight), exponent);
            self.len += 1;
        }
    }

    /// Smallest and largest exponent. An empty sum gives zeros.
    fn span(&self) -> (u32, u32) {
        let exponents = self.terms[..self.len].iter().map(|&(_, e)| e);
        exponents
            .clone()
            .min()
            .zip(exponents.max())
            .unwrap_or_default()
    }

    /// The sum over `2^low`, when all terms share a window.
    fn windowed(&self, (low, high): (u32, u32)) -> Option<i128> {
        let aligned = |&(m, e): &(i64, u32)| i128::from(m) << (e - low);
        (high - low <= Self::WINDOW).then(|| self.terms[..self.len].iter().map(aligned).sum())
    }

    /// Round `sum * 2^exponent` once, to nearest, ties to even.
    pub(crate) fn round(&self, exponent: i64) -> f64 {
        if self.len == 0 {
            return 0.0;
        }
        let span = self.span();
        let power = exponent + i64::from(span.0);
        if let Some(sum) = self.windowed(span) {
            if sum == 0 {
                return 0.0;
            }
            if (-1022..=1023).contains(&power) {
                // The cast rounds once. Scaling is exact unless it leaves the normal range.
                let value = sum as f64 * f64::from_bits(((power + 1023) as u64) << 52);
                if value.is_normal() {
                    return value;
                }
            }
            let mag = sum.unsigned_abs();
            return nearest_u192_pow2([mag as u64, (mag >> 64) as u64, 0], sum < 0, power);
        }
        self.divide(&BigUint::from(1_u8), exponent)
    }

    /// Round `sum * factor * 2^exponent` once, to nearest, ties to even.
    /// `factor` is split as `mantissa * 2^(factor_exp - 1074)`; caller folds `-1074` into `exponent`.
    pub(crate) fn mul_split_round(
        &self,
        factor_mantissa: i64,
        factor_exp: u32,
        exponent: i64,
    ) -> f64 {
        if self.len == 0 || factor_mantissa == 0 {
            return 0.0;
        }
        let span = self.span();
        if let Some(sum) = self.windowed(span) {
            if sum == 0 {
                return 0.0;
            }
            let negative = (sum < 0) ^ (factor_mantissa < 0);
            let prod = mul_u128_u64(sum.unsigned_abs(), factor_mantissa.unsigned_abs());
            let power = exponent + i64::from(span.0) + i64::from(factor_exp);
            return nearest_u192_pow2(prod, negative, power);
        }
        let aligned = |&(m, e): &(i64, u32)| BigInt::from(m) << (e - span.0);
        let sum: BigInt = self.terms[..self.len].iter().map(aligned).sum();
        let one = BigUint::from(1_u8);
        nearest(
            sum * factor_mantissa,
            &one,
            exponent + i64::from(span.0) + i64::from(factor_exp),
        )
    }

    /// Round `sum / denominator * 2^exponent` once using exact stack arithmetic when windowed.
    /// The denominator is positive.
    pub(crate) fn divide_u128(&self, denominator: u128, exponent: i64) -> f64 {
        debug_assert!(denominator > 0);
        if self.len == 0 {
            return 0.0;
        }
        if denominator == 1 {
            return self.round(exponent);
        }
        let span = self.span();
        if let Some(sum) = self.windowed(span) {
            return nearest_u128(sum, denominator, exponent + i64::from(span.0));
        }
        let aligned = |&(m, e): &(i64, u32)| BigInt::from(m) << (e - span.0);
        let sum: BigInt = self.terms[..self.len].iter().map(aligned).sum();
        let den = BigUint::from(denominator);
        nearest(sum, &den, exponent + i64::from(span.0))
    }

    /// Round `sum / denominator * 2^exponent` once. The denominator is positive.
    #[cfg(test)]
    pub(crate) fn divide(&self, denominator: &BigUint, exponent: i64) -> f64 {
        if self.len == 0 {
            return 0.0;
        }
        let span = self.span();
        let sum = self.windowed(span).map_or_else(
            || {
                let aligned = |&(m, e): &(i64, u32)| BigInt::from(m) << (e - span.0);
                self.terms[..self.len].iter().map(aligned).sum()
            },
            BigInt::from,
        );
        nearest(sum, denominator, exponent + i64::from(span.0))
    }

    #[cfg(not(test))]
    fn divide(&self, denominator: &BigUint, exponent: i64) -> f64 {
        let span = self.span();
        let aligned = |&(m, e): &(i64, u32)| BigInt::from(m) << (e - span.0);
        let sum: BigInt = self.terms[..self.len].iter().map(aligned).sum();
        nearest(sum, denominator, exponent + i64::from(span.0))
    }
}

fn mul_u128_u64(a: u128, b: u64) -> [u64; 3] {
    let b = u128::from(b);
    let lo = (a & u128::from(u64::MAX)) * b;
    let hi = (a >> 64) * b + (lo >> 64);
    [lo as u64, hi as u64, (hi >> 64) as u64]
}

fn shl_u128_to_u192(a: u128, shift: u32) -> [u64; 3] {
    let w = (shift / 64) as usize;
    let b = shift % 64;
    let a0 = a as u64;
    let a1 = (a >> 64) as u64;
    let mut out = [0_u64; 3];
    if b == 0 {
        if w < 3 {
            out[w] = a0;
        }
        if w + 1 < 3 {
            out[w + 1] = a1;
        }
    } else {
        if w < 3 {
            out[w] = a0 << b;
        }
        if w + 1 < 3 {
            out[w + 1] = (a0 >> (64 - b)) | (a1 << b);
        }
        if w + 2 < 3 {
            out[w + 2] = a1 >> (64 - b);
        }
    }
    out
}

fn shl_u192(a: [u64; 3], shift: u32) -> [u64; 3] {
    let w = (shift / 64) as usize;
    let b = shift % 64;
    let mut out = [0_u64; 3];
    if b == 0 {
        out[w..3].copy_from_slice(&a[..(3 - w)]);
    } else {
        let mut carry = 0_u64;
        for i in 0..(3 - w) {
            out[i + w] = (a[i] << b) | carry;
            carry = a[i] >> (64 - b);
        }
    }
    out
}

fn shr1_u192(a: [u64; 3]) -> [u64; 3] {
    [
        (a[0] >> 1) | (a[1] << 63),
        (a[1] >> 1) | (a[2] << 63),
        a[2] >> 1,
    ]
}

fn cmp_u192(a: [u64; 3], b: [u64; 3]) -> Ordering {
    a[2].cmp(&b[2])
        .then_with(|| a[1].cmp(&b[1]))
        .then_with(|| a[0].cmp(&b[0]))
}

fn sub_u192(a: [u64; 3], b: [u64; 3]) -> [u64; 3] {
    let (d0, b0) = a[0].overflowing_sub(b[0]);
    let (d1, b1a) = a[1].overflowing_sub(b[1]);
    let (d1, b1b) = d1.overflowing_sub(u64::from(b0));
    let d2 = a[2].wrapping_sub(b[2]).wrapping_sub(u64::from(b1a || b1b));
    [d0, d1, d2]
}

fn shr_u192_u64(a: [u64; 3], shift: u32) -> u64 {
    let w = (shift / 64) as usize;
    if w >= 3 {
        return 0;
    }
    let b = shift % 64;
    if b == 0 {
        a[w]
    } else {
        let hi = if w + 1 < 3 { a[w + 1] << (64 - b) } else { 0 };
        (a[w] >> b) | hi
    }
}

fn bit_u192(a: [u64; 3], pos: u32) -> bool {
    let w = (pos / 64) as usize;
    w < 3 && ((a[w] >> (pos % 64)) & 1) != 0
}

fn any_below_u192(a: [u64; 3], pos: u32) -> bool {
    let w = (pos / 64) as usize;
    let b = pos % 64;
    for &limb in &a[..w.min(3)] {
        if limb != 0 {
            return true;
        }
    }
    w < 3 && b > 0 && (a[w] & ((1_u64 << b) - 1)) != 0
}

/// Round `(-1)^negative * mag * 2^exponent` once, to nearest, ties to even.
fn nearest_u192_pow2(mag: [u64; 3], negative: bool, exponent: i64) -> f64 {
    let Some(top_word) = mag.iter().rposition(|&w| w != 0) else {
        return 0.0;
    };
    let bits = (top_word as i64) * 64 + (64 - i64::from(mag[top_word].leading_zeros()));
    let top = (bits - 1) + exponent;
    let magnitude_word = if top > 1023 {
        f64::INFINITY
    } else if top < -1075 {
        0.0
    } else {
        let spacing = (-1074_i64).max(top - 52);
        let shift = exponent - spacing;
        let (count, increment) = if shift >= 0 {
            (mag[0] << (shift as u32), false)
        } else {
            let r = (-shift) as u32;
            let count = shr_u192_u64(mag, r);
            let half = bit_u192(mag, r - 1);
            let sticky = any_below_u192(mag, r - 1);
            (count, half && (sticky || !count.is_multiple_of(2)))
        };
        f64::from_bits(((spacing + 1074) as u64) * (1_u64 << 52) + count + u64::from(increment))
    };
    if negative {
        -magnitude_word
    } else {
        magnitude_word
    }
}

/// Round `(numerator / denominator) * 2^exponent` once, to nearest, ties to even,
/// without heap allocation. The denominator is positive.
pub(crate) fn nearest_u128(numerator: i128, denominator: u128, exponent: i64) -> f64 {
    debug_assert!(denominator > 0);
    if numerator == 0 {
        return 0.0;
    }
    let negative = numerator < 0;
    let mag = numerator.unsigned_abs();
    let mag_bits = 128 - mag.leading_zeros();
    let den_bits = 128 - denominator.leading_zeros();
    let leading = i64::from(mag_bits) - i64::from(den_bits);
    let below = if leading >= 0 {
        mag < (denominator << (leading as u32))
    } else {
        (mag << ((-leading) as u32)) < denominator
    };
    let top = leading - i64::from(below) + exponent;
    let magnitude_word = if top > 1023 {
        f64::INFINITY
    } else if top < -1075 {
        0.0
    } else {
        let spacing = (-1074_i64).max(top - 52);
        let shift = exponent - spacing;
        let (count, increment) = if shift >= 0 && mag_bits + (shift as u32) <= 128 {
            let scaled = mag << (shift as u32);
            let q = (scaled / denominator) as u64;
            let rem = scaled % denominator;
            let cmp = rem.cmp(&(denominator - rem));
            let inc = matches!(cmp, Ordering::Greater)
                || (matches!(cmp, Ordering::Equal) && !q.is_multiple_of(2));
            (q, inc)
        } else if shift < 0 && den_bits + ((-shift) as u32) <= 128 {
            let div = denominator << ((-shift) as u32);
            let q = (mag / div) as u64;
            let rem = mag % div;
            let cmp = rem.cmp(&(div - rem));
            let inc = matches!(cmp, Ordering::Greater)
                || (matches!(cmp, Ordering::Equal) && !q.is_multiple_of(2));
            (q, inc)
        } else {
            // Exact bounds: for shift >= 0, scaled < 2^181; for shift < 0, div < 2^129.
            // Both scaled, div, and div << (q_bits - 1) fit in 192 bits.
            let (scaled, div) = if shift >= 0 {
                (
                    shl_u128_to_u192(mag, shift as u32),
                    [denominator as u64, (denominator >> 64) as u64, 0],
                )
            } else {
                (
                    [mag as u64, (mag >> 64) as u64, 0],
                    shl_u128_to_u192(denominator, (-shift) as u32),
                )
            };
            let q_bits = (top - spacing + 1) as u32;
            let mut rem = scaled;
            let mut q = 0_u64;
            if q_bits > 0 {
                let mut d = shl_u192(div, q_bits - 1);
                for bit in (0..q_bits).rev() {
                    if cmp_u192(rem, d) != Ordering::Less {
                        rem = sub_u192(rem, d);
                        q |= 1_u64 << bit;
                    }
                    d = shr1_u192(d);
                }
            }
            let twice_rem = shl_u192(rem, 1);
            let inc = match cmp_u192(twice_rem, div) {
                Ordering::Greater => true,
                Ordering::Equal => !q.is_multiple_of(2),
                Ordering::Less => false,
            };
            (q, inc)
        };
        f64::from_bits(((spacing + 1074) as u64) * (1_u64 << 52) + count + u64::from(increment))
    };
    if negative {
        -magnitude_word
    } else {
        magnitude_word
    }
}

/// Round (numerator / denominator) × 2^exponent once, to nearest, ties to even.
/// The denominator is positive. Exact cancellation yields +0; nonzero values
/// preserve their sign when rounded to zero or infinity.
pub(crate) fn nearest(numerator: BigInt, denominator: &BigUint, exponent: i64) -> f64 {
    debug_assert!(denominator.bits() > 0);
    if numerator.sign() == Sign::NoSign {
        return 0.0;
    }
    let magnitude = numerator.magnitude();
    let leading = magnitude.bits() as i64 - denominator.bits() as i64;
    let below = if leading >= 0 {
        magnitude < &(denominator << leading as usize)
    } else {
        &(magnitude << (-leading) as usize) < denominator
    };
    let top = leading - i64::from(below) + exponent;
    let magnitude_word = if top > 1023 {
        f64::INFINITY
    } else if top < -1075 {
        0.0
    } else {
        // Divide in units of the target spacing. Including the remainder in
        // the halfway test handles non-dyadic mass division and subnormal ties.
        let spacing = (-1074).max(top - 52);
        let shift = exponent - spacing;
        let (scaled, divisor) = if shift >= 0 {
            (magnitude << shift as usize, denominator.clone())
        } else {
            (magnitude.clone(), denominator << (-shift) as usize)
        };
        let quotient = &scaled / &divisor;
        let twice_remainder = (scaled - &quotient * &divisor) << 1_usize;
        let count = u64::try_from(quotient).expect("at most 53 bits");
        let increment =
            twice_remainder > divisor || (twice_remainder == divisor && !count.is_multiple_of(2));
        // The hidden normal bit is in count; an increment may carry into the exponent.
        f64::from_bits(((spacing + 1074) as u64) * (1_u64 << 52) + count + u64::from(increment))
    };
    if numerator.sign() == Sign::Minus {
        -magnitude_word
    } else {
        magnitude_word
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use proptest::prelude::*;

    #[test]
    fn nearest_handles_signed_ties_and_carry_at_the_range_limits() {
        let q = f64::from_bits(1);
        let one = BigUint::from(1_u8);
        for (coefficient, exponent, expected) in [
            (1_u64, -1075, 0.0),
            (3, -1075, 2.0 * q),
            ((1 << 53) - 1, -1075, f64::MIN_POSITIVE),
            ((1 << 53) + 1, -53, 1.0),
            ((1 << 53) + 3, -53, 1.0_f64.next_up().next_up()),
            ((1 << 55) - 3, 969, f64::MAX),
            ((1 << 54) - 1, 970, f64::INFINITY),
        ] {
            let n = BigInt::from(coefficient);
            assert_eq!(
                nearest(n.clone(), &one, exponent).to_bits(),
                expected.to_bits()
            );
            assert_eq!(nearest(-n, &one, exponent).to_bits(), (-expected).to_bits());
        }
    }

    #[test]
    fn exact_units_cover_signed_zero_subnormal_and_normal_transitions() {
        let q = BigInt::from(1);
        for (x, expected) in [
            (0.0, BigInt::default()),
            (f64::from_bits(1), q.clone()),
            (f64::MIN_POSITIVE.next_down(), (&q << 52) - 1),
            (f64::MIN_POSITIVE, &q << 52),
            (1.0, &q << 1074),
            (f64::MAX, ((&q << 53) - 1) << 2045),
        ] {
            assert_eq!(units(x), expected);
            assert_eq!(units(-x), -expected);
        }
    }

    #[test]
    fn carries_and_borrows_recover_one_quantum_after_wide_cancellation() {
        let tiny = f64::from_bits(1);
        for sign in [1.0, -1.0] {
            for exponent in 1..=2046_u64 {
                // A full significand spans each bit offset in the two touched limbs.
                let wide = f64::from_bits(((exponent + 1) << 52) - 1);
                let mut sum = ExactWordSum::new();
                let mut expected = BigInt::default();
                for x in [-tiny, wide, wide, tiny, -wide, -wide, tiny] {
                    sum.add(sign * x);
                    expected += units(sign * x);
                    assert_eq!(sum.clone().into_bigint(), expected);
                }
                assert_eq!(sum.into_bigint(), units(sign * tiny));
            }
        }
    }

    // Finite words of every size. Half of them share a narrow window.
    fn word() -> impl Strategy<Value = f64> {
        let any_word = any::<f64>().prop_filter("finite", |x| x.is_finite());
        let edge = prop::sample::select(vec![
            0.0,
            -0.0,
            f64::MAX,
            -f64::MAX,
            f64::MIN_POSITIVE,
            5e-324,
        ]);
        prop_oneof![4 => -8.0..8.0_f64, 2 => any_word, 1 => edge, 1 => -1e-307..1e-307_f64]
    }

    proptest! {
        #[test]
        fn decoded_units_reconstruct_the_exact_rational_word(raw in any::<u64>()) {
            use num_rational::BigRational as Q;

            let x = f64::from_bits(raw);
            prop_assume!(x.is_finite());
            let value = Q::new(units(x), BigInt::from(1) << 1074);
            prop_assert_eq!(value, Q::from_float(x).unwrap());
        }

        #[test]
        fn weighted_sum_rounds_like_the_full_integers(
            terms in prop::collection::vec((word(), -36..=64_i32), 0..=19),
            exponent in prop::sample::select(vec![-1074_i64, -1076, -1080, -2000, 0]),
            density in 1e-3..1e3_f64,
            volume in 1e-3..1e3_f64,
        ) {
            let mut sum = WeightedSum::<19>::new();
            let mut full = BigInt::default();
            for (value, weight) in terms {
                sum.add(value, weight);
                full += units(value) * weight;
            }
            let one = BigUint::from(1_u8);
            let mass = (units(density) * units(volume)).into_parts().1;
            let tz = mass.trailing_zeros().unwrap();
            let odd_u128 = u128::try_from(&(&mass >> tz)).unwrap();
            let odd_big = BigUint::from(odd_u128);
            for (denominator, value) in [
                (&one, sum.round(exponent)),
                (&one, sum.divide(&one, exponent)),
                (&one, sum.divide_u128(1, exponent)),
                (&odd_big, sum.divide(&odd_big, exponent)),
                (&odd_big, sum.divide_u128(odd_u128, exponent)),
            ] {
                let expected = nearest(full.clone(), denominator, exponent);
                prop_assert_eq!(value.to_bits(), expected.to_bits());
            }
        }

        #[test]
        fn nearest_u128_matches_bigint_across_full_128_bit_ratios(
            num in any::<i128>(),
            den in 1_u128..=u128::MAX,
            exponent in -1200_i64..=1200_i64,
        ) {
            let expected = nearest(BigInt::from(num), &BigUint::from(den), exponent);
            prop_assert_eq!(nearest_u128(num, den, exponent).to_bits(), expected.to_bits());
        }

        #[test]
        fn mul_split_round_matches_bigint_product(
            terms in prop::collection::vec((word(), -36..=64_i32), 0..=19),
            exponent in prop::sample::select(vec![-2148_i64, -2149, -2000, -1074]),
            factor in word(),
        ) {
            let mut sum = WeightedSum::<19>::new();
            let mut full = BigInt::default();
            for (value, weight) in terms {
                sum.add(value, weight);
                full += units(value) * weight;
            }
            let one = BigUint::from(1_u8);
            let (fm, fe) = split(factor);
            let expected = nearest(full * units(factor), &one, exponent);
            prop_assert_eq!(
                sum.mul_split_round(fm, fe, exponent).to_bits(),
                expected.to_bits()
            );
        }

        #[test]
        fn exact_word_sum_matches_bigint_units(
            values in prop::collection::vec(word(), 0..=48),
        ) {
            let mut acc = ExactWordSum::new();
            let mut expected = BigInt::default();
            for v in values {
                acc.add(v);
                expected += units(v);
                prop_assert_eq!(&acc.clone().into_bigint(), &expected);
            }
            prop_assert_eq!(acc.into_bigint(), expected);
        }
    }

    proptest! {
        #![proptest_config(ProptestConfig::with_cases(128))]
        #[test]
        fn projection_of_a_ratio_of_binary64_words_agrees_with_division(
            numerator_bits in 1..f64::INFINITY.to_bits(),
            denominator_bits in 1..f64::INFINITY.to_bits(),
            negative in any::<bool>(),
        ) {
            let x = f64::from_bits(numerator_bits | (u64::from(negative) << 63));
            let y = f64::from_bits(denominator_bits);
            prop_assert_eq!(nearest(units(x), units(y).magnitude(), 0).to_bits(), (x/y).to_bits());
        }
    }
}
