//! Signed 512-bit words for the cleared-denominator residual.

#![allow(clippy::question_mark)] // Keep branches explicit for extraction.

const LIMBS: usize = 16;
const RADIX: u64 = 4_294_967_296;

/// A signed integer whose magnitude is below `2^512`.
///
/// Limbs hold the magnitude in little-endian base `2^32`. Zero is never
/// negative, so each value has one representation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Word {
    negative: bool,
    limbs: [u32; LIMBS],
}

impl Word {
    pub(super) const ZERO: Self = Self {
        negative: false,
        limbs: [0; LIMBS],
    };

    pub(super) const fn from_u64(value: u64) -> Self {
        let mut limbs = [0; LIMBS];
        limbs[0] = (value % RADIX) as u32;
        limbs[1] = (value / RADIX) as u32;
        Self {
            negative: false,
            limbs,
        }
    }

    pub(super) const fn from_i128(value: i128) -> Self {
        let radix = RADIX as u128;
        // Spelled out because Aeneas has no model of `i128::unsigned_abs`.
        // Negating `value + 1` cannot overflow, even at `i128::MIN`.
        let mut magnitude = if value >= 0 {
            value as u128
        } else {
            (-(value + 1)) as u128 + 1
        };
        let mut limbs = [0; LIMBS];
        let mut i = 0;
        while i < 4 {
            limbs[i] = (magnitude % radix) as u32;
            magnitude /= radix;
            i += 1;
        }
        Self {
            negative: value < 0,
            limbs,
        }
    }

    pub(super) const fn is_negative(self) -> bool {
        self.negative
    }

    pub(super) const fn abs(self) -> Self {
        Self {
            negative: false,
            limbs: self.limbs,
        }
    }

    const fn neg(self) -> Self {
        signed(!self.negative, self.limbs)
    }

    /// The exact product, or `None` if its magnitude reaches `2^512`.
    pub(super) fn mul(self, rhs: Self) -> Option<Self> {
        let Some(limbs) = mul_magnitudes(self.limbs, rhs.limbs) else {
            return None;
        };
        Some(signed(self.negative != rhs.negative, limbs))
    }

    /// The exact sum, or `None` if its magnitude reaches `2^512`.
    pub(super) fn add(self, rhs: Self) -> Option<Self> {
        if self.negative == rhs.negative {
            let Some(limbs) = add_magnitudes(self.limbs, rhs.limbs) else {
                return None;
            };
            return Some(signed(self.negative, limbs));
        }
        if at_most(rhs.limbs, self.limbs) {
            Some(signed(self.negative, sub_magnitudes(self.limbs, rhs.limbs)))
        } else {
            Some(signed(rhs.negative, sub_magnitudes(rhs.limbs, self.limbs)))
        }
    }

    /// The exact difference, or `None` if its magnitude reaches `2^512`.
    pub(super) fn sub(self, rhs: Self) -> Option<Self> {
        self.add(rhs.neg())
    }
}

const fn signed(negative: bool, limbs: [u32; LIMBS]) -> Word {
    Word {
        negative: negative && !is_zero(limbs),
        limbs,
    }
}

const fn is_zero(limbs: [u32; LIMBS]) -> bool {
    let mut i = 0;
    while i < LIMBS {
        if limbs[i] != 0 {
            return false;
        }
        i += 1;
    }
    true
}

// The highest differing limb decides the comparison.
const fn at_most(left: [u32; LIMBS], right: [u32; LIMBS]) -> bool {
    let mut at_most = true;
    let mut i = 0;
    while i < LIMBS {
        if left[i] != right[i] {
            at_most = left[i] < right[i];
        }
        i += 1;
    }
    at_most
}

fn add_magnitudes(left: [u32; LIMBS], right: [u32; LIMBS]) -> Option<[u32; LIMBS]> {
    let mut limbs = [0; LIMBS];
    let mut carry = 0u64;
    let mut i = 0;
    while i < LIMBS {
        let sum = left[i] as u64 + right[i] as u64 + carry;
        limbs[i] = (sum % RADIX) as u32;
        carry = sum / RADIX;
        i += 1;
    }
    if carry == 0 { Some(limbs) } else { None }
}

// Requires `right <= left`, so the final borrow is zero.
fn sub_magnitudes(left: [u32; LIMBS], right: [u32; LIMBS]) -> [u32; LIMBS] {
    let mut limbs = [0; LIMBS];
    let mut borrow = 0u64;
    let mut i = 0;
    while i < LIMBS {
        let subtrahend = right[i] as u64 + borrow;
        let minuend = left[i] as u64;
        if subtrahend <= minuend {
            limbs[i] = (minuend - subtrahend) as u32;
            borrow = 0;
        } else {
            limbs[i] = (minuend + RADIX - subtrahend) as u32;
            borrow = 1;
        }
        i += 1;
    }
    limbs
}

// Append a digit: `RADIX * accumulator + left * digit`.
fn append_product(
    accumulator: [u32; LIMBS],
    left: [u32; LIMBS],
    digit: u32,
) -> Option<[u32; LIMBS]> {
    let mut limbs = [0; LIMBS];
    let mut carry = 0u64;
    let mut shifted = 0u32;
    let mut i = 0;
    while i < LIMBS {
        // Each limb and the carry are below RADIX, so sum is at most RADIX² - 1.
        let sum = left[i] as u64 * digit as u64 + shifted as u64 + carry;
        limbs[i] = (sum % RADIX) as u32;
        carry = sum / RADIX;
        shifted = accumulator[i];
        i += 1;
    }
    if carry == 0 && shifted == 0 {
        Some(limbs)
    } else {
        None
    }
}

fn mul_magnitudes(left: [u32; LIMBS], right: [u32; LIMBS]) -> Option<[u32; LIMBS]> {
    let mut accumulator = [0; LIMBS];
    let mut i = LIMBS;
    while i > 0 {
        i -= 1;
        accumulator = match append_product(accumulator, left, right[i]) {
            Some(next) => next,
            None => return None,
        };
    }
    Some(accumulator)
}

#[cfg(test)]
mod tests {
    use super::{LIMBS, Word};

    fn power_of_two(exponent: usize) -> Word {
        let mut limbs = [0; LIMBS];
        limbs[exponent / 32] = 1 << (exponent % 32);
        Word {
            negative: false,
            limbs,
        }
    }

    fn top() -> Word {
        Word {
            negative: false,
            limbs: [u32::MAX; LIMBS],
        }
    }

    #[test]
    fn small_values_match_native_arithmetic() {
        let samples = [
            0,
            1,
            -1,
            7,
            -12,
            u32::MAX as i128,
            i64::MAX as i128,
            i64::MIN as i128,
            (1 << 63) + 5,
            -(1 << 63) - 5,
        ];
        for a in samples {
            for b in samples {
                let x = Word::from_i128(a);
                let y = Word::from_i128(b);
                assert_eq!(x.add(y), Some(Word::from_i128(a + b)), "{a} + {b}");
                assert_eq!(x.sub(y), Some(Word::from_i128(a - b)), "{a} - {b}");
                assert_eq!(x.mul(y), Some(Word::from_i128(a * b)), "{a} * {b}");
            }
        }
    }

    #[test]
    fn zero_has_one_sign() {
        let one = Word::from_i128(1);
        assert_eq!(one.sub(one), Some(Word::ZERO));
        assert_eq!(Word::from_i128(-5).mul(Word::ZERO), Some(Word::ZERO));
        assert_eq!(Word::ZERO.neg(), Word::ZERO);
        assert!(!Word::from_i128(-0).is_negative());
        assert!(Word::from_i128(i128::MIN).is_negative());
    }

    #[test]
    fn extreme_native_inputs_are_exact() {
        let min = Word::from_i128(i128::MIN);
        assert_eq!(min.abs(), power_of_two(127));
        assert_eq!(Word::from_u64(u64::MAX), Word::from_i128(u64::MAX as i128));
        let square = min.mul(min).unwrap();
        assert_eq!(square, power_of_two(254));
    }

    #[test]
    fn products_refuse_at_two_to_the_512() {
        let high = power_of_two(511);
        assert_eq!(high.mul(Word::from_i128(1)), Some(high));
        assert_eq!(high.mul(Word::from_i128(2)), None);
        assert_eq!(power_of_two(256).mul(power_of_two(255)), Some(high));
        assert_eq!(power_of_two(256).mul(power_of_two(256)), None);
        assert_eq!(top().mul(Word::from_i128(-1)), Some(top().neg()));
        assert_eq!(top().mul(Word::ZERO), Some(Word::ZERO));
    }

    #[test]
    fn sums_carry_and_refuse_at_two_to_the_512() {
        let one = Word::from_i128(1);
        assert_eq!(top().add(one), None);
        assert_eq!(top().neg().sub(one), None);
        assert_eq!(top().sub(one).unwrap().add(one), Some(top()));
        assert_eq!(top().add(top().neg()), Some(Word::ZERO));
        let carried = power_of_two(64).sub(one).unwrap().add(one);
        assert_eq!(carried, Some(power_of_two(64)));
        let borrowed = power_of_two(300).sub(power_of_two(299)).unwrap();
        assert_eq!(borrowed, power_of_two(299));
        assert!(
            power_of_two(299)
                .sub(power_of_two(300))
                .unwrap()
                .is_negative()
        );
    }

    #[test]
    fn mersenne_squares_propagate_every_carry() {
        let one = Word::from_i128(1);
        for k in [33, 64, 127, 200, 255] {
            let mersenne = power_of_two(k).sub(one).unwrap();
            let expected = power_of_two(2 * k)
                .sub(power_of_two(k + 1))
                .unwrap()
                .add(one)
                .unwrap();
            assert_eq!(mersenne.mul(mersenne), Some(expected), "k = {k}");
            assert_eq!(mersenne.neg().mul(mersenne), Some(expected.neg()));
        }
    }

    #[test]
    fn wide_identities_hold_on_a_deterministic_corpus() {
        let mut state = 0x9e37_79b9_7f4a_7c15_u64;
        let mut next = || {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            state
        };
        for _ in 0..200 {
            let mut factors = [Word::ZERO; 3];
            for factor in &mut factors {
                let value = (((next() as i128) << 64) | next() as i128) >> (next() % 64);
                *factor = Word::from_i128(value);
            }
            let [a, b, c] = factors;
            let left = a.mul(b).unwrap().mul(c).unwrap();
            let right = a.mul(b.mul(c).unwrap()).unwrap();
            assert_eq!(left, right);
            let distributed = a.mul(b).unwrap().add(a.mul(c).unwrap()).unwrap();
            assert_eq!(a.mul(b.add(c).unwrap()).unwrap(), distributed);
            let wide = a.mul(b).unwrap();
            assert_eq!(wide.add(c).unwrap().sub(c), Some(wide));
            assert_eq!(
                wide.sub(wide.abs()).unwrap().is_negative(),
                wide.is_negative()
            );
        }
    }
}
