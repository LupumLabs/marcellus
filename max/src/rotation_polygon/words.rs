const RADIX: u64 = 4_294_967_296;

/// An unsigned 320-bit polygon certificate magnitude in base 2^32.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct PolygonWord {
    /// Limbs in little-endian order, starting with the least significant limb.
    pub limbs: [u32; 10],
}

impl PolygonWord {
    /// Construct a magnitude from a native unsigned integer.
    pub const fn from_u64(value: u64) -> Self {
        let mut limbs = [0; 10];
        limbs[0] = (value % RADIX) as u32;
        limbs[1] = (value / RADIX) as u32;
        Self { limbs }
    }

    pub(super) fn fits(self, words: u8) -> bool {
        let mut i = words as usize;
        while i < 10 {
            if self.limbs[i] != 0 {
                return false;
            }
            i += 1;
        }
        true
    }

    pub(super) fn is_zero(self) -> bool {
        self.fits(0)
    }
}

/// An unsigned temporary with 28 base-2^32 limbs.
#[derive(Clone, Copy)]
pub(super) struct Wide {
    limbs: [u32; 28],
}

impl Wide {
    pub(super) const ZERO: Self = Self { limbs: [0; 28] };
    pub(super) const ONE: Self = Self {
        limbs: [
            1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0,
        ],
    };

    pub(super) fn from_word(word: PolygonWord) -> Self {
        let mut limbs = [0; 28];
        let mut i = 0;
        while i < 10 {
            limbs[i] = word.limbs[i];
            i += 1;
        }
        Self { limbs }
    }

    pub(super) fn add(self, rhs: Self) -> Option<Self> {
        let mut limbs = [0; 28];
        let mut carry = 0u64;
        let mut i = 0;
        while i < 28 {
            let sum = self.limbs[i] as u64 + rhs.limbs[i] as u64 + carry;
            limbs[i] = (sum % RADIX) as u32;
            carry = sum / RADIX;
            i += 1;
        }
        if carry == 0 {
            Some(Self { limbs })
        } else {
            None
        }
    }

    // Append a digit by computing RADIX * accumulator + self * digit.
    fn append_product(self, accumulator: Self, digit: u32) -> Option<Self> {
        let mut limbs = [0; 28];
        let mut carry = 0u64;
        let mut shifted = 0u32;
        let mut i = 0;
        while i < 28 {
            // Each limb and the carry are below RADIX, so sum is at most RADIX² - 1.
            let sum = self.limbs[i] as u64 * digit as u64 + shifted as u64 + carry;
            limbs[i] = (sum % RADIX) as u32;
            carry = sum / RADIX;
            shifted = accumulator.limbs[i];
            i += 1;
        }
        if carry == 0 && shifted == 0 {
            Some(Self { limbs })
        } else {
            None
        }
    }

    #[allow(clippy::question_mark)] // Keep the branches explicit for extraction.
    pub(super) fn mul(self, factor: PolygonWord) -> Option<Self> {
        let mut accumulator = Self::ZERO;
        let mut i = 10;
        while i > 0 {
            i -= 1;
            accumulator = match self.append_product(accumulator, factor.limbs[i]) {
                Some(next) => next,
                None => return None,
            };
        }
        Some(accumulator)
    }

    pub(super) fn at_most(self, rhs: Self) -> bool {
        // The highest differing limb decides the comparison.
        let mut at_most = true;
        let mut i = 0;
        while i < 28 {
            if self.limbs[i] != rhs.limbs[i] {
                at_most = self.limbs[i] < rhs.limbs[i];
            }
            i += 1;
        }
        at_most
    }
}

#[cfg(test)]
mod tests {
    use super::{PolygonWord, Wide};

    #[test]
    fn word_width_uses_little_endian_limbs() {
        let word = PolygonWord::from_u64((1 << 32) + 2);
        assert_eq!(word.limbs, [2, 1, 0, 0, 0, 0, 0, 0, 0, 0]);
        assert!(!word.fits(1));
        assert!(word.fits(2));
        assert!(!word.is_zero());
        assert!(PolygonWord::from_u64(0).is_zero());
    }

    #[test]
    fn addition_propagates_carry_and_refuses_overflow() {
        let mut low = Wide {
            limbs: [u32::MAX; 28],
        };
        assert!(low.add(Wide::ONE).is_none());

        low.limbs[27] = 0;
        let high = low.add(Wide::ONE).unwrap();
        let mut expected = [0; 28];
        expected[27] = 1;
        assert_eq!(high.limbs, expected);
        assert!(low.at_most(high));
        assert!(!high.at_most(low));
        assert!(high.at_most(high));
    }

    #[test]
    fn multiplication_keeps_all_factor_limbs() {
        let word = PolygonWord {
            limbs: [u32::MAX; 10],
        };
        let wide = Wide::from_word(word);
        assert_eq!(Wide::ONE.mul(word).unwrap().limbs, wide.limbs);

        let square = wide.mul(word).unwrap();
        let mut expected = [0; 28];
        expected[0] = 1;
        expected[10] = u32::MAX - 1;
        expected[11..20].fill(u32::MAX);
        assert_eq!(square.limbs, expected);
    }

    #[test]
    fn multiplication_refuses_shift_or_carry_overflow() {
        let mut high = Wide::ZERO;
        high.limbs[27] = 1 << 31;
        assert_eq!(high.mul(PolygonWord::from_u64(0)).unwrap().limbs, [0; 28]);
        assert_eq!(
            high.mul(PolygonWord::from_u64(1)).unwrap().limbs,
            high.limbs
        );
        assert!(high.mul(PolygonWord::from_u64(2)).is_none());
        assert!(high.mul(PolygonWord::from_u64(1 << 32)).is_none());
    }
}
