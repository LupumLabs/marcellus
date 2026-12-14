//! Fixed 6,656-bit signed integers. Every carry and discarded shift is checked.
use super::PatchTraction3Error as Error;
use crate::binary64::Finite;
use crate::reference::encoding::{BinaryFormat, BinaryLattice, Sign};
use crate::reference::{NonZeroRegister, Register};
use std::cmp::Ordering;

pub(super) const LIMBS: usize = 104;
pub(super) const BASE: usize = 3366;
#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct Integer {
    pub negative: bool,
    pub magnitude: Register<LIMBS>,
}
impl Integer {
    pub fn zero() -> Self {
        Self {
            negative: false,
            magnitude: Register::ZERO,
        }
    }
    pub fn natural(value: u128) -> Self {
        let mut limbs = [0; LIMBS];
        limbs[0] = value as u64;
        limbs[1] = (value >> 64) as u64;
        Self {
            negative: false,
            magnitude: Register::from_limbs(limbs),
        }
    }
    pub fn negate(&self) -> Self {
        Self {
            negative: !self.negative && !self.magnitude.is_zero(),
            magnitude: self.magnitude.clone(),
        }
    }
    pub fn absolute(&self) -> Self {
        Self {
            negative: false,
            magnitude: self.magnitude.clone(),
        }
    }
    pub fn compare_abs(&self, other: &Self) -> Ordering {
        let mut i = LIMBS;
        while i != 0 {
            i -= 1;
            match self.magnitude.limbs()[i].cmp(&other.magnitude.limbs()[i]) {
                Ordering::Equal => {}
                ordering => return ordering,
            }
        }
        Ordering::Equal
    }
    pub fn compare(&self, other: &Self) -> Ordering {
        if self.negative != other.negative {
            return if self.negative {
                Ordering::Less
            } else {
                Ordering::Greater
            };
        }
        let result = self.compare_abs(other);
        if self.negative {
            result.reverse()
        } else {
            result
        }
    }
    fn difference(&self, other: &Self, negative: bool) -> Result<Self, Error> {
        let mut limbs = [0; LIMBS];
        let mut borrow = false;
        let mut i = 0;
        while i < LIMBS {
            let (a, first) = self.magnitude.limbs()[i].overflowing_sub(other.magnitude.limbs()[i]);
            let (b, second) = a.overflowing_sub(u64::from(borrow));
            limbs[i] = b;
            borrow = first || second;
            i += 1;
        }
        if borrow {
            return Err(Error::Capacity);
        }
        let magnitude = Register::from_limbs(limbs);
        Ok(Self {
            negative: negative && !magnitude.is_zero(),
            magnitude,
        })
    }
    pub fn add(&self, other: &Self) -> Result<Self, Error> {
        if self.negative == other.negative {
            let mut magnitude = self.magnitude.clone();
            if magnitude.overflowing_add(&other.magnitude) {
                return Err(Error::Capacity);
            }
            Ok(Self {
                negative: self.negative && !magnitude.is_zero(),
                magnitude,
            })
        } else if self.compare_abs(other) == Ordering::Less {
            other.difference(self, other.negative)
        } else {
            self.difference(other, self.negative)
        }
    }
    pub fn subtract(&self, other: &Self) -> Result<Self, Error> {
        self.add(&other.negate())
    }
    pub fn multiply(&self, word: u64, negative: bool) -> Result<Self, Error> {
        let (magnitude, carry) = self.magnitude.mul_word(word);
        if carry != 0 {
            return Err(Error::Capacity);
        }
        Ok(Self {
            negative: (self.negative != negative) && !magnitude.is_zero(),
            magnitude,
        })
    }
    pub fn signed_weight(&self, word: i64) -> Result<Self, Error> {
        self.multiply(word.unsigned_abs(), word < 0)
    }
    pub fn shift(&self, shift: usize) -> Result<Self, Error> {
        if let Some(bit) = self.magnitude.highest_bit() {
            let highest = 64 * bit.limb() + bit.bit() as usize;
            if highest.checked_add(shift).is_none_or(|h| h >= 64 * LIMBS) {
                return Err(Error::Capacity);
            }
        }
        let mut limbs = [0; LIMBS];
        let mut i = 0;
        while i < LIMBS {
            limbs[i] = self.magnitude.shifted_limb(shift, i);
            i += 1;
        }
        Ok(Self {
            negative: self.negative,
            magnitude: Register::from_limbs(limbs),
        })
    }
    /// Exact finite word in units 2^-1074.
    pub fn word(word: u64) -> Result<Self, Error> {
        let value = Finite::from_bits(word).ok_or(Error::Nonfinite)?;
        let (significand, shift) = value.magnitude().parts();
        let mut result = Self::natural(u128::from(significand)).shift(shift)?;
        result.negative = value.is_negative();
        Ok(result)
    }
    /// Multiply by the exact integer denoted by one word in units 2^-1074.
    pub fn factor(&self, word: u64) -> Result<Self, Error> {
        let value = Finite::from_bits(word).ok_or(Error::Nonfinite)?;
        let (significand, shift) = value.magnitude().parts();
        self.multiply(significand, value.is_negative())?
            .shift(shift)
    }
    /// Three factors in units 2^-3222, without any floating product. Explicit
    /// calls avoid fallible iterator/drop loops in the pinned extractor.
    pub fn product(words: [u64; 3]) -> Result<Self, Error> {
        let first = Self::natural(1).factor(words[0])?;
        let second = first.factor(words[1])?;
        second.factor(words[2])
    }
    pub fn divide(&self, divisor: u128, upper: bool) -> Result<Self, Error> {
        let denominator =
            NonZeroRegister::new(Self::natural(divisor).magnitude).ok_or(Error::Capacity)?;
        let result = self.magnitude.div_rem(&denominator);
        let mut magnitude = result.quotient().clone();
        if !result.remainder().is_zero()
            && (upper != self.negative)
            && magnitude.overflowing_add(&Self::natural(1).magnitude)
        {
            return Err(Error::Capacity);
        }
        Ok(Self {
            negative: self.negative && !magnitude.is_zero(),
            magnitude,
        })
    }
    pub fn encode(&self, base: usize, upward: bool) -> Result<u64, Error> {
        let minimum = base.checked_sub(1074).ok_or(Error::Capacity)?;
        let highest = self
            .magnitude
            .highest_bit()
            .map_or(0, |p| 64 * p.limb() + p.bit() as usize);
        let scale = highest.saturating_sub(minimum + 52);
        if scale > 2045 {
            return Err(Error::OutputOverflow);
        }
        let lattice = BinaryLattice::new(BinaryFormat::Binary64, scale as u16)
            .map_err(|_| Error::OutputOverflow)?;
        let denominator = NonZeroRegister::new(Self::natural(1).shift(minimum + scale)?.magnitude)
            .ok_or(Error::Capacity)?;
        let sign = if self.negative {
            Sign::Negative
        } else {
            Sign::Positive
        };
        let word = if upward {
            let divided = self.magnitude.div_rem(&denominator);
            let mut quotient = divided.quotient().clone();
            if !divided.remainder().is_zero()
                && quotient.overflowing_add(&Self::natural(1).magnitude)
            {
                return Err(Error::Capacity);
            }
            if quotient.limbs()[1..].iter().any(|word| *word != 0) {
                return Err(Error::OutputOverflow);
            }
            lattice
                .point(quotient.limbs()[0])
                .map_err(|_| Error::OutputOverflow)?
                .encode(sign)
                .to_bits()
        } else {
            lattice
                .round(sign, &self.magnitude, &denominator)
                .map_err(|_| Error::OutputOverflow)?
                .to_bits()
        };
        if (word >> 52) & 0x7ff == 0x7ff {
            return Err(Error::OutputOverflow);
        }
        Ok(word)
    }
}

#[derive(Debug, Clone)]
pub(super) struct Interval {
    pub lower: Integer,
    pub upper: Integer,
}
impl Interval {
    pub fn zero() -> Self {
        Self {
            lower: Integer::zero(),
            upper: Integer::zero(),
        }
    }
    pub fn exact(value: Integer) -> Self {
        Self {
            lower: value.clone(),
            upper: value,
        }
    }
    pub fn add(&self, other: &Self) -> Result<Self, Error> {
        Ok(Self {
            lower: self.lower.add(&other.lower)?,
            upper: self.upper.add(&other.upper)?,
        })
    }
    pub fn weight(&self, weight: super::weights::PatchWeight3) -> Result<Self, Error> {
        let candidates = [
            self.lower.signed_weight(weight.lower)?,
            self.lower.signed_weight(weight.upper)?,
            self.upper.signed_weight(weight.lower)?,
            self.upper.signed_weight(weight.upper)?,
        ];
        let mut lower = candidates[0].clone();
        let mut upper = lower.clone();
        for candidate in &candidates[1..] {
            if candidate.compare(&lower) == Ordering::Less {
                lower = candidate.clone();
            }
            if candidate.compare(&upper) == Ordering::Greater {
                upper = candidate.clone();
            }
        }
        Ok(Self { lower, upper })
    }
    pub fn negate(&self) -> Self {
        Self {
            lower: self.upper.negate(),
            upper: self.lower.negate(),
        }
    }
    pub fn rounded(&self) -> Result<(u64, u64), Error> {
        let midpoint = self.lower.add(&self.upper)?;
        let center = midpoint.encode(BASE + 1, false)?;
        let decoded = Integer::word(center)?.shift(BASE - 1074)?;
        let first = self.lower.subtract(&decoded)?.absolute();
        let second = self.upper.subtract(&decoded)?.absolute();
        let radius = if first.compare_abs(&second) == Ordering::Less {
            second
        } else {
            first
        };
        Ok((center, radius.encode(BASE, true)?))
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use num_bigint::{BigInt, Sign as BigSign};
    use num_rational::BigRational;

    fn integer(value: &Integer) -> BigInt {
        let bytes: Vec<_> = value
            .magnitude
            .limbs()
            .iter()
            .flat_map(|v| v.to_le_bytes())
            .collect();
        BigInt::from_bytes_le(
            if value.negative {
                BigSign::Minus
            } else {
                BigSign::Plus
            },
            &bytes,
        )
    }
    fn real(value: &Integer, base: usize) -> BigRational {
        BigRational::new(integer(value), BigInt::from(1) << base)
    }
    #[test]
    fn patch_integer_extremes_products_signed_division_and_capacity() {
        let words = [
            0_u64,
            1,
            0x8000_0000_0000_0001,
            1.0_f64.to_bits(),
            (-3.25_f64).to_bits(),
            f64::MAX.to_bits(),
        ];
        for a in words {
            for b in words {
                for c in words {
                    let actual = Integer::product([a, b, c]).unwrap();
                    let expected = [a, b, c]
                        .into_iter()
                        .map(|w| BigRational::from_float(f64::from_bits(w)).unwrap())
                        .product::<BigRational>();
                    assert_eq!(real(&actual, 3222), expected);
                }
            }
        }
        for n in 0..40 {
            for negative in [false, true] {
                for d in 1..17 {
                    let value = if negative {
                        Integer::natural(n).negate()
                    } else {
                        Integer::natural(n)
                    };
                    let low = integer(&value.divide(d, false).unwrap());
                    let high = integer(&value.divide(d, true).unwrap());
                    let exact = BigRational::new(integer(&value), BigInt::from(d));
                    assert!(
                        BigRational::from_integer(low.clone()) <= exact
                            && exact <= BigRational::from_integer(high.clone())
                    );
                    assert!(high - low <= BigInt::from(1));
                }
            }
        }
        let full = Integer {
            negative: false,
            magnitude: Register::from_limbs([u64::MAX; LIMBS]),
        };
        assert_eq!(full.add(&Integer::natural(1)), Err(Error::Capacity));
        assert_eq!(full.shift(1), Err(Error::Capacity));
        assert_eq!(
            Integer::word(f64::INFINITY.to_bits()),
            Err(Error::Nonfinite)
        );
        assert_eq!(
            Integer::word(f64::MAX.to_bits())
                .unwrap()
                .shift(BASE - 1074)
                .unwrap()
                .multiply(2, false)
                .unwrap()
                .encode(BASE, false),
            Err(Error::OutputOverflow)
        );
    }
    #[test]
    fn patch_rounding_gap_uses_actual_tie_even_center_and_outward_subnormals() {
        let one = Integer::word(1.0_f64.to_bits())
            .unwrap()
            .shift(BASE - 1074)
            .unwrap();
        let half_ulp = Integer::word((2.0_f64).powi(-53).to_bits())
            .unwrap()
            .shift(BASE - 1074)
            .unwrap();
        let exact = Interval::exact(one.add(&half_ulp).unwrap());
        let (center, radius) = exact.rounded().unwrap();
        assert_eq!(f64::from_bits(center), 1.0);
        assert_eq!(f64::from_bits(radius), 2.0_f64.powi(-53));
        let tiny = Interval::exact(Integer::natural(1));
        let (center, radius) = tiny.rounded().unwrap();
        assert_eq!(center, 0);
        assert_eq!(radius, 1);
        for interval in [exact.clone(), exact.negate(), tiny.clone(), tiny.negate()] {
            let (center, radius) = interval.rounded().unwrap();
            let c = BigRational::from_float(f64::from_bits(center)).unwrap();
            let r = BigRational::from_float(f64::from_bits(radius)).unwrap();
            assert!(
                &c - &r <= real(&interval.lower, BASE) && real(&interval.upper, BASE) <= &c + &r
            );
        }
    }
}
