//! Private checked integers for one fixed residual evaluation.

use crate::reference::{NonZeroRegister, Register};
use std::cmp::Ordering;

pub(super) const LIMBS: usize = 64;
pub(super) type Natural = Register<LIMBS>;
pub(super) type Positive = NonZeroRegister<LIMBS>;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) struct Capacity;

pub(super) fn natural(value: u64) -> Natural {
    let mut limbs = [0; LIMBS];
    limbs[0] = value;
    Natural::from_limbs(limbs)
}

pub(super) fn compare(left: &Natural, right: &Natural) -> Ordering {
    let mut index = LIMBS;
    while index != 0 {
        index -= 1;
        if left.limbs()[index] < right.limbs()[index] {
            return Ordering::Less;
        }
        if left.limbs()[index] > right.limbs()[index] {
            return Ordering::Greater;
        }
    }
    Ordering::Equal
}

pub(super) fn add(left: &Natural, right: &Natural) -> Result<Natural, Capacity> {
    let mut result = left.clone();
    if result.overflowing_add(right) {
        Err(Capacity)
    } else {
        Ok(result)
    }
}

fn subtract(left: &Natural, right: &Natural) -> Result<Natural, Capacity> {
    let mut result = [0; LIMBS];
    let mut borrow = false;
    let mut index = 0;
    while index < LIMBS {
        let (difference, first) = left.limbs()[index].overflowing_sub(right.limbs()[index]);
        let (difference, second) = difference.overflowing_sub(u64::from(borrow));
        result[index] = difference;
        borrow = first || second;
        index += 1;
    }
    if borrow {
        Err(Capacity)
    } else {
        Ok(Natural::from_limbs(result))
    }
}

pub(super) fn mul_word(value: &Natural, factor: u64) -> Result<Natural, Capacity> {
    let (result, carry) = value.mul_word(factor);
    if carry == 0 {
        Ok(result)
    } else {
        Err(Capacity)
    }
}

/// Exact 64-by-64-limb multiplication, followed by checked narrowing.
/// Each digit product plus destination and carry is at most 2^128 - 1.
pub(super) fn multiply(left: &Natural, right: &Natural) -> Result<Natural, Capacity> {
    if left.is_zero() || right.is_zero() {
        return Ok(Natural::ZERO);
    }
    let mut wide = [0_u64; 2 * LIMBS];
    let mut first = 0;
    while first < LIMBS {
        let mut carry = 0_u128;
        let mut second = 0;
        while second < LIMBS {
            let digit = u128::from(left.limbs()[first]) * u128::from(right.limbs()[second])
                + u128::from(wide[first + second])
                + carry;
            wide[first + second] = digit as u64;
            carry = digit >> 64;
            second += 1;
        }
        // Earlier rows end at first + LIMBS - 1.
        wide[first + LIMBS] = carry as u64;
        first += 1;
    }
    let mut result = [0; LIMBS];
    let mut index = 0;
    while index < LIMBS {
        if wide[index + LIMBS] != 0 {
            return Err(Capacity);
        }
        result[index] = wide[index];
        index += 1;
    }
    Ok(Natural::from_limbs(result))
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub(super) struct Signed {
    negative: bool,
    magnitude: Natural,
}

impl Signed {
    pub(super) const ZERO: Self = Self {
        negative: false,
        magnitude: Natural::ZERO,
    };

    pub(super) fn positive(magnitude: Natural) -> Self {
        Self {
            negative: false,
            magnitude,
        }
    }

    pub(super) fn from_word(word: u64) -> Self {
        if word >> 63 == 0 {
            Self::positive(natural(word))
        } else {
            Self {
                negative: true,
                magnitude: natural((!word) + 1),
            }
        }
    }

    pub(super) fn magnitude(&self) -> &Natural {
        &self.magnitude
    }

    pub(super) fn is_negative(&self) -> bool {
        self.negative
    }

    pub(super) fn negate(&self) -> Self {
        let magnitude = self.magnitude.clone();
        let zero = magnitude.is_zero();
        Self {
            negative: !self.negative && !zero,
            magnitude,
        }
    }

    pub(super) fn add(&self, other: &Self) -> Result<Self, Capacity> {
        let (negative, magnitude) = if self.negative == other.negative {
            (self.negative, add(&self.magnitude, &other.magnitude)?)
        } else if !matches!(compare(&self.magnitude, &other.magnitude), Ordering::Less) {
            (self.negative, subtract(&self.magnitude, &other.magnitude)?)
        } else {
            (other.negative, subtract(&other.magnitude, &self.magnitude)?)
        };
        let zero = magnitude.is_zero();
        Ok(Self {
            negative: negative && !zero,
            magnitude,
        })
    }

    pub(super) fn subtract(&self, other: &Self) -> Result<Self, Capacity> {
        self.add(&other.negate())
    }

    pub(super) fn scale(&self, factor: &Natural) -> Result<Self, Capacity> {
        let magnitude = multiply(&self.magnitude, factor)?;
        let zero = magnitude.is_zero();
        Ok(Self {
            negative: self.negative && !zero,
            magnitude,
        })
    }

    pub(super) fn scale_word(&self, factor: u64) -> Result<Self, Capacity> {
        let magnitude = mul_word(&self.magnitude, factor)?;
        let zero = magnitude.is_zero();
        Ok(Self {
            negative: self.negative && !zero,
            magnitude,
        })
    }

    pub(super) fn multiply(&self, other: &Self) -> Result<Self, Capacity> {
        let magnitude = multiply(&self.magnitude, &other.magnitude)?;
        let zero = magnitude.is_zero();
        Ok(Self {
            negative: (self.negative != other.negative) && !zero,
            magnitude,
        })
    }
}
