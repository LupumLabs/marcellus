//! Bounded integer arithmetic for exact endpoint references.
//!
//! Arithmetic results carry no authority to install a simulation candidate.

use std::cmp::Ordering;

#[cfg(any(feature = "simulation", feature = "periodic-reference"))]
pub mod duration;
pub mod encoding;
pub(crate) mod free_surface;
#[cfg(feature = "simulation")]
pub mod handoff;
#[cfg(feature = "simulation")]
pub mod history;
#[cfg(feature = "simulation")]
pub mod observation;
#[cfg(any(feature = "simulation", feature = "periodic-reference"))]
pub mod operations;
#[cfg(any(feature = "simulation", feature = "periodic-reference"))]
mod product;
#[cfg(feature = "simulation")]
pub(crate) mod quartic;
#[cfg(feature = "simulation")]
pub(crate) mod quartic_square;
#[cfg(feature = "simulation")]
pub(crate) mod quartic_squares;
#[cfg(feature = "simulation")]
pub mod release;
#[cfg(any(feature = "simulation", feature = "periodic-reference"))]
pub mod rhs;
#[cfg(any(feature = "simulation", feature = "periodic-reference"))]
mod signed;
#[cfg(any(feature = "simulation", feature = "periodic-reference"))]
pub mod transport;
#[cfg(feature = "simulation")]
pub mod weighted_barycentric;

/// An unsigned integer in least-significant-first 64-bit limbs.
///
/// Width is part of the type. No operation allocates or resizes a register.
/// A zero-width register represents only zero.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Register<const LIMBS: usize> {
    limbs: [u64; LIMBS],
}

/// A limb and bit coordinate without flattening the register's bit index.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct BitPosition {
    limb: usize,
    bit: u32,
}

impl BitPosition {
    pub fn limb(self) -> usize {
        self.limb
    }

    pub fn bit(self) -> u32 {
        self.bit
    }
}

/// A divisor whose represented integer is positive.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct NonZeroRegister<const LIMBS: usize>(Register<LIMBS>);

/// Euclidean quotient and remainder for one division.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Division<const LIMBS: usize> {
    quotient: Register<LIMBS>,
    remainder: Register<LIMBS>,
}

impl<const LIMBS: usize> Register<LIMBS> {
    pub const ZERO: Self = Self { limbs: [0; LIMBS] };

    pub const fn from_limbs(limbs: [u64; LIMBS]) -> Self {
        Self { limbs }
    }

    pub fn limbs(&self) -> &[u64; LIMBS] {
        &self.limbs
    }

    pub fn is_zero(&self) -> bool {
        let mut index = 0;
        while index < LIMBS {
            if self.limbs[index] != 0 {
                return false;
            }
            index += 1;
        }
        true
    }

    /// Returns the highest set bit, or `None` exactly for zero.
    pub fn highest_bit(&self) -> Option<BitPosition> {
        let mut index = LIMBS;
        while index != 0 {
            index -= 1;
            let word = self.limbs[index];
            if word != 0 {
                return Some(BitPosition {
                    limb: index,
                    bit: 63 - word.leading_zeros(),
                });
            }
        }
        None
    }

    /// Replaces this register with the low sum and returns the final carry.
    ///
    /// Overflow retains the modular result, including at zero width.
    pub fn overflowing_add(&mut self, other: &Self) -> bool {
        let mut carry = false;
        let mut index = 0;
        while index < LIMBS {
            let (sum, first) = self.limbs[index].overflowing_add(other.limbs[index]);
            let (sum, second) = sum.overflowing_add(u64::from(carry));
            self.limbs[index] = sum;
            carry = first || second;
            index += 1;
        }
        carry
    }

    /// Returns the low register and high limb of the exact product.
    ///
    /// Visits each input limb once, with no allocation or cancellation points.
    pub fn mul_word(&self, factor: u64) -> (Self, u64) {
        let mut product = Self { limbs: [0; LIMBS] };
        let mut carry = 0_u128;
        let mut index = 0;
        while index < LIMBS {
            // A limb product plus a limb carry fits u128.
            let wide = u128::from(self.limbs[index]) * u128::from(factor) + carry;
            product.limbs[index] = wide as u64;
            carry = wide >> 64;
            index += 1;
        }
        (product, carry as u64)
    }

    /// Reads one limb of the zero-extended integer shifted left by `shift` bits.
    ///
    /// Output indexing avoids work proportional to the shift and retains access
    /// to bits beyond this register's width. At most two input limbs are read.
    pub fn shifted_limb(&self, shift: usize, output: usize) -> u64 {
        let first = shift / 64;
        if output < first {
            return 0;
        }
        let source = output - first;
        let offset = shift % 64;
        let low = if source < LIMBS {
            self.limbs[source] << offset
        } else {
            0
        };
        if offset == 0 || source == 0 {
            return low;
        }
        let previous = source - 1;
        if previous < LIMBS {
            low | (self.limbs[previous] >> (64 - offset))
        } else {
            low
        }
    }

    /// Borrows both operands; intermediate registers remain private until return.
    ///
    /// The source loops consume 64 bits per limb, with at most three limb scans
    /// per bit. These counts exclude compiler and runtime costs. Callers provide
    /// storage and scheduling policy; this call has no cancellation points.
    pub fn div_rem(&self, divisor: &NonZeroRegister<LIMBS>) -> Division<LIMBS> {
        let mut quotient = Self { limbs: [0; LIMBS] };
        let mut remainder = Self { limbs: [0; LIMBS] };
        let mut word = LIMBS;
        while word != 0 {
            word -= 1;
            quotient.limbs[word] = remainder.divide_word(self.limbs[word], divisor);
        }
        Division {
            quotient,
            remainder,
        }
    }

    /// Rounds the exact quotient to the nearest integer, with midpoint ties even.
    ///
    /// Borrows both operands and retains the register width. The rounded result
    /// cannot overflow: rounding up requires a nonzero remainder, so `q + 1`
    /// is at most the numerator. Work is bounded by `div_rem` plus limb scans.
    pub fn div_round_ties_even(&self, divisor: &NonZeroRegister<LIMBS>) -> Self {
        let Division {
            mut quotient,
            remainder,
        } = self.div_rem(divisor);
        let mut complement = divisor.0.clone();
        complement.subtract(&remainder);
        // Comparing r with d - r avoids overflow in 2 * r.
        let round_up = match remainder.compare(&complement) {
            Ordering::Less => false,
            Ordering::Equal => quotient.limbs[0] & 1 != 0,
            Ordering::Greater => true,
        };
        if round_up {
            let mut one = Self { limbs: [0; LIMBS] };
            one.limbs[0] = 1;
            quotient.overflowing_add(&one);
        }
        quotient
    }

    fn divide_word(&mut self, numerator: u64, divisor: &NonZeroRegister<LIMBS>) -> u64 {
        let mut quotient = 0;
        let mut bit = 64_u32;
        while bit != 0 {
            bit -= 1;
            let incoming = (numerator >> bit) & 1 != 0;
            let carry = self.shift_in(incoming);
            if carry || !matches!(self.compare(&divisor.0), Ordering::Less) {
                // Subtraction also consumes the shifted-out high bit.
                self.subtract(&divisor.0);
                quotient |= 1 << bit;
            }
        }
        quotient
    }

    fn compare(&self, other: &Self) -> Ordering {
        let mut index = LIMBS;
        while index != 0 {
            index -= 1;
            if self.limbs[index] < other.limbs[index] {
                return Ordering::Less;
            }
            if self.limbs[index] > other.limbs[index] {
                return Ordering::Greater;
            }
        }
        Ordering::Equal
    }

    fn shift_in(&mut self, bit: bool) -> bool {
        let mut carry = u64::from(bit);
        let mut index = 0;
        while index < LIMBS {
            let word = self.limbs[index];
            self.limbs[index] = (word << 1) | carry;
            carry = word >> 63;
            index += 1;
        }
        carry != 0
    }

    fn subtract(&mut self, other: &Self) {
        let mut borrow = false;
        let mut index = 0;
        while index < LIMBS {
            let (difference, first) = self.limbs[index].overflowing_sub(other.limbs[index]);
            let (difference, second) = difference.overflowing_sub(u64::from(borrow));
            self.limbs[index] = difference;
            borrow = first || second;
            index += 1;
        }
    }
}

impl<const LIMBS: usize> NonZeroRegister<LIMBS> {
    pub fn new(value: Register<LIMBS>) -> Option<Self> {
        if value.is_zero() {
            None
        } else {
            Some(Self(value))
        }
    }

    pub fn register(&self) -> &Register<LIMBS> {
        &self.0
    }
}

impl<const LIMBS: usize> Division<LIMBS> {
    pub fn quotient(&self) -> &Register<LIMBS> {
        &self.quotient
    }

    pub fn remainder(&self) -> &Register<LIMBS> {
        &self.remainder
    }

    pub fn into_parts(self) -> (Register<LIMBS>, Register<LIMBS>) {
        (self.quotient, self.remainder)
    }
}

#[cfg(feature = "simulation")]
pub(crate) mod momentum;
#[cfg(feature = "simulation")]
pub mod square;
#[cfg(feature = "simulation")]
pub mod squares;
pub mod triple;
