//! Rounded operations on validated finite stored operands.

use super::Register;
use super::encoding::{BinaryFormat, Sign};
use super::product::product;
use crate::binary64::{Finite, Nonnegative};
use std::cmp::Ordering;

/// A finite binary64 operand retaining its original word, including signed zero.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct FiniteBinary64 {
    bits: u64,
    decoded: Finite,
}

impl FiniteBinary64 {
    pub const ZERO: Self = Self {
        bits: 0,
        decoded: Finite::ZERO,
    };

    #[allow(clippy::manual_map)] // The pinned lowering treats Option::map as external.
    pub fn from_bits(bits: u64) -> Option<Self> {
        match Finite::from_bits(bits) {
            Some(decoded) => Some(Self { bits, decoded }),
            None => None,
        }
    }

    pub fn to_bits(self) -> u64 {
        self.bits
    }

    pub(crate) fn is_negative(self) -> bool {
        self.decoded.is_negative()
    }

    /// Multiplies once with nearest-even rounding, returning a binary64 word.
    ///
    /// Finite inputs can overflow to signed infinity. Neither input nor output
    /// can be NaN. This integer reference does not execute native multiplication.
    pub fn multiply(self, other: Self) -> u64 {
        let sign = if (self.bits ^ other.bits) >> 63 != 0 {
            Sign::Negative
        } else {
            Sign::Positive
        };
        let magnitude = product(self.decoded.magnitude(), other.decoded.magnitude());
        BinaryFormat::Binary64
            .round_product_units(sign, &magnitude)
            .to_bits()
    }

    /// Adds once with nearest-even rounding, returning a binary64 word.
    /// Exact cancellation produces positive zero; two negative zeros stay negative.
    #[allow(clippy::should_implement_trait)] // Keep arithmetic extraction roots concrete.
    pub fn add(self, other: Self) -> u64 {
        self.add_signed(other, other.bits >> 63 != 0)
    }

    /// Subtracts once with nearest-even rounding, returning a binary64 word.
    /// The right sign is reversed before applying the addition zero-sign rule.
    pub fn subtract(self, other: Self) -> u64 {
        self.add_signed(other, other.bits >> 63 == 0)
    }

    fn add_signed(self, other: Self, right_negative: bool) -> u64 {
        let left_negative = self.bits >> 63 != 0;
        let mut left = product(self.decoded.magnitude(), Nonnegative::ONE);
        let mut right = product(other.decoded.magnitude(), Nonnegative::ONE);
        let (negative, magnitude) = if left_negative == right_negative {
            // Two aligned finite magnitudes fit in 66 limbs.
            let _ = left.overflowing_add(&right);
            (left_negative, left)
        } else {
            match left.compare(&right) {
                Ordering::Less => {
                    right.subtract(&left);
                    (right_negative, right)
                }
                Ordering::Equal => (false, Register::ZERO),
                Ordering::Greater => {
                    left.subtract(&right);
                    (left_negative, left)
                }
            }
        };
        let sign = if negative {
            Sign::Negative
        } else {
            Sign::Positive
        };
        BinaryFormat::Binary64
            .round_product_units(sign, &magnitude)
            .to_bits()
    }
}
