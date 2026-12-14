//! Correctly rounded binary64 values of exact scaled ratios.
#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs, clippy::all, clippy::pedantic)]

use num_bigint::{BigInt, BigUint, Sign};

/// A finite nonzero value has rounded outside the finite nonzero range.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum RangeRefusal {
    /// The magnitude rounds to infinity.
    Overflow {
        /// Sign of the exact value.
        negative: bool,
    },
    /// The magnitude rounds to zero.
    RoundedZero {
        /// Sign of the exact value.
        negative: bool,
    },
}

impl RangeRefusal {
    /// Recover the signed IEEE result when the caller accepts range loss.
    #[must_use]
    pub const fn ieee_word(self) -> f64 {
        match self {
            Self::Overflow { negative: false } => f64::INFINITY,
            Self::Overflow { negative: true } => f64::NEG_INFINITY,
            Self::RoundedZero { negative: false } => 0.0,
            Self::RoundedZero { negative: true } => -0.0,
        }
    }
}

/// A strictly positive divisor, borrowed across any number of conversions.
#[derive(Clone, Copy, Debug)]
pub struct Divisor<'a>(&'a BigUint);

impl<'a> Divisor<'a> {
    /// Returns `None` exactly for zero.
    #[must_use]
    pub fn new(value: &'a BigUint) -> Option<Self> {
        (value.bits() != 0).then_some(Self(value))
    }

    /// Round `(numerator / self) * 2^exponent` to nearest, ties to even.
    ///
    /// Exact zero yields positive zero.
    ///
    /// # Errors
    ///
    /// Returns a [`RangeRefusal`] if a nonzero input rounds to signed zero or infinity.
    pub fn round(self, numerator: &BigInt, exponent: i64) -> Result<f64, RangeRefusal> {
        let negative = match numerator.sign() {
            Sign::NoSign => return Ok(0.0),
            Sign::Minus => true,
            Sign::Plus => false,
        };
        let a = numerator.magnitude();
        let b = self.0;
        // The top bit is at estimate or one below. Bound the scale before
        // shifting so even extreme exponents cost only operand-sized storage.
        let gap = i128::from(a.bits()) - i128::from(b.bits());
        let estimate = gap + i128::from(exponent);
        if estimate > 1024 {
            return Err(RangeRefusal::Overflow { negative });
        }
        if estimate < -1075 {
            return Err(RangeRefusal::RoundedZero { negative });
        }
        let distance = a.bits().abs_diff(b.bits());
        let below = if gap >= 0 {
            a < &(b << distance)
        } else {
            &(a << distance) < b
        };
        let top = estimate - i128::from(below);
        if top > 1023 {
            return Err(RangeRefusal::Overflow { negative });
        }
        // Subnormals share a single unit with the lowest normal binade.
        let unit = (top - 52).max(-1074);
        let shift = i128::from(exponent) - unit;
        let count = if shift >= 0 {
            nearest_integer(&(a << shift.unsigned_abs()), b)
        } else {
            nearest_integer(a, &(b << shift.unsigned_abs()))
        };
        if count == 0 {
            return Err(RangeRefusal::RoundedZero { negative });
        }
        let bits = magnitude_bits(unit, count);
        if bits == f64::INFINITY.to_bits() {
            return Err(RangeRefusal::Overflow { negative });
        }
        Ok(f64::from_bits(bits | (u64::from(negative) << 63)))
    }
}

// The implicit leading bit adds one to the biased exponent. A carry out
// of the significand advances to the next binade, including infinity.
fn magnitude_bits(unit: i128, count: u64) -> u64 {
    let bias = u64::try_from(unit + 1074).expect("binary64 unit in -1074..=971");
    (bias << 52) + count
}

/// The quotient has at most 53 bits before rounding.
fn nearest_integer(a: &BigUint, b: &BigUint) -> u64 {
    let quotient = a / b;
    let twice = (a - &quotient * b) << 1_u32;
    let count = u64::try_from(&quotient).expect("normalized binary64 significand");
    count + u64::from(twice > *b || (twice == *b && !count.is_multiple_of(2)))
}
