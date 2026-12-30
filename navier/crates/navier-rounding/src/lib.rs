#![doc = include_str!("../README.md")]
#![no_std]
#![forbid(unsafe_code)]
#![deny(missing_docs, clippy::all, clippy::pedantic)]

use core::cmp::Ordering;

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
        let (floor, rest) = self.floor(numerator.magnitude(), exponent);
        let up = match rest {
            Rest::Exact | Rest::BelowHalf => false,
            Rest::Half => !floor.is_multiple_of(2),
            Rest::AboveHalf => true,
        };
        match floor + u64::from(up) {
            0 => Err(RangeRefusal::RoundedZero { negative }),
            INFINITY => Err(RangeRefusal::Overflow { negative }),
            bits => Ok(signed(bits, negative)),
        }
    }

    /// The greatest `f64` at or below `q = (numerator / self) * 2^exponent`, and
    /// the least one at or above it.
    ///
    /// They are equal exactly when `q` is a finite `f64`, and adjacent otherwise.
    /// Beyond `f64::MAX` the outer bound is infinite and the inner one is the
    /// largest finite value. A zero bound has the sign of `q`, positive if `q` is
    /// zero. [`round`](Self::round), or [`RangeRefusal::ieee_word`] when it
    /// refuses, is always one of the two.
    #[must_use]
    pub fn bounds(self, numerator: &BigInt, exponent: i64) -> (f64, f64) {
        let negative = numerator.sign() == Sign::Minus;
        let (floor, rest) = self.floor(numerator.magnitude(), exponent);
        let inner = signed(floor, negative);
        let outer = signed(floor + u64::from(rest != Rest::Exact), negative);
        if negative {
            (outer, inner)
        } else {
            (inner, outer)
        }
    }

    /// The bits of the greatest finite `f64` at or below `(a / self) * 2^exponent`,
    /// and where that value lies above it. The next bits are the next `f64` up,
    /// across binades and into infinity.
    fn floor(self, a: &BigUint, exponent: i64) -> (u64, Rest) {
        if a.bits() == 0 {
            return (0, Rest::Exact);
        }
        let b = self.0;
        // The top bit is at estimate or one below. Bound the scale before
        // shifting so even extreme exponents cost only operand-sized storage.
        let gap = i128::from(a.bits()) - i128::from(b.bits());
        let estimate = gap + i128::from(exponent);
        if estimate > 1024 {
            return (INFINITY - 1, Rest::AboveHalf);
        }
        if estimate < -1075 {
            return (0, Rest::BelowHalf);
        }
        let distance = a.bits().abs_diff(b.bits());
        let below = if gap >= 0 {
            a < &(b << distance)
        } else {
            &(a << distance) < b
        };
        let top = estimate - i128::from(below);
        if top > 1023 {
            return (INFINITY - 1, Rest::AboveHalf);
        }
        // Subnormals share a single unit with the lowest normal binade.
        let unit = (top - 52).max(-1074);
        let shift = i128::from(exponent) - unit;
        let (count, rest) = if shift >= 0 {
            divide(&(a << shift.unsigned_abs()), b)
        } else {
            divide(a, &(b << shift.unsigned_abs()))
        };
        // The implicit leading bit adds one to the biased exponent.
        let bias = u64::try_from(unit + 1074).expect("binary64 unit in -1074..=971");
        ((bias << 52) + count, rest)
    }
}

const INFINITY: u64 = f64::INFINITY.to_bits();

/// Where a magnitude lies between its floor and the next `f64` up. Overflow
/// rounds as if past the middle.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Rest {
    Exact,
    BelowHalf,
    Half,
    AboveHalf,
}

fn signed(magnitude: u64, negative: bool) -> f64 {
    f64::from_bits(magnitude | (u64::from(negative) << 63))
}

/// The quotient has at most 53 bits.
fn divide(a: &BigUint, b: &BigUint) -> (u64, Rest) {
    let quotient = a / b;
    let twice = (a - &quotient * b) << 1_u32;
    let rest = match twice.cmp(b) {
        _ if twice.bits() == 0 => Rest::Exact,
        Ordering::Less => Rest::BelowHalf,
        Ordering::Equal => Rest::Half,
        Ordering::Greater => Rest::AboveHalf,
    };
    let count = u64::try_from(&quotient).expect("normalized binary64 significand");
    (count, rest)
}
