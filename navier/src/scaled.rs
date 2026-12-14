//! Range-safe products, quotients, sums and cube roots.
//!
//! A [`Scaled`] value is (head + tail)·2^exponent with |head| in [1, 2)
//! and head = fl(head + tail). The head–tail pair carries about 104
//! significand bits. The exponent is an `i32`, so the short chains in this
//! crate never overflow or underflow it. [`Scaled::round`] then rounds the
//! whole chain once to binary64: the result is within one ulp of the exact
//! value of the chain, normal or subnormal. It refuses a value that
//! overflows or rounds to zero.

use navier_rounding::Divisor;
pub(crate) use navier_rounding::RangeRefusal;
use num_bigint::{BigInt, BigUint, Sign};
use num_rational::BigRational;

use crate::NumericalError;

/// Fraction field of a binary64 word.
const FRACTION: u64 = (1 << 52) - 1;

/// A sum drops a term under 2^-113 of the other: below the pair precision.
const SUM_GAP: i32 = 114;

/// 2^n for n in [-1022, 1023].
fn power_of_two(n: i32) -> f64 {
    debug_assert!((-1022..=1023).contains(&n));
    f64::from_bits(((n + 1023) as u64) << 52)
}

/// k such that |x| is in [2^k, 2^(k+1)), for a normal x.
fn binade(x: f64) -> i32 {
    ((x.to_bits() >> 52) & 0x7ff) as i32 - 1023
}

/// (s, e) with s = fl(a + b) and s + e = a + b exactly (Knuth).
fn two_sum(a: f64, b: f64) -> (f64, f64) {
    let s = a + b;
    let b_part = s - a;
    let a_part = s - b_part;
    (s, (a - a_part) + (b - b_part))
}

/// [`two_sum`] for |a| ≥ |b| (Dekker).
fn fast_two_sum(a: f64, b: f64) -> (f64, f64) {
    let s = a + b;
    (s, b - (s - a))
}

/// Nonzero value (head + tail)·2^exponent; see the module docs.
#[derive(Debug, Clone, Copy)]
pub(crate) struct Scaled {
    head: f64,
    tail: f64,
    exponent: i32,
}

impl Scaled {
    pub(crate) const ONE: Self = Self {
        head: 1.0,
        tail: 0.0,
        exponent: 0,
    };

    /// Exact split of a finite nonzero word, subnormals included.
    pub(crate) fn new(x: f64) -> Self {
        debug_assert!(x.is_finite() && x != 0.0);
        let bits = x.to_bits() & !(1 << 63);
        let field = (bits >> 52) as i32;
        let (fraction, exponent) = if field == 0 {
            // |x| = m·2^-1074: move the leading bit of m to bit 52.
            let shift = bits.leading_zeros() as i32 - 11;
            ((bits << shift) & FRACTION, -1022 - shift)
        } else {
            (bits & FRACTION, field - 1023)
        };
        let head = f64::from_bits(fraction | (1023 << 52));
        Self {
            head: head.copysign(x),
            tail: 0.0,
            exponent,
        }
    }

    /// A finite word; `None` for zero.
    pub(crate) fn word(x: f64) -> Option<Self> {
        (x != 0.0).then(|| Self::new(x))
    }

    /// a + b of finite words without range loss; `None` if it is zero.
    pub(crate) fn sum(a: f64, b: f64) -> Option<Self> {
        Self::total([Self::word(a), Self::word(b)])
    }

    /// Sum of terms, `None` standing for zero; `None` if the sum is zero.
    pub(crate) fn total(terms: impl IntoIterator<Item = Option<Self>>) -> Option<Self> {
        terms.into_iter().fold(None, |sum, term| match (sum, term) {
            (None, other) | (other, None) => other,
            (Some(a), Some(b)) => a.add(b),
        })
    }

    /// Round a two-term sum without losing an addend at an output boundary.
    pub(crate) fn round_sum(terms: [Option<Self>; 2]) -> Result<f64, NumericalError> {
        match Self::total(terms) {
            Some(sum) if (-1021..=1022).contains(&sum.exponent) => sum.round(),
            _ => Self::round_exact_sum(terms),
        }
    }

    /// Exact dyadic sum of the carried words, used only near zero or overflow.
    fn round_exact_sum(terms: [Option<Self>; 2]) -> Result<f64, NumericalError> {
        let mut exact = ExactDyadic::zero();
        for term in terms.into_iter().flatten() {
            for word in [term.head, term.tail] {
                if word != 0.0 {
                    exact = exact.add(ExactDyadic::word(word).shifted(term.exponent));
                }
            }
        }
        exact.round()
    }

    /// Bring |head| back into [1, 2). Scaling by 2^-k is exact here.
    fn renormalized(head: f64, tail: f64, exponent: i32) -> Self {
        let shift = binade(head);
        let scale = power_of_two(-shift);
        Self {
            head: head * scale,
            tail: tail * scale,
            exponent: exponent + shift,
        }
    }

    pub(crate) fn is_negative(self) -> bool {
        self.head < 0.0
    }

    pub(crate) fn exponent(self) -> i32 {
        self.exponent
    }

    pub(crate) fn neg(self) -> Self {
        Self {
            head: -self.head,
            tail: -self.tail,
            exponent: self.exponent,
        }
    }

    pub(crate) fn mul(self, other: Self) -> Self {
        let product = self.head * other.head;
        // The fused multiply-add gives the exact error of the head product.
        let error = self.head.mul_add(other.head, -product)
            + (self.head * other.tail + self.tail * other.head);
        let (head, tail) = fast_two_sum(product, error);
        Self::renormalized(head, tail, self.exponent + other.exponent)
    }

    pub(crate) fn div(self, other: Self) -> Self {
        let quotient = self.head / other.head;
        // x − q·y for the rounded quotient q is exact under a fused
        // multiply-add. For two words the head is the binary64 quotient.
        let residual =
            (-quotient).mul_add(other.head, self.head) + (self.tail - quotient * other.tail);
        let (head, tail) = fast_two_sum(quotient, residual / other.head);
        Self::renormalized(head, tail, self.exponent - other.exponent)
    }

    /// Sum; `None` when it is exactly zero. Under cancellation the error is
    /// relative to the larger term.
    pub(crate) fn add(self, other: Self) -> Option<Self> {
        let (big, small) = if self.exponent >= other.exponent {
            (self, other)
        } else {
            (other, self)
        };
        let gap = big.exponent - small.exponent;
        if gap > SUM_GAP {
            return Some(big);
        }
        let scale = power_of_two(-gap);
        let (sum, error) = two_sum(big.head, small.head * scale);
        let (head, tail) = two_sum(sum, error + (big.tail + small.tail * scale));
        // fl(sum + x) = 0 only if sum + x = 0, so tail is zero too.
        (head != 0.0).then(|| Self::renormalized(head, tail, big.exponent))
    }

    /// Real cube root of a positive value: one Newton step on the binary64
    /// root of the head.
    pub(crate) fn cbrt(self) -> Self {
        debug_assert!(self.head > 0.0);
        let rest = self.exponent.rem_euclid(3);
        let scale = f64::from(1_u8 << rest);
        let (value, tail) = (self.head * scale, self.tail * scale);
        let root = value.cbrt();
        // root³ = cube + cube_error to about 2^-104.
        let square = root * root;
        let square_error = root.mul_add(root, -square);
        let cube = root * square;
        let cube_error = root.mul_add(square, -cube) + root * square_error;
        // cube agrees with value to a few ulps, so value − cube is exact.
        let residual = (value - cube) - cube_error + tail;
        let (head, tail) = fast_two_sum(root, residual / (3.0 * square));
        Self::renormalized(head, tail, (self.exponent - rest) / 3)
    }

    /// Round once to binary64, normal or subnormal. Refuses with
    /// [`NumericalError::Nonfinite`] a value that overflows or rounds to
    /// zero.
    pub(crate) fn round(self) -> Result<f64, NumericalError> {
        let (head, tail) = if self.is_negative() {
            (-self.head, -self.tail)
        } else {
            (self.head, self.tail)
        };
        if self.exponent > 1023 {
            return Err(NumericalError::Nonfinite);
        }
        let magnitude = if self.exponent >= -1022 {
            // head = fl(head + tail) is already the rounded significand.
            let field = (self.exponent + 1023) as u64;
            f64::from_bits((field << 52) | (head.to_bits() & FRACTION))
        } else {
            // Count units of 2^-1074; head·2^shift is exact in [1/2, 2^52).
            let shift = self.exponent + 1074;
            if shift < -1 {
                return Err(NumericalError::Nonfinite);
            }
            let units = head * power_of_two(shift);
            let whole = units.floor();
            let fraction = units - whole;
            let mut count = whole as u64;
            // |tail·2^shift| is below half a unit of `units`, so it only
            // breaks an exact tie.
            let up = fraction > 0.5
                || (fraction == 0.5 && (tail > 0.0 || (tail == 0.0 && !count.is_multiple_of(2))));
            count += u64::from(up);
            if count == 0 {
                return Err(NumericalError::Nonfinite);
            }
            // The subnormal word of `count` units; 2^52 units is MIN_POSITIVE.
            f64::from_bits(count)
        };
        Ok(magnitude.copysign(self.head))
    }
}

/// An exact finite binary word expression: integer·2^exponent.
#[derive(Clone, Debug, Default)]
pub(crate) struct ExactDyadic {
    integer: BigInt,
    exponent: i64,
}

impl ExactDyadic {
    fn zero() -> Self {
        Self {
            integer: BigInt::from(0),
            exponent: 0,
        }
    }

    pub(crate) fn word(word: f64) -> Self {
        debug_assert!(word.is_finite());
        if word == 0.0 {
            return Self::zero();
        }
        let bits = word.abs().to_bits();
        let field = (bits >> 52) as i64;
        let fraction = bits & FRACTION;
        let (mantissa, exponent) = if field == 0 {
            (fraction, -1074)
        } else {
            (fraction | (1 << 52), field - 1075)
        };
        let integer = BigInt::from(mantissa);
        Self {
            integer: if word.is_sign_negative() {
                -integer
            } else {
                integer
            },
            exponent,
        }
    }

    pub(crate) fn count(value: usize) -> Self {
        Self {
            integer: BigInt::from(value),
            exponent: 0,
        }
    }

    pub(crate) fn rational(self) -> BigRational {
        if self.exponent >= 0 {
            BigRational::from_integer(self.integer << self.exponent as usize)
        } else {
            BigRational::new(
                self.integer,
                BigInt::from(1_u8) << (-self.exponent) as usize,
            )
        }
    }

    fn shifted(mut self, exponent: i32) -> Self {
        self.exponent += i64::from(exponent);
        self
    }

    pub(crate) fn shift(mut self, exponent: i64) -> Self {
        self.exponent += exponent;
        self
    }

    pub(crate) fn positive_parts(self) -> (BigUint, i64) {
        debug_assert!(self.integer.sign() != Sign::Minus);
        (self.integer.magnitude().clone(), self.exponent)
    }

    pub(crate) fn mul_unsigned(mut self, value: &BigUint) -> Self {
        self.integer *= BigInt::from(value.clone());
        self
    }

    pub(crate) fn is_zero(&self) -> bool {
        self.integer == BigInt::from(0)
    }

    pub(crate) fn add(self, other: Self) -> Self {
        if self.integer == BigInt::from(0) {
            return other;
        }
        if other.integer == BigInt::from(0) {
            return self;
        }
        let exponent = self.exponent.min(other.exponent);
        Self {
            integer: (self.integer << (self.exponent - exponent) as usize)
                + (other.integer << (other.exponent - exponent) as usize),
            exponent,
        }
    }

    pub(crate) fn accumulate(&mut self, value: Self) {
        *self = std::mem::take(self).add(value);
    }

    pub(crate) fn sub(self, other: Self) -> Self {
        self.add(Self {
            integer: -other.integer,
            exponent: other.exponent,
        })
    }

    pub(crate) fn mul(self, other: Self) -> Self {
        Self {
            integer: self.integer * other.integer,
            exponent: self.exponent + other.exponent,
        }
    }

    pub(crate) fn round(self) -> Result<f64, NumericalError> {
        self.round_status().map_err(|_| NumericalError::Nonfinite)
    }

    fn round_status(&self) -> Result<f64, RangeRefusal> {
        Divisor::new(&BigUint::from(1_u8))
            .expect("unit divisor")
            .round(&self.integer, self.exponent)
    }

    /// Round to nearest, ties to even, including signed zero and infinity.
    pub(crate) fn nearest_word(self) -> f64 {
        self.round_status().unwrap_or_else(RangeRefusal::ieee_word)
    }

    /// The nearest-even word and the least binary64 upper bound on the magnitude.
    pub(crate) fn round_with_magnitude_ceiling(self) -> (f64, f64) {
        let sign = self.integer.sign();
        let nearest = self.clone().nearest_word();
        let magnitude = nearest.abs();
        if sign == Sign::NoSign || nearest.is_infinite() {
            return (nearest, magnitude);
        }
        // Exactly when the rounding went toward zero, the adjacent magnitude
        // is the ceiling. This includes underflow to zero and MAX.next_up().
        let error = self.sub(Self::word(nearest));
        let ceiling = if error.integer.sign() == sign {
            magnitude.next_up()
        } else {
            magnitude
        };
        (nearest, ceiling)
    }

    pub(crate) fn div_round(self, divisor: Self) -> Result<f64, NumericalError> {
        self.div_round_status(divisor)
            .map_err(|_| NumericalError::Nonfinite)
    }

    pub(crate) fn div_round_status(self, divisor: Self) -> Result<f64, RangeRefusal> {
        let denominator =
            Divisor::new(divisor.integer.magnitude()).expect("nonzero dyadic divisor");
        let numerator = if divisor.integer.sign() == Sign::Minus {
            -self.integer
        } else {
            self.integer
        };
        denominator.round(&numerator, self.exponent - divisor.exponent)
    }
}

pub(crate) fn round_rational_status(value: &BigRational) -> Result<f64, RangeRefusal> {
    Divisor::new(value.denom().magnitude())
        .expect("nonzero rational denominator")
        .round(value.numer(), 0)
}
