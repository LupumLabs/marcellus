//! Directed binary enclosures for bounds over many coefficients.
//!
//! [`CertificateRational`] is exact and reduces after every operation on
//! 10240-bit registers; that is right for a handful of final comparisons and
//! far too slow for a reference curve of 8,064 coefficients, or for the
//! residual check that needs millions of products, in debug builds. A
//! [`Dyadic`] is `m 2^e` with an `i128` mantissa of at most [`DYADIC_BITS`]
//! bits, and every operation rounds its exact result outward, never to
//! nearest: a lower endpoint toward minus infinity, an upper toward plus
//! infinity. An [`Enclosure`] `[lo, hi]` therefore contains the exact value
//! of the same operations on any operands it contains. Every endpoint is an
//! exact dyadic rational, so [`Dyadic::to_rational`] is exact and a bound
//! compared with a supplied rational is compared exactly.

use super::CertificateRefusal;
use super::arithmetic::CertificateRational;
use std::cmp::Ordering;

/// Mantissa bits of every rounded result.
pub const DYADIC_BITS: u32 = 120;

const TOP: u128 = 1 << DYADIC_BITS;
const HALF: u128 = 1 << (DYADIC_BITS - 1);
/// Headroom of an aligned addend: `2^(DYADIC_BITS + ALIGN) + 2^DYADIC_BITS < 2^127`.
const ALIGN: i64 = 6;
/// Taylor order `n` of [`Dyadic::exp_upper`]; `T_n(1) - e < 2^-120`.
pub const EXP_ORDER: u32 = 32;
/// Largest number of halvings in [`Dyadic::exp_upper`].
const EXP_SPLIT: u32 = 64;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
enum Direction {
    Down,
    Up,
}

/// `mantissa 2^exponent` with `mantissa` zero or `2^119 <= |mantissa| < 2^120`;
/// zero has exponent zero, so derived equality is value equality.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Dyadic {
    mantissa: i128,
    exponent: i32,
}

/// `(high, low)` of the 256-bit product `a b`.
fn wide_product(a: u128, b: u128) -> (u128, u128) {
    let mask = u128::from(u64::MAX);
    let (a1, a0) = (a >> 64, a & mask);
    let (b1, b0) = (b >> 64, b & mask);
    let low = a0 * b0;
    let cross = (a0 * b1) + (low >> 64);
    let (cross, carry) = cross.overflowing_add(a1 * b0);
    let high = a1 * b1 + (cross >> 64) + (u128::from(carry) << 64);
    (high, (cross << 64) | (low & mask))
}

fn bit_length(high: u128, low: u128) -> u32 {
    if high != 0 {
        256 - high.leading_zeros()
    } else {
        128 - low.leading_zeros()
    }
}

/// `floor(sqrt(high 2^128 + low))` for a radicand below `2^242`.
fn isqrt_wide(high: u128, low: u128) -> u128 {
    let mut root = 0_u128;
    let mut bit = bit_length(high, low).div_ceil(2);
    while bit != 0 {
        bit -= 1;
        let candidate = root | (1 << bit);
        if wide_product(candidate, candidate) <= (high, low) {
            root = candidate;
        }
    }
    root
}

impl Dyadic {
    pub const ZERO: Self = Self {
        mantissa: 0,
        exponent: 0,
    };

    /// Rounds `(-1)^negative (magnitude + f) 2^exponent` in `direction`,
    /// where `magnitude = high 2^128 + low` and `f` lies in `(0, 1)` when
    /// `sticky` and is zero otherwise.
    fn round(
        negative: bool,
        (high, low): (u128, u128),
        exponent: i64,
        sticky: bool,
        direction: Direction,
    ) -> Result<Self, CertificateRefusal> {
        let length = bit_length(high, low);
        let (mut magnitude, mut exponent, lost) = if length > DYADIC_BITS {
            let shift = length - DYADIC_BITS;
            let (kept, dropped) = if shift >= 128 {
                (
                    high >> (shift - 128),
                    low != 0 || high & ((1 << (shift - 128)) - 1) != 0,
                )
            } else {
                (
                    (low >> shift) | (high << (128 - shift)),
                    low & ((1 << shift) - 1) != 0,
                )
            };
            (kept, exponent + i64::from(shift), dropped || sticky)
        } else {
            (low, exponent, sticky)
        };
        if lost && (direction == Direction::Up) != negative {
            magnitude += 1;
        }
        if magnitude == 0 {
            return Ok(Self::ZERO);
        }
        if magnitude == TOP {
            magnitude = HALF;
            exponent += 1;
        }
        let lift = DYADIC_BITS - (128 - magnitude.leading_zeros());
        magnitude <<= lift;
        exponent -= i64::from(lift);
        let exponent = i32::try_from(exponent).map_err(|_| CertificateRefusal::Capacity)?;
        // `magnitude < 2^120`, so the cast is exact.
        let mantissa = magnitude as i128;
        Ok(Self {
            mantissa: if negative { -mantissa } else { mantissa },
            exponent,
        })
    }

    /// The exact integer, rounded only beyond [`DYADIC_BITS`] bits.
    fn integer(value: i128, direction: Direction) -> Result<Self, CertificateRefusal> {
        Self::round(value < 0, (0, value.unsigned_abs()), 0, false, direction)
    }

    /// `value` rounded in `direction`.
    fn from_rational(
        value: &CertificateRational,
        direction: Direction,
    ) -> Result<Self, CertificateRefusal> {
        if let Some((negative, numerator, denominator)) = value.narrow_parts() {
            return Self::from_narrow_parts(negative, numerator, denominator, direction);
        }
        let (negative, quotient, exponent, sticky) = value.binary_window(DYADIC_BITS)?;
        Self::round(negative, (0, quotient), exponent, sticky, direction)
    }

    fn from_narrow_parts(
        negative: bool,
        numerator: u128,
        denominator: u128,
        direction: Direction,
    ) -> Result<Self, CertificateRefusal> {
        let (quotient, exponent, sticky) = divide(numerator, denominator);
        Self::round(negative, (0, quotient), exponent, sticky, direction)
    }

    pub fn is_zero(self) -> bool {
        self.mantissa == 0
    }

    pub fn is_negative(self) -> bool {
        self.mantissa < 0
    }

    fn is_positive(self) -> bool {
        self.mantissa > 0
    }

    /// The exact value.
    pub fn to_rational(self) -> Result<CertificateRational, CertificateRefusal> {
        Ok(CertificateRational::from_dyadic(
            self.is_negative(),
            self.mantissa.unsigned_abs(),
            self.exponent,
        )?)
    }

    fn negate(self) -> Self {
        Self {
            mantissa: -self.mantissa,
            exponent: self.exponent,
        }
    }

    fn absolute(self) -> Self {
        Self {
            mantissa: self.mantissa.abs(),
            exponent: self.exponent,
        }
    }

    /// The exact `self 2^shift`.
    fn shifted(self, shift: i32) -> Result<Self, CertificateRefusal> {
        if self.is_zero() {
            return Ok(self);
        }
        let exponent = self
            .exponent
            .checked_add(shift)
            .ok_or(CertificateRefusal::Capacity)?;
        Ok(Self {
            mantissa: self.mantissa,
            exponent,
        })
    }

    fn add(self, other: Self, direction: Direction) -> Result<Self, CertificateRefusal> {
        if self.is_zero() {
            return Ok(other);
        }
        if other.is_zero() {
            return Ok(self);
        }
        let (big, small) = if self.exponent >= other.exponent {
            (self, other)
        } else {
            (other, self)
        };
        let (eb, es) = (i64::from(big.exponent), i64::from(small.exponent));
        let target = es.max(eb - ALIGN);
        let lifted = big.mantissa << (eb - target);
        // `floor(small 2^(es - target))` and whether it is inexact.
        let drop = target - es;
        let (floor, sticky) = if drop >= 127 {
            (if small.mantissa < 0 { -1 } else { 0 }, true)
        } else {
            let floor = small.mantissa >> drop;
            (floor, floor << drop != small.mantissa)
        };
        // `lifted + floor + f` with `f` in `[0, 1)`, nonzero when `sticky`.
        let sum = lifted + floor;
        if sum >= 0 || !sticky {
            Self::round(sum < 0, (0, sum.unsigned_abs()), target, sticky, direction)
        } else {
            // `sum + f = -((|sum| - 1) + (1 - f))`.
            Self::round(true, (0, sum.unsigned_abs() - 1), target, true, direction)
        }
    }

    fn multiply(self, other: Self, direction: Direction) -> Result<Self, CertificateRefusal> {
        if self.is_zero() || other.is_zero() {
            return Ok(Self::ZERO);
        }
        let product = wide_product(self.mantissa.unsigned_abs(), other.mantissa.unsigned_abs());
        let exponent = i64::from(self.exponent) + i64::from(other.exponent);
        Self::round(
            self.is_negative() != other.is_negative(),
            product,
            exponent,
            false,
            direction,
        )
    }

    /// An upper bound of `sqrt(self)`; refuses a negative value.
    pub fn sqrt_upper(self) -> Result<Self, CertificateRefusal> {
        if self.is_negative() {
            return Err(CertificateRefusal::NegativeOperand);
        }
        if self.is_zero() {
            return Ok(self);
        }
        // `self = m 2^e = (m 2^s) 2^(e - s)` with `e - s` even, `m 2^s < 2^242`.
        let lift = 120 + (self.exponent & 1) as u32;
        let magnitude = self.mantissa.unsigned_abs();
        let radicand = (magnitude >> (128 - lift), magnitude << lift);
        let root = isqrt_wide(radicand.0, radicand.1);
        let exact = wide_product(root, root) == radicand;
        let exponent = (i64::from(self.exponent) - i64::from(lift)) / 2;
        Self::round(false, (0, root), exponent, !exact, Direction::Up)
    }

    /// An upper bound of `e^self` for `self >= 0`: the Taylor upper
    /// `T_n(y) = sum_(m < n) y^m/m! + y^n (n + 1)/(n! n) >= e^y` on `[0, 1]`
    /// (Mathlib `Real.exp_bound'`) at `y = self 2^-j <= 1`, squared `j` times.
    /// Every step rounds up and is monotone on nonnegative operands. Refuses
    /// a negative value and `self > 2^EXP_SPLIT`.
    pub fn exp_upper(self) -> Result<Self, CertificateRefusal> {
        if self.is_negative() {
            return Err(CertificateRefusal::NegativeOperand);
        }
        let one = Self::integer(1, Direction::Up)?;
        let mut halvings = 0;
        let mut y = self;
        while y > one {
            if halvings == EXP_SPLIT {
                return Err(CertificateRefusal::Capacity);
            }
            y = y.shifted(-1)?;
            halvings += 1;
        }
        let up = |value: &CertificateRational| Self::from_rational(value, Direction::Up);
        let mut term = one;
        let mut sum = one;
        for m in 1..EXP_ORDER {
            let inverse = up(&CertificateRational::new(1, u128::from(m))?)?;
            term = term
                .multiply(y, Direction::Up)?
                .multiply(inverse, Direction::Up)?;
            sum = sum.add(term, Direction::Up)?;
        }
        let n = u128::from(EXP_ORDER);
        let tail = up(&CertificateRational::new((n + 1) as i128, n * n)?)?;
        let last = term
            .multiply(y, Direction::Up)?
            .multiply(tail, Direction::Up)?;
        sum = sum.add(last, Direction::Up)?;
        for _ in 0..halvings {
            sum = sum.multiply(sum, Direction::Up)?;
        }
        Ok(sum)
    }
}

/// `(q, -k, sticky)` with `q = floor(n 2^k / d)` of `DYADIC_BITS` or more bits.
fn divide(numerator: u128, denominator: u128) -> (u128, i64, bool) {
    if numerator == 0 {
        return (0, 0, false);
    }
    let mut quotient = numerator / denominator;
    let mut remainder = numerator % denominator;
    let mut exponent = 0_i64;
    while quotient < HALF << 1 {
        // `remainder < denominator`, so the doubled remainder needs one carry bit.
        let carry = remainder >> 127 == 1;
        let doubled = remainder << 1;
        quotient <<= 1;
        if carry || doubled >= denominator {
            remainder = doubled.wrapping_sub(denominator);
            quotient |= 1;
        } else {
            remainder = doubled;
        }
        exponent -= 1;
    }
    (quotient, exponent, remainder != 0)
}

impl PartialOrd for Dyadic {
    fn partial_cmp(&self, other: &Self) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Dyadic {
    /// Normalized mantissas order equal signs by exponent first.
    fn cmp(&self, other: &Self) -> Ordering {
        let sign = |d: &Self| d.mantissa.signum();
        match sign(self).cmp(&sign(other)) {
            Ordering::Equal => {}
            order => return order,
        }
        let magnitude = match self.exponent.cmp(&other.exponent) {
            Ordering::Equal => self
                .mantissa
                .unsigned_abs()
                .cmp(&other.mantissa.unsigned_abs()),
            order => order,
        };
        if self.is_negative() {
            magnitude.reverse()
        } else {
            magnitude
        }
    }
}

/// `[lo, hi]` with `lo <= hi`, closed under outward operations.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Enclosure {
    lo: Dyadic,
    hi: Dyadic,
}

#[cfg_attr(
    not(test),
    expect(dead_code, reason = "the point query and scaling serve the tests")
)]
impl Enclosure {
    pub const ZERO: Self = Self {
        lo: Dyadic::ZERO,
        hi: Dyadic::ZERO,
    };

    /// The integer, widened only beyond [`DYADIC_BITS`] bits.
    pub fn integer(value: i128) -> Result<Self, CertificateRefusal> {
        Ok(Self {
            lo: Dyadic::integer(value, Direction::Down)?,
            hi: Dyadic::integer(value, Direction::Up)?,
        })
    }

    /// The tightest enclosure of `value` with [`DYADIC_BITS`]-bit endpoints;
    /// a point when `value` is such a dyadic.
    pub fn from_rational(value: &CertificateRational) -> Result<Self, CertificateRefusal> {
        Ok(Self {
            lo: Dyadic::from_rational(value, Direction::Down)?,
            hi: Dyadic::from_rational(value, Direction::Up)?,
        })
    }

    /// Directed enclosure of signed machine words through the narrow ratio path.
    #[cfg(test)]
    pub(super) fn from_narrow_ratio(
        numerator: i128,
        denominator: u128,
    ) -> Result<Self, CertificateRefusal> {
        if denominator == 0 {
            return Err(CertificateRefusal::ZeroDenominator);
        }
        let negative = numerator < 0;
        let magnitude = numerator.unsigned_abs();
        Ok(Self {
            lo: Dyadic::from_narrow_parts(negative, magnitude, denominator, Direction::Down)?,
            hi: Dyadic::from_narrow_parts(negative, magnitude, denominator, Direction::Up)?,
        })
    }

    pub fn point(value: Dyadic) -> Self {
        Self {
            lo: value,
            hi: value,
        }
    }

    pub fn lower(self) -> Dyadic {
        self.lo
    }

    pub fn upper(self) -> Dyadic {
        self.hi
    }

    /// The least enclosure of both.
    pub fn hull(self, other: Self) -> Self {
        Self {
            lo: self.lo.min(other.lo),
            hi: self.hi.max(other.hi),
        }
    }

    /// Whether both endpoints coincide.
    pub fn is_point(self) -> bool {
        self.lo == self.hi
    }

    pub fn sum(self, other: Self) -> Result<Self, CertificateRefusal> {
        Ok(Self {
            lo: self.lo.add(other.lo, Direction::Down)?,
            hi: self.hi.add(other.hi, Direction::Up)?,
        })
    }

    pub fn negate(self) -> Self {
        Self {
            lo: self.hi.negate(),
            hi: self.lo.negate(),
        }
    }

    pub fn subtract(self, other: Self) -> Result<Self, CertificateRefusal> {
        self.sum(other.negate())
    }

    /// The endpoint products by sign case: two rounded products unless both
    /// operands straddle zero.
    pub fn multiply(self, other: Self) -> Result<Self, CertificateRefusal> {
        let (a, b, c, d) = (self.lo, self.hi, other.lo, other.hi);
        let ends =
            |lo: (Dyadic, Dyadic), hi: (Dyadic, Dyadic)| -> Result<Self, CertificateRefusal> {
                Ok(Self {
                    lo: lo.0.multiply(lo.1, Direction::Down)?,
                    hi: hi.0.multiply(hi.1, Direction::Up)?,
                })
            };
        let (nonnegative, nonpositive) =
            (|x: Dyadic| !x.is_negative(), |x: Dyadic| !x.is_positive());
        if nonnegative(a) {
            if nonnegative(c) {
                ends((a, c), (b, d))
            } else if nonpositive(d) {
                ends((b, c), (a, d))
            } else {
                ends((b, c), (b, d))
            }
        } else if nonpositive(b) {
            if nonnegative(c) {
                ends((a, d), (b, c))
            } else if nonpositive(d) {
                ends((b, d), (a, c))
            } else {
                ends((a, d), (a, c))
            }
        } else if nonnegative(c) {
            ends((a, d), (b, d))
        } else if nonpositive(d) {
            ends((b, c), (a, c))
        } else {
            let lo = a
                .multiply(d, Direction::Down)?
                .min(b.multiply(c, Direction::Down)?);
            let hi = a
                .multiply(c, Direction::Up)?
                .max(b.multiply(d, Direction::Up)?);
            Ok(Self { lo, hi })
        }
    }

    /// `self value`, with `value` enclosed outward first.
    pub fn scale(self, value: &CertificateRational) -> Result<Self, CertificateRefusal> {
        self.multiply(Self::from_rational(value)?)
    }

    /// The exact `self 2^shift`.
    pub fn shifted(self, shift: i32) -> Result<Self, CertificateRefusal> {
        Ok(Self {
            lo: self.lo.shifted(shift)?,
            hi: self.hi.shifted(shift)?,
        })
    }

    /// `max(|lo|, |hi|)`, an upper bound of `|x|` for every enclosed `x`.
    pub fn magnitude_upper(self) -> Dyadic {
        self.lo.absolute().max(self.hi.absolute())
    }
}

#[cfg(test)]
mod tests;

impl Dyadic {
    /// The exact `mantissa 2^exponent`; refuses an exponent that leaves `i32`
    /// after normalization (`Capacity`).
    pub fn from_parts(mantissa: i64, exponent: i32) -> Result<Self, CertificateRefusal> {
        // `|mantissa| < 2^64 < 2^DYADIC_BITS`, so nothing rounds.
        Self::round(
            mantissa < 0,
            (0, u128::from(mantissa.unsigned_abs())),
            i64::from(exponent),
            false,
            Direction::Down,
        )
    }

    /// The normalized mantissa: zero or `2^119 <= |m| < 2^120`.
    pub fn mantissa(self) -> i128 {
        self.mantissa
    }

    /// The exponent `e` of `m 2^e`; zero for zero.
    pub fn exponent(self) -> i32 {
        self.exponent
    }
}
