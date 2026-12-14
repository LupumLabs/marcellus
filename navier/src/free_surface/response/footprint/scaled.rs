use super::{Calc, FootprintRefusal, Interval};
use crate::binary64::Nonnegative;
use std::cmp::Ordering;

const MIN_NORMAL_EXPONENT: i32 = -1022;
const MAX_NORMAL_EXPONENT: i32 = 1023;
const SUBNORMAL_EXPONENT: i32 = -1074;
const HIDDEN_BIT: u64 = 1 << 52;

fn normal_power_of_two(exponent: i32) -> f64 {
    debug_assert!((MIN_NORMAL_EXPONENT..=MAX_NORMAL_EXPONENT).contains(&exponent));
    f64::from_bits(((exponent + 1023) as u64) << 52)
}

/// A signed binary64 significand and its separate power of two. Each nonzero
/// significand has magnitude in [1, 2). The exponents of finite inputs, the
/// fixed per-cell products and at most 256 merges fit comfortably in i32.
#[derive(Clone, Copy)]
struct Endpoint {
    significand: f64,
    exponent: i32,
}

impl Endpoint {
    const ZERO: Self = Self {
        significand: 0.0,
        exponent: 0,
    };

    fn normalized(value: f64, scale: i32) -> Self {
        let (significand, shift) = Nonnegative::from_bits(value.abs().to_bits())
            .expect("finite significand")
            .parts();
        let Some(high) = significand.checked_ilog2() else {
            return Self::ZERO;
        };
        Self {
            significand: (significand as f64 * normal_power_of_two(-(high as i32))).copysign(value),
            exponent: scale + shift as i32 + high as i32 + SUBNORMAL_EXPONENT,
        }
    }

    fn abs_cmp(self, rhs: Self) -> Ordering {
        self.exponent
            .cmp(&rhs.exponent)
            .then_with(|| self.significand.abs().total_cmp(&rhs.significand.abs()))
    }

    fn cmp(self, rhs: Self) -> Ordering {
        if self.significand == 0.0
            || rhs.significand == 0.0
            || self.is_negative() != rhs.is_negative()
        {
            self.significand.total_cmp(&rhs.significand)
        } else if self.is_negative() {
            rhs.abs_cmp(self)
        } else {
            self.abs_cmp(rhs)
        }
    }

    fn min(self, rhs: Self) -> Self {
        if self.cmp(rhs).is_gt() { rhs } else { self }
    }

    fn max(self, rhs: Self) -> Self {
        if self.cmp(rhs).is_lt() { rhs } else { self }
    }

    fn is_negative(self) -> bool {
        self.significand < 0.0
    }

    fn negate(self) -> Self {
        if self.significand == 0.0 {
            Self::ZERO
        } else {
            Self {
                significand: -self.significand,
                exponent: self.exponent,
            }
        }
    }

    fn directed(nearest: f64, scale: i32, residual: f64, upward: bool) -> Self {
        let value = if upward && residual > 0.0 {
            nearest.next_up()
        } else if !upward && residual < 0.0 {
            nearest.next_down()
        } else {
            nearest
        };
        Self::normalized(value, scale)
    }

    fn add(self, rhs: Self, upward: bool) -> Self {
        if self.significand == 0.0 {
            return rhs;
        }
        if rhs.significand == 0.0 {
            return self;
        }
        let (large, small) = if self.abs_cmp(rhs).is_lt() {
            (rhs, self)
        } else {
            (self, rhs)
        };
        let shift = small.exponent - large.exponent;
        let (nearest, residual) = if shift <= -54 {
            // The smaller addend is within one adjacent spacing of the
            // larger significand. Only its sign is needed to round outward.
            (large.significand, small.significand)
        } else {
            let small = small.significand * normal_power_of_two(shift);
            let nearest = large.significand + small;
            // FastTwoSum recovers the exact error with the larger addend first.
            (nearest, small - (nearest - large.significand))
        };
        Self::directed(nearest, large.exponent, residual, upward)
    }

    fn mul(self, rhs: Self, upward: bool) -> Self {
        let nearest = self.significand * rhs.significand;
        // At unit scale the fused residual keeps its sign even when the
        // unscaled product lies outside the binary64 range.
        let residual = self.significand.mul_add(rhs.significand, -nearest);
        Self::directed(nearest, self.exponent + rhs.exponent, residual, upward)
    }

    fn div_positive(self, rhs: Self, upward: bool) -> Self {
        debug_assert!(rhs.significand > 0.0);
        let nearest = self.significand / rhs.significand;
        let residual = (-nearest).mul_add(rhs.significand, self.significand);
        Self::directed(nearest, self.exponent - rhs.exponent, residual, upward)
    }

    fn fixed_product(self, factor: i128) -> FixedProduct {
        if self.significand == 0.0 {
            return FixedProduct {
                integer: 0,
                exponent: 0,
            };
        }
        let significand = (self.significand.to_bits() & (HIDDEN_BIT - 1)) | HIDDEN_BIT;
        let integer = i128::from(significand) * factor;
        FixedProduct {
            integer: if self.is_negative() {
                -integer
            } else {
                integer
            },
            exponent: self.exponent - 52,
        }
    }

    fn encode(self, upward: bool) -> Calc<f64> {
        if self.significand == 0.0 {
            return Ok(0.0);
        }
        if self.exponent > MAX_NORMAL_EXPONENT {
            return Err(FootprintRefusal::ArithmeticCapacity);
        }
        if self.exponent >= MIN_NORMAL_EXPONENT {
            return Ok(self.significand * normal_power_of_two(self.exponent));
        }
        // Round to the integer lattice in units of the smallest subnormal.
        // A shift past all 53 bits has a zero quotient and a nonzero remainder.
        let significand = self.significand.to_bits() & (HIDDEN_BIT - 1) | HIDDEN_BIT;
        let shift = (MIN_NORMAL_EXPONENT - self.exponent).min(53) as u32;
        let away_from_zero = upward != self.is_negative();
        let increment = away_from_zero && significand.trailing_zeros() < shift;
        let magnitude = (significand >> shift) + u64::from(increment);
        Ok(f64::from_bits(magnitude).copysign(self.significand))
    }
}

// A product of a 53-bit endpoint significand and a fixed phase word. An
// i128 holds the sum of two normalized or three unit rotation products.
struct FixedProduct {
    integer: i128,
    exponent: i32,
}

impl FixedProduct {
    const ZERO: Self = Self {
        integer: 0,
        exponent: 0,
    };

    fn add(self, rhs: Self, upward: bool) -> Self {
        if self.integer == 0 {
            return rhs;
        }
        if rhs.integer == 0 {
            return self;
        }
        let (large, small) = if self.exponent >= rhs.exponent {
            (self, rhs)
        } else {
            (rhs, self)
        };
        // A signed right shift rounds toward negative infinity. At a shift
        // of 127 or more only the sign and whether a bit was lost matter.
        let shift = (large.exponent - small.exponent).min(127) as u32;
        let floor = small.integer >> shift;
        let increment = upward && small.integer.trailing_zeros() < shift;
        Self {
            integer: large.integer + floor + i128::from(increment),
            exponent: large.exponent,
        }
    }

    fn endpoint(self, fractional_bits: i32, upward: bool) -> Endpoint {
        let magnitude = self.integer.unsigned_abs();
        let Some(top) = magnitude.checked_ilog2() else {
            return Endpoint::ZERO;
        };
        let shift = top.saturating_sub(52);
        let negative = self.integer < 0;
        let away = upward != negative;
        let increment = away && magnitude.trailing_zeros() < shift;
        let significand = ((magnitude >> shift) + u128::from(increment)) as f64;
        let significand = if negative { -significand } else { significand };
        Endpoint::normalized(significand, self.exponent + shift as i32 - fractional_bits)
    }
}

/// A closed interval with independent endpoint exponents. Only the published
/// footprint bounds are encoded as binary64, after exposure normalization.
#[derive(Clone, Copy)]
pub(super) struct ScaledInterval {
    lower: Endpoint,
    upper: Endpoint,
}

impl From<Interval> for ScaledInterval {
    fn from(value: Interval) -> Self {
        Self {
            lower: Endpoint::normalized(value.lower(), 0),
            upper: Endpoint::normalized(value.upper(), 0),
        }
    }
}

impl ScaledInterval {
    pub(super) const ZERO: Self = Self {
        lower: Endpoint::ZERO,
        upper: Endpoint::ZERO,
    };

    pub(super) fn point(value: f64) -> Self {
        let endpoint = Endpoint::normalized(value, 0);
        Self {
            lower: endpoint,
            upper: endpoint,
        }
    }

    pub(super) fn add(self, rhs: Self) -> Self {
        Self {
            lower: self.lower.add(rhs.lower, false),
            upper: self.upper.add(rhs.upper, true),
        }
    }

    pub(super) fn sub(self, rhs: Self) -> Self {
        self.add(rhs.negate())
    }

    pub(super) fn negate(self) -> Self {
        Self {
            lower: self.upper.negate(),
            upper: self.lower.negate(),
        }
    }

    pub(super) fn mul(self, rhs: Self) -> Self {
        let (a, b) = (self.lower, self.upper);
        let (c, d) = (rhs.lower, rhs.upper);
        if (a.significand == 0.0 && b.significand == 0.0)
            || (c.significand == 0.0 && d.significand == 0.0)
        {
            return Self::ZERO;
        }
        let (lower, upper) = if !a.is_negative() {
            let left = if c.is_negative() { b } else { a };
            let right = if d.is_negative() { a } else { b };
            (left.mul(c, false), right.mul(d, true))
        } else if b.significand <= 0.0 {
            let left = if d.is_negative() { b } else { a };
            let right = if c.is_negative() { a } else { b };
            (left.mul(d, false), right.mul(c, true))
        } else if !c.is_negative() {
            (a.mul(d, false), b.mul(d, true))
        } else if d.significand <= 0.0 {
            (b.mul(c, false), a.mul(c, true))
        } else {
            (
                a.mul(d, false).min(b.mul(c, false)),
                a.mul(c, true).max(b.mul(d, true)),
            )
        };
        Self { lower, upper }
    }

    /// Sum the wide phase products before reducing to the endpoint
    /// significand. Three-term forms use factors of magnitude at most one.
    pub(super) fn linear_fixed<const TERMS: usize>(
        terms: [(Self, [i128; 2]); TERMS],
        fractional_bits: i32,
    ) -> Self {
        debug_assert!(matches!(TERMS, 2 | 3) && fractional_bits == 72);
        debug_assert!(
            TERMS != 3
                || terms.iter().all(|(_, [lo, hi])| {
                    lo.unsigned_abs().max(hi.unsigned_abs()) <= 1 << fractional_bits
                })
        );
        let endpoint = |upward| {
            terms
                .into_iter()
                .fold(FixedProduct::ZERO, |sum, (input, factor)| {
                    sum.add(input.fixed_product(factor, upward), upward)
                })
                .endpoint(fractional_bits, upward)
        };
        Self {
            lower: endpoint(false),
            upper: endpoint(true),
        }
    }

    fn fixed_product(self, [lower, upper]: [i128; 2], upward: bool) -> FixedProduct {
        debug_assert!(lower <= upper && (lower >= 0 || upper <= 0));
        debug_assert!(lower.unsigned_abs().max(upper.unsigned_abs()) < 1 << 73);
        let input = if upward == (lower >= 0) {
            self.upper
        } else {
            self.lower
        };
        let factor = if upward != input.is_negative() {
            upper
        } else {
            lower
        };
        input.fixed_product(factor)
    }

    pub(super) fn square(self) -> Self {
        let a = self.lower;
        let b = self.upper;
        if !a.is_negative() {
            return Self {
                lower: a.mul(a, false),
                upper: b.mul(b, true),
            };
        }
        if b.significand <= 0.0 {
            return Self {
                lower: b.mul(b, false),
                upper: a.mul(a, true),
            };
        }
        let far = if a.abs_cmp(b).is_lt() { b } else { a };
        Self {
            lower: Endpoint::ZERO,
            upper: far.mul(far, true),
        }
    }

    pub(super) fn div_positive(self, rhs: Self) -> Calc<Self> {
        if rhs.lower.significand <= 0.0 {
            return Err(FootprintRefusal::ArithmeticCapacity);
        }
        let low_divisor = if self.lower.is_negative() {
            rhs.lower
        } else {
            rhs.upper
        };
        let high_divisor = if self.upper.is_negative() {
            rhs.upper
        } else {
            rhs.lower
        };
        Ok(Self {
            lower: self.lower.div_positive(low_divisor, false),
            upper: self.upper.div_positive(high_divisor, true),
        })
    }

    pub(super) fn intersect(self, rhs: Self) -> Calc<Self> {
        let lower = self.lower.max(rhs.lower);
        let upper = self.upper.min(rhs.upper);
        if lower.cmp(upper).is_gt() {
            return Err(FootprintRefusal::ArithmeticCapacity);
        }
        Ok(Self { lower, upper })
    }

    pub(super) fn encode(self) -> Calc<Interval> {
        Interval::from_bounds(self.lower.encode(false)?, self.upper.encode(true)?)
    }
}
