use crate::free_surface::response::footprint::FootprintRefusal;

type Calc<T> = Result<T, FootprintRefusal>;

/// Closed binary64 endpoints enclosing a finite-reference footprint quantity.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct FootprintInterval {
    lower: f64,
    upper: f64,
}

// The primitives operate with ordinary binary64 rounding. Each computed
// endpoint steps outward by one representable value, including at underflow.
// Unrepresentable bounds return an arithmetic capacity refusal.
impl FootprintInterval {
    pub(in crate::free_surface::response::footprint) const ZERO: Self = Self::point(0.0);
    pub(super) const ONE: Self = Self::point(1.0);
    pub const fn lower(self) -> f64 {
        self.lower
    }

    pub const fn upper(self) -> f64 {
        self.upper
    }

    /// A numerical representative within the reported bounds.
    pub fn midpoint(self) -> f64 {
        (0.5 * self.lower + 0.5 * self.upper).clamp(self.lower, self.upper)
    }

    pub(in crate::free_surface::response::footprint) const fn point(value: f64) -> Self {
        Self {
            lower: value,
            upper: value,
        }
    }

    pub(super) const fn round(value: f64) -> Self {
        Self {
            lower: value.next_down(),
            upper: value.next_up(),
        }
    }

    /// Binary64 conversion for Q64 words in the footprint frequency range.
    pub(super) fn from_q64(word: u128) -> Self {
        debug_assert!(word <= 4_u128 << 64);
        let rounded = word as f64;
        let integer = rounded as u128;
        let scaled = rounded * (1.0 / (1_u128 << 64) as f64);
        Self {
            lower: if integer > word {
                scaled.next_down()
            } else {
                scaled
            },
            upper: if integer < word {
                scaled.next_up()
            } else {
                scaled
            },
        }
    }

    pub(in crate::free_surface::response::footprint) fn from_bounds(
        lower: f64,
        upper: f64,
    ) -> Calc<Self> {
        if lower.is_finite() && upper.is_finite() && lower <= upper {
            Ok(Self { lower, upper })
        } else {
            Err(FootprintRefusal::ArithmeticCapacity)
        }
    }

    fn outward(lower: f64, upper: f64) -> Calc<Self> {
        Self::from_bounds(lower.next_down(), upper.next_up())
    }

    pub(super) fn negate(self) -> Self {
        Self {
            lower: -self.upper,
            upper: -self.lower,
        }
    }

    pub(super) fn intersect(self, rhs: Self) -> Calc<Self> {
        Self::from_bounds(self.lower.max(rhs.lower), self.upper.min(rhs.upper))
    }

    pub(in crate::free_surface::response::footprint) fn nonnegative(self) -> Calc<Self> {
        Self::from_bounds(self.lower.max(0.0), self.upper)
    }

    pub(in crate::free_surface::response::footprint) fn add(self, rhs: Self) -> Calc<Self> {
        if self == Self::ZERO {
            return Ok(rhs);
        }
        if rhs == Self::ZERO {
            return Ok(self);
        }
        Self::outward(self.lower + rhs.lower, self.upper + rhs.upper)
    }

    pub(in crate::free_surface::response::footprint) fn sub(self, rhs: Self) -> Calc<Self> {
        if self.lower == self.upper && self == rhs {
            return Ok(Self::ZERO);
        }
        self.add(rhs.negate())
    }

    pub(in crate::free_surface::response::footprint) fn mul(self, rhs: Self) -> Calc<Self> {
        if self == Self::ZERO || rhs == Self::ZERO {
            return Ok(Self::ZERO);
        }
        if self == Self::ONE {
            return Ok(rhs);
        }
        if rhs == Self::ONE {
            return Ok(self);
        }
        Self::outward_extrema([
            self.lower * rhs.lower,
            self.lower * rhs.upper,
            self.upper * rhs.lower,
            self.upper * rhs.upper,
        ])
    }

    pub(in crate::free_surface::response::footprint) fn div(self, rhs: Self) -> Calc<Self> {
        if rhs.lower <= 0.0 && rhs.upper >= 0.0 {
            return Err(FootprintRefusal::ArithmeticCapacity);
        }
        if self == Self::ZERO || rhs == Self::ONE {
            return Ok(self);
        }
        Self::outward_extrema([
            self.lower / rhs.lower,
            self.lower / rhs.upper,
            self.upper / rhs.lower,
            self.upper / rhs.upper,
        ])
    }

    fn outward_extrema([a, b, c, d]: [f64; 4]) -> Calc<Self> {
        Self::outward(a.min(b).min(c).min(d), a.max(b).max(c).max(d))
    }

    pub(super) fn square(self) -> Calc<Self> {
        if self == Self::ZERO || self == Self::ONE {
            return Ok(self);
        }
        let a = self.lower * self.lower;
        let b = self.upper * self.upper;
        let lower = if self.lower <= 0.0 && self.upper >= 0.0 {
            0.0
        } else {
            a.min(b).next_down().max(0.0)
        };
        Self::from_bounds(lower, a.max(b).next_up())
    }
}
