//! Outward binary64 arithmetic for wet volume bounds.

use super::super::{
    super::{TraceInterval, invalid},
    I,
};
use num_rational::BigRational as Q;
use std::io;

#[derive(Clone, Copy, Debug)]
pub(in super::super) struct Rounded {
    lower: f64,
    upper: f64,
}

impl Rounded {
    pub(in super::super) const ZERO: Self = Self {
        lower: 0.0,
        upper: 0.0,
    };
    pub(in super::super) const ONE: Self = Self {
        lower: 1.0,
        upper: 1.0,
    };
    const UNBOUNDED: Self = Self {
        lower: f64::NEG_INFINITY,
        upper: f64::INFINITY,
    };

    pub(in super::super) fn rational(value: &Q) -> io::Result<Self> {
        let TraceInterval { lower, upper } = TraceInterval::rational(value)?;
        Ok(Self { lower, upper })
    }

    pub(in super::super) fn from_fixed(value: &I) -> io::Result<Self> {
        Ok(Self {
            lower: Self::rational(&value.lower())?.lower,
            upper: Self::rational(&value.upper())?.upper,
        })
    }

    pub(in super::super) fn span(lower: &Q, upper: &Q) -> io::Result<Self> {
        debug_assert!(lower <= upper);
        Ok(Self {
            lower: Self::rational(lower)?.lower,
            upper: Self::rational(upper)?.upper,
        })
    }

    pub(in super::super) fn point(word: f64) -> Self {
        Self {
            lower: word,
            upper: word,
        }
    }

    pub(in super::super) fn midpoint(self) -> f64 {
        self.lower.midpoint(self.upper)
    }

    pub(in super::super) fn magnitude(self) -> f64 {
        if self.lower.is_finite() && self.upper.is_finite() && self.lower <= self.upper {
            self.lower.abs().max(self.upper.abs())
        } else {
            f64::INFINITY
        }
    }

    pub(super) fn fixed(self) -> io::Result<I> {
        let [lower, upper] = [self.lower, self.upper].map(Q::from_float);
        match (lower, upper) {
            (Some(lower), Some(upper)) => Ok(I::bounds(&lower, &upper)),
            _ => Err(invalid("swept work cubature overflowed binary64")),
        }
    }

    fn is_zero(self) -> bool {
        self.lower == 0.0 && self.upper == 0.0
    }

    pub(super) fn negate(self) -> Self {
        Self {
            lower: -self.upper,
            upper: -self.lower,
        }
    }

    pub(in super::super) fn add(self, rhs: Self) -> Self {
        if self.is_zero() {
            return rhs;
        }
        if rhs.is_zero() {
            return self;
        }
        Self {
            lower: (self.lower + rhs.lower).next_down(),
            upper: (self.upper + rhs.upper).next_up(),
        }
    }

    pub(in super::super) fn multiply(self, rhs: Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::ZERO;
        }
        // A finite product endpoint may overflow. Subsequent nonzero products
        // then widen to the full line, avoiding an indeterminate 0 * infinity.
        if ![self.lower, self.upper, rhs.lower, rhs.upper]
            .into_iter()
            .all(f64::is_finite)
        {
            return Self::UNBOUNDED;
        }
        let [ac, ad, bc, bd] = [
            self.lower * rhs.lower,
            self.lower * rhs.upper,
            self.upper * rhs.lower,
            self.upper * rhs.upper,
        ];
        Self {
            lower: ac.min(ad).min(bc).min(bd).next_down(),
            upper: ac.max(ad).max(bc).max(bd).next_up(),
        }
    }

    pub(in super::super) fn scale(self, word: f64) -> Self {
        if word == 0.0 || self.is_zero() {
            return Self::ZERO;
        }
        let (lower, upper) = if word > 0.0 {
            (self.lower, self.upper)
        } else {
            (self.upper, self.lower)
        };
        Self {
            lower: (word * lower).next_down(),
            upper: (word * upper).next_up(),
        }
    }

    pub(in super::super) fn divide_positive(self, word: f64) -> Self {
        debug_assert!(word.is_finite() && word > 0.0);
        if self.is_zero() {
            return Self::ZERO;
        }
        Self {
            lower: (self.lower / word).next_down(),
            upper: (self.upper / word).next_up(),
        }
    }
}
