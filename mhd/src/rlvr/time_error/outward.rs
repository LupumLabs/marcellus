//! Binary64 bounds that round away from the exact value.
//!
//! Every operation moves its nearest result one step outward. That also covers underflow, and an
//! overflow gives an infinite bound.

use std::ops::{Add, Mul, Sub};

/// Upper bound on a nonnegative number.
#[derive(Clone, Copy, Debug, PartialEq, PartialOrd)]
pub(in crate::rlvr) struct Upper(f64);

impl Upper {
    pub(in crate::rlvr) const ZERO: Self = Self(0.0);

    /// A nonnegative number that needs no rounding.
    pub(super) const fn exact(value: f64) -> Self {
        Self(value)
    }

    /// Bound on a number that was rounded once to `nearest`.
    pub(super) fn rounded(nearest: f64) -> Self {
        Self(if nearest.is_nan() {
            f64::INFINITY
        } else {
            nearest.next_up()
        })
    }

    /// Bound on the quotient by a positive word.
    pub(super) fn over(self, divisor: f64) -> Self {
        if self == Self::ZERO {
            self
        } else {
            Self::rounded(self.0 / divisor)
        }
    }

    pub(super) fn sqrt(self) -> Self {
        if self == Self::ZERO {
            self
        } else {
            Self::rounded(self.0.sqrt())
        }
    }

    pub(super) fn min(self, other: Self) -> Self {
        Self(self.0.min(other.0))
    }

    pub(super) fn max(self, other: Self) -> Self {
        Self(self.0.max(other.0))
    }

    pub(in crate::rlvr) const fn get(self) -> f64 {
        self.0
    }

    /// Bound on the Euclidean norm. Scaling by the largest entry keeps the squares in range.
    pub(super) fn norm(entries: impl Iterator<Item = Self> + Clone) -> Self {
        let largest = entries.clone().fold(Self::ZERO, Self::max);
        if largest == Self::ZERO || largest.0 == f64::INFINITY {
            return largest;
        }
        let squares = entries.map(|entry| {
            let ratio = entry.over(largest.0);
            ratio * ratio
        });
        largest * squares.fold(Self::ZERO, Add::add).sqrt()
    }
}

/// Lower bound on a nonnegative number that was rounded once to `nearest`. An unknown one gives zero.
pub(super) fn floor(nearest: f64) -> f64 {
    nearest.next_down().max(0.0)
}

/// Lower bound on the Euclidean norm of nonnegative lower bounds.
pub(super) fn norm_floor(entries: impl Iterator<Item = f64> + Clone) -> f64 {
    let largest = entries.clone().fold(0.0, f64::max);
    if largest == 0.0 {
        return 0.0;
    }
    let squares = entries.map(|entry| {
        let ratio = floor(entry / largest);
        floor(ratio * ratio)
    });
    floor(largest * floor(squares.fold(0.0, |sum, square| floor(sum + square)).sqrt()))
}

impl Add for Upper {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        if self == Self::ZERO {
            other
        } else if other == Self::ZERO {
            self
        } else {
            Self::rounded(self.0 + other.0)
        }
    }
}

impl Mul for Upper {
    type Output = Self;

    fn mul(self, other: Self) -> Self {
        // A zero bound is exact, also next to an infinite one.
        if self == Self::ZERO || other == Self::ZERO {
            Self::ZERO
        } else {
            Self::rounded(self.0 * other.0)
        }
    }
}

/// Closed range that contains the exact value. A NaN endpoint means that nothing is known.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Interval {
    pub(super) lo: f64,
    pub(super) hi: f64,
}

impl Interval {
    pub(super) const ZERO: Self = Self::word(0.0);

    pub(super) const fn word(value: f64) -> Self {
        Self {
            lo: value,
            hi: value,
        }
    }

    const fn outward(lo: f64, hi: f64) -> Self {
        Self {
            lo: lo.next_down(),
            hi: hi.next_up(),
        }
    }

    pub(super) fn times(self, factor: f64) -> Self {
        if self == Self::ZERO || factor == 0.0 {
            Self::ZERO
        } else if factor > 0.0 {
            Self::outward(self.lo * factor, self.hi * factor)
        } else {
            Self::outward(self.hi * factor, self.lo * factor)
        }
    }

    /// Quotient by a positive word.
    pub(super) fn over(self, divisor: f64) -> Self {
        if self == Self::ZERO {
            self
        } else {
            Self::outward(self.lo / divisor, self.hi / divisor)
        }
    }

    /// Smallest absolute value in the range.
    pub(super) const fn mignitude(self) -> f64 {
        if self.lo > 0.0 {
            self.lo
        } else if self.hi < 0.0 {
            -self.hi
        } else {
            0.0
        }
    }

    /// Bound on every absolute value in the range.
    pub(super) fn magnitude(self) -> Upper {
        if self.lo.is_nan() || self.hi.is_nan() {
            Upper(f64::INFINITY)
        } else {
            Upper(self.lo.abs().max(self.hi.abs()))
        }
    }
}

impl Add for Interval {
    type Output = Self;

    fn add(self, other: Self) -> Self {
        if self == Self::ZERO {
            other
        } else if other == Self::ZERO {
            self
        } else {
            Self::outward(self.lo + other.lo, self.hi + other.hi)
        }
    }
}

impl Sub for Interval {
    type Output = Self;

    fn sub(self, other: Self) -> Self {
        let negated = Self {
            lo: -other.hi,
            hi: -other.lo,
        };
        self + negated
    }
}

#[cfg(test)]
mod tests {
    use num_bigint::BigInt;
    use proptest::prelude::*;

    use super::*;
    use crate::binary64::units;

    fn word() -> impl Strategy<Value = f64> {
        let any_word = any::<f64>().prop_filter("finite", |x| x.is_finite());
        prop_oneof![
            4 => -8.0..8.0_f64,
            2 => any_word,
            1 => -1e-307..1e-307_f64,
            1 => prop::sample::select(vec![0.0, f64::MAX, -f64::MAX, 5e-324]),
        ]
    }

    /// Compare an endpoint with an exact number of `2^-2148`.
    fn below(lo: f64, exact: &BigInt) -> bool {
        lo == f64::NEG_INFINITY || (lo.is_finite() && units(lo) << 1074 <= *exact)
    }

    proptest! {
        #[test]
        fn interval_encloses_the_exact_value([a, b, c, w] in prop::array::uniform4(word())) {
            let range = (Interval::word(a) - Interval::word(b)).times(w) + Interval::word(c);
            let exact = (units(a) - units(b)) * units(w) + (units(c) << 1074);
            if range.lo.is_nan() || range.hi.is_nan() {
                prop_assert_eq!(range.magnitude().get(), f64::INFINITY);
            } else {
                prop_assert!(below(range.lo, &exact) && below(-range.hi, &-&exact));
                let size = BigInt::from(exact.magnitude().clone());
                prop_assert!(below(range.mignitude(), &size));
                prop_assert!(below(-range.magnitude().get(), &-size));
            }
        }

        #[test]
        fn quotients_enclose_the_exact_value(a in word(), b in word(), d in word()) {
            let d = d.abs().max(5e-324);
            let sum = Interval::word(a) + Interval::word(b);
            let range = sum.over(d);
            let exact = (units(a) + units(b)) << 1074;
            if !range.lo.is_nan() && !range.hi.is_nan() {
                let times_d = |x: f64| units(x) * units(d);
                prop_assert!(!range.lo.is_finite() || times_d(range.lo) <= exact);
                prop_assert!(!range.hi.is_finite() || times_d(range.hi) >= exact);
                prop_assert!(range.lo < f64::INFINITY && range.hi > f64::NEG_INFINITY);
            }
            let bound = Upper::exact(a.abs()).over(d).get();
            prop_assert!(!bound.is_finite() || units(bound) * units(d) >= units(a.abs()) << 1074);
        }

        #[test]
        fn norm_bounds_the_exact_norm(entries in prop::collection::vec(word(), 0..12)) {
            let bound = Upper::norm(entries.iter().map(|x| Upper::exact(x.abs()))).get();
            let exact: BigInt = entries.iter().map(|&x| units(x).pow(2)).sum();
            prop_assert!(bound == f64::INFINITY || units(bound).pow(2) >= exact);
            let largest = entries.iter().fold(0.0_f64, |max, x| max.max(x.abs()));
            prop_assert!(bound == f64::INFINITY || bound <= 4.0 * largest);
            let least = norm_floor(entries.iter().map(|x| x.abs()));
            prop_assert!(units(least).pow(2) <= exact);
            prop_assert!(least >= 0.5 * largest || largest < 1e-300);
        }
    }

    #[test]
    fn an_unknown_difference_has_an_infinite_magnitude() {
        let huge = Interval::word(f64::MAX).times(f64::MAX);
        assert_eq!((huge - huge).magnitude().get(), f64::INFINITY);
        assert_eq!((huge - huge).mignitude(), 0.0);
        assert_eq!(Upper::rounded(f64::NAN).get(), f64::INFINITY);
        assert_eq!(floor(f64::NAN), 0.0);
    }
}
