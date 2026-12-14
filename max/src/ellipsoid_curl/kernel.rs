#![allow(clippy::manual_map, clippy::question_mark)] // Preserve explicit branches for extraction.

use std::cmp::Ordering;

/// A reduced signed rational with a positive denominator.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Rational {
    numerator: i128,
    denominator: i128,
}

impl Rational {
    pub(crate) const ZERO: Self = Self {
        numerator: 0,
        denominator: 1,
    };
    pub(crate) const ONE: Self = Self {
        numerator: 1,
        denominator: 1,
    };

    pub(crate) fn from_word(numerator: i64, denominator: u64) -> Self {
        assert!(denominator != 0);
        Self {
            numerator: numerator as i128,
            denominator: denominator as i128,
        }
        .reduce()
    }

    pub(super) fn is_zero(self) -> bool {
        self.numerator == 0
    }

    pub(super) fn is_negative(self) -> bool {
        self.numerator < 0
    }

    pub(crate) fn add(self, other: Self) -> Option<Self> {
        if self.is_zero() {
            return Some(other);
        }
        if other.is_zero() {
            return Some(self);
        }
        let Some((left, right)) = self.align(other) else {
            return None;
        };
        finish(combine_words(left, right, false))
    }

    pub(crate) fn sub(self, other: Self) -> Option<Self> {
        if other.is_zero() {
            return Some(self);
        }
        let Some((left, right)) = self.align(other) else {
            return None;
        };
        finish(combine_words(left, right, true))
    }

    pub(crate) fn mul(self, other: Self) -> Option<Self> {
        if self.is_zero() || other.is_zero() {
            return Some(Self::ZERO);
        }
        finish(multiply_words(self, other))
    }

    pub(super) fn compare(self, other: Self) -> Option<Ordering> {
        let Some((left, right)) = self.align(other) else {
            return None;
        };
        compare_words(left, right)
    }

    pub(crate) fn same(self, other: Self) -> bool {
        self.numerator == other.numerator && self.denominator == other.denominator
    }

    pub(crate) fn at_most(self, other: Self) -> Option<bool> {
        match self.compare(other) {
            Some(Ordering::Greater) => Some(false),
            Some(_) => Some(true),
            None => None,
        }
    }

    pub(super) fn upper_matches(self, energy: Self, factor: Self) -> Option<bool> {
        let Some(pencil) = self.sub(energy) else {
            return None;
        };
        Some(pencil.same(factor))
    }

    pub(super) fn strict_support(self, variance: Self, threshold: Self) -> Option<bool> {
        let Some(center_square) = self.mul(self) else {
            return None;
        };
        let Some(remainder) = center_square.sub(variance) else {
            return None;
        };
        let Some(gap) = remainder.sub(threshold) else {
            return None;
        };
        // A positive gap justifies squaring the support inequality.
        if gap.is_zero() || gap.is_negative() {
            return Some(false);
        }
        if variance.is_zero() || threshold.is_zero() {
            return Some(true);
        }
        let Some(gap_square) = gap.mul(gap) else {
            return None;
        };
        let Some(product) = variance.mul(threshold) else {
            return None;
        };
        let four = Self {
            numerator: 4,
            denominator: 1,
        };
        let Some(limit) = four.mul(product) else {
            return None;
        };
        strict_less(limit, gap_square)
    }

    pub(crate) fn strict_point(self, threshold: Self) -> Option<bool> {
        let Some(square) = self.mul(self) else {
            return None;
        };
        strict_less(threshold, square)
    }

    fn align(self, other: Self) -> Option<(Self, Self)> {
        if self.denominator == other.denominator {
            return Some((self, other));
        }
        let divisor = gcd(self.denominator, other.denominator);
        let Some(left) = scale_words(self, other.denominator / divisor) else {
            return None;
        };
        let Some(right) = scale_words(other, self.denominator / divisor) else {
            return None;
        };
        Some((left, right))
    }

    fn reduce(self) -> Self {
        if self.is_zero() {
            return Self::ZERO;
        }
        // Taking the remainder first also handles i128::MIN.
        let remainder = self.numerator % self.denominator;
        let remainder = if remainder < 0 { -remainder } else { remainder };
        let divisor = gcd(self.denominator, remainder);
        match reduce_words(self, divisor) {
            Some(reduced) => reduced,
            None => self,
        }
    }
}

fn strict_less(left: Rational, right: Rational) -> Option<bool> {
    match left.compare(right) {
        Some(Ordering::Less) => Some(true),
        Some(_) => Some(false),
        None => None,
    }
}

fn finish(value: Option<Rational>) -> Option<Rational> {
    match value {
        Some(value) => Some(value.reduce()),
        None => None,
    }
}

fn gcd(mut left: i128, mut right: i128) -> i128 {
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    left
}

fn scale_words(value: Rational, scale: i128) -> Option<Rational> {
    if value.denominator <= 0 || scale <= 0 {
        return None;
    }
    let Some(numerator) = value.numerator.checked_mul(scale) else {
        return None;
    };
    let Some(denominator) = value.denominator.checked_mul(scale) else {
        return None;
    };
    Some(Rational {
        numerator,
        denominator,
    })
}

fn reduce_words(value: Rational, divisor: i128) -> Option<Rational> {
    if value.denominator <= 0 || divisor <= 0 {
        return None;
    }
    if value.numerator % divisor != 0 || value.denominator % divisor != 0 {
        return None;
    }
    Some(Rational {
        numerator: value.numerator / divisor,
        denominator: value.denominator / divisor,
    })
}

fn combine_words(left: Rational, right: Rational, subtract: bool) -> Option<Rational> {
    if left.denominator <= 0 || left.denominator != right.denominator {
        return None;
    }
    let numerator = if subtract {
        left.numerator.checked_sub(right.numerator)
    } else {
        left.numerator.checked_add(right.numerator)
    };
    let Some(numerator) = numerator else {
        return None;
    };
    Some(Rational {
        numerator,
        denominator: left.denominator,
    })
}

fn multiply_words(left: Rational, right: Rational) -> Option<Rational> {
    if left.denominator <= 0 || right.denominator <= 0 {
        return None;
    }
    let Some(numerator) = left.numerator.checked_mul(right.numerator) else {
        return None;
    };
    let Some(denominator) = left.denominator.checked_mul(right.denominator) else {
        return None;
    };
    Some(Rational {
        numerator,
        denominator,
    })
}

fn compare_words(left: Rational, right: Rational) -> Option<Ordering> {
    if left.denominator <= 0 || left.denominator != right.denominator {
        None
    } else if left.numerator < right.numerator {
        Some(Ordering::Less)
    } else if left.numerator > right.numerator {
        Some(Ordering::Greater)
    } else {
        Some(Ordering::Equal)
    }
}

impl Rational {
    pub(crate) fn to_word(self) -> Option<(i64, u64)> {
        Some((
            i64::try_from(self.numerator).ok()?,
            u64::try_from(self.denominator).ok()?,
        ))
    }

    pub(crate) fn positive_reciprocal(self) -> Option<Self> {
        if self.numerator <= 0 {
            return None;
        }
        Some(Self {
            numerator: self.denominator,
            denominator: self.numerator,
        })
    }

    pub(crate) const fn parts(self) -> (i128, u128) {
        (self.numerator, self.denominator as u128)
    }
}
