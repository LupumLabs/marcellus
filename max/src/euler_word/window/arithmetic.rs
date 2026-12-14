//! Bounded, nonnegative rational arithmetic for the window checkers.

#![allow(
    clippy::question_mark,
    reason = "Keep refusal branches explicit for extraction."
)]

use super::{MAX_TAYLOR_ORDER, Ratio};

/// A reduced fraction with positive denominator. Zero is represented as `0/1`.
#[derive(Clone, Copy, Debug)]
pub(super) struct Fraction {
    numerator: u128,
    denominator: u128,
}

impl Fraction {
    pub(super) fn new(input: Ratio) -> Option<Self> {
        if input.denominator == 0 {
            return None;
        }
        let divisor = gcd(input.numerator, input.denominator);
        Some(Self {
            numerator: input.numerator / divisor,
            denominator: input.denominator / divisor,
        })
    }

    pub(super) const fn whole(numerator: u128) -> Self {
        Self {
            numerator,
            denominator: 1,
        }
    }

    pub(super) const fn as_ratio(self) -> Ratio {
        Ratio {
            numerator: self.numerator,
            denominator: self.denominator,
        }
    }

    pub(super) const fn is_zero(self) -> bool {
        self.numerator == 0
    }

    pub(super) const fn same(self, other: Self) -> bool {
        self.numerator == other.numerator && self.denominator == other.denominator
    }

    /// A cleared intermediate outside `u128` is refused.
    pub(super) fn add(self, other: Self) -> Option<Self> {
        self.combine(other, false)
    }

    /// A negative result or a cleared intermediate outside `u128` is refused.
    pub(super) fn sub(self, other: Self) -> Option<Self> {
        self.combine(other, true)
    }

    fn combine(self, other: Self, subtract: bool) -> Option<Self> {
        let common = gcd(self.denominator, other.denominator);
        let left_scale = other.denominator / common;
        let right_scale = self.denominator / common;
        let Some(left) = self.numerator.checked_mul(left_scale) else {
            return None;
        };
        let Some(right) = other.numerator.checked_mul(right_scale) else {
            return None;
        };
        let numerator = if subtract {
            left.checked_sub(right)
        } else {
            left.checked_add(right)
        };
        let Some(numerator) = numerator else {
            return None;
        };
        // The cleared numerator is coprime to both scales. Cancel any
        // remaining factor from the shared part before multiplying.
        let divisor = gcd(numerator, common);
        let Some(denominator) = right_scale.checked_mul(other.denominator / divisor) else {
            return None;
        };
        Some(Self {
            numerator: numerator / divisor,
            denominator,
        })
    }

    pub(super) fn mul(self, other: Self) -> Option<Self> {
        let left_cancel = gcd(self.numerator, other.denominator);
        let right_cancel = gcd(other.numerator, self.denominator);
        let Some(numerator) =
            (self.numerator / left_cancel).checked_mul(other.numerator / right_cancel)
        else {
            return None;
        };
        let Some(denominator) =
            (self.denominator / right_cancel).checked_mul(other.denominator / left_cancel)
        else {
            return None;
        };
        Some(Self {
            numerator,
            denominator,
        })
    }

    pub(super) fn div(self, other: Self) -> Option<Self> {
        if other.is_zero() {
            return None;
        }
        self.mul(Self {
            numerator: other.denominator,
            denominator: other.numerator,
        })
    }

    pub(super) fn abs_diff(self, other: Self) -> Option<Self> {
        if self.lt(other) {
            other.sub(self)
        } else {
            self.sub(other)
        }
    }

    pub(super) fn le(self, other: Self) -> bool {
        !other.lt(self)
    }

    pub(super) fn lt(self, other: Self) -> bool {
        let mut left = self;
        let mut right = other;
        loop {
            let left_whole = left.numerator / left.denominator;
            let right_whole = right.numerator / right.denominator;
            if left_whole != right_whole {
                return left_whole < right_whole;
            }
            let left_remainder = left.numerator % left.denominator;
            let right_remainder = right.numerator % right.denominator;
            if left_remainder == 0 || right_remainder == 0 {
                return left_remainder < right_remainder;
            }
            // Inverting the fractional parts reverses the comparison. Both
            // new denominators are positive and their sum strictly decreases.
            let left_denominator = left.denominator;
            left = Self {
                numerator: right.denominator,
                denominator: right_remainder,
            };
            right = Self {
                numerator: left_denominator,
                denominator: left_remainder,
            };
        }
    }

    pub(super) fn pow(self, exponent: u64) -> Option<Self> {
        let mut power = Self::whole(1);
        let mut factor = self;
        let mut remaining = exponent;
        while remaining != 0 {
            if remaining & 1 != 0 {
                let Some(product) = power.mul(factor) else {
                    return None;
                };
                power = product;
            }
            remaining >>= 1;
            if remaining != 0 {
                let Some(square) = factor.mul(factor) else {
                    return None;
                };
                factor = square;
            }
        }
        Some(power)
    }
}

fn gcd(mut left: u128, mut right: u128) -> u128 {
    while right != 0 {
        let remainder = left % right;
        left = right;
        right = remainder;
    }
    left
}

fn taylor_term(term: Fraction, x: Fraction, degree: u128) -> Option<Fraction> {
    // Cancel the positive degree against both numerators before computing
    // the product. This keeps the recurrence within the rational bound
    // whenever its reduced result fits.
    let term_cancel = gcd(term.numerator, degree);
    let degree = degree / term_cancel;
    let x_cancel = gcd(x.numerator, degree);
    let term = Fraction {
        numerator: term.numerator / term_cancel,
        denominator: term.denominator,
    };
    let x = Fraction {
        numerator: x.numerator / x_cancel,
        denominator: x.denominator,
    };
    let Some(product) = term.mul(x) else {
        return None;
    };
    let Some(denominator) = product.denominator.checked_mul(degree / x_cancel) else {
        return None;
    };
    Some(Fraction {
        numerator: product.numerator,
        denominator,
    })
}

fn taylor_sum_and_term(x: Fraction, order: u32) -> Option<(Fraction, Fraction)> {
    if order > MAX_TAYLOR_ORDER {
        return None;
    }
    let mut sum = Fraction::whole(1);
    let mut term = sum;
    let mut degree = 1;
    while degree <= order {
        let Some(next_term) = taylor_term(term, x, degree as u128) else {
            return None;
        };
        let Some(next_sum) = sum.add(next_term) else {
            return None;
        };
        term = next_term;
        sum = next_sum;
        degree += 1;
    }
    Some((sum, term))
}

/// Sum the exponential series through degree `order`, including the constant.
/// Oversized orders and results outside the checked arithmetic are refused.
pub(super) fn taylor_lower(x: Fraction, order: u32) -> Option<Fraction> {
    let Some((sum, _)) = taylor_sum_and_term(x, order) else {
        return None;
    };
    Some(sum)
}

/// Return the Taylor sum and its upper enclosure using the geometric tail
/// from the first omitted term. The tail requires `x < order + 2`.
/// Oversized orders and results outside the checked arithmetic are refused.
pub(super) fn taylor_bounds(x: Fraction, order: u32) -> Option<(Fraction, Fraction)> {
    let limit = Fraction::whole(order as u128 + 2);
    if !x.lt(limit) {
        return None;
    }
    let Some((lower, term)) = taylor_sum_and_term(x, order) else {
        return None;
    };
    let Some(omitted) = taylor_term(term, x, order as u128 + 1) else {
        return None;
    };
    let Some(ratio) = x.div(limit) else {
        return None;
    };
    let Some(margin) = Fraction::whole(1).sub(ratio) else {
        return None;
    };
    let Some(tail) = omitted.div(margin) else {
        return None;
    };
    let Some(upper) = lower.add(tail) else {
        return None;
    };
    Some((lower, upper))
}

#[cfg(test)]
mod tests {
    use super::*;

    fn fraction(numerator: u128, denominator: u128) -> Fraction {
        Fraction::new(Ratio {
            numerator,
            denominator,
        })
        .unwrap()
    }

    #[test]
    fn normalizes_and_cancels_before_multiplying() {
        let max = u128::MAX;
        let one = Fraction::whole(1);
        assert!(
            Fraction::new(Ratio {
                numerator: 1,
                denominator: 0
            })
            .is_none()
        );
        assert!(fraction(0, max).same(Fraction::whole(0)));
        let large = fraction(max, max - 1);
        assert!(large.mul(fraction(max - 1, max)).unwrap().same(one));
        assert!(large.div(large).unwrap().same(one));

        let common = 1_u128 << 125;
        let left = fraction(1, 3 * common);
        let right = fraction(1, 5 * common);
        assert!(
            left.add(right)
                .unwrap()
                .same(fraction(1, 15 * (common / 8)))
        );
        assert!(
            right
                .abs_diff(left)
                .unwrap()
                .same(fraction(1, 15 * (common / 2)))
        );
        assert!(right.sub(left).is_none());
        assert!(one.div(Fraction::whole(0)).is_none());
        assert!(large.mul(large).is_none());
    }

    #[test]
    fn compares_without_cross_products_and_bounds_large_powers() {
        let max = u128::MAX;
        let larger = fraction(max - 1, max);
        let smaller = fraction(max - 2, max - 1);
        assert!(smaller.lt(larger));
        assert!(!larger.le(smaller));
        assert!(!larger.lt(larger));
        assert!(larger.le(larger));

        let exponent = (1_u64 << 61) - 2;
        let one = Fraction::whole(1);
        assert!(one.pow(exponent).unwrap().same(one));
        assert!(fraction(1, 2).pow(exponent).is_none());
        assert!(larger.pow(0).unwrap().same(one));
        assert!(larger.pow(1).unwrap().same(larger));
    }

    #[test]
    fn encloses_exponentials_with_the_geometric_tail() {
        let one = Fraction::whole(1);
        let (lower, upper) = taylor_bounds(one, 2).unwrap();
        assert!(lower.same(fraction(5, 2)));
        assert!(upper.same(fraction(49, 18)));
        let (_, upper) = taylor_bounds(fraction(1, 2), 2).unwrap();
        assert!(upper.same(fraction(277, 168)));
        assert!(
            taylor_lower(fraction(6, 5), 3)
                .unwrap()
                .same(fraction(401, 125))
        );
        assert!(taylor_lower(one, 0).unwrap().same(one));
        assert!(taylor_lower(one, MAX_TAYLOR_ORDER + 1).is_none());
        let four = Fraction::whole(4);
        assert!(taylor_lower(four, 2).unwrap().same(Fraction::whole(13)));
        assert!(taylor_bounds(four, 2).is_none());
        let small = fraction(1, u128::MAX);
        assert!(
            taylor_term(Fraction::whole(2), small, 2)
                .unwrap()
                .same(small)
        );
    }
}
