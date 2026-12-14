//! Checked signed fractions and directed dyadic powers for anchor replay.

#![allow(
    clippy::question_mark,
    reason = "Keep refusal branches explicit for extraction."
)]

use super::arithmetic::Fraction;
use super::{MAX_ANCHOR_PRECISION, Ratio};

/// A signed rational input. Replay checks the denominator and reduces the magnitude.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SignedRatio {
    /// Whether the value is negative. Either sign is accepted for zero.
    pub negative: bool,
    /// The nonnegative magnitude.
    pub magnitude: Ratio,
}

/// A reduced signed fraction whose zero always has a nonnegative sign.
#[derive(Clone, Copy, Debug)]
pub(super) struct SignedFraction {
    negative: bool,
    magnitude: Fraction,
}

impl SignedFraction {
    fn from_parts(negative: bool, magnitude: Fraction) -> Self {
        Self {
            negative: negative && !magnitude.is_zero(),
            magnitude,
        }
    }

    pub(super) fn new(input: SignedRatio) -> Option<Self> {
        let Some(magnitude) = Fraction::new(input.magnitude) else {
            return None;
        };
        Some(Self::from_parts(input.negative, magnitude))
    }

    pub(super) const fn from_unsigned(magnitude: Fraction) -> Self {
        Self {
            negative: false,
            magnitude,
        }
    }

    pub(super) const fn whole(numerator: u128) -> Self {
        Self::from_unsigned(Fraction::whole(numerator))
    }

    pub(super) const fn is_positive(self) -> bool {
        !self.negative && !self.magnitude.is_zero()
    }

    pub(super) const fn same(self, other: Self) -> bool {
        self.negative == other.negative && self.magnitude.same(other.magnitude)
    }

    pub(super) fn add(self, other: Self) -> Option<Self> {
        let (negative, magnitude) = if self.negative == other.negative {
            (self.negative, self.magnitude.add(other.magnitude))
        } else if self.magnitude.lt(other.magnitude) {
            (other.negative, other.magnitude.sub(self.magnitude))
        } else {
            (self.negative, self.magnitude.sub(other.magnitude))
        };
        let Some(magnitude) = magnitude else {
            return None;
        };
        Some(Self::from_parts(negative, magnitude))
    }

    pub(super) fn sub(self, other: Self) -> Option<Self> {
        self.add(Self::from_parts(!other.negative, other.magnitude))
    }

    pub(super) fn mul(self, other: Self) -> Option<Self> {
        let Some(magnitude) = self.magnitude.mul(other.magnitude) else {
            return None;
        };
        Some(Self::from_parts(self.negative != other.negative, magnitude))
    }

    pub(super) const fn abs(self) -> Fraction {
        self.magnitude
    }
}

/// Endpoint numerators on one common power-of-two grid.
#[derive(Clone, Copy)]
struct DyadicBounds {
    lower: u128,
    upper: u128,
}

#[allow(
    clippy::manual_is_multiple_of,
    reason = "Keep the rounding remainder in the extracted arithmetic."
)]
fn ceil_scaled(numerator: u128, denominator: u128) -> Option<u128> {
    let floor = numerator / denominator;
    if numerator % denominator == 0 {
        return Some(floor);
    }
    floor.checked_add(1)
}

impl DyadicBounds {
    fn mul(self, other: Self, grid: u128) -> Option<Self> {
        let Some(low) = self.lower.checked_mul(other.lower) else {
            return None;
        };
        let Some(high) = self.upper.checked_mul(other.upper) else {
            return None;
        };
        let Some(upper) = ceil_scaled(high, grid) else {
            return None;
        };
        Some(Self {
            lower: low / grid,
            upper,
        })
    }

    fn pow(self, degree: u64, grid: u128) -> Option<Self> {
        let mut power = Self {
            lower: grid,
            upper: grid,
        };
        let mut factor = self;
        let mut remaining = degree;
        while remaining != 0 {
            if remaining & 1 != 0 {
                let Some(product) = power.mul(factor, grid) else {
                    return None;
                };
                power = product;
            }
            remaining >>= 1;
            if remaining != 0 {
                let Some(square) = factor.mul(factor, grid) else {
                    return None;
                };
                factor = square;
            }
        }
        Some(power)
    }
}

/// Enclose `node^degree` for a unit-interval node by at most two directed
/// interval products per degree bit. Refuse a grid or scaled input outside
/// the checked arithmetic.
pub(super) fn power_bounds(
    node: Fraction,
    degree: u64,
    precision: u32,
) -> Option<(Fraction, Fraction)> {
    if precision > MAX_ANCHOR_PRECISION {
        return None;
    }
    let node = node.as_ratio();
    if node.numerator > node.denominator {
        return None;
    }

    // Unit-interval ticks are at most 2^63, so their products fit in u128.
    // Scaling an arbitrary input numerator can still overflow.
    let grid = 1_u128 << precision;
    let Some(scaled) = node.numerator.checked_mul(grid) else {
        return None;
    };
    let Some(upper) = ceil_scaled(scaled, node.denominator) else {
        return None;
    };
    let base = DyadicBounds {
        lower: scaled / node.denominator,
        upper,
    };
    let Some(power) = base.pow(degree, grid) else {
        return None;
    };
    let Some(lower) = Fraction::new(Ratio {
        numerator: power.lower,
        denominator: grid,
    }) else {
        return None;
    };
    let Some(upper) = Fraction::new(Ratio {
        numerator: power.upper,
        denominator: grid,
    }) else {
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

    fn signed(negative: bool, numerator: u128, denominator: u128) -> SignedFraction {
        SignedFraction::new(SignedRatio {
            negative,
            magnitude: Ratio {
                numerator,
                denominator,
            },
        })
        .unwrap()
    }

    #[test]
    fn signed_arithmetic_canonicalizes_zero_and_checks_overflow() {
        let zero = SignedFraction::whole(0);
        let half = signed(false, 1, 2);
        let minus_half = signed(true, 2, 4);
        let minus_third = signed(true, 1, 3);
        assert!(signed(true, 0, 11).same(zero));
        assert!(half.add(minus_half).unwrap().same(zero));
        assert!(minus_half.add(half).unwrap().same(zero));
        assert!(minus_half.sub(minus_half).unwrap().same(zero));
        assert!(minus_half.mul(zero).unwrap().same(zero));
        assert!(half.is_positive());
        assert!(!minus_half.is_positive());
        assert!(!zero.is_positive());
        assert!(minus_half.abs().same(half.abs()));
        assert!(half.add(minus_third).unwrap().same(signed(false, 1, 6)));
        assert!(minus_third.add(half).unwrap().same(signed(false, 1, 6)));
        assert!(
            minus_half
                .sub(minus_third)
                .unwrap()
                .same(signed(true, 1, 6))
        );
        assert!(
            minus_half
                .mul(minus_third)
                .unwrap()
                .same(signed(false, 1, 6))
        );
        assert!(half.mul(minus_third).unwrap().same(signed(true, 1, 6)));
        assert!(signed(true, u128::MAX, 1).sub(half).is_none());
        assert!(
            SignedFraction::new(SignedRatio {
                negative: true,
                magnitude: Ratio {
                    numerator: 0,
                    denominator: 0,
                },
            })
            .is_none()
        );
    }

    #[test]
    fn power_rounds_outward_at_the_precision_limit_and_large_degree() {
        let (lower, upper) = power_bounds(fraction(3, 5), 2, 3).unwrap();
        assert!(lower.same(fraction(1, 4)));
        assert!(upper.same(fraction(1, 2)));

        let precision = MAX_ANCHOR_PRECISION;
        let grid = 1_u128 << precision;
        let (lower, upper) = power_bounds(fraction(1, 2), u64::MAX, precision).unwrap();
        assert!(lower.is_zero());
        assert!(upper.same(fraction(1, grid)));

        let near_one = fraction(grid - 1, grid);
        let (lower, upper) = power_bounds(near_one, (1_u64 << 61) - 2, precision).unwrap();
        assert!(fraction(3, 4).le(lower));
        assert!(upper.lt(Fraction::whole(1)));
        assert!(lower.le(upper));

        let zero = Fraction::whole(0);
        let one = Fraction::whole(1);
        let (lower, upper) = power_bounds(zero, 0, precision).unwrap();
        assert!(lower.same(one) && upper.same(one));
        let (lower, upper) = power_bounds(one, u64::MAX, precision).unwrap();
        assert!(lower.same(one) && upper.same(one));
        assert!(power_bounds(one, 1, precision + 1).is_none());
        assert!(power_bounds(Fraction::whole(2), 1, precision).is_none());
        assert!(power_bounds(fraction(u128::MAX - 1, u128::MAX), 1, precision).is_none());
    }
}
