//! Normalized exact signed rational numbers over bounded `i128` words.
//!
//! Every [`Rational`] maintains the canonical invariants:
//! - `denominator > 0`,
//! - `gcd(|numerator|, denominator) == 1`,
//! - `numerator == 0` implies `denominator == 1`.
//!
//! Every arithmetic operation fails closed by returning `None` when the reduced
//! result or its checked intermediate arithmetic overflows its bounded integer
//! width.

use core::cmp::Ordering;

/// A normalized exact signed rational number `numerator / denominator`.
///
/// The representation is canonical: `denominator > 0` and
/// `gcd(|numerator|, denominator) == 1`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Rational {
    numerator: i128,
    denominator: i128,
}

impl Rational {
    /// Additive identity `0 / 1`.
    pub const ZERO: Self = Self {
        numerator: 0,
        denominator: 1,
    };

    /// Multiplicative identity `1 / 1`.
    pub const ONE: Self = Self {
        numerator: 1,
        denominator: 1,
    };

    /// Construct an exact rational from a 64-bit signed integer.
    #[must_use]
    pub const fn from_int(value: i64) -> Self {
        Self {
            numerator: value as i128,
            denominator: 1,
        }
    }

    /// Construct a normalized rational from a signed `i64` numerator and
    /// positive `u64` denominator.
    ///
    /// Returns `None` if `denominator == 0`.
    #[must_use]
    pub const fn from_word(numerator: i64, denominator: u64) -> Option<Self> {
        if denominator == 0 {
            return None;
        }
        reduce(numerator as i128, denominator as u128)
    }

    /// Construct a normalized rational from signed `i128` numerator and
    /// nonzero `i128` denominator.
    ///
    /// Magnitudes are reduced before applying the combined sign. Returns
    /// `None` if `denominator == 0` or if the reduced numerator or reduced
    /// positive denominator does not fit in `i128`.
    #[must_use]
    pub const fn new(numerator: i128, denominator: i128) -> Option<Self> {
        if denominator == 0 {
            return None;
        }
        let negative = (numerator < 0) ^ (denominator < 0);
        reduce_unsigned(abs_u128(numerator), abs_u128(denominator), negative)
    }

    /// Canonical signed numerator.
    #[must_use]
    pub const fn numerator(self) -> i128 {
        self.numerator
    }

    /// Canonical positive denominator.
    #[must_use]
    pub const fn denominator(self) -> i128 {
        self.denominator
    }

    /// Return `(numerator, denominator)` if both fit in `(i64, u64)`.
    #[must_use]
    pub const fn to_word(self) -> Option<(i64, u64)> {
        if self.numerator < i64::MIN as i128 || self.numerator > i64::MAX as i128 {
            return None;
        }
        if self.denominator <= 0 || self.denominator > u64::MAX as i128 {
            return None;
        }
        Some((self.numerator as i64, self.denominator as u64))
    }

    /// True when this rational equals zero.
    #[must_use]
    pub const fn is_zero(self) -> bool {
        self.numerator == 0
    }

    /// True when this rational is strictly negative.
    #[must_use]
    pub const fn is_negative(self) -> bool {
        self.numerator < 0
    }

    /// True when this rational is nonnegative (`>= 0`).
    #[must_use]
    pub const fn is_nonnegative(self) -> bool {
        self.numerator >= 0
    }

    /// True when this rational is strictly positive (`> 0`).
    #[must_use]
    pub const fn is_positive(self) -> bool {
        self.numerator > 0
    }

    /// Exact negation, returning `None` if `numerator == i128::MIN`.
    #[must_use]
    pub const fn checked_neg(self) -> Option<Self> {
        let Some(numerator) = checked_neg_i128(self.numerator) else {
            return None;
        };
        Some(Self {
            numerator,
            denominator: self.denominator,
        })
    }

    /// Exact absolute value, returning `None` if `numerator == i128::MIN`.
    #[must_use]
    pub const fn checked_abs(self) -> Option<Self> {
        if self.numerator < 0 {
            self.checked_neg()
        } else {
            Some(self)
        }
    }

    /// Exact reciprocal `1 / self`, returning `None` if `self == 0` or if
    /// canonicalizing the sign overflows `i128`.
    #[must_use]
    pub const fn checked_reciprocal(self) -> Option<Self> {
        if self.numerator == 0 {
            return None;
        }
        if self.numerator < 0 {
            let Some(numerator) = checked_neg_i128(self.denominator) else {
                return None;
            };
            let abs_num = abs_u128(self.numerator);
            if abs_num > i128::MAX as u128 {
                return None;
            }
            Some(Self {
                numerator,
                denominator: abs_num as i128,
            })
        } else {
            Some(Self {
                numerator: self.denominator,
                denominator: self.numerator,
            })
        }
    }

    /// Exact reciprocal for strictly positive values, returning `None` when
    /// `self <= 0`.
    #[must_use]
    pub const fn positive_reciprocal(self) -> Option<Self> {
        if self.numerator <= 0 {
            return None;
        }
        Some(Self {
            numerator: self.denominator,
            denominator: self.numerator,
        })
    }

    /// Exact addition `self + other`, failing closed on intermediate overflow.
    #[must_use]
    pub const fn checked_add(self, other: Self) -> Option<Self> {
        let common = gcd_u128(self.denominator as u128, other.denominator as u128);
        let left_scale = (other.denominator as u128) / common;
        let right_scale = (self.denominator as u128) / common;
        if left_scale > i128::MAX as u128 || right_scale > i128::MAX as u128 {
            return None;
        }
        let Some(left_term) = self.numerator.checked_mul(left_scale as i128) else {
            return None;
        };
        let Some(right_term) = other.numerator.checked_mul(right_scale as i128) else {
            return None;
        };
        let Some(numerator) = left_term.checked_add(right_term) else {
            return None;
        };
        let Some(denominator) = (self.denominator as u128).checked_mul(left_scale) else {
            return None;
        };
        reduce(numerator, denominator)
    }

    /// Exact subtraction `self - other`, failing closed on intermediate overflow.
    #[must_use]
    pub const fn checked_sub(self, other: Self) -> Option<Self> {
        let Some(neg_other) = other.checked_neg() else {
            return None;
        };
        self.checked_add(neg_other)
    }

    /// Exact multiplication `self * other`, pre-canceling cross-factors before
    /// multiplying to minimize transient width.
    #[must_use]
    pub const fn checked_mul(self, other: Self) -> Option<Self> {
        if self.numerator == 0 || other.numerator == 0 {
            return Some(Self::ZERO);
        }
        let g1 = gcd_u128(abs_u128(self.numerator), other.denominator as u128);
        let g2 = gcd_u128(abs_u128(other.numerator), self.denominator as u128);
        let left_num_abs = abs_u128(self.numerator) / g1;
        let right_num_abs = abs_u128(other.numerator) / g2;
        let left_den = (self.denominator as u128) / g2;
        let right_den = (other.denominator as u128) / g1;
        let Some(num_abs) = left_num_abs.checked_mul(right_num_abs) else {
            return None;
        };
        let Some(den) = left_den.checked_mul(right_den) else {
            return None;
        };
        if den > i128::MAX as u128 {
            return None;
        }
        let negative = (self.numerator < 0) ^ (other.numerator < 0);
        let Some(numerator) = signed_from_magnitude(num_abs, negative) else {
            return None;
        };
        Some(Self {
            numerator,
            denominator: den as i128,
        })
    }

    /// Exact division `self / other`, returning `None` on division by zero or
    /// intermediate overflow.
    #[must_use]
    pub const fn checked_div(self, other: Self) -> Option<Self> {
        let Some(inv) = other.checked_reciprocal() else {
            return None;
        };
        self.checked_mul(inv)
    }

    /// Exact comparison between `self` and `other`, failing closed if
    /// cross-multiplication overflows `u128`.
    #[must_use]
    pub const fn checked_cmp(self, other: Self) -> Option<Ordering> {
        if self.numerator < 0 && other.numerator >= 0 {
            return Some(Ordering::Less);
        }
        if self.numerator >= 0 && other.numerator < 0 {
            return Some(Ordering::Greater);
        }
        let common = gcd_u128(self.denominator as u128, other.denominator as u128);
        let left_scale = (other.denominator as u128) / common;
        let right_scale = (self.denominator as u128) / common;
        let left_abs = abs_u128(self.numerator);
        let right_abs = abs_u128(other.numerator);
        let Some(left_prod) = left_abs.checked_mul(left_scale) else {
            return None;
        };
        let Some(right_prod) = right_abs.checked_mul(right_scale) else {
            return None;
        };
        let ord = if left_prod < right_prod {
            Ordering::Less
        } else if left_prod > right_prod {
            Ordering::Greater
        } else {
            Ordering::Equal
        };
        if self.numerator < 0 {
            Some(reverse_ordering(ord))
        } else {
            Some(ord)
        }
    }

    /// Exact `self <= other`, failing closed on overflow.
    #[must_use]
    pub const fn checked_le(self, other: Self) -> Option<bool> {
        let Some(ord) = self.checked_cmp(other) else {
            return None;
        };
        Some(!matches!(ord, Ordering::Greater))
    }

    /// Exact `self < other`, failing closed on overflow.
    #[must_use]
    pub const fn checked_lt(self, other: Self) -> Option<bool> {
        let Some(ord) = self.checked_cmp(other) else {
            return None;
        };
        Some(matches!(ord, Ordering::Less))
    }

    /// Exact `self >= other`, failing closed on overflow.
    #[must_use]
    pub const fn checked_ge(self, other: Self) -> Option<bool> {
        let Some(ord) = self.checked_cmp(other) else {
            return None;
        };
        Some(!matches!(ord, Ordering::Less))
    }

    /// Exact `self > other`, failing closed on overflow.
    #[must_use]
    pub const fn checked_gt(self, other: Self) -> Option<bool> {
        let Some(ord) = self.checked_cmp(other) else {
            return None;
        };
        Some(matches!(ord, Ordering::Greater))
    }
}

const fn checked_neg_i128(value: i128) -> Option<i128> {
    if value == i128::MIN {
        None
    } else {
        Some(-value)
    }
}

const fn abs_u128(value: i128) -> u128 {
    if value == i128::MIN {
        (i128::MAX as u128) + 1
    } else if value < 0 {
        (-value) as u128
    } else {
        value as u128
    }
}

const fn reverse_ordering(ord: Ordering) -> Ordering {
    match ord {
        Ordering::Less => Ordering::Greater,
        Ordering::Equal => Ordering::Equal,
        Ordering::Greater => Ordering::Less,
    }
}

const fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let rem = a % b;
        a = b;
        b = rem;
    }
    a
}

const fn signed_from_magnitude(magnitude: u128, negative: bool) -> Option<i128> {
    if negative {
        if magnitude == (i128::MAX as u128) + 1 {
            Some(i128::MIN)
        } else if magnitude <= i128::MAX as u128 {
            Some(-(magnitude as i128))
        } else {
            None
        }
    } else if magnitude <= i128::MAX as u128 {
        Some(magnitude as i128)
    } else {
        None
    }
}

const fn reduce_unsigned(abs_num: u128, denominator: u128, negative: bool) -> Option<Rational> {
    if denominator == 0 {
        return None;
    }
    if abs_num == 0 {
        return Some(Rational::ZERO);
    }
    let common = gcd_u128(abs_num, denominator);
    let reduced_den = denominator / common;
    if reduced_den > i128::MAX as u128 {
        return None;
    }
    let reduced_abs_num = abs_num / common;
    let Some(reduced_num) = signed_from_magnitude(reduced_abs_num, negative) else {
        return None;
    };
    Some(Rational {
        numerator: reduced_num,
        denominator: reduced_den as i128,
    })
}

const fn reduce(numerator: i128, denominator: u128) -> Option<Rational> {
    reduce_unsigned(abs_u128(numerator), denominator, numerator < 0)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonicalizes_zero_and_sign() {
        assert_eq!(Rational::new(0, 7), Some(Rational::ZERO));
        assert_eq!(Rational::new(0, -9), Some(Rational::ZERO));
        assert_eq!(Rational::new(6, -9), Rational::from_word(-2, 3));
        assert_eq!(Rational::new(-6, -9), Rational::from_word(2, 3));
        assert_eq!(Rational::new(1, 0), None);
        assert_eq!(Rational::from_word(1, 0), None);
    }

    #[test]
    fn arithmetic_laws_on_small_grid() {
        let nums = [-5_i64, -2, -1, 0, 1, 2, 3, 5];
        let dens = [1_u64, 2, 3, 4, 6];
        for &n1 in &nums {
            for &d1 in &dens {
                let a = Rational::from_word(n1, d1).unwrap();
                assert_eq!(a.checked_add(Rational::ZERO), Some(a));
                assert_eq!(a.checked_mul(Rational::ONE), Some(a));
                assert_eq!(a.checked_sub(a), Some(Rational::ZERO));
                if !a.is_zero() {
                    let inv = a.checked_reciprocal().unwrap();
                    assert_eq!(a.checked_mul(inv), Some(Rational::ONE));
                }
                for &n2 in &nums {
                    for &d2 in &dens {
                        let b = Rational::from_word(n2, d2).unwrap();
                        let sum = a.checked_add(b).unwrap();
                        assert_eq!(sum, b.checked_add(a).unwrap());
                        assert_eq!(sum.checked_sub(b), Some(a));
                        let prod = a.checked_mul(b).unwrap();
                        assert_eq!(prod, b.checked_mul(a).unwrap());
                        if !b.is_zero() {
                            assert_eq!(prod.checked_div(b), Some(a));
                        }
                        let lhs = (n1 as i128) * (d2 as i128);
                        let rhs = (n2 as i128) * (d1 as i128);
                        assert_eq!(a.checked_cmp(b), Some(lhs.cmp(&rhs)));
                    }
                }
            }
        }
    }

    #[test]
    fn boundary_and_overflow_semantics() {
        let min_rat = Rational::new(i128::MIN, 1).unwrap();
        assert_eq!(min_rat.checked_neg(), None);
        assert_eq!(min_rat.checked_abs(), None);
        assert_eq!(min_rat.checked_reciprocal(), None);
        assert_eq!(min_rat.checked_sub(min_rat), None);
        assert_eq!(min_rat.checked_div(min_rat), None);
        assert_eq!(Rational::new(i128::MIN, -1), None);
        assert_eq!(Rational::new(1, i128::MIN), None);
        assert_eq!(Rational::new(i128::MIN, i128::MIN), Some(Rational::ONE));
        assert_eq!(
            Rational::new(2, i128::MIN),
            Rational::new(-1, 1_i128 << 126)
        );
        assert_eq!(
            Rational::new(i128::MIN, 2),
            Some(Rational::new(i128::MIN / 2, 1).unwrap())
        );

        let huge = Rational::new(i128::MAX, 1).unwrap();
        assert_eq!(huge.checked_add(Rational::ONE), None);
        assert_eq!(huge.checked_mul(Rational::from_int(2)), None);
        // Pre-cancellation allows multiplying large coprime-reduced fractions cleanly.
        let half_max = Rational::new(1, i128::MAX).unwrap();
        assert_eq!(huge.checked_mul(half_max), Some(Rational::ONE));
        assert_eq!(Rational::ZERO.checked_reciprocal(), None);
        assert_eq!(Rational::from_int(-3).positive_reciprocal(), None);
    }

    #[test]
    fn word_round_trip_bounds() {
        let r = Rational::from_word(i64::MIN, u64::MAX).unwrap();
        assert_eq!(r.to_word(), Some((i64::MIN, u64::MAX)));
        let too_large = Rational::new(i64::MAX as i128 + 1, 1).unwrap();
        assert_eq!(too_large.to_word(), None);
    }
}
