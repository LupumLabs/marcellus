use num_bigint::{BigInt, Sign};
use num_rational::BigRational as Q;

const BITS: usize = 160;

/// Outward bounds on the 2^-160 grid. Every arithmetic operation uses integers.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(super) struct Interval {
    lower: BigInt,
    upper: BigInt,
}

fn floor_div(numerator: BigInt, denominator: &BigInt) -> BigInt {
    if numerator.sign() == Sign::Minus {
        (numerator + 1_u8) / denominator - 1_u8
    } else {
        numerator / denominator
    }
}

fn ceil_div(numerator: BigInt, denominator: &BigInt) -> BigInt {
    -floor_div(-numerator, denominator)
}

fn round_up(value: BigInt) -> BigInt {
    -((-value) >> BITS)
}

fn rational(integer: BigInt) -> Q {
    Q::new(integer, BigInt::from(1) << BITS)
}

impl Interval {
    pub(super) fn exact(value: &Q) -> Self {
        Self::bounds(value, value)
    }

    pub(super) fn bounds(lower: &Q, upper: &Q) -> Self {
        debug_assert!(lower <= upper);
        Self {
            lower: floor_div(lower.numer() << BITS, lower.denom()),
            upper: ceil_div(upper.numer() << BITS, upper.denom()),
        }
    }

    pub(super) fn integer(value: i64) -> Self {
        let endpoint = BigInt::from(value) << BITS;
        Self {
            lower: endpoint.clone(),
            upper: endpoint,
        }
    }

    pub(super) fn embed([a, b]: &[Q; 2], root_two: &Self) -> Self {
        Self::exact(a).add(&Self::exact(b).multiply(root_two))
    }

    pub(super) fn lower(&self) -> Q {
        rational(self.lower.clone())
    }

    pub(super) fn upper(&self) -> Q {
        rational(self.upper.clone())
    }

    pub(super) fn midpoint(&self) -> Q {
        rational(&self.lower + &self.upper) / BigInt::from(2)
    }

    pub(super) fn is_zero(&self) -> bool {
        self.lower == BigInt::ZERO && self.upper == BigInt::ZERO
    }

    pub(super) fn strictly_positive(&self) -> bool {
        self.lower.sign() == Sign::Plus
    }

    pub(super) fn add(&self, rhs: &Self) -> Self {
        Self {
            lower: &self.lower + &rhs.lower,
            upper: &self.upper + &rhs.upper,
        }
    }

    pub(super) fn subtract(&self, rhs: &Self) -> Self {
        Self {
            lower: &self.lower - &rhs.upper,
            upper: &self.upper - &rhs.lower,
        }
    }

    pub(super) fn multiply(&self, rhs: &Self) -> Self {
        if self.is_zero() || rhs.is_zero() {
            return Self::default();
        }
        let endpoints = [
            &self.lower * &rhs.lower,
            &self.lower * &rhs.upper,
            &self.upper * &rhs.lower,
            &self.upper * &rhs.upper,
        ];
        Self {
            lower: endpoints.iter().min().unwrap() >> BITS,
            upper: round_up(endpoints.into_iter().max().unwrap()),
        }
    }

    pub(super) fn divide_positive(&self, rhs: &Self) -> Self {
        assert!(rhs.strictly_positive());
        if self.is_zero() {
            return Self::default();
        }
        let lower_denominator = if self.lower.sign() == Sign::Minus {
            &rhs.lower
        } else {
            &rhs.upper
        };
        let upper_denominator = if self.upper.sign() == Sign::Minus {
            &rhs.upper
        } else {
            &rhs.lower
        };
        Self {
            lower: floor_div(&self.lower << BITS, lower_denominator),
            upper: ceil_div(&self.upper << BITS, upper_denominator),
        }
    }

    pub(super) fn square(&self) -> Self {
        let lower = &self.lower * &self.lower;
        let upper = &self.upper * &self.upper;
        if self.lower.sign() == self.upper.sign() {
            Self {
                lower: lower.clone().min(upper.clone()) >> BITS,
                upper: round_up(lower.max(upper)),
            }
        } else {
            Self {
                lower: BigInt::ZERO,
                upper: round_up(lower.max(upper)),
            }
        }
    }

    /// The caller supplies a structurally nonnegative quantity.
    pub(super) fn sqrt_nonnegative(&self) -> Self {
        assert!(self.upper.sign() != Sign::Minus);
        let lower = (self.lower.clone().max(BigInt::ZERO) << BITS).sqrt();
        let upper_value = &self.upper << BITS;
        let floor = upper_value.sqrt();
        let upper = if &floor * &floor == upper_value {
            floor
        } else {
            floor + 1_u8
        };
        Self { lower, upper }
    }

    pub(super) fn widen_nonnegative(&self, radius: &Q) -> Self {
        let radius = Self::exact(radius);
        Self {
            lower: (&self.lower - &radius.upper).max(BigInt::ZERO),
            upper: &self.upper + &radius.upper,
        }
    }
}

pub(super) fn dot(a: &[Interval], b: &[Interval]) -> Interval {
    debug_assert_eq!(a.len(), b.len());
    a.iter()
        .zip(b)
        .filter(|(a, b)| !a.is_zero() && !b.is_zero())
        .fold(Interval::default(), |sum, (a, b)| sum.add(&a.multiply(b)))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn signed_rounding_and_division_enclose() {
        let q = |n: i64, d: i64| Q::new(n.into(), d.into());
        for (n, d) in [(-100, 3), (-1, 1), (-2, 11), (1, 8), (4, 7)] {
            let value = q(n, d);
            let exact = Interval::exact(&value);
            assert!(exact.lower() <= value && value <= exact.upper());
            for rhs in [q(1, 3), q(7, 4), q(891, 24)] {
                let quotient = &value / &rhs;
                let bound = exact.divide_positive(&Interval::exact(&rhs));
                assert!(bound.lower() <= quotient && quotient <= bound.upper());
                let product = &value * &rhs;
                let bound = exact.multiply(&Interval::exact(&rhs));
                assert!(bound.lower() <= product && product <= bound.upper());
            }
        }
        let zero_straddling = Interval::bounds(&q(-2, 7), &q(3, 11));
        assert_eq!(zero_straddling.square().lower(), Q::ZERO);
        let radical = Interval::integer(2).sqrt_nonnegative();
        assert!(radical.lower().pow(2) < Q::from_integer(2.into()));
        assert!(radical.upper().pow(2) > Q::from_integer(2.into()));
    }
}
