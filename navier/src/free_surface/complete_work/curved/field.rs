//! Quotient-rule arithmetic specialized to the fixed depth-independent J.

use super::{Check, Natural, Refusal, Work, WorkLimit, polynomial::Polynomial};

const MAX_JACOBIAN_POWER: u8 = 8;

#[derive(Clone, Debug)]
pub(super) struct RationalField {
    pub(super) numerator: Polynomial,
    pub(super) power: u8,
}

impl RationalField {
    pub(super) fn polynomial(numerator: Polynomial) -> Self {
        Self {
            numerator,
            power: 0,
        }
    }

    pub(super) fn zero() -> Self {
        Self::polynomial(Polynomial::zero())
    }
    pub(super) fn one() -> Self {
        Self::polynomial(Polynomial::word(1))
    }

    pub(super) fn negate(&self) -> Self {
        Self {
            numerator: self.numerator.negate(),
            power: self.power,
        }
    }

    pub(super) fn scale_word(&self, value: u64) -> Check<Self> {
        Ok(Self {
            numerator: self.numerator.scale_word(value)?,
            power: self.power,
        })
    }

    pub(super) fn half(&self) -> Check<Self> {
        Ok(Self {
            numerator: self.numerator.divided_by_two()?,
            power: self.power,
        })
    }

    pub(super) fn at_depth(&self, top: bool) -> Check<Self> {
        Ok(Self {
            numerator: self.numerator.at_depth(top)?,
            power: self.power,
        })
    }

    pub(super) fn at_time_zero(&self) -> Check<Self> {
        // The only denominator is the fixed J=1+t*cos(x)*cos(y)/100; J(0)=1.
        Ok(Self {
            numerator: self.numerator.at_time_zero()?,
            power: 0,
        })
    }

    pub(super) fn primitive_to_top(&self) -> Check<Self> {
        Ok(Self {
            numerator: self.numerator.primitive_to_top()?,
            power: self.power,
        })
    }
}

pub(super) struct Kernel {
    pub(super) denominator: Natural,
    jacobian: Polynomial,
    pub(super) work: Work,
}

impl Kernel {
    pub(super) fn new(denominator: Natural, jacobian: Polynomial, limit: WorkLimit) -> Self {
        Self {
            denominator,
            jacobian,
            work: Work {
                limit: limit.coefficient_pairs,
                used: 0,
            },
        }
    }

    fn multiply_polynomials(&mut self, left: &Polynomial, right: &Polynomial) -> Check<Polynomial> {
        // Both lengths are at most MAX_TERMS, so the product fits u64.
        self.work
            .charge((left.terms.len() as u64) * (right.terms.len() as u64))?;
        left.times(right)
    }

    fn lift(&mut self, field: &RationalField, power: u8) -> Check<Polynomial> {
        let mut result = Ok(field.numerator.clone());
        let mut current = field.power;
        while current < power {
            result = match result {
                Ok(out) => {
                    let jacobian = self.jacobian.clone();
                    self.multiply_polynomials(&out, &jacobian)
                }
                Err(error) => Err(error),
            };
            current += 1;
        }
        result
    }

    pub(super) fn add(
        &mut self,
        left: &RationalField,
        right: &RationalField,
    ) -> Check<RationalField> {
        let power = if left.power < right.power {
            right.power
        } else {
            left.power
        };
        let first = self.lift(left, power)?;
        let second = self.lift(right, power)?;
        Ok(RationalField {
            numerator: first.add(&second, &self.denominator)?,
            power,
        })
    }

    pub(super) fn subtract(
        &mut self,
        left: &RationalField,
        right: &RationalField,
    ) -> Check<RationalField> {
        self.add(left, &right.negate())
    }

    pub(super) fn multiply(
        &mut self,
        left: &RationalField,
        right: &RationalField,
    ) -> Check<RationalField> {
        let power = left.power + right.power;
        if power > MAX_JACOBIAN_POWER {
            return Err(Refusal::PolynomialBandwidth);
        }
        Ok(RationalField {
            numerator: self.multiply_polynomials(&left.numerator, &right.numerator)?,
            power,
        })
    }

    pub(super) fn inverse_jacobian(&self) -> RationalField {
        RationalField {
            numerator: Polynomial::word(1),
            power: 1,
        }
    }

    /// Exact reference derivative before any reciprocal expansion.
    pub(super) fn partial(&mut self, field: &RationalField, axis: usize) -> Check<RationalField> {
        let derivative = field.numerator.partial(axis)?;
        let jacobian_derivative = self.jacobian.partial(axis)?;
        if field.power == 0 || jacobian_derivative.terms.is_empty() {
            return Ok(RationalField {
                numerator: derivative,
                power: field.power,
            });
        }
        if field.power == MAX_JACOBIAN_POWER {
            return Err(Refusal::PolynomialBandwidth);
        }
        let jacobian = self.jacobian.clone();
        let first = self.multiply_polynomials(&derivative, &jacobian)?;
        let second = self
            .multiply_polynomials(&field.numerator, &jacobian_derivative)?
            .scale_word(u64::from(field.power))?;
        Ok(RationalField {
            numerator: first.add(&second.negate(), &self.denominator)?,
            power: field.power + 1,
        })
    }

    /// factor is r*eta_x/J or r*eta_y/J; depth factor is 1/J.
    pub(super) fn physical_partial(
        &mut self,
        field: &RationalField,
        axis: usize,
        factors: &[RationalField; 3],
    ) -> Check<RationalField> {
        let vertical = self.partial(field, 2)?;
        let correction = self.multiply(&factors[axis], &vertical)?;
        if axis == 2 {
            return Ok(correction);
        }
        let horizontal = self.partial(field, axis)?;
        self.subtract(&horizontal, &correction)
    }

    pub(super) fn laplacian(
        &mut self,
        field: &RationalField,
        factors: &[RationalField; 3],
    ) -> Check<RationalField> {
        let x = self.physical_partial(field, 0, factors)?;
        let xx = self.physical_partial(&x, 0, factors)?;
        let y = self.physical_partial(field, 1, factors)?;
        let yy = self.physical_partial(&y, 1, factors)?;
        let z = self.physical_partial(field, 2, factors)?;
        let zz = self.physical_partial(&z, 2, factors)?;
        let horizontal = self.add(&xx, &yy)?;
        self.add(&horizontal, &zz)
    }

    pub(super) fn dot(
        &mut self,
        left: &[RationalField; 3],
        right: &[RationalField; 3],
    ) -> Check<RationalField> {
        let first = self.multiply(&left[0], &right[0])?;
        let second = self.multiply(&left[1], &right[1])?;
        let third = self.multiply(&left[2], &right[2])?;
        let horizontal = self.add(&first, &second)?;
        self.add(&horizontal, &third)
    }

    pub(super) fn require_equal(
        &mut self,
        left: &RationalField,
        right: &RationalField,
        identity: super::Identity,
    ) -> Check<()> {
        let difference = self.subtract(left, right)?;
        if difference.numerator.terms.is_empty() {
            Ok(())
        } else {
            Err(Refusal::Identity(identity))
        }
    }
}
