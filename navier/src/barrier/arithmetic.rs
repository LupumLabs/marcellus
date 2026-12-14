use num_bigint::BigInt;
use num_rational::BigRational as Rat;

use super::{Budget, CheckError};

const MAX_BITS: u64 = 4096;

pub(super) fn integer(value: i64) -> Rat {
    Rat::from_integer(BigInt::from(value))
}

pub(super) struct Arithmetic<'a>(pub &'a mut Budget);

impl Arithmetic<'_> {
    fn admit(value: Rat) -> Result<Rat, CheckError> {
        if value.numer().bits() > MAX_BITS || value.denom().bits() > MAX_BITS {
            Err(CheckError::Arithmetic)
        } else {
            Ok(value)
        }
    }

    pub fn add(&mut self, left: &Rat, right: &Rat) -> Result<Rat, CheckError> {
        self.0.operation()?;
        Self::admit(left + right)
    }

    pub fn sub(&mut self, left: &Rat, right: &Rat) -> Result<Rat, CheckError> {
        self.0.operation()?;
        Self::admit(left - right)
    }

    pub fn mul(&mut self, left: &Rat, right: &Rat) -> Result<Rat, CheckError> {
        self.0.operation()?;
        Self::admit(left * right)
    }

    pub fn div(&mut self, left: &Rat, right: &Rat) -> Result<Rat, CheckError> {
        self.0.operation()?;
        if right == &integer(0) {
            return Err(CheckError::Arithmetic);
        }
        Self::admit(left / right)
    }

    pub fn pow(&mut self, value: &Rat, exponent: usize) -> Result<Rat, CheckError> {
        let mut result = integer(1);
        for _ in 0..exponent {
            result = self.mul(&result, value)?;
        }
        Ok(result)
    }
}

#[derive(Debug, Clone)]
pub(super) struct Bounds {
    pub lo: Rat,
    pub hi: Rat,
}
