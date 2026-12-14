use num_bigint::BigInt;
use num_rational::BigRational as Rat;

use super::{Budget, CheckError};

const MAX_BITS: u64 = 4096;

pub(super) fn integer(value: i64) -> Rat {
    Rat::from_integer(BigInt::from(value))
}

pub(super) struct Arithmetic<'a>(pub &'a mut Budget);

impl Arithmetic<'_> {
    fn debit(&mut self) -> Result<(), CheckError> {
        if self.0.remaining == 0 {
            return Err(CheckError::Operations);
        }
        self.0.remaining -= 1;
        Ok(())
    }

    fn admit(value: Rat) -> Result<Rat, CheckError> {
        if value.numer().bits() > MAX_BITS || value.denom().bits() > MAX_BITS {
            return Err(CheckError::Arithmetic);
        }
        Ok(value)
    }

    pub fn add(&mut self, left: &Rat, right: &Rat) -> Result<Rat, CheckError> {
        self.debit()?;
        Self::admit(left + right)
    }

    pub fn sub(&mut self, left: &Rat, right: &Rat) -> Result<Rat, CheckError> {
        self.debit()?;
        Self::admit(left - right)
    }

    pub fn mul(&mut self, left: &Rat, right: &Rat) -> Result<Rat, CheckError> {
        self.debit()?;
        Self::admit(left * right)
    }

    pub fn div(&mut self, left: &Rat, right: &Rat) -> Result<Rat, CheckError> {
        self.debit()?;
        if right == &integer(0) {
            return Err(CheckError::Arithmetic);
        }
        Self::admit(left / right)
    }
}
