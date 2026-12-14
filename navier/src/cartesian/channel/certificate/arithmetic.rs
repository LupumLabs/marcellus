use std::cmp::Ordering;

use num_bigint::BigInt;
use num_rational::BigRational as Q;

use super::{ChannelCheckBudget, ChannelCheckError};

pub(super) fn integer(value: usize) -> Q {
    Q::from_integer(BigInt::from(value))
}

/// Each admitted operation has bounded operands and conservative bounds on
/// its unreduced intermediates. Refusal precedes integer multiplication.
pub(super) struct Arithmetic<'a> {
    pub budget: &'a mut ChannelCheckBudget,
    pub bits: u64,
}

impl Arithmetic<'_> {
    fn admit_bits(&self, bits: u64) -> Result<(), ChannelCheckError> {
        if bits > self.bits {
            Err(ChannelCheckError::IntegerLimit)
        } else {
            Ok(())
        }
    }

    fn product_bits(&self, a: u64, b: u64) -> Result<(), ChannelCheckError> {
        self.admit_bits(a.checked_add(b).ok_or(ChannelCheckError::IntegerLimit)?)
    }

    pub fn word(&mut self, word: f64) -> Result<Q, ChannelCheckError> {
        self.budget.charge()?;
        let value = crate::binary64::Finite::from_bits(word.to_bits())
            .ok_or(ChannelCheckError::Nonfinite)?;
        let (mut significand, shift) = value.magnitude().parts();
        if significand == 0 {
            return Ok(integer(0));
        }
        let trailing = significand.trailing_zeros();
        significand >>= trailing;
        let exponent = shift as i32 - 1074 + trailing as i32;
        self.admit_bits(u64::from(64 - significand.leading_zeros()) + exponent.max(0) as u64)?;
        self.admit_bits(1 + (-exponent).max(0) as u64)?;
        let mut numerator = BigInt::from(significand) << exponent.max(0) as usize;
        if value.is_negative() {
            numerator = -numerator;
        }
        Ok(Q::new(
            numerator,
            BigInt::from(1) << (-exponent).max(0) as usize,
        ))
    }

    fn sum_bounds(&self, a: &Q, b: &Q) -> Result<(), ChannelCheckError> {
        let left = a.numer().bits().checked_add(b.denom().bits());
        let right = b.numer().bits().checked_add(a.denom().bits());
        let width = left
            .zip(right)
            .and_then(|(x, y)| x.max(y).checked_add(1))
            .ok_or(ChannelCheckError::IntegerLimit)?;
        self.admit_bits(width)?;
        self.product_bits(a.denom().bits(), b.denom().bits())
    }

    pub fn add(&mut self, a: &Q, b: &Q) -> Result<Q, ChannelCheckError> {
        self.budget.charge()?;
        self.sum_bounds(a, b)?;
        Ok(a + b)
    }

    pub fn sub(&mut self, a: &Q, b: &Q) -> Result<Q, ChannelCheckError> {
        self.budget.charge()?;
        self.sum_bounds(a, b)?;
        Ok(a - b)
    }

    pub fn mul(&mut self, a: &Q, b: &Q) -> Result<Q, ChannelCheckError> {
        self.budget.charge()?;
        self.product_bits(a.numer().bits(), b.numer().bits())?;
        self.product_bits(a.denom().bits(), b.denom().bits())?;
        Ok(a * b)
    }

    pub fn div(&mut self, a: &Q, b: &Q) -> Result<Q, ChannelCheckError> {
        self.budget.charge()?;
        if b.numer() == &BigInt::from(0) {
            return Err(ChannelCheckError::Arithmetic);
        }
        self.product_bits(a.numer().bits(), b.denom().bits())?;
        self.product_bits(a.denom().bits(), b.numer().bits())?;
        Ok(a / b)
    }

    pub fn cmp(&mut self, a: &Q, b: &Q) -> Result<Ordering, ChannelCheckError> {
        self.budget.charge()?;
        self.product_bits(a.numer().bits(), b.denom().bits())?;
        self.product_bits(b.numer().bits(), a.denom().bits())?;
        Ok((a.numer() * b.denom()).cmp(&(b.numer() * a.denom())))
    }

    pub fn sum(&mut self, values: &[Q]) -> Result<Q, ChannelCheckError> {
        values
            .iter()
            .try_fold(integer(0), |acc, value| self.add(&acc, value))
    }

    pub fn dot(&mut self, x: &[Q], y: &[Q]) -> Result<Q, ChannelCheckError> {
        let mut sum = integer(0);
        for (x, y) in x.iter().zip(y) {
            let product = self.mul(x, y)?;
            sum = self.add(&sum, &product)?;
        }
        Ok(sum)
    }

    pub fn words(&mut self, words: &[f64]) -> Result<Vec<Q>, ChannelCheckError> {
        let mut result = scratch(words.len())?;
        for &word in words {
            result.push(self.word(word)?);
        }
        Ok(result)
    }
}

pub(super) fn scratch<T>(len: usize) -> Result<Vec<T>, ChannelCheckError> {
    let mut result = Vec::new();
    result
        .try_reserve_exact(len)
        .map_err(|_| ChannelCheckError::Allocation)?;
    Ok(result)
}
