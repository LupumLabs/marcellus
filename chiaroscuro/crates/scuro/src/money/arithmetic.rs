use std::cmp::Ordering;

use num_bigint::BigInt;
use rust_decimal::Decimal;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(super) enum ExactProductError {
    Overflow,
    Inexact,
}

pub(super) fn exact_product(left: Decimal, right: Decimal) -> Result<Decimal, ExactProductError> {
    let coefficient = BigInt::from(left.mantissa()) * BigInt::from(right.mantissa());
    let scale = left.scale() + right.scale();
    let Some(product) = left.checked_mul(right) else {
        return if exact_magnitude_overflows(&coefficient, scale) {
            Err(ExactProductError::Overflow)
        } else {
            Err(ExactProductError::Inexact)
        };
    };
    if decimal_equals_exact(product, &coefficient, scale) {
        Ok(product)
    } else {
        Err(ExactProductError::Inexact)
    }
}

pub(super) fn exact_magnitude_overflows(coefficient: &BigInt, scale: u32) -> bool {
    let maximum = BigInt::from(Decimal::MAX.mantissa()) * BigInt::from(10_u8).pow(scale);
    coefficient > &maximum || coefficient < &-maximum
}

fn decimal_equals_exact(value: Decimal, coefficient: &BigInt, scale: u32) -> bool {
    let value_coefficient = BigInt::from(value.mantissa());
    match value.scale().cmp(&scale) {
        Ordering::Less => {
            value_coefficient * BigInt::from(10_u8).pow(scale - value.scale()) == *coefficient
        }
        Ordering::Equal => value_coefficient == *coefficient,
        Ordering::Greater => {
            value_coefficient == coefficient * BigInt::from(10_u8).pow(value.scale() - scale)
        }
    }
}
