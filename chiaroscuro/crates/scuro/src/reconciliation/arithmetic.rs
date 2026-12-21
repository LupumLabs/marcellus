use num_bigint::BigInt;
use rust_decimal::Decimal;

use super::IndeterminateReconciliation;
use crate::{InferredDecimalAccuracy, ReportedFact, ReportedFactValue};

#[derive(Debug, Clone)]
pub(super) struct DecimalInterval {
    lower: ExactDecimal,
    upper: ExactDecimal,
}

impl DecimalInterval {
    pub(super) fn from_fact(fact: &ReportedFact) -> Result<Self, IndeterminateReconciliation> {
        let ReportedFactValue::Numeric { value, .. } = fact.value() else {
            return Err(IndeterminateReconciliation::NonNumericFact {
                fact: fact.id().clone(),
            });
        };
        let number = value.ok_or_else(|| IndeterminateReconciliation::NilFact {
            fact: fact.id().clone(),
        })?;
        let value = ExactDecimal::from_decimal(number.value());
        match number.inferred_decimals() {
            InferredDecimalAccuracy::Exact => Ok(Self {
                lower: value.clone(),
                upper: value,
            }),
            InferredDecimalAccuracy::Unknown => Err(IndeterminateReconciliation::UnknownAccuracy {
                fact: fact.id().clone(),
            }),
            InferredDecimalAccuracy::DecimalPlaces(places) => {
                let radius = accuracy_radius(places)
                    .ok_or(IndeterminateReconciliation::UnrepresentableArithmetic)?;
                let lower = value.subtract(&radius);
                let upper = value.add(&radius);
                Ok(Self { lower, upper })
            }
        }
    }

    pub(super) fn zero() -> Self {
        let zero = ExactDecimal::from_decimal(Decimal::ZERO);
        Self {
            lower: zero.clone(),
            upper: zero,
        }
    }

    pub(super) fn weighted(self, weight: Decimal) -> Self {
        let left = self.lower.multiply_decimal(weight);
        let right = self.upper.multiply_decimal(weight);
        if weight.is_sign_negative() {
            Self {
                lower: right,
                upper: left,
            }
        } else {
            Self {
                lower: left,
                upper: right,
            }
        }
    }

    pub(super) fn add(self, other: &Self) -> Self {
        Self {
            lower: self.lower.add(&other.lower),
            upper: self.upper.add(&other.upper),
        }
    }

    pub(super) fn overlaps(&self, other: &Self) -> bool {
        self.lower <= other.upper && other.lower <= self.upper
    }
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub(super) struct ExactDecimal {
    coefficient: BigInt,
    scale: u32,
}

impl ExactDecimal {
    pub(super) fn from_decimal(value: Decimal) -> Self {
        Self::new(BigInt::from(value.mantissa()), value.scale())
    }

    pub(super) fn new(mut coefficient: BigInt, mut scale: u32) -> Self {
        let ten = BigInt::from(10u8);
        while scale > 0 && &coefficient % &ten == BigInt::from(0u8) {
            coefficient /= &ten;
            scale -= 1;
        }
        Self { coefficient, scale }
    }

    pub(super) fn add(&self, other: &Self) -> Self {
        self.combine(other, false)
    }

    pub(super) fn subtract(&self, other: &Self) -> Self {
        self.combine(other, true)
    }

    fn combine(&self, other: &Self, subtract: bool) -> Self {
        let scale = self.scale.max(other.scale);
        let left = self.scaled_coefficient(scale);
        let right = other.scaled_coefficient(scale);
        let coefficient = if subtract { left - right } else { left + right };
        Self::new(coefficient, scale)
    }

    pub(super) fn multiply_decimal(&self, other: Decimal) -> Self {
        Self::new(
            &self.coefficient * BigInt::from(other.mantissa()),
            self.scale + other.scale(),
        )
    }

    fn scaled_coefficient(&self, scale: u32) -> BigInt {
        &self.coefficient * BigInt::from(10u8).pow(scale - self.scale)
    }
}

impl PartialOrd for ExactDecimal {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for ExactDecimal {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        let scale = self.scale.max(other.scale);
        self.scaled_coefficient(scale)
            .cmp(&other.scaled_coefficient(scale))
    }
}

pub(super) fn accuracy_radius(decimal_places: i64) -> Option<ExactDecimal> {
    const MAX_EXPONENT: i64 = 128;

    if !(-MAX_EXPONENT - 1..=MAX_EXPONENT - 1).contains(&decimal_places) {
        return None;
    }
    if decimal_places >= 0 {
        Some(ExactDecimal::new(
            BigInt::from(5u8),
            u32::try_from(decimal_places + 1).ok()?,
        ))
    } else {
        let exponent = u32::try_from(-decimal_places - 1).ok()?;
        Some(ExactDecimal::new(
            BigInt::from(5u8) * BigInt::from(10u8).pow(exponent),
            0,
        ))
    }
}
