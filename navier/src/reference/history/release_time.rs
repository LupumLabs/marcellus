//! Origin-relative release-time assumptions and their fixed-storage amount charge.

use super::{
    AmountRadius, ElapsedTime, HistoryError, HistoryQuantity, checked_sum, decoded, place,
};
use crate::{
    binary64::Nonnegative,
    reference::{
        Register,
        duration::{Duration, DurationError},
    },
};
use std::cmp::Ordering;

#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum ReleaseTimeWindowError {
    #[error("invalid lower release duration: {0:?}")]
    Lower(DurationError),
    #[error("invalid upper release duration: {0:?}")]
    Upper(DurationError),
    #[error("release-time window endpoints are reversed")]
    Reversed,
}

/// A declared closed interval of seconds since the episode origin.
///
/// Admission validates its words and ordering. It does not establish that a
/// physical or autonomous event lies inside it. Both signed zeros denote zero.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ReleaseTimeWindow {
    lower: Duration,
    upper: Duration,
}

impl ReleaseTimeWindow {
    pub fn from_bits(lower_bits: u64, upper_bits: u64) -> Result<Self, ReleaseTimeWindowError> {
        let lower = match Duration::from_bits(lower_bits) {
            Ok(value) => value,
            Err(error) => return Err(ReleaseTimeWindowError::Lower(error)),
        };
        let upper = match Duration::from_bits(upper_bits) {
            Ok(value) => value,
            Err(error) => return Err(ReleaseTimeWindowError::Upper(error)),
        };
        // Admitted nonnegative finite words are ordered by their sign-cleared bits.
        if (lower_bits & 0x7fff_ffff_ffff_ffff) > (upper_bits & 0x7fff_ffff_ffff_ffff) {
            return Err(ReleaseTimeWindowError::Reversed);
        }
        Ok(Self { lower, upper })
    }

    pub fn lower(self) -> Duration {
        self.lower
    }

    pub fn upper(self) -> Duration {
        self.upper
    }

    pub(crate) fn bounds(self) -> Result<(ElapsedTime, ElapsedTime), HistoryError> {
        Ok((
            ElapsedTime::ZERO.after_delay(self.lower)?,
            ElapsedTime::ZERO.after_delay(self.upper)?,
        ))
    }
}

pub(crate) fn maximum_displacement(
    lower: &ElapsedTime,
    nominal: &ElapsedTime,
    upper: &ElapsedTime,
) -> Option<Register<34>> {
    if matches!(nominal.0.compare(&lower.0), Ordering::Less)
        || matches!(nominal.0.compare(&upper.0), Ordering::Greater)
    {
        return None;
    }
    let mut left = nominal.0.clone();
    left.subtract(&lower.0);
    let mut right = upper.0.clone();
    right.subtract(&nominal.0);
    if matches!(left.compare(&right), Ordering::Greater) {
        Some(left)
    } else {
        Some(right)
    }
}

pub(crate) fn at_or_after(time: &ElapsedTime, cut: &ElapsedTime) -> bool {
    !matches!(time.0.compare(&cut.0), Ordering::Less)
}

fn rate_charge(
    stock: Nonnegative,
    rate: Nonnegative,
    displacement: &Register<34>,
) -> Result<Register<132>, HistoryError> {
    let quantity = HistoryQuantity::FieldAmount;
    let (stock, stock_shift) = stock.parts();
    let (rate, rate_shift) = rate.parts();
    let expanded = place::<34, 36>(displacement, 0, quantity)?;
    let (with_stock, high) = expanded.mul_word(stock);
    if high != 0 {
        return Err(HistoryError::Capacity { quantity });
    }
    let (product, high) = with_stock.mul_word(rate);
    if high != 0 {
        return Err(HistoryError::Capacity { quantity });
    }
    // 2 * rate * stock * displacement, from 2^-3222 onto 2^-4297.
    place(&product, stock_shift + rate_shift + 1076, quantity)
}

impl AmountRadius {
    pub(crate) fn release_timing(
        stock: Nonnegative,
        rates: [Nonnegative; 2],
        displacement: &Register<34>,
    ) -> Result<Self, HistoryError> {
        let quantity = HistoryQuantity::FieldAmount;
        let right = rate_charge(stock, rates[0], displacement)?;
        let left = rate_charge(stock, rates[1], displacement)?;
        let charge = checked_sum(&right, &left, quantity)?;
        let cap = place::<33, 132>(&decoded::<33>(stock, quantity)?, 3224, quantity)?;
        Ok(Self(if matches!(charge.compare(&cap), Ordering::Greater) {
            cap
        } else {
            charge
        }))
    }
}

#[cfg(test)]
mod tests;
