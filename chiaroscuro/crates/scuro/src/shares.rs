use rust_decimal::Decimal;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use crate::UnitExpr;

/// An exact non-negative quantity measured in shares.
///
/// This numeric value does not identify an issuer, share class, security, or
/// corporate-action adjustment basis. Those belong to the containing domain
/// coordinate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
#[serde(transparent)]
pub struct ShareQuantity(#[serde(with = "rust_decimal::serde::str")] Decimal);

impl ShareQuantity {
    /// Construct a share quantity at or above zero.
    ///
    /// # Errors
    /// Returns [`InvalidShareQuantity`] when `amount` is negative.
    pub fn new(amount: Decimal) -> Result<Self, InvalidShareQuantity> {
        if amount < Decimal::ZERO {
            Err(InvalidShareQuantity)
        } else {
            Ok(Self(amount))
        }
    }

    #[must_use]
    pub const fn zero() -> Self {
        Self(Decimal::ZERO)
    }

    #[must_use]
    pub const fn amount(self) -> Decimal {
        self.0
    }

    #[must_use]
    pub fn unit() -> UnitExpr {
        UnitExpr::shares()
    }

    /// Add two share quantities exactly.
    ///
    /// # Errors
    /// Returns [`ShareQuantityArithmeticError::Overflow`] when the exact sum
    /// exceeds `Decimal`'s range, or [`ShareQuantityArithmeticError::Inexact`]
    /// when it would require rounding.
    pub fn checked_add(self, rhs: Self) -> Result<Self, ShareQuantityArithmeticError> {
        let sum = self
            .0
            .checked_add(rhs.0)
            .ok_or(ShareQuantityArithmeticError::Overflow)?;
        if exact_sum_reconciles(self.0, rhs.0, sum) {
            Ok(Self(sum))
        } else {
            Err(ShareQuantityArithmeticError::Inexact)
        }
    }

    /// Subtract one share quantity exactly without crossing zero.
    ///
    /// # Errors
    /// Returns [`ShareQuantityArithmeticError::Negative`] when `rhs` exceeds
    /// `self`. Other failures have the same meaning as [`Self::checked_add`].
    pub fn checked_sub(self, rhs: Self) -> Result<Self, ShareQuantityArithmeticError> {
        let difference = self
            .0
            .checked_sub(rhs.0)
            .ok_or(ShareQuantityArithmeticError::Overflow)?;
        if !exact_difference_reconciles(self.0, rhs.0, difference) {
            return Err(ShareQuantityArithmeticError::Inexact);
        }
        Self::new(difference).map_err(|_| ShareQuantityArithmeticError::Negative)
    }
}

impl<'de> Deserialize<'de> for ShareQuantity {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let amount = DecimalString::deserialize(deserializer)?.0;
        Self::new(amount).map_err(D::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(transparent)]
struct DecimalString(#[serde(with = "rust_decimal::serde::str")] Decimal);

fn exact_sum_reconciles(left: Decimal, right: Decimal, sum: Decimal) -> bool {
    matches!(sum.checked_sub(right), Some(value) if value == left)
        && matches!(sum.checked_sub(left), Some(value) if value == right)
}

fn exact_difference_reconciles(left: Decimal, right: Decimal, difference: Decimal) -> bool {
    matches!(difference.checked_add(right), Some(value) if value == left)
        && matches!(left.checked_sub(difference), Some(value) if value == right)
}

/// A share quantity was negative.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("share quantity cannot be negative")]
pub struct InvalidShareQuantity;

/// Why exact non-negative share arithmetic failed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum ShareQuantityArithmeticError {
    #[error("share quantity arithmetic overflow")]
    Overflow,
    #[error("share quantity arithmetic requires rounding")]
    Inexact,
    #[error("share quantity arithmetic would produce a negative value")]
    Negative,
}

/// Shares outstanding at an economic instant.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct OutstandingShares(ShareQuantity);

impl OutstandingShares {
    #[must_use]
    pub const fn new(quantity: ShareQuantity) -> Self {
        Self(quantity)
    }

    #[must_use]
    pub const fn quantity(self) -> ShareQuantity {
        self.0
    }
}

/// Basic weighted-average shares over an economic duration.
///
/// ```compile_fail
/// use scuro::{BasicWeightedAverageShares, OutstandingShares, ShareQuantity};
///
/// fn eps_denominator(_: BasicWeightedAverageShares) {}
/// let ending = OutstandingShares::new(ShareQuantity::zero());
/// eps_denominator(ending);
/// ```
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct BasicWeightedAverageShares(ShareQuantity);

impl BasicWeightedAverageShares {
    #[must_use]
    pub const fn new(quantity: ShareQuantity) -> Self {
        Self(quantity)
    }

    #[must_use]
    pub const fn quantity(self) -> ShareQuantity {
        self.0
    }
}

/// Diluted weighted-average shares over an economic duration.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(transparent)]
pub struct DilutedWeightedAverageShares(ShareQuantity);

impl DilutedWeightedAverageShares {
    #[must_use]
    pub const fn new(quantity: ShareQuantity) -> Self {
        Self(quantity)
    }

    #[must_use]
    pub const fn quantity(self) -> ShareQuantity {
        self.0
    }
}

#[cfg(test)]
mod tests {
    use proptest::prelude::*;

    use super::*;

    fn shares(amount: i64) -> ShareQuantity {
        ShareQuantity::new(Decimal::from(amount)).unwrap()
    }

    #[test]
    fn construction_and_deserialization_enforce_the_share_floor() {
        assert_eq!(
            ShareQuantity::new(Decimal::NEGATIVE_ONE),
            Err(InvalidShareQuantity)
        );
        assert_eq!(ShareQuantity::zero().amount(), Decimal::ZERO);
        assert!(ShareQuantity::unit().is_shares());

        let quantity = shares(125);
        let json = serde_json::to_string(&quantity).unwrap();
        assert_eq!(json, "\"125\"");
        assert_eq!(
            serde_json::from_str::<ShareQuantity>(&json).unwrap(),
            quantity
        );
        assert!(serde_json::from_str::<ShareQuantity>("\"-1\"").is_err());
    }

    #[test]
    fn semantic_share_roles_remain_distinct_and_transparent() {
        let quantity = shares(100);
        let outstanding = OutstandingShares::new(quantity);
        let basic = BasicWeightedAverageShares::new(quantity);
        let diluted = DilutedWeightedAverageShares::new(quantity);

        assert_eq!(outstanding.quantity(), quantity);
        assert_eq!(basic.quantity(), quantity);
        assert_eq!(diluted.quantity(), quantity);
        assert_eq!(serde_json::to_string(&outstanding).unwrap(), "\"100\"");
        assert_eq!(serde_json::to_string(&basic).unwrap(), "\"100\"");
        assert_eq!(serde_json::to_string(&diluted).unwrap(), "\"100\"");
    }

    #[test]
    fn arithmetic_rejects_negative_overflow_and_rounding() {
        assert_eq!(
            shares(1).checked_sub(shares(2)),
            Err(ShareQuantityArithmeticError::Negative)
        );
        let maximum = ShareQuantity::new(Decimal::MAX).unwrap();
        assert_eq!(
            maximum.checked_add(maximum),
            Err(ShareQuantityArithmeticError::Overflow)
        );
        let coarse =
            ShareQuantity::new(Decimal::from_str_exact("108053.27500000000000000000000").unwrap())
                .unwrap();
        let fine =
            ShareQuantity::new(Decimal::from_str_exact("0.000000000000000000000001").unwrap())
                .unwrap();
        assert_eq!(
            coarse.checked_add(fine),
            Err(ShareQuantityArithmeticError::Inexact)
        );
        assert_eq!(
            coarse.checked_sub(fine),
            Err(ShareQuantityArithmeticError::Inexact)
        );
    }

    #[test]
    fn zero_is_exact_across_scales_at_the_magnitude_limit() {
        let maximum = ShareQuantity::new(Decimal::MAX).unwrap();
        for scale in 0..=6 {
            let zero = ShareQuantity::new(Decimal::new(0, scale)).unwrap();
            assert_eq!(maximum.checked_add(zero), Ok(maximum));
            assert_eq!(zero.checked_add(maximum), Ok(maximum));
            assert_eq!(maximum.checked_sub(zero), Ok(maximum));
        }
    }

    proptest! {
        #[test]
        fn bounded_share_arithmetic_is_exact_and_reconciles(
            left in 0i64..=i64::MAX,
            right in 0i64..=i64::MAX,
        ) {
            let left = shares(left);
            let right = shares(right);
            let sum = left.checked_add(right).unwrap();
            prop_assert_eq!(sum.checked_sub(right).unwrap(), left);
            prop_assert_eq!(sum.checked_sub(left).unwrap(), right);
        }

        #[test]
        fn share_quantity_json_round_trips(
            amount in 0i64..=i64::MAX,
            scale in 0u32..=8,
        ) {
            let quantity = ShareQuantity::new(Decimal::new(amount, scale)).unwrap();
            let json = serde_json::to_string(&quantity).unwrap();
            prop_assert_eq!(serde_json::from_str::<ShareQuantity>(&json).unwrap(), quantity);
        }
    }
}
