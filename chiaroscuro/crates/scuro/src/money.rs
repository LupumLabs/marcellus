use std::cmp::Ordering;

use num_bigint::BigInt;
use num_traits::ToPrimitive;
use rust_decimal::Decimal;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use self::arithmetic::{ExactProductError, exact_magnitude_overflows, exact_product};
use crate::Currency;

mod arithmetic;

/// A monetary amount tagged with its currency.
///
/// The amount is a fixed-precision base-10 [`Decimal`] (up to 28 significant
/// digits), so line items reconcile without the drift a binary float
/// accumulates. The currency travels with the amount and is checked at every
/// combining operation: amounts in different currencies cannot be silently
/// added or ordered, because there is no cross-currency `Add` or `Ord` and the
/// fallible operations return a [`CurrencyMismatch`].
///
/// Arithmetic is exact or it fails. Addition and subtraction return
/// [`MoneyError`]; scalar multiplication returns [`MoneyProductError`]. Both
/// distinguish magnitude overflow from a result that would require rounding.
///
/// `Money` is signed but imposes no accounting presentation polarity. A
/// reported sign remains source data; any convention that makes liabilities or
/// expenses negative belongs to a versioned analytical view. `Money` carries
/// no minor-unit scale of its own; each `Decimal` tracks its own precision.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct Money {
    #[serde(with = "rust_decimal::serde::str")]
    amount: Decimal,
    currency: Currency,
}

/// A monetary amount proved to be non-negative.
///
/// Deserialization repeats the sign check; the inner [`Money`] is never
/// exposed by mutable reference.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
#[serde(transparent)]
pub struct NonNegativeMoney(Money);

impl NonNegativeMoney {
    /// Construct a monetary amount at or above zero.
    ///
    /// # Errors
    /// Returns [`InvalidNonNegativeMoney`] when `amount` is negative.
    pub fn new(amount: Decimal, currency: Currency) -> Result<Self, InvalidNonNegativeMoney> {
        Self::try_from(Money::new(amount, currency))
    }

    #[must_use]
    pub const fn zero(currency: Currency) -> Self {
        Self(Money::zero(currency))
    }

    #[must_use]
    pub const fn money(self) -> Money {
        self.0
    }

    #[must_use]
    pub const fn amount(self) -> Decimal {
        self.0.amount()
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.0.currency()
    }
}

impl TryFrom<Money> for NonNegativeMoney {
    type Error = InvalidNonNegativeMoney;

    fn try_from(value: Money) -> Result<Self, Self::Error> {
        if value.amount() < Decimal::ZERO {
            Err(InvalidNonNegativeMoney {
                currency: value.currency(),
            })
        } else {
            Ok(Self(value))
        }
    }
}

impl From<NonNegativeMoney> for Money {
    fn from(value: NonNegativeMoney) -> Self {
        value.money()
    }
}

impl<'de> Deserialize<'de> for NonNegativeMoney {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        Self::try_from(Money::deserialize(deserializer)?).map_err(D::Error::custom)
    }
}

/// A monetary amount was negative where the domain requires a stock floor.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("monetary amount cannot be negative in {currency}")]
pub struct InvalidNonNegativeMoney {
    currency: Currency,
}

impl InvalidNonNegativeMoney {
    #[must_use]
    pub const fn currency(self) -> Currency {
        self.currency
    }
}

impl Money {
    #[must_use]
    pub const fn new(amount: Decimal, currency: Currency) -> Self {
        Self { amount, currency }
    }

    /// Zero in `currency`. Still currency-tagged: zero USD and zero EUR are
    /// distinct and do not combine.
    #[must_use]
    pub const fn zero(currency: Currency) -> Self {
        Self {
            amount: Decimal::ZERO,
            currency,
        }
    }

    #[must_use]
    pub const fn amount(self) -> Decimal {
        self.amount
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.currency
    }

    #[must_use]
    pub fn is_zero(self) -> bool {
        self.amount.is_zero()
    }

    /// Sum, when both sides share a currency and it is representable exactly.
    ///
    /// # Errors
    /// [`MoneyError::CurrencyMismatch`] if the currencies differ;
    /// [`MoneyError::Overflow`] if the exact sum leaves `Decimal`'s range;
    /// [`MoneyError::Inexact`] if the exact sum would have to be rounded to fit.
    pub fn checked_add(self, rhs: Self) -> Result<Self, MoneyError> {
        self.require_same_currency(rhs)?;
        let sum = self
            .amount
            .checked_add(rhs.amount)
            .ok_or_else(|| self.overflow())?;
        // Exact iff it reconciles under the inverse in both directions. Value
        // equality ignores scale, so a result that sheds trailing zeros (adding
        // zero, say) is accepted, while a rounded result fails the direction
        // whose operand was rounded away.
        if eq_opt(sum.checked_sub(rhs.amount), self.amount)
            && eq_opt(sum.checked_sub(self.amount), rhs.amount)
        {
            Ok(Self {
                amount: sum,
                currency: self.currency,
            })
        } else {
            Err(self.inexact())
        }
    }

    /// Difference, when both sides share a currency and it is representable
    /// exactly.
    ///
    /// # Errors
    /// As [`Money::checked_add`].
    pub fn checked_sub(self, rhs: Self) -> Result<Self, MoneyError> {
        self.require_same_currency(rhs)?;
        let diff = self
            .amount
            .checked_sub(rhs.amount)
            .ok_or_else(|| self.overflow())?;
        // Reconcile the inverse both ways, as in `checked_add`.
        if eq_opt(diff.checked_add(rhs.amount), self.amount)
            && eq_opt(self.amount.checked_sub(diff), rhs.amount)
        {
            Ok(Self {
                amount: diff,
                currency: self.currency,
            })
        } else {
            Err(self.inexact())
        }
    }

    pub(crate) fn checked_sum(
        first: Self,
        rest: impl IntoIterator<Item = Self>,
    ) -> Result<Self, MoneyError> {
        let mut coefficient = BigInt::from(first.amount.mantissa());
        let mut scale = first.amount.scale();
        for value in rest {
            first.require_same_currency(value)?;
            let value_scale = value.amount.scale();
            if value_scale > scale {
                coefficient *= BigInt::from(10u8).pow(value_scale - scale);
                scale = value_scale;
            }
            coefficient +=
                BigInt::from(value.amount.mantissa()) * BigInt::from(10u8).pow(scale - value_scale);
        }
        let ten = BigInt::from(10u8);
        while scale > 0 && &coefficient % &ten == BigInt::from(0u8) {
            coefficient /= &ten;
            scale -= 1;
        }
        let amount = coefficient
            .to_i128()
            .and_then(|mantissa| Decimal::try_from_i128_with_scale(mantissa, scale).ok())
            .ok_or_else(|| {
                if exact_magnitude_overflows(&coefficient, scale) {
                    first.overflow()
                } else {
                    first.inexact()
                }
            })?;
        Ok(Self::new(amount, first.currency))
    }

    /// Multiply by an exact dimensionless scalar without rounding.
    ///
    /// # Errors
    /// Returns [`MoneyProductError::Overflow`] when the exact product exceeds
    /// [`Decimal`]'s magnitude, or [`MoneyProductError::Inexact`] when it needs
    /// more precision than [`Decimal`] can represent.
    pub fn checked_mul(self, factor: Decimal) -> Result<Self, MoneyProductError> {
        exact_product(self.amount, factor)
            .map(|amount| Self {
                amount,
                currency: self.currency,
            })
            .map_err(|error| match error {
                ExactProductError::Overflow => MoneyProductError::Overflow {
                    currency: self.currency,
                },
                ExactProductError::Inexact => MoneyProductError::Inexact {
                    currency: self.currency,
                },
            })
    }

    /// Order two amounts of the same currency.
    ///
    /// # Errors
    /// [`CurrencyMismatch`] if the currencies differ: amounts in different
    /// currencies have no order without a conversion rate this core does not
    /// carry.
    pub fn checked_cmp(self, rhs: Self) -> Result<Ordering, CurrencyMismatch> {
        self.require_same_currency(rhs)?;
        Ok(self.amount.cmp(&rhs.amount))
    }

    fn overflow(self) -> MoneyError {
        MoneyError::Overflow {
            currency: self.currency,
        }
    }

    fn inexact(self) -> MoneyError {
        MoneyError::Inexact {
            currency: self.currency,
        }
    }

    fn require_same_currency(self, rhs: Self) -> Result<(), CurrencyMismatch> {
        if self.currency == rhs.currency {
            Ok(())
        } else {
            Err(CurrencyMismatch {
                left: self.currency,
                right: rhs.currency,
            })
        }
    }
}

/// Whether an optional `Decimal` result equals `expected` by value. Decimal
/// equality ignores scale, so this reconciles amounts differing only in
/// trailing zeros.
fn eq_opt(result: Option<Decimal>, expected: Decimal) -> bool {
    matches!(result, Some(value) if value == expected)
}

impl std::ops::Neg for Money {
    type Output = Self;

    fn neg(self) -> Self {
        Self {
            amount: -self.amount,
            currency: self.currency,
        }
    }
}

/// Two amounts that had to share a currency did not.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("currency mismatch: {left} and {right}")]
pub struct CurrencyMismatch {
    left: Currency,
    right: Currency,
}

impl CurrencyMismatch {
    #[must_use]
    pub fn left(self) -> Currency {
        self.left
    }

    #[must_use]
    pub fn right(self) -> Currency {
        self.right
    }
}

/// Why a monetary operation could not produce a result.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum MoneyError {
    #[error(transparent)]
    CurrencyMismatch(#[from] CurrencyMismatch),
    #[error("monetary overflow in {currency}")]
    Overflow { currency: Currency },
    #[error("inexact result in {currency}: exact value needs precision beyond Decimal's range")]
    Inexact { currency: Currency },
}

/// Why exact scalar multiplication could not produce a monetary amount.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum MoneyProductError {
    #[error("monetary product overflows in {currency}")]
    Overflow { currency: Currency },
    #[error("inexact monetary product in {currency}: exact value cannot be represented")]
    Inexact { currency: Currency },
}

#[cfg(test)]
mod tests;
