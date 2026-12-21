use std::cmp::Ordering;

use num_bigint::BigUint;
use num_integer::Integer as _;
use num_traits::Zero as _;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use crate::accounting::dilution::{
    ExactDecimalError, decimal_scaled_biguint, exact_scaled_biguint_to_decimal,
    round_rational_biguint_to_decimal,
};
use crate::{
    BasicWeightedAverageShares, ConvertibleSeniorClaim, Currency, DilutedEarningPower,
    DilutedWeightedAverageShares, InvalidDilutedEarningPower, MAX_CONVERTIBLE_CLAIMS, Money,
    MoneyError, NonNegativeMoney, PerShareEarningPower, ShareQuantity,
    ShareQuantityArithmeticError,
};

/// Maximum zero-numerator dilutive equity award tranches (options, warrants,
/// RSUs) admitted in one [`EarningsPerShareDerivation`].
pub const MAX_EQUITY_AWARD_TRANCHES: usize = 16;

/// One dilutive zero-numerator equity award tranche (stock options, warrants,
/// or restricted stock units) contributing strictly positive incremental shares
/// under the treasury-stock method (ASC 260 / IAS 33).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
pub struct DilutiveEquityAward {
    incremental_shares: ShareQuantity,
}

impl<'de> Deserialize<'de> for DilutiveEquityAward {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawAward {
            incremental_shares: ShareQuantity,
        }
        let raw = RawAward::deserialize(deserializer)?;
        Self::try_new(raw.incremental_shares).map_err(D::Error::custom)
    }
}

impl DilutiveEquityAward {
    /// Wrap a pre-validated strictly positive incremental share count.
    ///
    /// # Errors
    /// Returns [`InvalidEarningsPerShare::ZeroIncrementalShares`] if
    /// `incremental_shares` is zero.
    pub fn try_new(incremental_shares: ShareQuantity) -> Result<Self, InvalidEarningsPerShare> {
        if incremental_shares.amount().is_zero() {
            return Err(InvalidEarningsPerShare::ZeroIncrementalShares);
        }
        Ok(Self { incremental_shares })
    }

    /// Derive incremental shares under the treasury-stock method exactly
    /// without rounding:
    /// `granted_shares * (average_market_price - exercise_price) / average_market_price`.
    ///
    /// Returns `Ok(None)` when `exercise_price >= average_market_price`
    /// (out-of-the-money / anti-dilutive awards add zero shares). An
    /// `exercise_price` of zero models restricted stock units (RSUs) directly,
    /// returning `granted_shares`.
    ///
    /// # Errors
    /// Returns [`InvalidEarningsPerShare`] if `granted_shares` or
    /// `average_market_price` is zero, currencies differ, or the exact
    /// quotient does not terminate in base-10 or overflows `Decimal`.
    pub fn from_treasury_stock_exact(
        granted_shares: ShareQuantity,
        exercise_price: NonNegativeMoney,
        average_market_price: NonNegativeMoney,
    ) -> Result<Option<Self>, InvalidEarningsPerShare> {
        let Some((num, den)) =
            treasury_stock_rational(granted_shares, exercise_price, average_market_price)?
        else {
            return Ok(None);
        };
        let scaled = num * BigUint::from(10_u8).pow(28);
        let (quotient, remainder) = scaled.div_rem(&den);
        if !remainder.is_zero() {
            return Err(InvalidEarningsPerShare::Shares(
                ShareQuantityArithmeticError::Inexact,
            ));
        }
        let dec = exact_scaled_biguint_to_decimal(&quotient).map_err(|err| match err {
            ExactDecimalError::Overflow => {
                InvalidEarningsPerShare::Shares(ShareQuantityArithmeticError::Overflow)
            }
            ExactDecimalError::Inexact => {
                InvalidEarningsPerShare::Shares(ShareQuantityArithmeticError::Inexact)
            }
        })?;
        let qty = ShareQuantity::new(dec)
            .map_err(|_| InvalidEarningsPerShare::Shares(ShareQuantityArithmeticError::Negative))?;
        if qty.amount().is_zero() {
            return Ok(None);
        }
        Ok(Some(Self {
            incremental_shares: qty,
        }))
    }

    /// Derive incremental shares under the treasury-stock method rounded via
    /// banker's midpoint-nearest-even rounding to `scale` decimal places
    /// (`scale <= 28`).
    ///
    /// Returns `Ok(None)` if the award is out-of-the-money or rounds to zero.
    ///
    /// # Errors
    /// Returns [`InvalidEarningsPerShare`] if `granted_shares` or
    /// `average_market_price` is zero, currencies differ, `scale > 28`, or
    /// decimal overflow occurs.
    pub fn from_treasury_stock_rounded(
        granted_shares: ShareQuantity,
        exercise_price: NonNegativeMoney,
        average_market_price: NonNegativeMoney,
        scale: u32,
    ) -> Result<Option<Self>, InvalidEarningsPerShare> {
        if scale > 28 {
            return Err(InvalidEarningsPerShare::Shares(
                ShareQuantityArithmeticError::Overflow,
            ));
        }
        let Some((num, den)) =
            treasury_stock_rational(granted_shares, exercise_price, average_market_price)?
        else {
            return Ok(None);
        };
        let dec =
            round_rational_biguint_to_decimal(&num, &den, scale).map_err(|err| match err {
                ExactDecimalError::Overflow => {
                    InvalidEarningsPerShare::Shares(ShareQuantityArithmeticError::Overflow)
                }
                ExactDecimalError::Inexact => {
                    InvalidEarningsPerShare::Shares(ShareQuantityArithmeticError::Inexact)
                }
            })?;
        let qty = ShareQuantity::new(dec)
            .map_err(|_| InvalidEarningsPerShare::Shares(ShareQuantityArithmeticError::Negative))?;
        if qty.amount().is_zero() {
            return Ok(None);
        }
        Ok(Some(Self {
            incremental_shares: qty,
        }))
    }

    #[must_use]
    pub const fn incremental_shares(self) -> ShareQuantity {
        self.incremental_shares
    }
}

fn treasury_stock_rational(
    granted_shares: ShareQuantity,
    exercise_price: NonNegativeMoney,
    average_market_price: NonNegativeMoney,
) -> Result<Option<(BigUint, BigUint)>, InvalidEarningsPerShare> {
    if granted_shares.amount().is_zero() {
        return Err(InvalidEarningsPerShare::ZeroIncrementalShares);
    }
    if average_market_price.amount().is_zero() {
        return Err(InvalidEarningsPerShare::ZeroAverageMarketPrice);
    }
    let ordering = average_market_price
        .money()
        .checked_cmp(exercise_price.money())
        .map_err(MoneyError::from)?;
    if !matches!(ordering, Ordering::Greater) {
        return Ok(None);
    }
    let avg_scaled = decimal_scaled_biguint(average_market_price.amount());
    let ex_scaled = decimal_scaled_biguint(exercise_price.amount());
    let spread_scaled = &avg_scaled - ex_scaled;
    let num = decimal_scaled_biguint(granted_shares.amount()) * spread_scaled;
    let den = BigUint::from(10_u8).pow(28) * avg_scaled;
    Ok(Some((num, den)))
}

/// Named-field input for [`EarningsPerShareDerivation::try_new`].
#[derive(Debug, Clone, Copy)]
pub struct EarningsPerShareInput<'a> {
    pub net_income: Money,
    pub preferred_dividends: NonNegativeMoney,
    pub participating_securities_allocation: NonNegativeMoney,
    pub basic_shares: BasicWeightedAverageShares,
    pub equity_awards: &'a [DilutiveEquityAward],
    pub convertible_claims: &'a [ConvertibleSeniorClaim],
}

/// Complete basic and conservatively diluted EPS derivation (ASC 260 / IAS 33
/// combined with Graham and Dodd Ch. 37 and Ch. 39).
///
/// Deducts preferred dividends and participating-security allocations from net
/// income to obtain exact earnings available to common shareholders, applies
/// in-the-money zero-numerator equity awards before iteratively evaluating
/// if-converted [`ConvertibleSeniorClaim`] tranches in exact ascending
/// incremental-EPS order, automatically excludes anti-dilutive claims, and
/// preserves qualitative deficit states without diluting losses.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct EarningsPerShareDerivation {
    net_income: Money,
    preferred_dividends: NonNegativeMoney,
    participating_securities_allocation: NonNegativeMoney,
    earnings_available_to_common: Money,
    basic_shares: BasicWeightedAverageShares,
    diluted_earnings: Money,
    diluted_shares: DilutedWeightedAverageShares,
    applied_equity_award_count: usize,
    applied_convertible_count: usize,
    basic: PerShareEarningPower,
    diluted: PerShareEarningPower,
}

impl EarningsPerShareDerivation {
    /// Derive basic and diluted per-share earning power from structured income
    /// deductions, zero-numerator equity awards, and convertible senior claims.
    ///
    /// # Errors
    /// Returns [`InvalidEarningsPerShare`] if `basic_shares` is zero, tranche
    /// counts exceed [`MAX_EQUITY_AWARD_TRANCHES`] or
    /// [`MAX_CONVERTIBLE_CLAIMS`], any tranche adds zero shares, currencies
    /// differ, or exact arithmetic overflows or requires rounding.
    pub fn try_new(input: &EarningsPerShareInput<'_>) -> Result<Self, InvalidEarningsPerShare> {
        if input.basic_shares.quantity().amount().is_zero() {
            return Err(InvalidEarningsPerShare::ZeroBasicShares);
        }
        if input.equity_awards.len() > MAX_EQUITY_AWARD_TRANCHES {
            return Err(InvalidEarningsPerShare::TooManyEquityAwards {
                limit: MAX_EQUITY_AWARD_TRANCHES,
            });
        }
        if input.convertible_claims.len() > MAX_CONVERTIBLE_CLAIMS {
            return Err(InvalidEarningsPerShare::TooManyConvertibleClaims {
                limit: MAX_CONVERTIBLE_CLAIMS,
            });
        }

        let currency = input.net_income.currency();
        let earnings_available_to_common = Money::checked_sum(
            input.net_income,
            [
                -input.preferred_dividends.money(),
                -input.participating_securities_allocation.money(),
            ],
        )?;

        // Validate every equity award tranche and convertible claim up front
        // even when earnings are negative or zero so malformed inputs always
        // fail closed.
        for award in input.equity_awards {
            if award.incremental_shares().amount().is_zero() {
                return Err(InvalidEarningsPerShare::ZeroIncrementalShares);
            }
        }
        for claim in input.convertible_claims {
            if claim.incremental_shares.amount().is_zero() {
                return Err(InvalidEarningsPerShare::ZeroIncrementalShares);
            }
            let _ = earnings_available_to_common
                .checked_cmp(claim.avoided_periodic_charge.money())
                .map_err(MoneyError::from)?;
        }

        // Only strictly positive earnings available to common can be diluted by
        // zero-numerator equity awards (0 / dS < E / S iff E > 0). Accumulate
        // in wide scaled BigUint so award ordering never triggers spurious
        // intermediate Decimal precision or overflow errors.
        let (post_award_basic_shares, applied_equity_award_count) =
            if earnings_available_to_common.amount().is_sign_positive()
                && !earnings_available_to_common.amount().is_zero()
                && !input.equity_awards.is_empty()
            {
                let mut combined_scaled =
                    decimal_scaled_biguint(input.basic_shares.quantity().amount());
                for award in input.equity_awards {
                    combined_scaled += decimal_scaled_biguint(award.incremental_shares().amount());
                }
                let combined_dec =
                    exact_scaled_biguint_to_decimal(&combined_scaled).map_err(|err| match err {
                        ExactDecimalError::Overflow => {
                            InvalidEarningsPerShare::Shares(ShareQuantityArithmeticError::Overflow)
                        }
                        ExactDecimalError::Inexact => {
                            InvalidEarningsPerShare::Shares(ShareQuantityArithmeticError::Inexact)
                        }
                    })?;
                let combined = ShareQuantity::new(combined_dec).map_err(|_| {
                    InvalidEarningsPerShare::Shares(ShareQuantityArithmeticError::Negative)
                })?;
                (
                    BasicWeightedAverageShares::new(combined),
                    input.equity_awards.len(),
                )
            } else {
                (input.basic_shares, 0)
            };

        let post_award_dilution = DilutedEarningPower::try_new(
            earnings_available_to_common,
            post_award_basic_shares,
            input.convertible_claims.iter().copied(),
        )
        .map_err(map_dilution_error)?;

        let basic = match NonNegativeMoney::try_from(earnings_available_to_common) {
            Ok(earnings) => PerShareEarningPower::NonNegative {
                earnings,
                shares: input.basic_shares.quantity(),
            },
            Err(_) => PerShareEarningPower::Deficit {
                loss: NonNegativeMoney::try_from(-earnings_available_to_common)
                    .unwrap_or_else(|_| NonNegativeMoney::zero(currency)),
                shares: input.basic_shares.quantity(),
            },
        };

        Ok(Self {
            net_income: input.net_income,
            preferred_dividends: input.preferred_dividends,
            participating_securities_allocation: input.participating_securities_allocation,
            earnings_available_to_common,
            basic_shares: input.basic_shares,
            diluted_earnings: post_award_dilution.diluted_earnings(),
            diluted_shares: post_award_dilution.diluted_shares(),
            applied_equity_award_count,
            applied_convertible_count: post_award_dilution.applied_tranche_count(),
            basic,
            diluted: post_award_dilution.diluted(),
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.net_income.currency()
    }

    #[must_use]
    pub const fn net_income(self) -> Money {
        self.net_income
    }

    #[must_use]
    pub const fn preferred_dividends(self) -> NonNegativeMoney {
        self.preferred_dividends
    }

    #[must_use]
    pub const fn participating_securities_allocation(self) -> NonNegativeMoney {
        self.participating_securities_allocation
    }

    #[must_use]
    pub const fn earnings_available_to_common(self) -> Money {
        self.earnings_available_to_common
    }

    #[must_use]
    pub const fn basic_shares(self) -> BasicWeightedAverageShares {
        self.basic_shares
    }

    #[must_use]
    pub const fn diluted_earnings(self) -> Money {
        self.diluted_earnings
    }

    #[must_use]
    pub const fn diluted_shares(self) -> DilutedWeightedAverageShares {
        self.diluted_shares
    }

    #[must_use]
    pub const fn applied_equity_award_count(self) -> usize {
        self.applied_equity_award_count
    }

    #[must_use]
    pub const fn applied_convertible_count(self) -> usize {
        self.applied_convertible_count
    }

    #[must_use]
    pub const fn basic(self) -> PerShareEarningPower {
        self.basic
    }

    #[must_use]
    pub const fn diluted(self) -> PerShareEarningPower {
        self.diluted
    }
}

const fn map_dilution_error(err: InvalidDilutedEarningPower) -> InvalidEarningsPerShare {
    match err {
        InvalidDilutedEarningPower::ZeroBasicShares => InvalidEarningsPerShare::ZeroBasicShares,
        InvalidDilutedEarningPower::ZeroIncrementalShares => {
            InvalidEarningsPerShare::ZeroIncrementalShares
        }
        InvalidDilutedEarningPower::TooManyClaims { limit } => {
            InvalidEarningsPerShare::TooManyConvertibleClaims { limit }
        }
        InvalidDilutedEarningPower::Money(e) => InvalidEarningsPerShare::Money(e),
        InvalidDilutedEarningPower::Shares(e) => InvalidEarningsPerShare::Shares(e),
    }
}

/// Why an [`EarningsPerShareDerivation`] or [`DilutiveEquityAward`] could not
/// be computed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidEarningsPerShare {
    #[error("basic weighted-average shares must be strictly positive")]
    ZeroBasicShares,
    #[error("dilutive tranche must add strictly positive incremental shares")]
    ZeroIncrementalShares,
    #[error("average market price must be strictly positive for treasury-stock dilution")]
    ZeroAverageMarketPrice,
    #[error("equity award tranches exceed the limit of {limit}")]
    TooManyEquityAwards { limit: usize },
    #[error("convertible claims exceed the limit of {limit}")]
    TooManyConvertibleClaims { limit: usize },
    #[error(transparent)]
    Money(#[from] MoneyError),
    #[error(transparent)]
    Shares(#[from] ShareQuantityArithmeticError),
}
