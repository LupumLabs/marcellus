use std::cmp::Ordering;

use num_bigint::BigUint;
use num_integer::Integer as _;
use num_traits::{ToPrimitive as _, Zero as _};
use rust_decimal::Decimal;
use scuro_kernel::dilution::{
    KernelConvertibleClaim, MAX_CONVERTIBLE_CLAIMS as KERNEL_MAX_CONVERTIBLE_CLAIMS,
    evaluate_diluted_earning_power as kernel_evaluate_diluted_earning_power,
};
use serde::{Deserialize, Serialize};

use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use crate::{
    BasicWeightedAverageShares, Currency, CurrencyMismatch, DilutedWeightedAverageShares, Money,
    MoneyError, NonNegativeMoney, ShareQuantity, ShareQuantityArithmeticError,
};

/// Maximum convertible or warrant tranches evaluated in one dilution pass.
pub const MAX_CONVERTIBLE_CLAIMS: usize = KERNEL_MAX_CONVERTIBLE_CLAIMS;

/// One potentially dilutive convertible senior security or option tranche.
///
/// `avoided_periodic_charge` is the after-tax interest or preferred dividend
/// saved if the tranche converts into `incremental_shares` common shares
/// (Graham and Dodd, Ch. 39, p. 504).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub struct ConvertibleSeniorClaim {
    pub avoided_periodic_charge: NonNegativeMoney,
    pub incremental_shares: ShareQuantity,
}

/// Per-share earning power classification.
///
/// Mirrors Graham and Dodd's Ch. 37 rule that negative earnings are a
/// qualitative deficit state rather than an ordinal per-share multiple.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum PerShareEarningPower {
    NonNegative {
        earnings: NonNegativeMoney,
        shares: ShareQuantity,
    },
    Deficit {
        loss: NonNegativeMoney,
        shares: ShareQuantity,
    },
}

/// Why two [`PerShareEarningPower`] values could not be compared.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum PerShareComparisonError {
    #[error(transparent)]
    CurrencyMismatch(#[from] CurrencyMismatch),
    #[error("per-share earning power comparison requires strictly positive share counts")]
    ZeroShares,
}

impl PerShareEarningPower {
    #[must_use]
    pub const fn currency(self) -> Currency {
        match self {
            Self::NonNegative { earnings, .. } => earnings.currency(),
            Self::Deficit { loss, .. } => loss.currency(),
        }
    }

    #[must_use]
    pub const fn shares(self) -> ShareQuantity {
        match self {
            Self::NonNegative { shares, .. } | Self::Deficit { shares, .. } => shares,
        }
    }

    #[must_use]
    pub fn approximate_per_share(self) -> Option<Decimal> {
        match self {
            Self::NonNegative { earnings, shares } => {
                earnings.amount().checked_div(shares.amount())
            }
            Self::Deficit { .. } => None,
        }
    }

    /// Compare two non-negative per-share earnings exactly without rounding.
    ///
    /// Returns `Ok(None)` when currencies match and both share counts are
    /// strictly positive, but at least one side is a qualitative [`Self::Deficit`].
    ///
    /// # Errors
    /// Returns [`PerShareComparisonError::CurrencyMismatch`] when the two sides
    /// carry different currencies, or [`PerShareComparisonError::ZeroShares`]
    /// when either denominator is zero.
    pub fn cmp_non_negative(
        self,
        other: Self,
    ) -> Result<Option<Ordering>, PerShareComparisonError> {
        let _ = Money::zero(self.currency()).checked_cmp(Money::zero(other.currency()))?;
        if self.shares().amount().is_zero() || other.shares().amount().is_zero() {
            return Err(PerShareComparisonError::ZeroShares);
        }
        match (self, other) {
            (
                Self::NonNegative {
                    earnings: le,
                    shares: ls,
                },
                Self::NonNegative {
                    earnings: re,
                    shares: rs,
                },
            ) => Ok(Some(cmp_positive_ratios(
                le.amount(),
                ls.amount(),
                re.amount(),
                rs.amount(),
            ))),
            _ => Ok(None),
        }
    }
}

/// Conservative diluted earning power after iteratively applying only strictly
/// dilutive convertible tranches (Graham and Dodd, Ch. 39, pp. 503-504).
///
/// Anti-dilutive tranches are automatically excluded because senior security
/// holders will not convert against their own interest; when basic earnings are
/// negative, dilution is skipped because deficits are qualitative.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct DilutedEarningPower {
    basic_earnings: Money,
    basic_shares: BasicWeightedAverageShares,
    diluted_earnings: Money,
    diluted_shares: DilutedWeightedAverageShares,
    applied_tranche_count: usize,
    basic: PerShareEarningPower,
    diluted: PerShareEarningPower,
}

impl DilutedEarningPower {
    /// Compute basic and conservatively diluted earning power.
    ///
    /// # Errors
    /// Returns [`InvalidDilutedEarningPower`] if basic shares are zero, any
    /// convertible tranche adds zero shares, tranche count exceeds
    /// [`MAX_CONVERTIBLE_CLAIMS`], currencies differ, or exact arithmetic on an
    /// applied dilutive tranche overflows.
    pub fn try_new(
        basic_earnings: Money,
        basic_shares: BasicWeightedAverageShares,
        claims: impl IntoIterator<Item = ConvertibleSeniorClaim>,
    ) -> Result<Self, InvalidDilutedEarningPower> {
        if basic_shares.quantity().amount().is_zero() {
            return Err(InvalidDilutedEarningPower::ZeroBasicShares);
        }

        let currency = basic_earnings.currency();
        let mut tranches = Vec::new();
        for claim in claims {
            if tranches.len() >= MAX_CONVERTIBLE_CLAIMS {
                return Err(InvalidDilutedEarningPower::TooManyClaims {
                    limit: MAX_CONVERTIBLE_CLAIMS,
                });
            }
            if claim.incremental_shares.amount().is_zero() {
                return Err(InvalidDilutedEarningPower::ZeroIncrementalShares);
            }
            // Enforce currency coherence without performing unused arithmetic.
            let _ = basic_earnings
                .checked_cmp(claim.avoided_periodic_charge.money())
                .map_err(MoneyError::from)?;
            tranches.push(claim);
        }

        let Ok(non_neg_basic) = NonNegativeMoney::try_from(basic_earnings) else {
            let loss = NonNegativeMoney::try_from(-basic_earnings)
                .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
            let outcome = PerShareEarningPower::Deficit {
                loss,
                shares: basic_shares.quantity(),
            };
            return Ok(Self {
                basic_earnings,
                basic_shares,
                diluted_earnings: basic_earnings,
                diluted_shares: DilutedWeightedAverageShares::new(basic_shares.quantity()),
                applied_tranche_count: 0,
                basic: outcome,
                diluted: outcome,
            });
        };

        // Fast path: delegate directly to the Charon/Aeneas-verified greedy
        // kernel when earnings and shares each admit a common u128/i128 scale.
        if let Some(diluted) = try_dilution_via_kernel(basic_earnings, basic_shares, &tranches) {
            return Ok(diluted);
        }

        // Sort candidate tranches by ascending incremental earnings-per-share
        // (most dilutive first) using exact arbitrary-precision comparison.
        tranches.sort_by(|left, right| {
            cmp_positive_ratios(
                left.avoided_periodic_charge.amount(),
                left.incremental_shares.amount(),
                right.avoided_periodic_charge.amount(),
                right.incremental_shares.amount(),
            )
        });

        let mut curr_earnings_scaled = decimal_scaled_biguint(non_neg_basic.amount());
        let mut curr_shares_scaled = decimal_scaled_biguint(basic_shares.quantity().amount());
        let mut applied_tranche_count = 0usize;

        for tranche in tranches {
            let tranche_charge_scaled =
                decimal_scaled_biguint(tranche.avoided_periodic_charge.amount());
            let tranche_shares_scaled = decimal_scaled_biguint(tranche.incremental_shares.amount());

            // For positive share counts, (E + dE) / (S + dS) < E / S iff dE / dS < E / S.
            // Checking incremental EPS against exact wide totals avoids both overflow on
            // excluded anti-dilutive tranches and order dependence among equal-EPS tranches.
            if &tranche_charge_scaled * &curr_shares_scaled
                >= &curr_earnings_scaled * &tranche_shares_scaled
            {
                break;
            }

            curr_earnings_scaled += tranche_charge_scaled;
            curr_shares_scaled += tranche_shares_scaled;
            applied_tranche_count += 1;
        }

        let (curr_earnings, curr_shares) = if applied_tranche_count == 0 {
            (non_neg_basic, basic_shares.quantity())
        } else {
            let diluted_earnings_dec = exact_scaled_biguint_to_decimal(&curr_earnings_scaled)
                .map_err(|err| match err {
                    ExactDecimalError::Overflow => MoneyError::Overflow { currency },
                    ExactDecimalError::Inexact => MoneyError::Inexact { currency },
                })?;
            let diluted_earnings =
                NonNegativeMoney::try_from(Money::new(diluted_earnings_dec, currency))
                    .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
            let diluted_shares_dec =
                exact_scaled_biguint_to_decimal(&curr_shares_scaled).map_err(|err| match err {
                    ExactDecimalError::Overflow => ShareQuantityArithmeticError::Overflow,
                    ExactDecimalError::Inexact => ShareQuantityArithmeticError::Inexact,
                })?;
            let diluted_shares = ShareQuantity::new(diluted_shares_dec)
                .map_err(|_| ShareQuantityArithmeticError::Negative)?;
            (diluted_earnings, diluted_shares)
        };

        let basic = PerShareEarningPower::NonNegative {
            earnings: non_neg_basic,
            shares: basic_shares.quantity(),
        };
        let diluted = PerShareEarningPower::NonNegative {
            earnings: curr_earnings,
            shares: curr_shares,
        };

        Ok(Self {
            basic_earnings,
            basic_shares,
            diluted_earnings: curr_earnings.money(),
            diluted_shares: DilutedWeightedAverageShares::new(curr_shares),
            applied_tranche_count,
            basic,
            diluted,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.basic_earnings.currency()
    }

    #[must_use]
    pub const fn basic_earnings(self) -> Money {
        self.basic_earnings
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
    pub const fn applied_tranche_count(self) -> usize {
        self.applied_tranche_count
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

/// Why diluted earning power could not be computed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidDilutedEarningPower {
    #[error("basic weighted-average shares must be strictly positive")]
    ZeroBasicShares,
    #[error("convertible claim must add strictly positive incremental shares")]
    ZeroIncrementalShares,
    #[error("convertible claims exceed the limit of {limit} tranches")]
    TooManyClaims { limit: usize },
    #[error(transparent)]
    Money(#[from] MoneyError),
    #[error(transparent)]
    Shares(#[from] ShareQuantityArithmeticError),
}

pub(crate) enum ExactDecimalError {
    Overflow,
    Inexact,
}

pub(crate) fn decimal_scaled_biguint(value: Decimal) -> BigUint {
    let mantissa = BigUint::from(value.mantissa().unsigned_abs());
    let shift = 28_u32.saturating_sub(value.scale());
    if shift == 0 {
        mantissa
    } else {
        mantissa * BigUint::from(10_u8).pow(shift)
    }
}

pub(crate) fn exact_scaled_biguint_to_decimal(
    scaled: &BigUint,
) -> Result<Decimal, ExactDecimalError> {
    let ten = BigUint::from(10_u8);
    let max_mantissa = BigUint::from(Decimal::MAX.mantissa().unsigned_abs());
    let mut reduced = scaled.clone();
    let mut scale = 28_u32;
    while scale > 0 {
        let (quotient, remainder) = reduced.div_rem(&ten);
        if remainder.is_zero() {
            reduced = quotient;
            scale -= 1;
        } else {
            break;
        }
    }
    if reduced <= max_mantissa {
        let unsigned = reduced.to_u128().ok_or(ExactDecimalError::Overflow)?;
        let signed = i128::try_from(unsigned).map_err(|_| ExactDecimalError::Overflow)?;
        return Ok(Decimal::from_i128_with_scale(signed, scale));
    }
    let max_scaled = max_mantissa * ten.pow(scale);
    if reduced > max_scaled {
        Err(ExactDecimalError::Overflow)
    } else {
        Err(ExactDecimalError::Inexact)
    }
}

pub(crate) fn round_rational_biguint_to_decimal(
    numerator: &BigUint,
    denominator: &BigUint,
    scale: u32,
) -> Result<Decimal, ExactDecimalError> {
    if scale > 28 || denominator.is_zero() {
        return Err(ExactDecimalError::Overflow);
    }
    let ten = BigUint::from(10_u8);
    let scaled_num = numerator * ten.pow(scale);
    let (mut quotient, remainder) = scaled_num.div_rem(denominator);
    let twice_rem = &remainder + &remainder;
    match twice_rem.cmp(denominator) {
        Ordering::Greater => {
            quotient += BigUint::from(1_u8);
        }
        Ordering::Equal => {
            // Midpoint ties-to-even (banker's rounding).
            if (&quotient % BigUint::from(2_u8)) == BigUint::from(1_u8) {
                quotient += BigUint::from(1_u8);
            }
        }
        Ordering::Less => {}
    }
    let mut effective_scale = scale;
    while effective_scale > 0 {
        let (q, r) = quotient.div_rem(&ten);
        if r.is_zero() {
            quotient = q;
            effective_scale -= 1;
        } else {
            break;
        }
    }
    let max_mantissa = BigUint::from(Decimal::MAX.mantissa().unsigned_abs());
    if quotient > max_mantissa {
        return Err(ExactDecimalError::Overflow);
    }
    let unsigned = quotient.to_u128().ok_or(ExactDecimalError::Overflow)?;
    let signed = i128::try_from(unsigned).map_err(|_| ExactDecimalError::Overflow)?;
    Ok(Decimal::from_i128_with_scale(signed, effective_scale))
}

fn decimal_fraction(value: Decimal) -> (BigUint, BigUint) {
    (
        BigUint::from(value.mantissa().unsigned_abs()),
        BigUint::from(10_u8).pow(value.scale()),
    )
}

fn cmp_positive_ratios(ln: Decimal, ld: Decimal, rn: Decimal, rd: Decimal) -> Ordering {
    let (l_num, l_num_den) = decimal_fraction(ln);
    let (l_den, l_den_den) = decimal_fraction(ld);
    let (r_num, r_num_den) = decimal_fraction(rn);
    let (r_den, r_den_den) = decimal_fraction(rd);

    let lhs = l_num * l_den_den * r_num_den * r_den;
    let rhs = r_num * r_den_den * l_num_den * l_den;
    lhs.cmp(&rhs)
}

fn try_dilution_via_kernel(
    basic_earnings: Money,
    basic_shares: BasicWeightedAverageShares,
    tranches: &[ConvertibleSeniorClaim],
) -> Option<DilutedEarningPower> {
    let currency = basic_earnings.currency();
    let mut money_scale = basic_earnings.amount().scale();
    let mut share_scale = basic_shares.quantity().amount().scale();
    for tranche in tranches {
        money_scale = money_scale.max(tranche.avoided_periodic_charge.amount().scale());
        share_scale = share_scale.max(tranche.incremental_shares.amount().scale());
    }

    let basic_e = decimal_to_scaled_i128(basic_earnings.amount(), money_scale)?;
    let basic_s = decimal_to_scaled_u128(basic_shares.quantity().amount(), share_scale)?;
    let mut k_claims = Vec::with_capacity(tranches.len());
    for tranche in tranches {
        k_claims.push(KernelConvertibleClaim {
            avoided_charge: decimal_to_scaled_u128(
                tranche.avoided_periodic_charge.amount(),
                money_scale,
            )?,
            incremental_shares: decimal_to_scaled_u128(
                tranche.incremental_shares.amount(),
                share_scale,
            )?,
        });
    }

    let k = kernel_evaluate_diluted_earning_power(basic_e, basic_s, &k_claims).ok()?;
    let non_neg_basic = NonNegativeMoney::try_from(basic_earnings).ok()?;
    let (diluted_earnings, diluted_shares) = if k.applied_count == 0 {
        (non_neg_basic, basic_shares.quantity())
    } else {
        let e_dec = scaled_i128_to_normalized_decimal(k.diluted_earnings, money_scale)?;
        let s_dec = scaled_u128_to_normalized_decimal(k.diluted_shares, share_scale)?;
        (
            NonNegativeMoney::new(e_dec, currency).ok()?,
            ShareQuantity::new(s_dec).ok()?,
        )
    };

    Some(DilutedEarningPower {
        basic_earnings,
        basic_shares,
        diluted_earnings: diluted_earnings.money(),
        diluted_shares: DilutedWeightedAverageShares::new(diluted_shares),
        applied_tranche_count: k.applied_count,
        basic: PerShareEarningPower::NonNegative {
            earnings: non_neg_basic,
            shares: basic_shares.quantity(),
        },
        diluted: PerShareEarningPower::NonNegative {
            earnings: diluted_earnings,
            shares: diluted_shares,
        },
    })
}
