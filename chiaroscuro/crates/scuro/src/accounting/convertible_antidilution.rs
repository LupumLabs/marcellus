//! Convertible anti-dilution and stock-split conversion price adjustments
//! (Graham and Dodd, *Security Analysis*, Ch. 24, pp. 313-314).

use std::cmp::Ordering;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::{
    AntiDilutionClause as KernelClause, RationalU128, adjust_conversion_price, stock_split_adjust,
};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{decimal_to_scaled_u128, non_negative_decimal_to_u128_rational};
use crate::{
    Currency, Money, MoneyError, NonNegativeMoney, ShareQuantity, ShareQuantityArithmeticError,
};

fn deserialize_exact_non_negative_money<'de, D>(
    deserializer: D,
) -> Result<NonNegativeMoney, D::Error>
where
    D: Deserializer<'de>,
{
    #[derive(Deserialize)]
    #[serde(deny_unknown_fields)]
    struct RawMoney {
        #[serde(deserialize_with = "deserialize_exact_decimal")]
        amount: Decimal,
        currency: Currency,
    }
    let raw = RawMoney::deserialize(deserializer)?;
    NonNegativeMoney::new(raw.amount, raw.currency).map_err(D::Error::custom)
}

fn deserialize_exact_share_quantity<'de, D>(deserializer: D) -> Result<ShareQuantity, D::Error>
where
    D: Deserializer<'de>,
{
    let value = deserialize_exact_decimal(deserializer)?;
    ShareQuantity::new(value).map_err(D::Error::custom)
}

fn serialize_exact_rational<S>(value: &ExactRational, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_str(&value.to_ratio_string())
}

/// Contractual anti-dilution protection clause on a convertible senior issue
/// (Graham and Dodd, Ch. 24, pp. 313-314).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ConvertibleAntiDilutionClause {
    /// Standard Graham and Dodd formula: `C' = (C * O + N * P) / (O + N)`.
    WeightedAverage,
    /// Full-ratchet clause reducing `C` directly to `P` whenever `P < C`.
    FullRatchet,
}

impl From<ConvertibleAntiDilutionClause> for KernelClause {
    fn from(value: ConvertibleAntiDilutionClause) -> Self {
        match value {
            ConvertibleAntiDilutionClause::WeightedAverage => Self::WeightedAverage,
            ConvertibleAntiDilutionClause::FullRatchet => Self::FullRatchet,
        }
    }
}

/// Corporate action triggering a convertible anti-dilution check.
///
/// Strictly price-free of market quotes: `issue_price_per_share` is the
/// contractual subscription/issuance price per share.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum ConvertibleCorporateAction {
    /// Pure stock split or stock dividend (`P = 0`) adding `added_shares`.
    StockSplitOrDividend {
        #[serde(deserialize_with = "deserialize_exact_share_quantity")]
        added_shares: ShareQuantity,
    },
    /// Issuance of `new_shares` at contractual `issue_price_per_share`.
    ShareIssuance {
        #[serde(deserialize_with = "deserialize_exact_share_quantity")]
        new_shares: ShareQuantity,
        #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
        issue_price_per_share: NonNegativeMoney,
    },
}

/// Caller-supplied input for one contractual anti-dilution adjustment.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ConvertibleAntiDilutionInput {
    pub clause: ConvertibleAntiDilutionClause,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub conversion_price_per_share: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub existing_shares: ShareQuantity,
    pub action: ConvertibleCorporateAction,
}

/// Exact rational conversion-price state after one or more anti-dilution
/// adjustments.
///
/// Retains the exact reduced rational conversion price internally so sequential
/// corporate actions (such as Central States Electric's 100% and 200% stock
/// dividends in Ch. 24, p. 314) compose with zero intermediate rounding drift.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct ConvertibleAntiDilutionAdjustment {
    clause: ConvertibleAntiDilutionClause,
    currency: Currency,
    #[serde(serialize_with = "serialize_exact_rational")]
    prior_conversion_price: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    adjusted_conversion_price: ExactRational,
    adjusted_conversion_price_exact: Option<NonNegativeMoney>,
    adjusted_conversion_price_rounded: NonNegativeMoney,
    existing_shares_before: ShareQuantity,
    shares_after: ShareQuantity,
    was_adjusted: bool,
}

impl ConvertibleAntiDilutionAdjustment {
    /// Evaluate a single anti-dilution adjustment from a decimal contractual
    /// conversion price.
    ///
    /// Delegates to the Charon/Aeneas-verified `scuro_kernel::antidilution`
    /// kernel whenever inputs fit in `u128` scaled integers, falling back to
    /// exact `BigInt` rational arithmetic only on extreme mixed scales.
    ///
    /// # Errors
    /// Returns [`InvalidConvertibleAntiDilution`] if conversion price or
    /// existing shares are zero, currencies disagree, or resulting shares
    /// overflow `ShareQuantity`.
    pub fn try_new(
        input: ConvertibleAntiDilutionInput,
    ) -> Result<Self, InvalidConvertibleAntiDilution> {
        let currency = input.conversion_price_per_share.currency();
        if input.conversion_price_per_share.amount().is_zero() {
            return Err(InvalidConvertibleAntiDilution::ZeroConversionPrice);
        }
        let prior_rat = ExactRational::from_decimal(input.conversion_price_per_share.amount());
        Self::evaluate_from_rational(
            input.clause,
            currency,
            prior_rat,
            input.existing_shares,
            input.action,
        )
    }

    /// Chain a subsequent corporate action directly from this adjustment's exact
    /// unrounded rational conversion price and post-action share count.
    ///
    /// # Errors
    /// Returns [`InvalidConvertibleAntiDilution`] on currency mismatch or
    /// arithmetic overflow.
    pub fn chain_action(
        &self,
        action: ConvertibleCorporateAction,
    ) -> Result<Self, InvalidConvertibleAntiDilution> {
        Self::evaluate_from_rational(
            self.clause,
            self.currency,
            self.adjusted_conversion_price.clone(),
            self.shares_after,
            action,
        )
    }

    fn evaluate_from_rational(
        clause: ConvertibleAntiDilutionClause,
        currency: Currency,
        prior_conversion_price: ExactRational,
        existing_shares: ShareQuantity,
        action: ConvertibleCorporateAction,
    ) -> Result<Self, InvalidConvertibleAntiDilution> {
        if prior_conversion_price.is_zero() || prior_conversion_price.is_negative() {
            return Err(InvalidConvertibleAntiDilution::ZeroConversionPrice);
        }
        if existing_shares.amount().is_zero() {
            return Err(InvalidConvertibleAntiDilution::ZeroExistingShares);
        }

        let (added_shares, issue_price_opt) = match action {
            ConvertibleCorporateAction::StockSplitOrDividend { added_shares } => {
                (added_shares, None)
            }
            ConvertibleCorporateAction::ShareIssuance {
                new_shares,
                issue_price_per_share,
            } => {
                Money::zero(currency)
                    .checked_cmp(issue_price_per_share.money())
                    .map_err(MoneyError::from)?;
                if clause == ConvertibleAntiDilutionClause::FullRatchet
                    && !new_shares.amount().is_zero()
                    && issue_price_per_share.amount().is_zero()
                {
                    return Err(InvalidConvertibleAntiDilution::ZeroIssuePriceUnderFullRatchet);
                }
                (new_shares, Some(issue_price_per_share))
            }
        };

        let shares_after = existing_shares.checked_add(added_shares)?;

        let adjusted = compute_adjusted_rational(
            clause,
            &prior_conversion_price,
            existing_shares.amount(),
            added_shares.amount(),
            issue_price_opt.map(NonNegativeMoney::amount),
        );
        if adjusted.is_zero() || adjusted.is_negative() {
            return Err(InvalidConvertibleAntiDilution::ZeroConversionPrice);
        }

        let was_adjusted = adjusted.cmp(&prior_conversion_price) == Ordering::Less;
        let adjusted_conversion_price_exact = adjusted
            .to_exact_decimal(currency)
            .ok()
            .and_then(|d| NonNegativeMoney::new(d, currency).ok());
        let rounded_dec = adjusted
            .to_rounded_decimal()
            .ok_or(MoneyError::Overflow { currency })?;
        let adjusted_conversion_price_rounded = NonNegativeMoney::new(rounded_dec, currency)
            .map_err(|_| MoneyError::Overflow { currency })?;

        Ok(Self {
            clause,
            currency,
            prior_conversion_price,
            adjusted_conversion_price: adjusted,
            adjusted_conversion_price_exact,
            adjusted_conversion_price_rounded,
            existing_shares_before: existing_shares,
            shares_after,
            was_adjusted,
        })
    }

    #[must_use]
    pub const fn clause(&self) -> ConvertibleAntiDilutionClause {
        self.clause
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    /// Canonical reduced rational string (`"num/den"` or `"num"`) for the exact
    /// unrounded post-action conversion price.
    #[must_use]
    pub fn adjusted_conversion_price_ratio_string(&self) -> String {
        self.adjusted_conversion_price.to_ratio_string()
    }

    /// Exact decimal conversion price when the reduced rational terminates in
    /// base 10 within `Decimal` precision, or `None` for repeating rationals
    /// (such as `59/3`).
    #[must_use]
    pub const fn adjusted_conversion_price_exact(&self) -> Option<NonNegativeMoney> {
        self.adjusted_conversion_price_exact
    }

    /// Nearest-even rounded conversion price for reporting and display.
    #[must_use]
    pub const fn adjusted_conversion_price_rounded(&self) -> NonNegativeMoney {
        self.adjusted_conversion_price_rounded
    }

    #[must_use]
    pub const fn existing_shares_before(&self) -> ShareQuantity {
        self.existing_shares_before
    }

    #[must_use]
    pub const fn shares_after(&self) -> ShareQuantity {
        self.shares_after
    }

    /// True when the corporate action strictly lowered the conversion price.
    #[must_use]
    pub const fn was_adjusted(&self) -> bool {
        self.was_adjusted
    }

    /// Exact comparison of two adjusted conversion prices in the same currency.
    ///
    /// # Errors
    /// Returns [`MoneyError`] if currencies disagree.
    pub fn cmp_adjusted_price(&self, other: &Self) -> Result<Ordering, MoneyError> {
        Money::zero(self.currency).checked_cmp(Money::zero(other.currency))?;
        Ok(self
            .adjusted_conversion_price
            .cmp(&other.adjusted_conversion_price))
    }

    /// Nearest-even rounded share count received upon converting `par_value`
    /// (`par_value / adjusted_conversion_price`).
    ///
    /// # Errors
    /// Returns [`MoneyError`] if `par_value` carries a different currency or
    /// the resulting share count overflows `Decimal`.
    pub fn conversion_shares_rounded(
        &self,
        par_value: NonNegativeMoney,
    ) -> Result<ShareQuantity, MoneyError> {
        Money::zero(self.currency).checked_cmp(par_value.money())?;
        let par_rat = ExactRational::from_decimal(par_value.amount());
        let shares_rat =
            par_rat
                .div(&self.adjusted_conversion_price)
                .ok_or(MoneyError::Overflow {
                    currency: self.currency,
                })?;
        let dec = shares_rat
            .to_rounded_decimal()
            .ok_or(MoneyError::Overflow {
                currency: self.currency,
            })?;
        ShareQuantity::new(dec).map_err(|_| MoneyError::Overflow {
            currency: self.currency,
        })
    }
}

/// Why a convertible anti-dilution adjustment could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidConvertibleAntiDilution {
    #[error("contractual conversion price must be strictly positive")]
    ZeroConversionPrice,
    #[error("existing share count must be strictly positive")]
    ZeroExistingShares,
    #[error(
        "full-ratchet share issuance requires a strictly positive issue price; model free shares as StockSplitOrDividend"
    )]
    ZeroIssuePriceUnderFullRatchet,
    #[error(transparent)]
    Shares(#[from] ShareQuantityArithmeticError),
    #[error(transparent)]
    Money(#[from] MoneyError),
}

fn try_rational_u128(rat: &ExactRational) -> Option<RationalU128> {
    let num = u128::try_from(rat.numerator()).ok()?;
    let den = u128::try_from(rat.denominator()).ok()?;
    Some(RationalU128 { num, den })
}

fn compute_adjusted_rational(
    clause: ConvertibleAntiDilutionClause,
    prior: &ExactRational,
    existing_shares: Decimal,
    added_shares: Decimal,
    issue_price: Option<Decimal>,
) -> ExactRational {
    // Fast path: delegate to the Charon/Aeneas-verified `scuro-kernel`.
    if let Some(kernel_out) =
        try_kernel_adjustment(clause, prior, existing_shares, added_shares, issue_price)
    {
        return ExactRational::new_reduced(
            BigInt::from(kernel_out.num),
            BigInt::from(kernel_out.den),
        );
    }

    compute_adjusted_rational_bigint(clause, prior, existing_shares, added_shares, issue_price)
}

pub(super) fn compute_adjusted_rational_bigint(
    clause: ConvertibleAntiDilutionClause,
    prior: &ExactRational,
    existing_shares: Decimal,
    added_shares: Decimal,
    issue_price: Option<Decimal>,
) -> ExactRational {
    let o_rat = ExactRational::from_decimal(existing_shares);
    let n_rat = ExactRational::from_decimal(added_shares);
    if n_rat.is_zero() {
        return prior.clone();
    }
    // Pure stock splits and stock dividends always adjust proportionally
    // (`C' = C * O / (O + N)`) regardless of whether the contract carries a
    // weighted-average or full-ratchet issuance clause.
    let Some(price_dec) = issue_price else {
        let total = o_rat.add(&n_rat);
        return prior
            .mul(&o_rat)
            .div(&total)
            .unwrap_or_else(|| prior.clone());
    };
    let p_rat = ExactRational::from_decimal(price_dec);
    if p_rat.cmp(prior) != Ordering::Less {
        return prior.clone();
    }
    match clause {
        ConvertibleAntiDilutionClause::FullRatchet => p_rat,
        ConvertibleAntiDilutionClause::WeightedAverage => {
            let num = prior.mul(&o_rat).add(&p_rat.mul(&n_rat));
            let den = o_rat.add(&n_rat);
            num.div(&den).unwrap_or_else(|| prior.clone())
        }
    }
}

fn try_kernel_adjustment(
    clause: ConvertibleAntiDilutionClause,
    prior: &ExactRational,
    existing_shares: Decimal,
    added_shares: Decimal,
    issue_price: Option<Decimal>,
) -> Option<RationalU128> {
    let c_u128 = try_rational_u128(prior)?;
    let share_scale = existing_shares.scale().max(added_shares.scale());
    let o_u128 = decimal_to_scaled_u128(existing_shares, share_scale)?;
    let n_u128 = decimal_to_scaled_u128(added_shares, share_scale)?;

    match issue_price {
        None => stock_split_adjust(c_u128, o_u128, n_u128).ok(),
        Some(price) => {
            let (issue_num, issue_den) = non_negative_decimal_to_u128_rational(price)?;
            adjust_conversion_price(
                clause.into(),
                c_u128,
                o_u128,
                n_u128,
                RationalU128 {
                    num: issue_num,
                    den: issue_den,
                },
            )
            .ok()
        }
    }
}
