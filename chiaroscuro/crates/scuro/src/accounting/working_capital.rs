//! Balance-sheet working-capital liquidity ladder, acid-test inventory quality,
//! and voluntary-reserve-adjusted tangible book value per share (Graham and
//! Dodd, *Security Analysis*, Ch. 42-43, pp. 548-568: U.S. Steel book value,
//! current/quick/cash liquidity ladder, acid-test inventory equivalence, and
//! current-ratio window-dressing).

use std::cmp::Ordering;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::subsidiary_earnings::RationalI128;
use scuro_kernel::working_capital::{
    KernelWorkingCapitalInput, WorkingCapitalKernelError, evaluate_working_capital,
};
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney, ShareQuantity};

fn deserialize_exact_money<'de, D>(deserializer: D) -> Result<Money, D::Error>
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
    Ok(Money::new(raw.amount, raw.currency))
}

fn deserialize_exact_non_negative_money<'de, D>(
    deserializer: D,
) -> Result<NonNegativeMoney, D::Error>
where
    D: Deserializer<'de>,
{
    let money = deserialize_exact_money(deserializer)?;
    NonNegativeMoney::try_from(money).map_err(D::Error::custom)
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

#[allow(clippy::ref_option)] // Required by serde `serialize_with` on `Option<T>` fields.
fn serialize_opt_exact_rational<S>(
    value: &Option<ExactRational>,
    serializer: S,
) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    match value {
        Some(v) => serializer.serialize_some(&v.to_ratio_string()),
        None => serializer.serialize_none(),
    }
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn kernel_u128_ratio_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_per_share_to_exact(
    value: RationalI128,
    money_scale: u32,
    share_scale: u32,
) -> ExactRational {
    if money_scale >= share_scale {
        ExactRational::new_reduced(
            BigInt::from(value.num),
            BigInt::from(value.den) * pow10_bigint(money_scale - share_scale),
        )
    } else {
        ExactRational::new_reduced(
            BigInt::from(value.num) * pow10_bigint(share_scale - money_scale),
            BigInt::from(value.den),
        )
    }
}

fn canonical_money(amount: Decimal, currency: Currency) -> Money {
    let mut normalized = amount.normalize();
    if normalized.is_zero() {
        normalized = Decimal::ZERO;
    }
    Money::new(normalized, currency)
}

fn canonical_non_negative_money(
    amount: Decimal,
    currency: Currency,
) -> Result<NonNegativeMoney, InvalidWorkingCapitalAudit> {
    let mut normalized = amount.normalize();
    if normalized.is_zero() {
        normalized = Decimal::ZERO;
    }
    NonNegativeMoney::new(normalized, currency)
        .map_err(|_| InvalidWorkingCapitalAudit::Monetary(MoneyError::Overflow { currency }))
}

/// Input bundle for [`WorkingCapitalLiquidityAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WorkingCapitalLiquidityInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_and_marketable: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub receivables: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub inventory: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub other_current_assets: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub current_liabilities: NonNegativeMoney,
    /// Common stock plus stated surplus before voluntary-reserve restoration
    /// and intangible deduction.
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub common_capital_and_surplus: Money,
    /// Voluntary surplus reserves treated as common equity (Ch. 42, p. 549).
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub voluntary_reserves: NonNegativeMoney,
    /// Goodwill, patents, trade names, and other intangibles to deduct.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub intangibles: NonNegativeMoney,
    /// Common shares outstanding (must be strictly positive).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub common_shares: ShareQuantity,
}

/// Exact Ch. 42-43 working-capital liquidity ladder, inventory quality ratios,
/// and Graham and Dodd tangible book value per share.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct WorkingCapitalLiquidityAudit {
    currency: Currency,
    total_current_assets: NonNegativeMoney,
    quick_assets: NonNegativeMoney,
    net_working_capital: Money,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    cash_ratio: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    quick_ratio: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    current_ratio: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    inventory_share_of_current_assets: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    inventory_to_working_capital: Option<ExactRational>,
    graham_dodd_tangible_book_equity: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    tangible_book_value_per_share: ExactRational,
}

/// Rejection reasons for [`WorkingCapitalLiquidityAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidWorkingCapitalAudit {
    #[error("common shares outstanding must be strictly positive")]
    ZeroCommonShares,
    #[error("monetary error in working capital audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn check_currency(expected: Currency, actual: Currency) -> Result<(), InvalidWorkingCapitalAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

impl WorkingCapitalLiquidityAudit {
    /// Construct a Ch. 42-43 working-capital liquidity and tangible book-value
    /// audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::working_capital` and
    /// falls back to exact `BigInt` scaled arithmetic if intermediate integers
    /// exceed `u128`/`i128`.
    ///
    /// # Errors
    /// Returns [`InvalidWorkingCapitalAudit::ZeroCommonShares`] on zero common
    /// shares, or [`InvalidWorkingCapitalAudit::Monetary`] on currency
    /// mismatch, magnitude overflow, or exact `Decimal` precision loss in a
    /// returned monetary field.
    pub fn try_new(
        input: &WorkingCapitalLiquidityInput,
    ) -> Result<Self, InvalidWorkingCapitalAudit> {
        let currency = validate_input(input)?;
        if let Some(via_kernel) = try_audit_via_kernel(input, currency)? {
            return Ok(via_kernel);
        }
        evaluate_audit_bigint(input, currency)
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn total_current_assets(&self) -> NonNegativeMoney {
        self.total_current_assets
    }

    #[must_use]
    pub const fn quick_assets(&self) -> NonNegativeMoney {
        self.quick_assets
    }

    #[must_use]
    pub const fn net_working_capital(&self) -> Money {
        self.net_working_capital
    }

    #[must_use]
    pub fn cash_ratio_string(&self) -> Option<String> {
        self.cash_ratio.as_ref().map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn quick_ratio_string(&self) -> Option<String> {
        self.quick_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn current_ratio_string(&self) -> Option<String> {
        self.current_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn inventory_share_of_current_assets_ratio_string(&self) -> Option<String> {
        self.inventory_share_of_current_assets
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn inventory_to_working_capital_ratio_string(&self) -> Option<String> {
        self.inventory_to_working_capital
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub const fn graham_dodd_tangible_book_equity(&self) -> Money {
        self.graham_dodd_tangible_book_equity
    }

    #[must_use]
    pub fn tangible_book_value_per_share_ratio_string(&self) -> String {
        self.tangible_book_value_per_share.to_ratio_string()
    }

    /// Returns `Some(true)` iff `quick_ratio >= 1` (acid-test passed),
    /// `Some(false)` when `quick_ratio < 1`, and `None` when
    /// `current_liabilities == 0`.
    #[must_use]
    pub fn passes_acid_test(&self) -> Option<bool> {
        let one = ExactRational::new_reduced(BigInt::from(1u8), BigInt::from(1u8));
        self.quick_ratio
            .as_ref()
            .map(|qr| qr.cmp(&one) != Ordering::Less)
    }

    /// Returns `Some(true)` iff `current_ratio >= 2`, `Some(false)` when
    /// `current_ratio < 2`, and `None` when `current_liabilities == 0`.
    #[must_use]
    pub fn passes_two_to_one_current_ratio(&self) -> Option<bool> {
        let two = ExactRational::new_reduced(BigInt::from(2u8), BigInt::from(1u8));
        self.current_ratio
            .as_ref()
            .map(|cr| cr.cmp(&two) != Ordering::Less)
    }
}

fn validate_input(
    input: &WorkingCapitalLiquidityInput,
) -> Result<Currency, InvalidWorkingCapitalAudit> {
    let currency = input.cash_and_marketable.currency();
    check_currency(currency, input.receivables.currency())?;
    check_currency(currency, input.inventory.currency())?;
    check_currency(currency, input.other_current_assets.currency())?;
    check_currency(currency, input.current_liabilities.currency())?;
    check_currency(currency, input.common_capital_and_surplus.currency())?;
    check_currency(currency, input.voluntary_reserves.currency())?;
    check_currency(currency, input.intangibles.currency())?;
    if input.common_shares.amount().is_zero() {
        return Err(InvalidWorkingCapitalAudit::ZeroCommonShares);
    }
    Ok(currency)
}

fn common_money_scale(input: &WorkingCapitalLiquidityInput) -> u32 {
    [
        input.cash_and_marketable.amount(),
        input.receivables.amount(),
        input.inventory.amount(),
        input.other_current_assets.amount(),
        input.current_liabilities.amount(),
        input.common_capital_and_surplus.amount(),
        input.voluntary_reserves.amount(),
        input.intangibles.amount(),
    ]
    .into_iter()
    .map(|d| d.normalize().scale())
    .max()
    .unwrap_or(0)
}

fn try_audit_via_kernel(
    input: &WorkingCapitalLiquidityInput,
    currency: Currency,
) -> Result<Option<WorkingCapitalLiquidityAudit>, InvalidWorkingCapitalAudit> {
    let money_scale = common_money_scale(input);
    let shares_norm = input.common_shares.amount().normalize();
    let share_scale = shares_norm.scale();

    let Some(cash) =
        decimal_to_scaled_u128(input.cash_and_marketable.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };
    let Some(receivables) =
        decimal_to_scaled_u128(input.receivables.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };
    let Some(inventory) = decimal_to_scaled_u128(input.inventory.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };
    let Some(other_ca) =
        decimal_to_scaled_u128(input.other_current_assets.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };
    let Some(cl) =
        decimal_to_scaled_u128(input.current_liabilities.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };
    let Some(cap_surplus) = decimal_to_scaled_i128(
        input.common_capital_and_surplus.amount().normalize(),
        money_scale,
    ) else {
        return Ok(None);
    };
    let Some(vol_reserves) =
        decimal_to_scaled_u128(input.voluntary_reserves.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };
    let Some(intangibles) =
        decimal_to_scaled_u128(input.intangibles.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };
    let Some(shares) = decimal_to_scaled_u128(shares_norm, share_scale) else {
        return Ok(None);
    };

    let audit = match evaluate_working_capital(KernelWorkingCapitalInput {
        cash_and_marketable: cash,
        receivables,
        inventory,
        other_current_assets: other_ca,
        current_liabilities: cl,
        common_capital_and_surplus: cap_surplus,
        voluntary_reserves: vol_reserves,
        intangibles,
        common_shares: shares,
    }) {
        Ok(audit) => audit,
        Err(WorkingCapitalKernelError::ZeroCommonShares | WorkingCapitalKernelError::Overflow) => {
            return Ok(None);
        }
    };

    let Some(ca_d) = scaled_u128_to_normalized_decimal(audit.total_current_assets, money_scale)
    else {
        return Ok(None);
    };
    let Some(qa_d) = scaled_u128_to_normalized_decimal(audit.quick_assets, money_scale) else {
        return Ok(None);
    };
    let Some(nwc_d) = scaled_i128_to_normalized_decimal(audit.net_working_capital, money_scale)
    else {
        return Ok(None);
    };
    let Some(tbe_d) =
        scaled_i128_to_normalized_decimal(audit.graham_dodd_tangible_book_equity, money_scale)
    else {
        return Ok(None);
    };

    Ok(Some(WorkingCapitalLiquidityAudit {
        currency,
        total_current_assets: canonical_non_negative_money(ca_d, currency)?,
        quick_assets: canonical_non_negative_money(qa_d, currency)?,
        net_working_capital: canonical_money(nwc_d, currency),
        cash_ratio: audit.cash_ratio.map(kernel_u128_ratio_to_exact),
        quick_ratio: audit.quick_ratio.map(kernel_u128_ratio_to_exact),
        current_ratio: audit.current_ratio.map(kernel_u128_ratio_to_exact),
        inventory_share_of_current_assets: audit
            .inventory_share_of_current_assets
            .map(kernel_u128_ratio_to_exact),
        inventory_to_working_capital: audit
            .inventory_to_working_capital
            .map(kernel_u128_ratio_to_exact),
        graham_dodd_tangible_book_equity: canonical_money(tbe_d, currency),
        tangible_book_value_per_share: kernel_per_share_to_exact(
            audit.tangible_book_value_per_share,
            money_scale,
            share_scale,
        ),
    }))
}

fn decimal_to_scaled_bigint(value: Decimal, scale: u32) -> BigInt {
    let norm = value.normalize();
    let shift = scale - norm.scale();
    BigInt::from(norm.mantissa()) * pow10_bigint(shift)
}

fn bigint_to_decimal(
    value: &BigInt,
    scale: u32,
    currency: Currency,
) -> Result<Decimal, InvalidWorkingCapitalAudit> {
    let dec = ExactRational::new_reduced(value.clone(), pow10_bigint(scale))
        .to_exact_decimal(currency)?;
    Ok(if dec.is_zero() { Decimal::ZERO } else { dec })
}

fn evaluate_audit_bigint(
    input: &WorkingCapitalLiquidityInput,
    currency: Currency,
) -> Result<WorkingCapitalLiquidityAudit, InvalidWorkingCapitalAudit> {
    let money_scale = common_money_scale(input);
    let shares_norm = input.common_shares.amount().normalize();
    let share_scale = shares_norm.scale();
    let zero = BigInt::from(0u8);

    let cash = decimal_to_scaled_bigint(input.cash_and_marketable.amount(), money_scale);
    let receivables = decimal_to_scaled_bigint(input.receivables.amount(), money_scale);
    let inventory = decimal_to_scaled_bigint(input.inventory.amount(), money_scale);
    let other_ca = decimal_to_scaled_bigint(input.other_current_assets.amount(), money_scale);
    let cl = decimal_to_scaled_bigint(input.current_liabilities.amount(), money_scale);
    let cap_surplus =
        decimal_to_scaled_bigint(input.common_capital_and_surplus.amount(), money_scale);
    let vol_reserves = decimal_to_scaled_bigint(input.voluntary_reserves.amount(), money_scale);
    let intangibles = decimal_to_scaled_bigint(input.intangibles.amount(), money_scale);
    let shares = BigInt::from(shares_norm.mantissa());

    let quick_assets = &cash + &receivables;
    let total_ca = &quick_assets + &inventory + &other_ca;
    let nwc = &total_ca - &cl;

    let (cash_ratio, quick_ratio, current_ratio) = if cl == zero {
        (None, None, None)
    } else {
        (
            Some(ExactRational::new_reduced(cash, cl.clone())),
            Some(ExactRational::new_reduced(quick_assets.clone(), cl.clone())),
            Some(ExactRational::new_reduced(total_ca.clone(), cl)),
        )
    };

    let inventory_share_of_current_assets = if total_ca == zero {
        None
    } else {
        Some(ExactRational::new_reduced(
            inventory.clone(),
            total_ca.clone(),
        ))
    };

    let inventory_to_working_capital = if nwc <= zero {
        None
    } else {
        Some(ExactRational::new_reduced(inventory, nwc.clone()))
    };

    let tbe = &cap_surplus + &vol_reserves - &intangibles;
    let tbvps = if money_scale >= share_scale {
        ExactRational::new_reduced(
            tbe.clone(),
            &shares * pow10_bigint(money_scale - share_scale),
        )
    } else {
        ExactRational::new_reduced(&tbe * pow10_bigint(share_scale - money_scale), shares)
    };

    Ok(WorkingCapitalLiquidityAudit {
        currency,
        total_current_assets: canonical_non_negative_money(
            bigint_to_decimal(&total_ca, money_scale, currency)?,
            currency,
        )?,
        quick_assets: canonical_non_negative_money(
            bigint_to_decimal(&quick_assets, money_scale, currency)?,
            currency,
        )?,
        net_working_capital: canonical_money(
            bigint_to_decimal(&nwc, money_scale, currency)?,
            currency,
        ),
        cash_ratio,
        quick_ratio,
        current_ratio,
        inventory_share_of_current_assets,
        inventory_to_working_capital,
        graham_dodd_tangible_book_equity: canonical_money(
            bigint_to_decimal(&tbe, money_scale, currency)?,
            currency,
        ),
        tangible_book_value_per_share: tbvps,
    })
}

#[cfg(test)]
pub(crate) fn try_working_capital_via_kernel_for_test(
    input: &WorkingCapitalLiquidityInput,
) -> Result<Option<WorkingCapitalLiquidityAudit>, InvalidWorkingCapitalAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(crate) fn evaluate_working_capital_fallback_for_test(
    input: &WorkingCapitalLiquidityInput,
) -> Result<WorkingCapitalLiquidityAudit, InvalidWorkingCapitalAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
