//! Dividend payout, plowed-back earnings reinvestment, sustainable book
//! growth, and stock-dividend surplus capitalization conservation (Graham and
//! Dodd, *Security Analysis*, Ch. 29, pp. 377-392; Ch. 30: American Sugar
//! Refining, Atchison, Topeka & Santa Fe vs. Union Pacific 1915-1924).

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::dividend_policy::{
    DividendPolicyKernelError, KernelDividendPolicyInput, evaluate_dividend_policy,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, non_negative_decimal_to_u128_rational,
    scaled_i128_to_normalized_decimal,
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

fn kernel_i128_ratio_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_scaled_u128_ratio_to_exact(value: RationalU128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
}

fn kernel_scaled_i128_ratio_to_exact(value: RationalI128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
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

/// Input bundle for [`DividendPolicyAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DividendPolicyInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub opening_common_book_equity: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub opening_earned_surplus: Money,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub opening_common_shares: ShareQuantity,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub net_income_to_common: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_dividends: NonNegativeMoney,
    /// Non-negative stock dividend rate as a decimal fraction (e.g. `0` for no
    /// stock dividend or `0.10` for a 10% stock dividend).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub stock_dividend_rate: Decimal,
    /// Par or stated value per newly issued stock-dividend share transferred
    /// from earned surplus to stated capital stock.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub capitalized_surplus_per_new_share: NonNegativeMoney,
    /// Pre-stock-dividend share count of a sample holder (`<= opening_common_shares`).
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub sample_holder_shares: ShareQuantity,
}

/// Exact Ch. 29-30 dividend payout, reinvestment, sustainable book growth, and
/// stock-dividend surplus capitalization audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DividendPolicyAudit {
    currency: Currency,
    retained_earnings: Money,
    ending_common_book_equity: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    new_stock_dividend_shares: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_common_shares: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    stock_dividend_surplus_transfer: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    net_earned_surplus_change: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_earned_surplus: ExactRational,
    earned_surplus_depleted: bool,
    #[serde(serialize_with = "serialize_exact_rational")]
    roe: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    payout_ratio: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    retention_ratio: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    dividend_coverage: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    sustainable_book_growth_rate: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    pre_split_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    post_stock_dividend_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    pre_split_ending_bvps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    post_stock_dividend_ending_bvps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    holder_shares_after: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    holder_ownership_before: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    holder_ownership_after: ExactRational,
}

/// Rejection reasons for [`DividendPolicyAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidDividendPolicyAudit {
    #[error("opening common book equity must be strictly positive")]
    ZeroOpeningBookEquity,
    #[error("opening common shares must be strictly positive")]
    ZeroOpeningShares,
    #[error("stock dividend rate must be non-negative")]
    NegativeStockDividendRate,
    #[error("sample holder shares cannot exceed opening common shares")]
    SampleHolderExceedsTotalShares,
    #[error("monetary error in dividend policy audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn check_currency(expected: Currency, actual: Currency) -> Result<(), InvalidDividendPolicyAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

fn validate_input(input: &DividendPolicyInput) -> Result<Currency, InvalidDividendPolicyAudit> {
    let currency = input.opening_common_book_equity.currency();
    check_currency(currency, input.opening_earned_surplus.currency())?;
    check_currency(currency, input.net_income_to_common.currency())?;
    check_currency(currency, input.cash_dividends.currency())?;
    check_currency(currency, input.capitalized_surplus_per_new_share.currency())?;
    if input.opening_common_book_equity.amount().is_zero() {
        return Err(InvalidDividendPolicyAudit::ZeroOpeningBookEquity);
    }
    if input.opening_common_shares.amount().is_zero() {
        return Err(InvalidDividendPolicyAudit::ZeroOpeningShares);
    }
    if input.stock_dividend_rate.is_sign_negative() {
        return Err(InvalidDividendPolicyAudit::NegativeStockDividendRate);
    }
    if input.sample_holder_shares.amount() > input.opening_common_shares.amount() {
        return Err(InvalidDividendPolicyAudit::SampleHolderExceedsTotalShares);
    }
    Ok(currency)
}

impl DividendPolicyAudit {
    /// Evaluate Ch. 29-30 dividend payout, retention, sustainable book growth,
    /// and stock-dividend surplus capitalization conservation.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::dividend_policy` and
    /// transparently falls back to exact arbitrary-precision `BigInt` rational
    /// arithmetic when fixed-width `u128`/`i128` intermediates overflow.
    ///
    /// # Errors
    /// Returns [`InvalidDividendPolicyAudit`] on zero opening book equity,
    /// zero opening shares, negative stock dividend rate, sample holder shares
    /// exceeding opening shares, currency mismatch, or `Decimal`
    /// overflow/inexactness in a returned monetary summary field.
    pub fn try_new(input: &DividendPolicyInput) -> Result<Self, InvalidDividendPolicyAudit> {
        let currency = validate_input(input)?;
        if let Some(via_kernel) = try_audit_via_kernel(input, currency) {
            return Ok(via_kernel);
        }
        evaluate_audit_bigint(input, currency)
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn retained_earnings(&self) -> Money {
        self.retained_earnings
    }

    #[must_use]
    pub const fn ending_common_book_equity(&self) -> Money {
        self.ending_common_book_equity
    }

    #[must_use]
    pub fn new_stock_dividend_shares_ratio_string(&self) -> String {
        self.new_stock_dividend_shares.to_ratio_string()
    }

    #[must_use]
    pub fn ending_common_shares_ratio_string(&self) -> String {
        self.ending_common_shares.to_ratio_string()
    }

    #[must_use]
    pub fn stock_dividend_surplus_transfer_ratio_string(&self) -> String {
        self.stock_dividend_surplus_transfer.to_ratio_string()
    }

    #[must_use]
    pub fn net_earned_surplus_change_ratio_string(&self) -> String {
        self.net_earned_surplus_change.to_ratio_string()
    }

    #[must_use]
    pub fn ending_earned_surplus_ratio_string(&self) -> String {
        self.ending_earned_surplus.to_ratio_string()
    }

    #[must_use]
    pub const fn earned_surplus_depleted(&self) -> bool {
        self.earned_surplus_depleted
    }

    #[must_use]
    pub fn roe_ratio_string(&self) -> String {
        self.roe.to_ratio_string()
    }

    #[must_use]
    pub fn payout_ratio_string(&self) -> Option<String> {
        self.payout_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn retention_ratio_string(&self) -> Option<String> {
        self.retention_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn dividend_coverage_ratio_string(&self) -> Option<String> {
        self.dividend_coverage
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn sustainable_book_growth_rate_ratio_string(&self) -> String {
        self.sustainable_book_growth_rate.to_ratio_string()
    }

    #[must_use]
    pub fn pre_split_eps_ratio_string(&self) -> String {
        self.pre_split_eps.to_ratio_string()
    }

    #[must_use]
    pub fn post_stock_dividend_eps_ratio_string(&self) -> String {
        self.post_stock_dividend_eps.to_ratio_string()
    }

    #[must_use]
    pub fn pre_split_ending_bvps_ratio_string(&self) -> String {
        self.pre_split_ending_bvps.to_ratio_string()
    }

    #[must_use]
    pub fn post_stock_dividend_ending_bvps_ratio_string(&self) -> String {
        self.post_stock_dividend_ending_bvps.to_ratio_string()
    }

    #[must_use]
    pub fn holder_shares_after_ratio_string(&self) -> String {
        self.holder_shares_after.to_ratio_string()
    }

    #[must_use]
    pub fn holder_ownership_before_ratio_string(&self) -> String {
        self.holder_ownership_before.to_ratio_string()
    }

    #[must_use]
    pub fn holder_ownership_after_ratio_string(&self) -> String {
        self.holder_ownership_after.to_ratio_string()
    }
}

fn kernel_audit_to_scuro(
    audit: &scuro_kernel::dividend_policy::KernelDividendPolicyAudit,
    money_scale: u32,
    share_scale: u32,
    currency: Currency,
) -> Option<DividendPolicyAudit> {
    let ret_d = scaled_i128_to_normalized_decimal(audit.retained_earnings, money_scale)?;
    let end_eq_d = scaled_i128_to_normalized_decimal(audit.ending_common_book_equity, money_scale)?;

    Some(DividendPolicyAudit {
        currency,
        retained_earnings: canonical_money(ret_d, currency),
        ending_common_book_equity: canonical_money(end_eq_d, currency),
        new_stock_dividend_shares: kernel_scaled_u128_ratio_to_exact(
            audit.new_stock_dividend_shares,
            share_scale,
        ),
        ending_common_shares: kernel_scaled_u128_ratio_to_exact(
            audit.ending_common_shares,
            share_scale,
        ),
        stock_dividend_surplus_transfer: kernel_scaled_u128_ratio_to_exact(
            audit.stock_dividend_surplus_transfer,
            money_scale,
        ),
        net_earned_surplus_change: kernel_scaled_i128_ratio_to_exact(
            audit.net_earned_surplus_change,
            money_scale,
        ),
        ending_earned_surplus: kernel_scaled_i128_ratio_to_exact(
            audit.ending_earned_surplus,
            money_scale,
        ),
        earned_surplus_depleted: audit.earned_surplus_depleted,
        roe: kernel_i128_ratio_to_exact(audit.roe),
        payout_ratio: audit.payout_ratio.map(kernel_u128_ratio_to_exact),
        retention_ratio: audit.retention_ratio.map(kernel_i128_ratio_to_exact),
        dividend_coverage: audit.dividend_coverage.map(kernel_u128_ratio_to_exact),
        sustainable_book_growth_rate: kernel_i128_ratio_to_exact(
            audit.sustainable_book_growth_rate,
        ),
        pre_split_eps: kernel_per_share_to_exact(audit.pre_split_eps, money_scale, share_scale),
        post_stock_dividend_eps: kernel_per_share_to_exact(
            audit.post_stock_dividend_eps,
            money_scale,
            share_scale,
        ),
        pre_split_ending_bvps: kernel_per_share_to_exact(
            audit.pre_split_ending_bvps,
            money_scale,
            share_scale,
        ),
        post_stock_dividend_ending_bvps: kernel_per_share_to_exact(
            audit.post_stock_dividend_ending_bvps,
            money_scale,
            share_scale,
        ),
        holder_shares_after: kernel_scaled_u128_ratio_to_exact(
            audit.holder_shares_after,
            share_scale,
        ),
        holder_ownership_before: kernel_u128_ratio_to_exact(audit.holder_ownership_before),
        holder_ownership_after: kernel_u128_ratio_to_exact(audit.holder_ownership_after),
    })
}

fn try_audit_via_kernel(
    input: &DividendPolicyInput,
    currency: Currency,
) -> Option<DividendPolicyAudit> {
    let sh_open_norm = input.opening_common_shares.amount().normalize();
    let sh_hold_norm = input.sample_holder_shares.amount().normalize();
    let share_scale = sh_open_norm.scale().max(sh_hold_norm.scale());

    let cap_norm = input.capitalized_surplus_per_new_share.amount().normalize();
    let cap_min_money_scale = share_scale.checked_add(cap_norm.scale())?;
    let money_scale = input
        .opening_common_book_equity
        .amount()
        .normalize()
        .scale()
        .max(input.opening_earned_surplus.amount().normalize().scale())
        .max(input.net_income_to_common.amount().normalize().scale())
        .max(input.cash_dividends.amount().normalize().scale())
        .max(cap_min_money_scale);
    let cap_per_share_scale = money_scale - share_scale;

    let opening_common_book_equity = decimal_to_scaled_u128(
        input.opening_common_book_equity.amount().normalize(),
        money_scale,
    )?;
    let opening_earned_surplus = decimal_to_scaled_i128(
        input.opening_earned_surplus.amount().normalize(),
        money_scale,
    )?;
    let opening_common_shares = decimal_to_scaled_u128(sh_open_norm, share_scale)?;
    let net_income_to_common =
        decimal_to_scaled_i128(input.net_income_to_common.amount().normalize(), money_scale)?;
    let cash_dividends =
        decimal_to_scaled_u128(input.cash_dividends.amount().normalize(), money_scale)?;
    let (stock_dividend_num, stock_dividend_den) =
        non_negative_decimal_to_u128_rational(input.stock_dividend_rate)?;
    let capitalized_surplus_per_new_share = decimal_to_scaled_u128(cap_norm, cap_per_share_scale)?;
    let sample_holder_shares = decimal_to_scaled_u128(sh_hold_norm, share_scale)?;

    let audit = match evaluate_dividend_policy(KernelDividendPolicyInput {
        opening_common_book_equity,
        opening_earned_surplus,
        opening_common_shares,
        net_income_to_common,
        cash_dividends,
        stock_dividend_num,
        stock_dividend_den,
        capitalized_surplus_per_new_share,
        sample_holder_shares,
    }) {
        Ok(audit) => audit,
        Err(
            DividendPolicyKernelError::ZeroOpeningBookEquity
            | DividendPolicyKernelError::ZeroOpeningShares
            | DividendPolicyKernelError::ZeroStockDividendDenominator
            | DividendPolicyKernelError::SampleHolderExceedsTotalShares
            | DividendPolicyKernelError::Overflow,
        ) => return None,
    };

    kernel_audit_to_scuro(&audit, money_scale, share_scale, currency)
}

fn evaluate_audit_bigint(
    input: &DividendPolicyInput,
    currency: Currency,
) -> Result<DividendPolicyAudit, InvalidDividendPolicyAudit> {
    let open_eq = ExactRational::from_decimal(input.opening_common_book_equity.amount());
    let open_surplus = ExactRational::from_decimal(input.opening_earned_surplus.amount());
    let open_sh = ExactRational::from_decimal(input.opening_common_shares.amount());
    let ni = ExactRational::from_decimal(input.net_income_to_common.amount());
    let cash_div = ExactRational::from_decimal(input.cash_dividends.amount());
    let sd_rate = ExactRational::from_decimal(input.stock_dividend_rate);
    let cap_per_sh = ExactRational::from_decimal(input.capitalized_surplus_per_new_share.amount());
    let holder_sh = ExactRational::from_decimal(input.sample_holder_shares.amount());

    let retained = ni.sub(&cash_div);
    let ending_eq = open_eq.add(&retained);

    let new_sh = open_sh.mul(&sd_rate);
    let ending_sh = open_sh.add(&new_sh);
    let transfer = new_sh.mul(&cap_per_sh);
    let net_surplus_change = retained.sub(&transfer);
    let ending_surplus = open_surplus.add(&net_surplus_change);
    let earned_surplus_depleted = net_surplus_change.is_negative();

    let roe = ni
        .div(&open_eq)
        .ok_or(InvalidDividendPolicyAudit::ZeroOpeningBookEquity)?;
    let (payout_ratio, retention_ratio) = if ni.is_positive() {
        (cash_div.div(&ni), retained.div(&ni))
    } else {
        (None, None)
    };
    let dividend_coverage = if cash_div.is_positive() && !ni.is_negative() {
        ni.div(&cash_div)
    } else {
        None
    };
    let sustainable_book_growth_rate = retained
        .div(&open_eq)
        .ok_or(InvalidDividendPolicyAudit::ZeroOpeningBookEquity)?;

    let pre_split_eps = ni
        .div(&open_sh)
        .ok_or(InvalidDividendPolicyAudit::ZeroOpeningShares)?;
    let post_stock_dividend_eps = ni
        .div(&ending_sh)
        .ok_or(InvalidDividendPolicyAudit::ZeroOpeningShares)?;
    let pre_split_ending_bvps = ending_eq
        .div(&open_sh)
        .ok_or(InvalidDividendPolicyAudit::ZeroOpeningShares)?;
    let post_stock_dividend_ending_bvps = ending_eq
        .div(&ending_sh)
        .ok_or(InvalidDividendPolicyAudit::ZeroOpeningShares)?;

    let holder_shares_after = holder_sh.add(&holder_sh.mul(&sd_rate));
    let holder_ownership_before = holder_sh
        .div(&open_sh)
        .ok_or(InvalidDividendPolicyAudit::ZeroOpeningShares)?;
    let holder_ownership_after = holder_shares_after
        .div(&ending_sh)
        .ok_or(InvalidDividendPolicyAudit::ZeroOpeningShares)?;

    Ok(DividendPolicyAudit {
        currency,
        retained_earnings: canonical_money(retained.to_exact_decimal(currency)?, currency),
        ending_common_book_equity: canonical_money(ending_eq.to_exact_decimal(currency)?, currency),
        new_stock_dividend_shares: new_sh,
        ending_common_shares: ending_sh,
        stock_dividend_surplus_transfer: transfer,
        net_earned_surplus_change: net_surplus_change,
        ending_earned_surplus: ending_surplus,
        earned_surplus_depleted,
        roe,
        payout_ratio,
        retention_ratio,
        dividend_coverage,
        sustainable_book_growth_rate,
        pre_split_eps,
        post_stock_dividend_eps,
        pre_split_ending_bvps,
        post_stock_dividend_ending_bvps,
        holder_shares_after,
        holder_ownership_before,
        holder_ownership_after,
    })
}

#[cfg(test)]
pub(crate) fn try_dividend_policy_via_kernel_for_test(
    input: &DividendPolicyInput,
) -> Result<Option<DividendPolicyAudit>, InvalidDividendPolicyAudit> {
    let currency = validate_input(input)?;
    Ok(try_audit_via_kernel(input, currency))
}

#[cfg(test)]
pub(crate) fn evaluate_dividend_policy_fallback_for_test(
    input: &DividendPolicyInput,
) -> Result<DividendPolicyAudit, InvalidDividendPolicyAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
