//! Source-of-income decomposition and high-cost vs. low-cost operating-margin
//! leverage (Graham and Dodd, *Security Analysis*, Ch. 41, pp. 524-531:
//! Company A/B/C copper-producer cost-interest equivalence, Northern Pipe Line
//! 1923-1925, Lackawanna Securities 1931, and Tobacco Products Corp. 1931).

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::income_source::{
    IncomeSourceKernelError, KernelIncomeSourceInput, evaluate_income_source,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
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

fn kernel_i128_ratio_to_exact(value: RationalI128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_scaled_i128_ratio_to_exact(value: RationalI128, scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(scale),
    )
}

fn kernel_per_share_i128_to_exact(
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

fn kernel_per_share_u128_to_exact(
    value: RationalU128,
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

fn canonical_decimal(value: Decimal) -> Decimal {
    let normalized = value.normalize();
    if normalized.is_zero() {
        Decimal::ZERO
    } else {
        normalized
    }
}

fn canonical_money(amount: Decimal, currency: Currency) -> Money {
    Money::new(canonical_decimal(amount), currency)
}

fn canonical_non_negative_money(
    amount: Decimal,
    currency: Currency,
) -> Result<NonNegativeMoney, InvalidIncomeSourceAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidIncomeSourceAudit::Monetary(MoneyError::Overflow { currency }))
}

/// Input bundle for [`IncomeSourceAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IncomeSourceInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub operating_revenue: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub operating_costs: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub senior_fixed_charges: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub passive_investment_income: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub operating_book_capital: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub passive_investment_assets: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub common_shares: ShareQuantity,
    /// Counterfactual fractional selling-price shift at constant physical
    /// output (e.g., `0.3` for a +30% price rise or `-0.2` for a -20% drop).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub selling_price_shift: Decimal,
}

/// Exact Ch. 41 source-of-income decomposition and operating-cost leverage
/// audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IncomeSourceAudit {
    currency: Currency,
    operating_profit: Money,
    total_hurdle_burden: NonNegativeMoney,
    common_operating_earnings: Money,
    total_common_earnings: Money,
    total_book_capital: NonNegativeMoney,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    operating_margin: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    net_operating_margin: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    price_leverage_multiplier: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    shifted_common_operating_earnings: ExactRational,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    shifted_earnings_change_pct: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    operating_earnings_share: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    passive_earnings_share: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    operating_return_on_operating_capital: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    passive_investment_yield: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    blended_return_on_total_capital: Option<ExactRational>,
    #[serde(serialize_with = "serialize_exact_rational")]
    operating_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    passive_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    passive_assets_per_share: ExactRational,
}

/// Rejection reasons for [`IncomeSourceAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidIncomeSourceAudit {
    #[error("common shares outstanding must be strictly positive")]
    ZeroCommonShares,
    #[error("monetary error in income source audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn check_currency(expected: Currency, actual: Currency) -> Result<(), InvalidIncomeSourceAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

fn validate_input(input: &IncomeSourceInput) -> Result<Currency, InvalidIncomeSourceAudit> {
    let currency = input.operating_revenue.currency();
    check_currency(currency, input.operating_costs.currency())?;
    check_currency(currency, input.senior_fixed_charges.currency())?;
    check_currency(currency, input.passive_investment_income.currency())?;
    check_currency(currency, input.operating_book_capital.currency())?;
    check_currency(currency, input.passive_investment_assets.currency())?;
    if input.common_shares.amount().is_zero() {
        return Err(InvalidIncomeSourceAudit::ZeroCommonShares);
    }
    Ok(currency)
}

impl IncomeSourceAudit {
    /// Evaluate Ch. 41 operating-vs-passive source-of-income decomposition and
    /// high-cost vs. low-cost operating-margin leverage.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::income_source` and
    /// transparently falls back to exact arbitrary-precision `BigInt` rational
    /// arithmetic when fixed-width `u128`/`i128` intermediates overflow.
    ///
    /// # Errors
    /// Returns [`InvalidIncomeSourceAudit`] on zero common shares, currency
    /// mismatch, or `Decimal` overflow/inexactness in a returned monetary
    /// summary field.
    pub fn try_new(input: &IncomeSourceInput) -> Result<Self, InvalidIncomeSourceAudit> {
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
    pub const fn operating_profit(&self) -> Money {
        self.operating_profit
    }

    #[must_use]
    pub const fn total_hurdle_burden(&self) -> NonNegativeMoney {
        self.total_hurdle_burden
    }

    #[must_use]
    pub const fn common_operating_earnings(&self) -> Money {
        self.common_operating_earnings
    }

    #[must_use]
    pub const fn total_common_earnings(&self) -> Money {
        self.total_common_earnings
    }

    #[must_use]
    pub const fn total_book_capital(&self) -> NonNegativeMoney {
        self.total_book_capital
    }

    #[must_use]
    pub fn operating_margin_ratio_string(&self) -> Option<String> {
        self.operating_margin
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn net_operating_margin_ratio_string(&self) -> Option<String> {
        self.net_operating_margin
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn price_leverage_multiplier_ratio_string(&self) -> Option<String> {
        self.price_leverage_multiplier
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn shifted_common_operating_earnings_ratio_string(&self) -> String {
        self.shifted_common_operating_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn shifted_earnings_change_pct_ratio_string(&self) -> Option<String> {
        self.shifted_earnings_change_pct
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn operating_earnings_share_ratio_string(&self) -> Option<String> {
        self.operating_earnings_share
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn passive_earnings_share_ratio_string(&self) -> Option<String> {
        self.passive_earnings_share
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn operating_return_on_operating_capital_ratio_string(&self) -> Option<String> {
        self.operating_return_on_operating_capital
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn passive_investment_yield_ratio_string(&self) -> Option<String> {
        self.passive_investment_yield
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn blended_return_on_total_capital_ratio_string(&self) -> Option<String> {
        self.blended_return_on_total_capital
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn operating_eps_ratio_string(&self) -> String {
        self.operating_eps.to_ratio_string()
    }

    #[must_use]
    pub fn passive_eps_ratio_string(&self) -> String {
        self.passive_eps.to_ratio_string()
    }

    #[must_use]
    pub fn total_eps_ratio_string(&self) -> String {
        self.total_eps.to_ratio_string()
    }

    #[must_use]
    pub fn passive_assets_per_share_ratio_string(&self) -> String {
        self.passive_assets_per_share.to_ratio_string()
    }
}

fn kernel_audit_to_scuro(
    audit: &scuro_kernel::income_source::KernelIncomeSourceAudit,
    money_scale: u32,
    share_scale: u32,
    currency: Currency,
) -> Result<Option<IncomeSourceAudit>, InvalidIncomeSourceAudit> {
    let Some(op_prof) = scaled_i128_to_normalized_decimal(audit.operating_profit, money_scale)
    else {
        return Ok(None);
    };
    let Some(hurdle) = scaled_u128_to_normalized_decimal(audit.total_hurdle_burden, money_scale)
    else {
        return Ok(None);
    };
    let Some(com_op) =
        scaled_i128_to_normalized_decimal(audit.common_operating_earnings, money_scale)
    else {
        return Ok(None);
    };
    let Some(tot_com) = scaled_i128_to_normalized_decimal(audit.total_common_earnings, money_scale)
    else {
        return Ok(None);
    };
    let Some(tot_cap) = scaled_u128_to_normalized_decimal(audit.total_book_capital, money_scale)
    else {
        return Ok(None);
    };

    Ok(Some(IncomeSourceAudit {
        currency,
        operating_profit: canonical_money(op_prof, currency),
        total_hurdle_burden: canonical_non_negative_money(hurdle, currency)?,
        common_operating_earnings: canonical_money(com_op, currency),
        total_common_earnings: canonical_money(tot_com, currency),
        total_book_capital: canonical_non_negative_money(tot_cap, currency)?,
        operating_margin: audit.operating_margin.map(kernel_i128_ratio_to_exact),
        net_operating_margin: audit.net_operating_margin.map(kernel_i128_ratio_to_exact),
        price_leverage_multiplier: audit
            .price_leverage_multiplier
            .map(kernel_u128_ratio_to_exact),
        shifted_common_operating_earnings: kernel_scaled_i128_ratio_to_exact(
            audit.shifted_common_operating_earnings,
            money_scale,
        ),
        shifted_earnings_change_pct: audit
            .shifted_earnings_change_pct
            .map(kernel_i128_ratio_to_exact),
        operating_earnings_share: audit
            .operating_earnings_share
            .map(kernel_i128_ratio_to_exact),
        passive_earnings_share: audit.passive_earnings_share.map(kernel_i128_ratio_to_exact),
        operating_return_on_operating_capital: audit
            .operating_return_on_operating_capital
            .map(kernel_i128_ratio_to_exact),
        passive_investment_yield: audit
            .passive_investment_yield
            .map(kernel_i128_ratio_to_exact),
        blended_return_on_total_capital: audit
            .blended_return_on_total_capital
            .map(kernel_i128_ratio_to_exact),
        operating_eps: kernel_per_share_i128_to_exact(
            audit.operating_eps,
            money_scale,
            share_scale,
        ),
        passive_eps: kernel_per_share_i128_to_exact(audit.passive_eps, money_scale, share_scale),
        total_eps: kernel_per_share_i128_to_exact(audit.total_eps, money_scale, share_scale),
        passive_assets_per_share: kernel_per_share_u128_to_exact(
            audit.passive_assets_per_share,
            money_scale,
            share_scale,
        ),
    }))
}

fn try_audit_via_kernel(
    input: &IncomeSourceInput,
    currency: Currency,
) -> Result<Option<IncomeSourceAudit>, InvalidIncomeSourceAudit> {
    let sh_norm = input.common_shares.amount().normalize();
    let share_scale = sh_norm.scale();
    let money_scale = input
        .operating_revenue
        .amount()
        .normalize()
        .scale()
        .max(input.operating_costs.amount().normalize().scale())
        .max(input.senior_fixed_charges.amount().normalize().scale())
        .max(input.passive_investment_income.amount().normalize().scale())
        .max(input.operating_book_capital.amount().normalize().scale())
        .max(input.passive_investment_assets.amount().normalize().scale());

    let Some(operating_revenue) =
        decimal_to_scaled_u128(input.operating_revenue.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };
    let Some(operating_costs) =
        decimal_to_scaled_u128(input.operating_costs.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };
    let Some(senior_fixed_charges) =
        decimal_to_scaled_u128(input.senior_fixed_charges.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };
    let Some(passive_investment_income) = decimal_to_scaled_i128(
        input.passive_investment_income.amount().normalize(),
        money_scale,
    ) else {
        return Ok(None);
    };
    let Some(operating_book_capital) = decimal_to_scaled_u128(
        input.operating_book_capital.amount().normalize(),
        money_scale,
    ) else {
        return Ok(None);
    };
    let Some(passive_investment_assets) = decimal_to_scaled_u128(
        input.passive_investment_assets.amount().normalize(),
        money_scale,
    ) else {
        return Ok(None);
    };
    let Some(common_shares) = decimal_to_scaled_u128(sh_norm, share_scale) else {
        return Ok(None);
    };

    let shift_norm = input.selling_price_shift.normalize();
    let selling_price_shift_num = shift_norm.mantissa();
    let Some(selling_price_shift_den) = 10_u128.checked_pow(shift_norm.scale()) else {
        return Ok(None);
    };

    let audit = match evaluate_income_source(KernelIncomeSourceInput {
        operating_revenue,
        operating_costs,
        senior_fixed_charges,
        passive_investment_income,
        operating_book_capital,
        passive_investment_assets,
        common_shares,
        selling_price_shift_num,
        selling_price_shift_den,
    }) {
        Ok(audit) => audit,
        Err(
            IncomeSourceKernelError::ZeroCommonShares
            | IncomeSourceKernelError::ZeroShiftDenominator
            | IncomeSourceKernelError::Overflow,
        ) => return Ok(None),
    };

    kernel_audit_to_scuro(&audit, money_scale, share_scale, currency)
}

fn evaluate_audit_bigint(
    input: &IncomeSourceInput,
    currency: Currency,
) -> Result<IncomeSourceAudit, InvalidIncomeSourceAudit> {
    let rev = ExactRational::from_decimal(input.operating_revenue.amount());
    let costs = ExactRational::from_decimal(input.operating_costs.amount());
    let senior = ExactRational::from_decimal(input.senior_fixed_charges.amount());
    let passive_inc = ExactRational::from_decimal(input.passive_investment_income.amount());
    let op_cap = ExactRational::from_decimal(input.operating_book_capital.amount());
    let passive_assets = ExactRational::from_decimal(input.passive_investment_assets.amount());
    let shares = ExactRational::from_decimal(input.common_shares.amount());
    let shift = ExactRational::from_decimal(input.selling_price_shift);

    let operating_profit = rev.sub(&costs);
    let total_hurdle = costs.add(&senior);
    let common_op = rev.sub(&total_hurdle);
    let total_com = common_op.add(&passive_inc);
    let total_cap = op_cap.add(&passive_assets);

    let operating_margin = if rev.is_positive() {
        operating_profit.div(&rev)
    } else {
        None
    };
    let net_operating_margin = if rev.is_positive() {
        common_op.div(&rev)
    } else {
        None
    };

    let (price_leverage_multiplier, shifted_earnings_change_pct) = if common_op.is_positive() {
        let mult = rev.div(&common_op);
        let pct = mult.as_ref().map(|m| m.mul(&shift));
        (mult, pct)
    } else {
        (None, None)
    };
    let shifted_common_operating_earnings = common_op.add(&rev.mul(&shift));

    let (operating_earnings_share, passive_earnings_share) = if total_com.is_positive() {
        (common_op.div(&total_com), passive_inc.div(&total_com))
    } else {
        (None, None)
    };

    let operating_return_on_operating_capital = if op_cap.is_positive() {
        common_op.div(&op_cap)
    } else {
        None
    };
    let passive_investment_yield = if passive_assets.is_positive() {
        passive_inc.div(&passive_assets)
    } else {
        None
    };
    let blended_return_on_total_capital = if total_cap.is_positive() {
        total_com.div(&total_cap)
    } else {
        None
    };

    let operating_eps = common_op
        .div(&shares)
        .ok_or(InvalidIncomeSourceAudit::ZeroCommonShares)?;
    let passive_eps = passive_inc
        .div(&shares)
        .ok_or(InvalidIncomeSourceAudit::ZeroCommonShares)?;
    let total_eps = total_com
        .div(&shares)
        .ok_or(InvalidIncomeSourceAudit::ZeroCommonShares)?;
    let passive_assets_per_share = passive_assets
        .div(&shares)
        .ok_or(InvalidIncomeSourceAudit::ZeroCommonShares)?;

    Ok(IncomeSourceAudit {
        currency,
        operating_profit: canonical_money(operating_profit.to_exact_decimal(currency)?, currency),
        total_hurdle_burden: canonical_non_negative_money(
            total_hurdle.to_exact_decimal(currency)?,
            currency,
        )?,
        common_operating_earnings: canonical_money(common_op.to_exact_decimal(currency)?, currency),
        total_common_earnings: canonical_money(total_com.to_exact_decimal(currency)?, currency),
        total_book_capital: canonical_non_negative_money(
            total_cap.to_exact_decimal(currency)?,
            currency,
        )?,
        operating_margin,
        net_operating_margin,
        price_leverage_multiplier,
        shifted_common_operating_earnings,
        shifted_earnings_change_pct,
        operating_earnings_share,
        passive_earnings_share,
        operating_return_on_operating_capital,
        passive_investment_yield,
        blended_return_on_total_capital,
        operating_eps,
        passive_eps,
        total_eps,
        passive_assets_per_share,
    })
}

#[cfg(test)]
pub(crate) fn try_income_source_via_kernel_for_test(
    input: &IncomeSourceInput,
) -> Result<Option<IncomeSourceAudit>, InvalidIncomeSourceAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(crate) fn evaluate_income_source_fallback_for_test(
    input: &IncomeSourceInput,
) -> Result<IncomeSourceAudit, InvalidIncomeSourceAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
