//! Nonrecurrent income restatement and asymmetric surplus-routing audit
//! (Graham and Dodd, *Security Analysis*, Ch. 31, pp. 412-423: Manhattan
//! Electrical Supply 1926, Gulf Oil 1932, U.S. Steel 1931, United Merchants
//! 1938).

use std::fmt;

use num_bigint::BigInt;
use num_traits::Signed as _;
use rust_decimal::Decimal;
use scuro_kernel::nonrecurrent::{
    KernelItemBooking, KernelItemNature, KernelSpecialItem,
    MAX_NONRECURRENT_ITEMS as KERNEL_MAX_NONRECURRENT_ITEMS, NonrecurrentKernelError,
    evaluate_nonrecurrent_audit,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, scaled_i128_to_normalized_decimal, scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum disclosed special items admitted in one [`NonrecurrentEarningsAudit`].
pub const MAX_NONRECURRENT_ITEMS: usize = KERNEL_MAX_NONRECURRENT_ITEMS;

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
) -> Result<NonNegativeMoney, InvalidNonrecurrentEarningsAudit> {
    let mut normalized = amount.normalize();
    if normalized.is_zero() {
        normalized = Decimal::ZERO;
    }
    NonNegativeMoney::new(normalized, currency)
        .map_err(|_| InvalidNonrecurrentEarningsAudit::Monetary(MoneyError::Overflow { currency }))
}

/// Where management booked a disclosed item.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ItemBooking {
    IncludedInIncome,
    DirectToSurplus,
}

impl From<ItemBooking> for KernelItemBooking {
    fn from(value: ItemBooking) -> Self {
        match value {
            ItemBooking::IncludedInIncome => Self::IncludedInIncome,
            ItemBooking::DirectToSurplus => Self::DirectToSurplus,
        }
    }
}

/// Analytical recurrence classification of a disclosed item.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum ItemNature {
    Nonrecurrent,
    OperatingRecurring,
}

impl From<ItemNature> for KernelItemNature {
    fn from(value: ItemNature) -> Self {
        match value {
            ItemNature::Nonrecurrent => Self::Nonrecurrent,
            ItemNature::OperatingRecurring => Self::OperatingRecurring,
        }
    }
}

/// One disclosed income-account or direct-to-surplus item.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SpecialItemSpec {
    /// Signed amount (positive for gains/credits, negative for losses/charges).
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub amount: Money,
    pub booking: ItemBooking,
    pub nature: ItemNature,
}

fn deserialize_bounded_items<'de, D>(deserializer: D) -> Result<Vec<SpecialItemSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct ItemsVisitor;

    impl<'de> Visitor<'de> for ItemsVisitor {
        type Value = Vec<SpecialItemSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a sequence of at most {MAX_NONRECURRENT_ITEMS} special items"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element::<SpecialItemSpec>()? {
                if items.len() >= MAX_NONRECURRENT_ITEMS {
                    return Err(A::Error::custom(format!(
                        "nonrecurrent earnings audit exceeds maximum of {MAX_NONRECURRENT_ITEMS} items"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(ItemsVisitor)
}

/// Input bundle for [`NonrecurrentEarningsAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NonrecurrentEarningsInput {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_net_income: Money,
    #[serde(deserialize_with = "deserialize_bounded_items")]
    pub items: Vec<SpecialItemSpec>,
}

/// Exact Ch. 31 nonrecurrent earnings restatement and asymmetric
/// surplus-routing audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct NonrecurrentEarningsAudit {
    currency: Currency,
    item_count: usize,
    distorting_item_count: usize,
    reported_net_income: Money,
    income_nonrecurrent_total: Money,
    income_operating_total: Money,
    surplus_operating_total: Money,
    surplus_nonrecurrent_total: Money,
    total_special_items_net: Money,
    total_direct_surplus_net: Money,
    recurring_operating_earnings: Money,
    all_inclusive_earnings: Money,
    headline_overstatement: Money,
    asymmetric_cherry_picking: bool,
    profit_sign_reversal: bool,
    max_abs_distortion_item: NonNegativeMoney,
    max_abs_distortion_index: Option<usize>,
}

/// Rejection reasons for [`NonrecurrentEarningsAudit::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidNonrecurrentEarningsAudit {
    #[error("nonrecurrent earnings audit has {count} items, exceeding maximum {max}")]
    TooManyItems { count: usize, max: usize },
    #[error("monetary error in nonrecurrent earnings audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidNonrecurrentEarningsAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

impl NonrecurrentEarningsAudit {
    /// Construct a Ch. 31 nonrecurrent earnings restatement and asymmetric
    /// surplus-routing audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::nonrecurrent` and falls
    /// back to exact `BigInt` scaled arithmetic if intermediate integer values
    /// exceed `i128`.
    ///
    /// # Errors
    /// Returns [`InvalidNonrecurrentEarningsAudit::TooManyItems`] on oversized
    /// item slices, or [`InvalidNonrecurrentEarningsAudit::Monetary`] on
    /// currency mismatch, magnitude overflow, or exact `Decimal` precision loss
    /// in a returned monetary field.
    pub fn try_new(
        input: &NonrecurrentEarningsInput,
    ) -> Result<Self, InvalidNonrecurrentEarningsAudit> {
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
    pub const fn item_count(&self) -> usize {
        self.item_count
    }

    #[must_use]
    pub const fn distorting_item_count(&self) -> usize {
        self.distorting_item_count
    }

    #[must_use]
    pub const fn reported_net_income(&self) -> Money {
        self.reported_net_income
    }

    #[must_use]
    pub const fn income_nonrecurrent_total(&self) -> Money {
        self.income_nonrecurrent_total
    }

    #[must_use]
    pub const fn income_operating_total(&self) -> Money {
        self.income_operating_total
    }

    #[must_use]
    pub const fn surplus_operating_total(&self) -> Money {
        self.surplus_operating_total
    }

    #[must_use]
    pub const fn surplus_nonrecurrent_total(&self) -> Money {
        self.surplus_nonrecurrent_total
    }

    #[must_use]
    pub const fn total_special_items_net(&self) -> Money {
        self.total_special_items_net
    }

    #[must_use]
    pub const fn total_direct_surplus_net(&self) -> Money {
        self.total_direct_surplus_net
    }

    #[must_use]
    pub const fn recurring_operating_earnings(&self) -> Money {
        self.recurring_operating_earnings
    }

    #[must_use]
    pub const fn all_inclusive_earnings(&self) -> Money {
        self.all_inclusive_earnings
    }

    #[must_use]
    pub const fn headline_overstatement(&self) -> Money {
        self.headline_overstatement
    }

    #[must_use]
    pub const fn asymmetric_cherry_picking(&self) -> bool {
        self.asymmetric_cherry_picking
    }

    #[must_use]
    pub const fn profit_sign_reversal(&self) -> bool {
        self.profit_sign_reversal
    }

    #[must_use]
    pub const fn max_abs_distortion_item(&self) -> NonNegativeMoney {
        self.max_abs_distortion_item
    }

    #[must_use]
    pub const fn max_abs_distortion_index(&self) -> Option<usize> {
        self.max_abs_distortion_index
    }
}

fn validate_input(
    input: &NonrecurrentEarningsInput,
) -> Result<Currency, InvalidNonrecurrentEarningsAudit> {
    if input.items.len() > MAX_NONRECURRENT_ITEMS {
        return Err(InvalidNonrecurrentEarningsAudit::TooManyItems {
            count: input.items.len(),
            max: MAX_NONRECURRENT_ITEMS,
        });
    }
    let currency = input.reported_net_income.currency();
    for item in &input.items {
        check_currency(currency, item.amount.currency())?;
    }
    Ok(currency)
}

fn common_scale(input: &NonrecurrentEarningsInput) -> u32 {
    let mut scale = input.reported_net_income.amount().normalize().scale();
    for item in &input.items {
        scale = scale.max(item.amount.amount().normalize().scale());
    }
    scale
}

fn try_audit_via_kernel(
    input: &NonrecurrentEarningsInput,
    currency: Currency,
) -> Result<Option<NonrecurrentEarningsAudit>, InvalidNonrecurrentEarningsAudit> {
    let scale = common_scale(input);
    let Some(reported) =
        decimal_to_scaled_i128(input.reported_net_income.amount().normalize(), scale)
    else {
        return Ok(None);
    };
    let mut kernel_items = Vec::with_capacity(input.items.len());
    for item in &input.items {
        let Some(amount) = decimal_to_scaled_i128(item.amount.amount().normalize(), scale) else {
            return Ok(None);
        };
        kernel_items.push(KernelSpecialItem {
            amount,
            booking: item.booking.into(),
            nature: item.nature.into(),
        });
    }

    let audit = match evaluate_nonrecurrent_audit(reported, &kernel_items) {
        Ok(audit) => audit,
        Err(NonrecurrentKernelError::TooManyItems | NonrecurrentKernelError::Overflow) => {
            return Ok(None);
        }
    };

    let Some(reported_d) = scaled_i128_to_normalized_decimal(audit.reported_net_income, scale)
    else {
        return Ok(None);
    };
    let Some(inc_nonrec_d) =
        scaled_i128_to_normalized_decimal(audit.income_nonrecurrent_total, scale)
    else {
        return Ok(None);
    };
    let Some(inc_oper_d) = scaled_i128_to_normalized_decimal(audit.income_operating_total, scale)
    else {
        return Ok(None);
    };
    let Some(sur_oper_d) = scaled_i128_to_normalized_decimal(audit.surplus_operating_total, scale)
    else {
        return Ok(None);
    };
    let Some(sur_nonrec_d) =
        scaled_i128_to_normalized_decimal(audit.surplus_nonrecurrent_total, scale)
    else {
        return Ok(None);
    };
    let Some(special_d) = scaled_i128_to_normalized_decimal(audit.total_special_items_net, scale)
    else {
        return Ok(None);
    };
    let Some(surplus_d) = scaled_i128_to_normalized_decimal(audit.total_direct_surplus_net, scale)
    else {
        return Ok(None);
    };
    let Some(recurring_d) =
        scaled_i128_to_normalized_decimal(audit.recurring_operating_earnings, scale)
    else {
        return Ok(None);
    };
    let Some(all_inc_d) = scaled_i128_to_normalized_decimal(audit.all_inclusive_earnings, scale)
    else {
        return Ok(None);
    };
    let Some(over_d) = scaled_i128_to_normalized_decimal(audit.headline_overstatement, scale)
    else {
        return Ok(None);
    };
    let Some(max_abs_d) = scaled_u128_to_normalized_decimal(audit.max_abs_distortion_item, scale)
    else {
        return Ok(None);
    };

    Ok(Some(NonrecurrentEarningsAudit {
        currency,
        item_count: audit.item_count,
        distorting_item_count: audit.distorting_item_count,
        reported_net_income: canonical_money(reported_d, currency),
        income_nonrecurrent_total: canonical_money(inc_nonrec_d, currency),
        income_operating_total: canonical_money(inc_oper_d, currency),
        surplus_operating_total: canonical_money(sur_oper_d, currency),
        surplus_nonrecurrent_total: canonical_money(sur_nonrec_d, currency),
        total_special_items_net: canonical_money(special_d, currency),
        total_direct_surplus_net: canonical_money(surplus_d, currency),
        recurring_operating_earnings: canonical_money(recurring_d, currency),
        all_inclusive_earnings: canonical_money(all_inc_d, currency),
        headline_overstatement: canonical_money(over_d, currency),
        asymmetric_cherry_picking: audit.asymmetric_cherry_picking,
        profit_sign_reversal: audit.profit_sign_reversal,
        max_abs_distortion_item: canonical_non_negative_money(max_abs_d, currency)?,
        max_abs_distortion_index: audit.max_abs_distortion_index,
    }))
}

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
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
) -> Result<Decimal, InvalidNonrecurrentEarningsAudit> {
    let dec = ExactRational::new_reduced(value.clone(), pow10_bigint(scale))
        .to_exact_decimal(currency)?;
    Ok(if dec.is_zero() { Decimal::ZERO } else { dec })
}

fn evaluate_audit_bigint(
    input: &NonrecurrentEarningsInput,
    currency: Currency,
) -> Result<NonrecurrentEarningsAudit, InvalidNonrecurrentEarningsAudit> {
    let scale = common_scale(input);
    let zero = BigInt::from(0u8);
    let reported = decimal_to_scaled_bigint(input.reported_net_income.amount(), scale);

    let mut inc_nonrec = zero.clone();
    let mut inc_oper = zero.clone();
    let mut sur_oper = zero.clone();
    let mut sur_nonrec = zero.clone();
    let mut distorting_item_count: usize = 0;
    let mut max_abs = zero.clone();
    let mut max_idx: Option<usize> = None;

    for (idx, item) in input.items.iter().enumerate() {
        let amt = decimal_to_scaled_bigint(item.amount.amount(), scale);
        let is_distorting = match (item.booking, item.nature) {
            (ItemBooking::IncludedInIncome, ItemNature::Nonrecurrent) => {
                inc_nonrec += &amt;
                true
            }
            (ItemBooking::IncludedInIncome, ItemNature::OperatingRecurring) => {
                inc_oper += &amt;
                false
            }
            (ItemBooking::DirectToSurplus, ItemNature::OperatingRecurring) => {
                sur_oper += &amt;
                true
            }
            (ItemBooking::DirectToSurplus, ItemNature::Nonrecurrent) => {
                sur_nonrec += &amt;
                false
            }
        };
        if is_distorting {
            distorting_item_count += 1;
            let abs_amt = amt.abs();
            if max_idx.is_none() || abs_amt > max_abs {
                max_abs = abs_amt;
                max_idx = Some(idx);
            }
        }
    }

    let total_special = &inc_nonrec + &sur_nonrec;
    let total_surplus = &sur_oper + &sur_nonrec;
    let recurring = &reported - &inc_nonrec + &sur_oper;
    let all_inclusive = &reported + &total_surplus;
    let overstatement = &inc_nonrec - &sur_oper;

    let asymmetric_cherry_picking = inc_nonrec > zero && total_surplus < zero;
    let profit_sign_reversal = reported > zero && recurring <= zero;

    Ok(NonrecurrentEarningsAudit {
        currency,
        item_count: input.items.len(),
        distorting_item_count,
        reported_net_income: canonical_money(
            bigint_to_decimal(&reported, scale, currency)?,
            currency,
        ),
        income_nonrecurrent_total: canonical_money(
            bigint_to_decimal(&inc_nonrec, scale, currency)?,
            currency,
        ),
        income_operating_total: canonical_money(
            bigint_to_decimal(&inc_oper, scale, currency)?,
            currency,
        ),
        surplus_operating_total: canonical_money(
            bigint_to_decimal(&sur_oper, scale, currency)?,
            currency,
        ),
        surplus_nonrecurrent_total: canonical_money(
            bigint_to_decimal(&sur_nonrec, scale, currency)?,
            currency,
        ),
        total_special_items_net: canonical_money(
            bigint_to_decimal(&total_special, scale, currency)?,
            currency,
        ),
        total_direct_surplus_net: canonical_money(
            bigint_to_decimal(&total_surplus, scale, currency)?,
            currency,
        ),
        recurring_operating_earnings: canonical_money(
            bigint_to_decimal(&recurring, scale, currency)?,
            currency,
        ),
        all_inclusive_earnings: canonical_money(
            bigint_to_decimal(&all_inclusive, scale, currency)?,
            currency,
        ),
        headline_overstatement: canonical_money(
            bigint_to_decimal(&overstatement, scale, currency)?,
            currency,
        ),
        asymmetric_cherry_picking,
        profit_sign_reversal,
        max_abs_distortion_item: canonical_non_negative_money(
            bigint_to_decimal(&max_abs, scale, currency)?,
            currency,
        )?,
        max_abs_distortion_index: max_idx,
    })
}

#[cfg(test)]
pub(crate) fn try_nonrecurrent_via_kernel_for_test(
    input: &NonrecurrentEarningsInput,
) -> Result<Option<NonrecurrentEarningsAudit>, InvalidNonrecurrentEarningsAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(crate) fn evaluate_nonrecurrent_fallback_for_test(
    input: &NonrecurrentEarningsInput,
) -> Result<NonrecurrentEarningsAudit, InvalidNonrecurrentEarningsAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
