//! Book-vs-tax income divergence and intangible/goodwill padding audit
//! (Graham and Dodd, *Security Analysis*, Ch. 33, pp. 435-441: Park and
//! Tilford 1925-1930 federal tax check and goodwill write-up padding, and
//! United Cigar Stores 1924-1927 leasehold appraisal appreciation).

use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::book_tax_divergence::{
    BookTaxKernelError, KernelBookTaxPeriod, MAX_BOOK_TAX_PERIODS as KERNEL_MAX_BOOK_TAX_PERIODS,
    evaluate_book_tax_divergence,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum reporting periods admitted in one Ch. 33 book-vs-tax audit.
pub const MAX_BOOK_TAX_PERIODS: usize = KERNEL_MAX_BOOK_TAX_PERIODS;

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
) -> Result<NonNegativeMoney, InvalidBookTaxDivergenceAudit> {
    NonNegativeMoney::new(canonical_decimal(amount), currency)
        .map_err(|_| InvalidBookTaxDivergenceAudit::Monetary(MoneyError::Overflow { currency }))
}

/// One reporting period in a Ch. 33 book-vs-tax income cross-check.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BookTaxPeriodSpec {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_pretax_income: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub current_tax_accrued: NonNegativeMoney,
    /// Applicable statutory corporate income tax rate in `(0, 1]` (e.g., `0.135` for 13.5%).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub statutory_tax_rate: Decimal,
    /// Untaxed goodwill/intangible write-up or appraisal appreciation included
    /// in reported income or deducted from operating expenses.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub intangible_writeup_padding: NonNegativeMoney,
    /// Operating or special charges routed directly to surplus bypassing income.
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub direct_surplus_charges: NonNegativeMoney,
}

fn deserialize_bounded_periods<'de, D>(deserializer: D) -> Result<Vec<BookTaxPeriodSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct PeriodsVisitor;

    impl<'de> Visitor<'de> for PeriodsVisitor {
        type Value = Vec<BookTaxPeriodSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a sequence of at most {MAX_BOOK_TAX_PERIODS} book-vs-tax periods"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element::<BookTaxPeriodSpec>()? {
                if items.len() >= MAX_BOOK_TAX_PERIODS {
                    return Err(A::Error::custom(format!(
                        "book-vs-tax audit exceeds maximum of {MAX_BOOK_TAX_PERIODS} periods"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(PeriodsVisitor)
}

/// Input bundle for [`BookTaxDivergenceAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BookTaxDivergenceInput {
    #[serde(deserialize_with = "deserialize_bounded_periods")]
    pub periods: Vec<BookTaxPeriodSpec>,
}

/// Exact Ch. 33 book-vs-tax income divergence and intangible/surplus padding audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct BookTaxDivergenceAudit {
    currency: Currency,
    period_count: usize,
    total_reported_pretax_income: Money,
    total_current_tax_accrued: NonNegativeMoney,
    total_intangible_padding: NonNegativeMoney,
    total_direct_surplus_charges: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_implied_taxable_income: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    book_minus_tax_divergence: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    unexplained_book_tax_gap: ExactRational,
    adjusted_pretax_income: Money,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    effective_tax_rate: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    adjusted_effective_tax_rate: Option<ExactRational>,
    book_exceeds_tax_period_count: usize,
    padded_period_count: usize,
    has_padding_or_surplus_artifice: bool,
}

/// Validation or arithmetic failure when constructing [`BookTaxDivergenceAudit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidBookTaxDivergenceAudit {
    #[error("book-vs-tax divergence audit requires at least one period")]
    EmptyPeriods,
    #[error("book-vs-tax divergence audit has {count} periods, exceeding maximum {max}")]
    TooManyPeriods { count: usize, max: usize },
    #[error("period {period_index} statutory tax rate must lie in (0, 1]")]
    InvalidStatutoryTaxRate { period_index: usize },
    #[error("monetary error in book-vs-tax divergence audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidBookTaxDivergenceAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

fn validate_input(
    input: &BookTaxDivergenceInput,
) -> Result<Currency, InvalidBookTaxDivergenceAudit> {
    if input.periods.is_empty() {
        return Err(InvalidBookTaxDivergenceAudit::EmptyPeriods);
    }
    if input.periods.len() > MAX_BOOK_TAX_PERIODS {
        return Err(InvalidBookTaxDivergenceAudit::TooManyPeriods {
            count: input.periods.len(),
            max: MAX_BOOK_TAX_PERIODS,
        });
    }
    let currency = input.periods[0].reported_pretax_income.currency();
    for (period_index, p) in input.periods.iter().enumerate() {
        check_currency(currency, p.reported_pretax_income.currency())?;
        check_currency(currency, p.current_tax_accrued.currency())?;
        check_currency(currency, p.intangible_writeup_padding.currency())?;
        check_currency(currency, p.direct_surplus_charges.currency())?;
        if p.statutory_tax_rate <= Decimal::ZERO || p.statutory_tax_rate > Decimal::ONE {
            return Err(InvalidBookTaxDivergenceAudit::InvalidStatutoryTaxRate { period_index });
        }
    }
    Ok(currency)
}

impl BookTaxDivergenceAudit {
    /// Evaluate Ch. 33 book-vs-tax income divergence and intangible/surplus
    /// padding across `1..=MAX_BOOK_TAX_PERIODS` periods.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::book_tax_divergence`
    /// and transparently falls back to exact arbitrary-precision `BigInt`
    /// rational arithmetic when fixed-width `u128`/`i128` intermediates
    /// overflow.
    ///
    /// # Errors
    /// Returns [`InvalidBookTaxDivergenceAudit`] on empty or over-limit
    /// periods, statutory tax rates outside `(0, 1]`, currency mismatch, or
    /// `MoneyError::Inexact` / `MoneyError::Overflow` in a returned monetary
    /// summary field.
    pub fn try_new(input: &BookTaxDivergenceInput) -> Result<Self, InvalidBookTaxDivergenceAudit> {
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
    pub const fn period_count(&self) -> usize {
        self.period_count
    }

    #[must_use]
    pub const fn total_reported_pretax_income(&self) -> Money {
        self.total_reported_pretax_income
    }

    #[must_use]
    pub const fn total_current_tax_accrued(&self) -> NonNegativeMoney {
        self.total_current_tax_accrued
    }

    #[must_use]
    pub const fn total_intangible_padding(&self) -> NonNegativeMoney {
        self.total_intangible_padding
    }

    #[must_use]
    pub const fn total_direct_surplus_charges(&self) -> NonNegativeMoney {
        self.total_direct_surplus_charges
    }

    #[must_use]
    pub fn total_implied_taxable_income_ratio_string(&self) -> String {
        self.total_implied_taxable_income.to_ratio_string()
    }

    #[must_use]
    pub fn book_minus_tax_divergence_ratio_string(&self) -> String {
        self.book_minus_tax_divergence.to_ratio_string()
    }

    #[must_use]
    pub fn unexplained_book_tax_gap_ratio_string(&self) -> String {
        self.unexplained_book_tax_gap.to_ratio_string()
    }

    #[must_use]
    pub const fn adjusted_pretax_income(&self) -> Money {
        self.adjusted_pretax_income
    }

    #[must_use]
    pub fn effective_tax_rate_ratio_string(&self) -> Option<String> {
        self.effective_tax_rate
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn adjusted_effective_tax_rate_ratio_string(&self) -> Option<String> {
        self.adjusted_effective_tax_rate
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub const fn book_exceeds_tax_period_count(&self) -> usize {
        self.book_exceeds_tax_period_count
    }

    #[must_use]
    pub const fn padded_period_count(&self) -> usize {
        self.padded_period_count
    }

    #[must_use]
    pub const fn has_padding_or_surplus_artifice(&self) -> bool {
        self.has_padding_or_surplus_artifice
    }
}

fn decimal_rate_to_u128_ratio(rate: Decimal) -> Option<(u128, u128)> {
    let norm = canonical_decimal(rate);
    let scale = norm.scale();
    let num = decimal_to_scaled_u128(norm, scale)?;
    let den = 10_u128.checked_pow(scale)?;
    Some((num, den))
}

fn build_kernel_periods(input: &BookTaxDivergenceInput) -> Option<(u32, Vec<KernelBookTaxPeriod>)> {
    let mut money_scale: u32 = 0;
    for p in &input.periods {
        money_scale = money_scale
            .max(canonical_decimal(p.reported_pretax_income.amount()).scale())
            .max(canonical_decimal(p.current_tax_accrued.amount()).scale())
            .max(canonical_decimal(p.intangible_writeup_padding.amount()).scale())
            .max(canonical_decimal(p.direct_surplus_charges.amount()).scale());
    }

    let mut kernel_periods = Vec::with_capacity(input.periods.len());
    for p in &input.periods {
        let reported_pretax_income = decimal_to_scaled_i128(
            canonical_decimal(p.reported_pretax_income.amount()),
            money_scale,
        )?;
        let current_tax_accrued = decimal_to_scaled_u128(
            canonical_decimal(p.current_tax_accrued.amount()),
            money_scale,
        )?;
        let (statutory_tax_rate_num, statutory_tax_rate_den) =
            decimal_rate_to_u128_ratio(p.statutory_tax_rate)?;
        let intangible_writeup_padding = decimal_to_scaled_u128(
            canonical_decimal(p.intangible_writeup_padding.amount()),
            money_scale,
        )?;
        let direct_surplus_charges = decimal_to_scaled_u128(
            canonical_decimal(p.direct_surplus_charges.amount()),
            money_scale,
        )?;
        kernel_periods.push(KernelBookTaxPeriod {
            reported_pretax_income,
            current_tax_accrued,
            statutory_tax_rate_num,
            statutory_tax_rate_den,
            intangible_writeup_padding,
            direct_surplus_charges,
        });
    }
    Some((money_scale, kernel_periods))
}

fn try_audit_via_kernel(
    input: &BookTaxDivergenceInput,
    currency: Currency,
) -> Result<Option<BookTaxDivergenceAudit>, InvalidBookTaxDivergenceAudit> {
    let Some((money_scale, kernel_periods)) = build_kernel_periods(input) else {
        return Ok(None);
    };

    let k = match evaluate_book_tax_divergence(&kernel_periods) {
        Ok(audit) => audit,
        Err(BookTaxKernelError::Overflow) => return Ok(None),
        Err(BookTaxKernelError::EmptyPeriods) => {
            return Err(InvalidBookTaxDivergenceAudit::EmptyPeriods);
        }
        Err(BookTaxKernelError::TooManyPeriods) => {
            return Err(InvalidBookTaxDivergenceAudit::TooManyPeriods {
                count: input.periods.len(),
                max: MAX_BOOK_TAX_PERIODS,
            });
        }
        Err(BookTaxKernelError::InvalidTaxRate) => {
            return Err(InvalidBookTaxDivergenceAudit::InvalidStatutoryTaxRate { period_index: 0 });
        }
    };

    let to_money = |scaled: i128| -> Option<Money> {
        let dec = scaled_i128_to_normalized_decimal(scaled, money_scale)?;
        Some(canonical_money(dec, currency))
    };
    let to_nn = |scaled: u128| -> Option<NonNegativeMoney> {
        let dec = scaled_u128_to_normalized_decimal(scaled, money_scale)?;
        NonNegativeMoney::new(canonical_decimal(dec), currency).ok()
    };

    let (
        Some(total_reported_pretax_income),
        Some(total_current_tax_accrued),
        Some(total_intangible_padding),
        Some(total_direct_surplus_charges),
        Some(adjusted_pretax_income),
    ) = (
        to_money(k.total_reported_pretax_income),
        to_nn(k.total_current_tax_accrued),
        to_nn(k.total_intangible_padding),
        to_nn(k.total_direct_surplus_charges),
        to_money(k.adjusted_pretax_income),
    )
    else {
        return Ok(None);
    };

    Ok(Some(BookTaxDivergenceAudit {
        currency,
        period_count: k.period_count,
        total_reported_pretax_income,
        total_current_tax_accrued,
        total_intangible_padding,
        total_direct_surplus_charges,
        total_implied_taxable_income: kernel_scaled_u128_ratio_to_exact(
            k.total_implied_taxable_income,
            money_scale,
        ),
        book_minus_tax_divergence: kernel_scaled_i128_ratio_to_exact(
            k.book_minus_tax_divergence,
            money_scale,
        ),
        unexplained_book_tax_gap: kernel_scaled_i128_ratio_to_exact(
            k.unexplained_book_tax_gap,
            money_scale,
        ),
        adjusted_pretax_income,
        effective_tax_rate: k.effective_tax_rate.map(kernel_u128_ratio_to_exact),
        adjusted_effective_tax_rate: k
            .adjusted_effective_tax_rate
            .map(kernel_u128_ratio_to_exact),
        book_exceeds_tax_period_count: k.book_exceeds_tax_period_count,
        padded_period_count: k.padded_period_count,
        has_padding_or_surplus_artifice: k.has_padding_or_surplus_artifice,
    }))
}

fn evaluate_audit_bigint(
    input: &BookTaxDivergenceInput,
    currency: Currency,
) -> Result<BookTaxDivergenceAudit, InvalidBookTaxDivergenceAudit> {
    let mut total_reported = ExactRational::zero();
    let mut total_tax = ExactRational::zero();
    let mut total_padding = ExactRational::zero();
    let mut total_surplus = ExactRational::zero();
    let mut total_implied = ExactRational::zero();
    let mut book_exceeds_tax_period_count: usize = 0;
    let mut padded_period_count: usize = 0;

    for p in &input.periods {
        let rep = ExactRational::from_decimal(canonical_decimal(p.reported_pretax_income.amount()));
        let tax = ExactRational::from_decimal(canonical_decimal(p.current_tax_accrued.amount()));
        let rate = ExactRational::from_decimal(canonical_decimal(p.statutory_tax_rate));
        let pad =
            ExactRational::from_decimal(canonical_decimal(p.intangible_writeup_padding.amount()));
        let surp =
            ExactRational::from_decimal(canonical_decimal(p.direct_surplus_charges.amount()));
        let implied = tax
            .div(&rate)
            .ok_or(InvalidBookTaxDivergenceAudit::InvalidStatutoryTaxRate { period_index: 0 })?;

        if rep.sub(&implied).is_positive() {
            book_exceeds_tax_period_count += 1;
        }
        if pad.is_positive() || surp.is_positive() {
            padded_period_count += 1;
        }

        total_reported = total_reported.add(&rep);
        total_tax = total_tax.add(&tax);
        total_padding = total_padding.add(&pad);
        total_surplus = total_surplus.add(&surp);
        total_implied = total_implied.add(&implied);
    }

    let divergence = total_reported.sub(&total_implied);
    let unexplained = divergence.sub(&total_padding);
    let adjusted = total_reported.sub(&total_padding).sub(&total_surplus);
    let effective_tax_rate = if total_reported.is_positive() {
        total_tax.div(&total_reported)
    } else {
        None
    };
    let adjusted_effective_tax_rate = if adjusted.is_positive() {
        total_tax.div(&adjusted)
    } else {
        None
    };

    let to_money = |r: &ExactRational| -> Result<Money, InvalidBookTaxDivergenceAudit> {
        Ok(canonical_money(r.to_exact_decimal(currency)?, currency))
    };
    let to_nn = |r: &ExactRational| -> Result<NonNegativeMoney, InvalidBookTaxDivergenceAudit> {
        canonical_non_negative_money(r.to_exact_decimal(currency)?, currency)
    };

    Ok(BookTaxDivergenceAudit {
        currency,
        period_count: input.periods.len(),
        total_reported_pretax_income: to_money(&total_reported)?,
        total_current_tax_accrued: to_nn(&total_tax)?,
        total_intangible_padding: to_nn(&total_padding)?,
        total_direct_surplus_charges: to_nn(&total_surplus)?,
        total_implied_taxable_income: total_implied,
        book_minus_tax_divergence: divergence,
        unexplained_book_tax_gap: unexplained,
        adjusted_pretax_income: to_money(&adjusted)?,
        effective_tax_rate,
        adjusted_effective_tax_rate,
        book_exceeds_tax_period_count,
        padded_period_count,
        has_padding_or_surplus_artifice: total_padding.is_positive() || total_surplus.is_positive(),
    })
}

#[cfg(test)]
pub(super) fn try_book_tax_via_kernel_for_test(
    input: &BookTaxDivergenceInput,
) -> Result<Option<BookTaxDivergenceAudit>, InvalidBookTaxDivergenceAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(super) fn evaluate_book_tax_fallback_for_test(
    input: &BookTaxDivergenceInput,
) -> Result<BookTaxDivergenceAudit, InvalidBookTaxDivergenceAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
