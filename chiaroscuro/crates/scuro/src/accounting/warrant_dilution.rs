//! Contractual option-warrant and subscription-right book-value and
//! earning-power dilution audit (Graham and Dodd, *Security Analysis*,
//! Ch. 39, pp. 503-506; Ch. 46-47, pp. 634-643: Petroleum Corporation of
//! America, American Airlines, and underwriter/officer option warrants).
//!
//! Strictly price-free of market stock quotes: uses only contractual strike
//! prices, accounting book equity, periodic earnings, share counts, and an
//! explicit caller-supplied incremental return rate on exercise cash proceeds.

use std::cmp::Ordering;
use std::collections::BTreeSet;
use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::subsidiary_earnings::RationalI128;
use scuro_kernel::warrant_dilution::{
    KernelWarrantDilutionInput, KernelWarrantTranche,
    MAX_WARRANT_TRANCHES as KERNEL_MAX_WARRANT_TRANCHES, WarrantDilutionKernelError,
    evaluate_warrant_dilution,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, non_negative_decimal_to_u128_rational,
    scaled_i128_to_normalized_decimal, scaled_u128_to_normalized_decimal,
};
use crate::{
    Currency, Money, MoneyError, NonNegativeMoney, ShareQuantity, ShareQuantityArithmeticError,
};

/// Maximum option-warrant tranches admitted in one dilution audit.
pub const MAX_WARRANT_TRANCHES: usize = KERNEL_MAX_WARRANT_TRANCHES;

/// Maximum UTF-8 byte length admitted for a [`WarrantTrancheLabel`].
pub const MAX_WARRANT_LABEL_LEN: usize = 64;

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

fn pow10_bigint(exp: u32) -> BigInt {
    BigInt::from(10u8).pow(exp)
}

fn kernel_u128_ratio_to_exact(value: RationalU128) -> ExactRational {
    ExactRational::new_reduced(BigInt::from(value.num), BigInt::from(value.den))
}

fn kernel_scaled_u128_ratio_to_exact(value: RationalU128, money_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(money_scale),
    )
}

fn kernel_scaled_i128_ratio_to_exact(value: RationalI128, money_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(money_scale),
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

fn canonical_non_negative_money(
    amount: Decimal,
    currency: Currency,
) -> Result<NonNegativeMoney, InvalidWarrantDilutionAudit> {
    let mut normalized = amount.normalize();
    if normalized.is_zero() {
        normalized = Decimal::ZERO;
    }
    NonNegativeMoney::new(normalized, currency)
        .map_err(|_| InvalidWarrantDilutionAudit::Monetary(MoneyError::Overflow { currency }))
}

fn canonical_share_quantity(amount: Decimal) -> Result<ShareQuantity, InvalidWarrantDilutionAudit> {
    let mut normalized = amount.normalize();
    if normalized.is_zero() {
        normalized = Decimal::ZERO;
    }
    ShareQuantity::new(normalized).map_err(|_| {
        InvalidWarrantDilutionAudit::ShareArithmetic(ShareQuantityArithmeticError::Negative)
    })
}

/// Validated non-empty identifier for one contractual option-warrant tranche.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct WarrantTrancheLabel(String);

/// Rejection reasons for [`WarrantTrancheLabel::try_new`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidWarrantTrancheLabel {
    #[error("warrant tranche label must not be empty")]
    Empty,
    #[error("warrant tranche label exceeds maximum length of {limit} bytes")]
    TooLong { limit: usize },
}

impl WarrantTrancheLabel {
    /// Construct a bounded, trimmed, non-empty warrant tranche label.
    ///
    /// # Errors
    /// Returns [`InvalidWarrantTrancheLabel`] when blank or exceeding
    /// [`MAX_WARRANT_LABEL_LEN`] UTF-8 bytes.
    pub fn try_new(raw: impl Into<String>) -> Result<Self, InvalidWarrantTrancheLabel> {
        let trimmed = raw.into().trim().to_owned();
        if trimmed.is_empty() {
            return Err(InvalidWarrantTrancheLabel::Empty);
        }
        if trimmed.len() > MAX_WARRANT_LABEL_LEN {
            return Err(InvalidWarrantTrancheLabel::TooLong {
                limit: MAX_WARRANT_LABEL_LEN,
            });
        }
        Ok(Self(trimmed))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl<'de> Deserialize<'de> for WarrantTrancheLabel {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        struct LabelVisitor;

        impl Visitor<'_> for LabelVisitor {
            type Value = WarrantTrancheLabel;

            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                write!(
                    f,
                    "a non-empty string up to {MAX_WARRANT_LABEL_LEN} UTF-8 bytes"
                )
            }

            fn visit_str<E>(self, v: &str) -> Result<Self::Value, E>
            where
                E: serde::de::Error,
            {
                if v.len() > MAX_WARRANT_LABEL_LEN * 2 {
                    return Err(E::custom(
                        "warrant tranche label exceeds maximum byte length",
                    ));
                }
                WarrantTrancheLabel::try_new(v).map_err(E::custom)
            }
        }

        deserializer.deserialize_str(LabelVisitor)
    }
}

/// One contractual option-warrant or subscription-right tranche.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WarrantTrancheSpec {
    pub label: WarrantTrancheLabel,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub warrant_shares: ShareQuantity,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub exercise_price_per_share: NonNegativeMoney,
}

fn deserialize_bounded_tranches<'de, D>(
    deserializer: D,
) -> Result<Vec<WarrantTrancheSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct TranchesVisitor;

    impl<'de> Visitor<'de> for TranchesVisitor {
        type Value = Vec<WarrantTrancheSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a sequence of at most {MAX_WARRANT_TRANCHES} warrant tranches"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element::<WarrantTrancheSpec>()? {
                if items.len() >= MAX_WARRANT_TRANCHES {
                    return Err(A::Error::custom(format!(
                        "warrant dilution audit exceeds maximum of {MAX_WARRANT_TRANCHES} tranches"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(TranchesVisitor)
}

/// Input bundle for [`WarrantDilutionAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WarrantDilutionInput {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub common_book_equity: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub net_income_to_common: Money,
    #[serde(deserialize_with = "deserialize_exact_share_quantity")]
    pub basic_shares: ShareQuantity,
    /// Caller-supplied non-negative incremental return rate on warrant exercise
    /// cash proceeds (e.g. `0` for zero return or `0.05` for 5%).
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub proceeds_return_rate: Decimal,
    #[serde(deserialize_with = "deserialize_bounded_tranches")]
    pub tranches: Vec<WarrantTrancheSpec>,
}

/// Exact Ch. 39 and Ch. 46-47 contractual option-warrant dilution audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct WarrantDilutionAudit {
    currency: Currency,
    tranche_count: usize,
    total_warrant_shares: ShareQuantity,
    total_exercise_proceeds: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    warrant_overhang_ratio: ExactRational,
    full_exercise_shares: ShareQuantity,
    full_exercise_book_equity: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    basic_bvps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    full_exercise_bvps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    basic_eps: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    full_exercise_eps_zero_return: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    incremental_proceeds_earnings: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    full_exercise_earnings_at_proceeds_rate: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    full_exercise_eps_at_proceeds_rate: ExactRational,
    dilutive_tranche_count: usize,
    dilutive_warrant_shares: ShareQuantity,
    dilutive_exercise_proceeds: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    min_post_exercise_bvps: ExactRational,
}

/// Rejection reasons for [`WarrantDilutionAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidWarrantDilutionAudit {
    #[error("basic common shares must be strictly positive")]
    ZeroBasicShares,
    #[error("proceeds return rate must be non-negative")]
    NegativeProceedsReturnRate,
    #[error("warrant dilution audit admits at most {limit} tranches, got {count}")]
    TooManyTranches { count: usize, limit: usize },
    #[error("duplicate warrant tranche label `{0}`")]
    DuplicateTrancheLabel(String),
    #[error("warrant tranche at index {index} has zero warrant_shares")]
    ZeroWarrantShares { index: usize },
    #[error("share quantity error in warrant dilution audit: {0}")]
    ShareArithmetic(#[from] ShareQuantityArithmeticError),
    #[error("monetary error in warrant dilution audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn check_currency(expected: Currency, actual: Currency) -> Result<(), InvalidWarrantDilutionAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

fn validate_input(input: &WarrantDilutionInput) -> Result<Currency, InvalidWarrantDilutionAudit> {
    if input.basic_shares.amount().is_zero() {
        return Err(InvalidWarrantDilutionAudit::ZeroBasicShares);
    }
    if input.proceeds_return_rate.is_sign_negative() {
        return Err(InvalidWarrantDilutionAudit::NegativeProceedsReturnRate);
    }
    if input.tranches.len() > MAX_WARRANT_TRANCHES {
        return Err(InvalidWarrantDilutionAudit::TooManyTranches {
            count: input.tranches.len(),
            limit: MAX_WARRANT_TRANCHES,
        });
    }
    let currency = input.common_book_equity.currency();
    check_currency(currency, input.net_income_to_common.currency())?;

    let mut seen_labels = BTreeSet::new();
    for (index, t) in input.tranches.iter().enumerate() {
        if !seen_labels.insert(t.label.as_str()) {
            return Err(InvalidWarrantDilutionAudit::DuplicateTrancheLabel(
                t.label.as_str().to_owned(),
            ));
        }
        if t.warrant_shares.amount().is_zero() {
            return Err(InvalidWarrantDilutionAudit::ZeroWarrantShares { index });
        }
        check_currency(currency, t.exercise_price_per_share.currency())?;
    }
    Ok(currency)
}

impl WarrantDilutionAudit {
    /// Evaluate contractual option-warrant full-exercise dilution and the
    /// globally worst-case post-exercise BVPS floor across all `2^n` warrant
    /// exercise subsets.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::warrant_dilution` and
    /// transparently falls back to exact arbitrary-precision `BigInt` rational
    /// arithmetic when intermediate integers overflow `u128`/`i128`.
    ///
    /// # Errors
    /// Returns [`InvalidWarrantDilutionAudit`] on invalid inputs, currency
    /// mismatch, or exact `Decimal` overflow/inexactness in a returned
    /// monetary or share total.
    pub fn try_new(input: &WarrantDilutionInput) -> Result<Self, InvalidWarrantDilutionAudit> {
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
    pub const fn tranche_count(&self) -> usize {
        self.tranche_count
    }

    #[must_use]
    pub const fn total_warrant_shares(&self) -> ShareQuantity {
        self.total_warrant_shares
    }

    #[must_use]
    pub const fn total_exercise_proceeds(&self) -> NonNegativeMoney {
        self.total_exercise_proceeds
    }

    #[must_use]
    pub fn warrant_overhang_ratio_string(&self) -> String {
        self.warrant_overhang_ratio.to_ratio_string()
    }

    #[must_use]
    pub const fn full_exercise_shares(&self) -> ShareQuantity {
        self.full_exercise_shares
    }

    #[must_use]
    pub const fn full_exercise_book_equity(&self) -> Money {
        self.full_exercise_book_equity
    }

    #[must_use]
    pub fn basic_bvps_ratio_string(&self) -> String {
        self.basic_bvps.to_ratio_string()
    }

    #[must_use]
    pub fn full_exercise_bvps_ratio_string(&self) -> String {
        self.full_exercise_bvps.to_ratio_string()
    }

    #[must_use]
    pub fn basic_eps_ratio_string(&self) -> String {
        self.basic_eps.to_ratio_string()
    }

    #[must_use]
    pub fn full_exercise_eps_zero_return_ratio_string(&self) -> String {
        self.full_exercise_eps_zero_return.to_ratio_string()
    }

    #[must_use]
    pub fn incremental_proceeds_earnings_ratio_string(&self) -> String {
        self.incremental_proceeds_earnings.to_ratio_string()
    }

    #[must_use]
    pub fn full_exercise_earnings_at_proceeds_rate_ratio_string(&self) -> String {
        self.full_exercise_earnings_at_proceeds_rate
            .to_ratio_string()
    }

    #[must_use]
    pub fn full_exercise_eps_at_proceeds_rate_ratio_string(&self) -> String {
        self.full_exercise_eps_at_proceeds_rate.to_ratio_string()
    }

    #[must_use]
    pub const fn dilutive_tranche_count(&self) -> usize {
        self.dilutive_tranche_count
    }

    #[must_use]
    pub const fn dilutive_warrant_shares(&self) -> ShareQuantity {
        self.dilutive_warrant_shares
    }

    #[must_use]
    pub const fn dilutive_exercise_proceeds(&self) -> NonNegativeMoney {
        self.dilutive_exercise_proceeds
    }

    #[must_use]
    pub fn min_post_exercise_bvps_ratio_string(&self) -> String {
        self.min_post_exercise_bvps.to_ratio_string()
    }
}

fn kernel_audit_to_scuro(
    audit: &scuro_kernel::warrant_dilution::KernelWarrantDilutionAudit,
    money_scale: u32,
    share_scale: u32,
    currency: Currency,
) -> Result<Option<WarrantDilutionAudit>, InvalidWarrantDilutionAudit> {
    let Some(tot_ws_d) = scaled_u128_to_normalized_decimal(audit.total_warrant_shares, share_scale)
    else {
        return Ok(None);
    };
    let Some(tot_pr_d) =
        scaled_u128_to_normalized_decimal(audit.total_exercise_proceeds, money_scale)
    else {
        return Ok(None);
    };
    let Some(full_sh_d) =
        scaled_u128_to_normalized_decimal(audit.full_exercise_shares, share_scale)
    else {
        return Ok(None);
    };
    let Some(full_eq_d) =
        scaled_i128_to_normalized_decimal(audit.full_exercise_book_equity, money_scale)
    else {
        return Ok(None);
    };
    let Some(dil_ws_d) =
        scaled_u128_to_normalized_decimal(audit.dilutive_warrant_shares, share_scale)
    else {
        return Ok(None);
    };
    let Some(dil_pr_d) =
        scaled_u128_to_normalized_decimal(audit.dilutive_exercise_proceeds, money_scale)
    else {
        return Ok(None);
    };

    Ok(Some(WarrantDilutionAudit {
        currency,
        tranche_count: audit.tranche_count,
        total_warrant_shares: canonical_share_quantity(tot_ws_d)?,
        total_exercise_proceeds: canonical_non_negative_money(tot_pr_d, currency)?,
        warrant_overhang_ratio: kernel_u128_ratio_to_exact(audit.warrant_overhang_ratio),
        full_exercise_shares: canonical_share_quantity(full_sh_d)?,
        full_exercise_book_equity: canonical_money(full_eq_d, currency),
        basic_bvps: kernel_per_share_to_exact(audit.basic_bvps, money_scale, share_scale),
        full_exercise_bvps: kernel_per_share_to_exact(
            audit.full_exercise_bvps,
            money_scale,
            share_scale,
        ),
        basic_eps: kernel_per_share_to_exact(audit.basic_eps, money_scale, share_scale),
        full_exercise_eps_zero_return: kernel_per_share_to_exact(
            audit.full_exercise_eps_zero_return,
            money_scale,
            share_scale,
        ),
        incremental_proceeds_earnings: kernel_scaled_u128_ratio_to_exact(
            audit.incremental_proceeds_earnings,
            money_scale,
        ),
        full_exercise_earnings_at_proceeds_rate: kernel_scaled_i128_ratio_to_exact(
            audit.full_exercise_earnings_at_proceeds_rate,
            money_scale,
        ),
        full_exercise_eps_at_proceeds_rate: kernel_per_share_to_exact(
            audit.full_exercise_eps_at_proceeds_rate,
            money_scale,
            share_scale,
        ),
        dilutive_tranche_count: audit.dilutive_tranche_count,
        dilutive_warrant_shares: canonical_share_quantity(dil_ws_d)?,
        dilutive_exercise_proceeds: canonical_non_negative_money(dil_pr_d, currency)?,
        min_post_exercise_bvps: kernel_per_share_to_exact(
            audit.min_post_exercise_bvps,
            money_scale,
            share_scale,
        ),
    }))
}

fn try_audit_via_kernel(
    input: &WarrantDilutionInput,
    currency: Currency,
) -> Result<Option<WarrantDilutionAudit>, InvalidWarrantDilutionAudit> {
    let mut share_scale = input.basic_shares.amount().normalize().scale();
    let mut money_scale = input
        .common_book_equity
        .amount()
        .normalize()
        .scale()
        .max(input.net_income_to_common.amount().normalize().scale());

    let mut exact_proceeds_decimals = Vec::with_capacity(input.tranches.len());
    for t in &input.tranches {
        let ws = t.warrant_shares.amount().normalize();
        let Ok(proceeds_money) = t.exercise_price_per_share.money().checked_mul(ws) else {
            return Ok(None);
        };
        let proc_norm = proceeds_money.amount().normalize();
        share_scale = share_scale.max(ws.scale());
        money_scale = money_scale.max(proc_norm.scale());
        exact_proceeds_decimals.push((ws, proc_norm));
    }

    let Some(common_book_equity) =
        decimal_to_scaled_i128(input.common_book_equity.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };
    let Some(net_income_to_common) =
        decimal_to_scaled_i128(input.net_income_to_common.amount().normalize(), money_scale)
    else {
        return Ok(None);
    };
    let Some(basic_shares) =
        decimal_to_scaled_u128(input.basic_shares.amount().normalize(), share_scale)
    else {
        return Ok(None);
    };
    let Some((proceeds_return_num, proceeds_return_den)) =
        non_negative_decimal_to_u128_rational(input.proceeds_return_rate)
    else {
        return Ok(None);
    };

    let mut kernel_tranches = Vec::with_capacity(exact_proceeds_decimals.len());
    for (ws, proc_norm) in exact_proceeds_decimals {
        let Some(warrant_shares) = decimal_to_scaled_u128(ws, share_scale) else {
            return Ok(None);
        };
        let Some(exercise_proceeds) = decimal_to_scaled_u128(proc_norm, money_scale) else {
            return Ok(None);
        };
        kernel_tranches.push(KernelWarrantTranche {
            warrant_shares,
            exercise_proceeds,
        });
    }

    let audit = match evaluate_warrant_dilution(
        KernelWarrantDilutionInput {
            common_book_equity,
            net_income_to_common,
            basic_shares,
            proceeds_return_num,
            proceeds_return_den,
        },
        &kernel_tranches,
    ) {
        Ok(audit) => audit,
        Err(
            WarrantDilutionKernelError::ZeroBasicShares
            | WarrantDilutionKernelError::ZeroProceedsReturnDenominator
            | WarrantDilutionKernelError::TooManyTranches
            | WarrantDilutionKernelError::ZeroWarrantShares(_)
            | WarrantDilutionKernelError::Overflow,
        ) => return Ok(None),
    };

    kernel_audit_to_scuro(&audit, money_scale, share_scale, currency)
}

fn exact_rational_to_share_quantity(
    rat: &ExactRational,
) -> Result<ShareQuantity, InvalidWarrantDilutionAudit> {
    let dec = rat
        .to_exact_decimal(Currency::USD)
        .map_err(|err| match err {
            MoneyError::Inexact { .. } => {
                InvalidWarrantDilutionAudit::ShareArithmetic(ShareQuantityArithmeticError::Inexact)
            }
            MoneyError::Overflow { .. } | MoneyError::CurrencyMismatch(_) => {
                InvalidWarrantDilutionAudit::ShareArithmetic(ShareQuantityArithmeticError::Overflow)
            }
        })?;
    canonical_share_quantity(dec)
}

fn evaluate_audit_bigint(
    input: &WarrantDilutionInput,
    currency: Currency,
) -> Result<WarrantDilutionAudit, InvalidWarrantDilutionAudit> {
    let eq = ExactRational::from_decimal(input.common_book_equity.amount());
    let ni = ExactRational::from_decimal(input.net_income_to_common.amount());
    let basic_sh = ExactRational::from_decimal(input.basic_shares.amount());
    let ret_rate = ExactRational::from_decimal(input.proceeds_return_rate);

    let mut total_ws = ExactRational::zero();
    let mut total_proc = ExactRational::zero();
    let mut tranche_rows: Vec<(ExactRational, ExactRational, ExactRational)> =
        Vec::with_capacity(input.tranches.len());

    for t in &input.tranches {
        let ws = ExactRational::from_decimal(t.warrant_shares.amount());
        let strike = ExactRational::from_decimal(t.exercise_price_per_share.amount());
        let proc = ws.mul(&strike);
        total_ws = total_ws.add(&ws);
        total_proc = total_proc.add(&proc);
        tranche_rows.push((strike, ws, proc));
    }

    let overhang = total_ws
        .div(&basic_sh)
        .ok_or(InvalidWarrantDilutionAudit::ZeroBasicShares)?;
    let full_sh = basic_sh.add(&total_ws);
    let full_eq = eq.add(&total_proc);

    let basic_bvps = eq
        .div(&basic_sh)
        .ok_or(InvalidWarrantDilutionAudit::ZeroBasicShares)?;
    let full_bvps = full_eq
        .div(&full_sh)
        .ok_or(InvalidWarrantDilutionAudit::ZeroBasicShares)?;
    let basic_eps = ni
        .div(&basic_sh)
        .ok_or(InvalidWarrantDilutionAudit::ZeroBasicShares)?;
    let full_eps_zero = ni
        .div(&full_sh)
        .ok_or(InvalidWarrantDilutionAudit::ZeroBasicShares)?;

    let inc_earnings = total_proc.mul(&ret_rate);
    let full_earnings_rate = ni.add(&inc_earnings);
    let full_eps_rate = full_earnings_rate
        .div(&full_sh)
        .ok_or(InvalidWarrantDilutionAudit::ZeroBasicShares)?;

    // Worst-case contractual BVPS floor via greedy ascending-strike order.
    let (dil_cnt, dil_sh, dil_pr, min_bvps) = if eq.is_negative() {
        (
            0,
            ExactRational::zero(),
            ExactRational::zero(),
            basic_bvps.clone(),
        )
    } else {
        tranche_rows.sort_by(|a, b| a.0.cmp(&b.0));
        let mut curr_eq = eq;
        let mut curr_sh = basic_sh;
        let mut d_sh = ExactRational::zero();
        let mut d_pr = ExactRational::zero();
        let mut d_cnt: usize = 0;

        for (strike, ws, proc) in tranche_rows {
            let curr_bvps = curr_eq
                .div(&curr_sh)
                .ok_or(InvalidWarrantDilutionAudit::ZeroBasicShares)?;
            if strike.cmp(&curr_bvps) != Ordering::Less {
                break;
            }
            curr_eq = curr_eq.add(&proc);
            curr_sh = curr_sh.add(&ws);
            d_sh = d_sh.add(&ws);
            d_pr = d_pr.add(&proc);
            d_cnt += 1;
        }
        let min_b = curr_eq
            .div(&curr_sh)
            .ok_or(InvalidWarrantDilutionAudit::ZeroBasicShares)?;
        (d_cnt, d_sh, d_pr, min_b)
    };

    Ok(WarrantDilutionAudit {
        currency,
        tranche_count: input.tranches.len(),
        total_warrant_shares: exact_rational_to_share_quantity(&total_ws)?,
        total_exercise_proceeds: canonical_non_negative_money(
            total_proc.to_exact_decimal(currency)?,
            currency,
        )?,
        warrant_overhang_ratio: overhang,
        full_exercise_shares: exact_rational_to_share_quantity(&full_sh)?,
        full_exercise_book_equity: canonical_money(full_eq.to_exact_decimal(currency)?, currency),
        basic_bvps,
        full_exercise_bvps: full_bvps,
        basic_eps,
        full_exercise_eps_zero_return: full_eps_zero,
        incremental_proceeds_earnings: inc_earnings,
        full_exercise_earnings_at_proceeds_rate: full_earnings_rate,
        full_exercise_eps_at_proceeds_rate: full_eps_rate,
        dilutive_tranche_count: dil_cnt,
        dilutive_warrant_shares: exact_rational_to_share_quantity(&dil_sh)?,
        dilutive_exercise_proceeds: canonical_non_negative_money(
            dil_pr.to_exact_decimal(currency)?,
            currency,
        )?,
        min_post_exercise_bvps: min_bvps,
    })
}

#[cfg(test)]
pub(crate) fn try_warrant_dilution_via_kernel_for_test(
    input: &WarrantDilutionInput,
) -> Result<Option<WarrantDilutionAudit>, InvalidWarrantDilutionAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(crate) fn evaluate_warrant_dilution_fallback_for_test(
    input: &WarrantDilutionInput,
) -> Result<WarrantDilutionAudit, InvalidWarrantDilutionAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
