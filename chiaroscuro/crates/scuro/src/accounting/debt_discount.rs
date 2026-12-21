//! Bond discount and debt-expense amortization restatement (Graham and Dodd,
//! *Security Analysis*, Ch. 32, pp. 433-434: Associated Gas and Electric
//! Company 1932 `$5,892,000` surplus write-off of debt discount and expense;
//! NYSE and SEC prohibition).

use std::collections::BTreeSet;
use std::fmt;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::antidilution::RationalU128;
use scuro_kernel::debt_discount::{
    DebtDiscountKernelError, KernelDebtDiscountTranche,
    MAX_DEBT_DISCOUNT_TRANCHES as KERNEL_MAX_DEBT_DISCOUNT_TRANCHES, evaluate_debt_discount,
};
use scuro_kernel::subsidiary_earnings::RationalI128;
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::credit_and_cycle::DebtTrancheLabel;
use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
    scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum funded debt tranches admitted in one Ch. 32 debt-discount audit.
pub const MAX_DEBT_DISCOUNT_TRANCHES: usize = KERNEL_MAX_DEBT_DISCOUNT_TRANCHES;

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

fn serialize_u128_str<S>(value: &u128, serializer: S) -> Result<S::Ok, S::Error>
where
    S: Serializer,
{
    serializer.serialize_str(&value.to_string())
}

fn deserialize_u128_any<'de, D>(deserializer: D) -> Result<u128, D::Error>
where
    D: Deserializer<'de>,
{
    struct U128Visitor;

    impl Visitor<'_> for U128Visitor {
        type Value = u128;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            f.write_str("a non-negative 128-bit integer or base-10 string")
        }

        fn visit_u64<E>(self, v: u64) -> Result<Self::Value, E> {
            Ok(u128::from(v))
        }

        fn visit_u128<E>(self, v: u128) -> Result<Self::Value, E> {
            Ok(v)
        }

        fn visit_str<E>(self, v: &str) -> Result<Self::Value, E>
        where
            E: serde::de::Error,
        {
            if v.len() > 40 {
                return Err(E::custom("term_periods string exceeds maximum length"));
            }
            v.parse::<u128>()
                .map_err(|_| E::custom("invalid non-negative u128 term_periods"))
        }
    }

    deserializer.deserialize_any(U128Visitor)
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

fn kernel_scaled_i128_ratio_to_exact(value: RationalI128, money_scale: u32) -> ExactRational {
    ExactRational::new_reduced(
        BigInt::from(value.num),
        BigInt::from(value.den) * pow10_bigint(money_scale),
    )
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
) -> Result<NonNegativeMoney, InvalidDebtDiscountAudit> {
    let mut normalized = amount.normalize();
    if normalized.is_zero() {
        normalized = Decimal::ZERO;
    }
    NonNegativeMoney::new(normalized, currency)
        .map_err(|_| InvalidDebtDiscountAudit::Monetary(MoneyError::Overflow { currency }))
}

/// One funded debt tranche audited for Ch. 32 straight-line bond discount and
/// debt-expense amortization restatement.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DebtDiscountTrancheSpec {
    pub label: DebtTrancheLabel,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub face_value: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub net_proceeds: NonNegativeMoney,
    #[serde(
        serialize_with = "serialize_u128_str",
        deserialize_with = "deserialize_u128_any"
    )]
    pub term_periods: u128,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub annual_nominal_coupon: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_amortization_in_income: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub discount_written_off_to_surplus: NonNegativeMoney,
}

fn deserialize_bounded_tranches<'de, D>(
    deserializer: D,
) -> Result<Vec<DebtDiscountTrancheSpec>, D::Error>
where
    D: Deserializer<'de>,
{
    struct TranchesVisitor;

    impl<'de> Visitor<'de> for TranchesVisitor {
        type Value = Vec<DebtDiscountTrancheSpec>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a sequence of at most {MAX_DEBT_DISCOUNT_TRANCHES} debt discount tranches"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut items = Vec::new();
            while let Some(item) = seq.next_element::<DebtDiscountTrancheSpec>()? {
                if items.len() >= MAX_DEBT_DISCOUNT_TRANCHES {
                    return Err(A::Error::custom(format!(
                        "debt discount audit exceeds maximum of {MAX_DEBT_DISCOUNT_TRANCHES} tranches"
                    )));
                }
                items.push(item);
            }
            Ok(items)
        }
    }

    deserializer.deserialize_seq(TranchesVisitor)
}

/// Input bundle for [`DebtDiscountAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct DebtDiscountAuditInput {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_ebit_before_interest: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub reported_net_income: Money,
    #[serde(deserialize_with = "deserialize_bounded_tranches")]
    pub tranches: Vec<DebtDiscountTrancheSpec>,
}

/// Exact Ch. 32 bond discount and debt-expense amortization restatement.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct DebtDiscountAudit {
    currency: Currency,
    tranche_count: usize,
    total_face_value: NonNegativeMoney,
    total_net_proceeds: NonNegativeMoney,
    net_issuance_discount: Money,
    total_nominal_coupon: NonNegativeMoney,
    total_reported_amortization: Money,
    total_reported_interest_expense: Money,
    total_surplus_discount_writeoffs: NonNegativeMoney,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_true_annual_amortization: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_effective_interest_cost: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    annual_interest_understatement: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    restated_net_income: ExactRational,
    surplus_writeoff_artifice: bool,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    reported_coverage_ratio: Option<ExactRational>,
    #[serde(serialize_with = "serialize_opt_exact_rational")]
    effective_coverage_ratio: Option<ExactRational>,
}

/// Rejection reasons for [`DebtDiscountAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidDebtDiscountAudit {
    #[error("debt discount audit admits at most {limit} tranches, got {count}")]
    TooManyTranches { count: usize, limit: usize },
    #[error("duplicate debt discount tranche label `{0}`")]
    DuplicateTrancheLabel(String),
    #[error("debt discount tranche at index {index} has zero term_periods")]
    ZeroTermPeriods { index: usize },
    #[error("monetary error in debt discount audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn check_currency(expected: Currency, actual: Currency) -> Result<(), InvalidDebtDiscountAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

fn validate_input(input: &DebtDiscountAuditInput) -> Result<Currency, InvalidDebtDiscountAudit> {
    if input.tranches.len() > MAX_DEBT_DISCOUNT_TRANCHES {
        return Err(InvalidDebtDiscountAudit::TooManyTranches {
            count: input.tranches.len(),
            limit: MAX_DEBT_DISCOUNT_TRANCHES,
        });
    }
    let currency = input.reported_ebit_before_interest.currency();
    check_currency(currency, input.reported_net_income.currency())?;

    let mut seen_labels = BTreeSet::new();
    for (index, t) in input.tranches.iter().enumerate() {
        if !seen_labels.insert(t.label.as_str()) {
            return Err(InvalidDebtDiscountAudit::DuplicateTrancheLabel(
                t.label.as_str().to_owned(),
            ));
        }
        if t.term_periods == 0 {
            return Err(InvalidDebtDiscountAudit::ZeroTermPeriods { index });
        }
        check_currency(currency, t.face_value.currency())?;
        check_currency(currency, t.net_proceeds.currency())?;
        check_currency(currency, t.annual_nominal_coupon.currency())?;
        check_currency(currency, t.reported_amortization_in_income.currency())?;
        check_currency(currency, t.discount_written_off_to_surplus.currency())?;
    }
    Ok(currency)
}

impl DebtDiscountAudit {
    /// Evaluate a Ch. 32 bond discount and debt-expense amortization audit.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::debt_discount` and
    /// transparently falls back to exact arbitrary-precision `BigInt` rational
    /// arithmetic when fixed-width `u128`/`i128` intermediates or running LCMs
    /// overflow.
    ///
    /// # Errors
    /// Returns [`InvalidDebtDiscountAudit`] on too many tranches, duplicate
    /// tranche labels, zero `term_periods`, currency mismatch, or `Decimal`
    /// overflow/inexactness in a returned monetary summary field.
    pub fn try_new(input: &DebtDiscountAuditInput) -> Result<Self, InvalidDebtDiscountAudit> {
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
    pub const fn total_face_value(&self) -> NonNegativeMoney {
        self.total_face_value
    }

    #[must_use]
    pub const fn total_net_proceeds(&self) -> NonNegativeMoney {
        self.total_net_proceeds
    }

    #[must_use]
    pub const fn net_issuance_discount(&self) -> Money {
        self.net_issuance_discount
    }

    #[must_use]
    pub const fn total_nominal_coupon(&self) -> NonNegativeMoney {
        self.total_nominal_coupon
    }

    #[must_use]
    pub const fn total_reported_amortization(&self) -> Money {
        self.total_reported_amortization
    }

    #[must_use]
    pub const fn total_reported_interest_expense(&self) -> Money {
        self.total_reported_interest_expense
    }

    #[must_use]
    pub const fn total_surplus_discount_writeoffs(&self) -> NonNegativeMoney {
        self.total_surplus_discount_writeoffs
    }

    #[must_use]
    pub fn total_true_annual_amortization_ratio_string(&self) -> String {
        self.total_true_annual_amortization.to_ratio_string()
    }

    #[must_use]
    pub fn total_effective_interest_cost_ratio_string(&self) -> String {
        self.total_effective_interest_cost.to_ratio_string()
    }

    #[must_use]
    pub fn annual_interest_understatement_ratio_string(&self) -> String {
        self.annual_interest_understatement.to_ratio_string()
    }

    #[must_use]
    pub fn restated_net_income_ratio_string(&self) -> String {
        self.restated_net_income.to_ratio_string()
    }

    #[must_use]
    pub const fn surplus_writeoff_artifice(&self) -> bool {
        self.surplus_writeoff_artifice
    }

    #[must_use]
    pub fn reported_coverage_ratio_string(&self) -> Option<String> {
        self.reported_coverage_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }

    #[must_use]
    pub fn effective_coverage_ratio_string(&self) -> Option<String> {
        self.effective_coverage_ratio
            .as_ref()
            .map(ExactRational::to_ratio_string)
    }
}

fn common_money_scale(input: &DebtDiscountAuditInput) -> u32 {
    let mut scale = input
        .reported_ebit_before_interest
        .amount()
        .normalize()
        .scale()
        .max(input.reported_net_income.amount().normalize().scale());
    for t in &input.tranches {
        scale = scale
            .max(t.face_value.amount().normalize().scale())
            .max(t.net_proceeds.amount().normalize().scale())
            .max(t.annual_nominal_coupon.amount().normalize().scale())
            .max(
                t.reported_amortization_in_income
                    .amount()
                    .normalize()
                    .scale(),
            )
            .max(
                t.discount_written_off_to_surplus
                    .amount()
                    .normalize()
                    .scale(),
            );
    }
    scale
}

fn kernel_audit_to_scuro(
    audit: &scuro_kernel::debt_discount::KernelDebtDiscountAudit,
    scale: u32,
    currency: Currency,
) -> Result<Option<DebtDiscountAudit>, InvalidDebtDiscountAudit> {
    let Some(face_d) = scaled_u128_to_normalized_decimal(audit.total_face_value, scale) else {
        return Ok(None);
    };
    let Some(proc_d) = scaled_u128_to_normalized_decimal(audit.total_net_proceeds, scale) else {
        return Ok(None);
    };
    let Some(disc_d) = scaled_i128_to_normalized_decimal(audit.net_issuance_discount, scale) else {
        return Ok(None);
    };
    let Some(coup_d) = scaled_u128_to_normalized_decimal(audit.total_nominal_coupon, scale) else {
        return Ok(None);
    };
    let Some(rep_am_d) =
        scaled_i128_to_normalized_decimal(audit.total_reported_amortization, scale)
    else {
        return Ok(None);
    };
    let Some(rep_int_d) =
        scaled_i128_to_normalized_decimal(audit.total_reported_interest_expense, scale)
    else {
        return Ok(None);
    };
    let Some(wo_d) =
        scaled_u128_to_normalized_decimal(audit.total_surplus_discount_writeoffs, scale)
    else {
        return Ok(None);
    };

    Ok(Some(DebtDiscountAudit {
        currency,
        tranche_count: audit.tranche_count,
        total_face_value: canonical_non_negative_money(face_d, currency)?,
        total_net_proceeds: canonical_non_negative_money(proc_d, currency)?,
        net_issuance_discount: canonical_money(disc_d, currency),
        total_nominal_coupon: canonical_non_negative_money(coup_d, currency)?,
        total_reported_amortization: canonical_money(rep_am_d, currency),
        total_reported_interest_expense: canonical_money(rep_int_d, currency),
        total_surplus_discount_writeoffs: canonical_non_negative_money(wo_d, currency)?,
        total_true_annual_amortization: kernel_scaled_i128_ratio_to_exact(
            audit.total_true_annual_amortization,
            scale,
        ),
        total_effective_interest_cost: kernel_scaled_i128_ratio_to_exact(
            audit.total_effective_interest_cost,
            scale,
        ),
        annual_interest_understatement: kernel_scaled_i128_ratio_to_exact(
            audit.annual_interest_understatement,
            scale,
        ),
        restated_net_income: kernel_scaled_i128_ratio_to_exact(audit.restated_net_income, scale),
        surplus_writeoff_artifice: audit.surplus_writeoff_artifice,
        reported_coverage_ratio: audit
            .reported_coverage_ratio
            .map(kernel_u128_ratio_to_exact),
        effective_coverage_ratio: audit
            .effective_coverage_ratio
            .map(kernel_u128_ratio_to_exact),
    }))
}

fn try_audit_via_kernel(
    input: &DebtDiscountAuditInput,
    currency: Currency,
) -> Result<Option<DebtDiscountAudit>, InvalidDebtDiscountAudit> {
    let scale = common_money_scale(input);
    let Some(ebit) = decimal_to_scaled_i128(
        input.reported_ebit_before_interest.amount().normalize(),
        scale,
    ) else {
        return Ok(None);
    };
    let Some(ni) = decimal_to_scaled_i128(input.reported_net_income.amount().normalize(), scale)
    else {
        return Ok(None);
    };

    let mut kernel_tranches = Vec::with_capacity(input.tranches.len());
    for t in &input.tranches {
        let Some(face_value) = decimal_to_scaled_u128(t.face_value.amount().normalize(), scale)
        else {
            return Ok(None);
        };
        let Some(net_proceeds) = decimal_to_scaled_u128(t.net_proceeds.amount().normalize(), scale)
        else {
            return Ok(None);
        };
        let Some(annual_nominal_coupon) =
            decimal_to_scaled_u128(t.annual_nominal_coupon.amount().normalize(), scale)
        else {
            return Ok(None);
        };
        let Some(reported_amortization_in_income) = decimal_to_scaled_i128(
            t.reported_amortization_in_income.amount().normalize(),
            scale,
        ) else {
            return Ok(None);
        };
        let Some(discount_written_off_to_surplus) = decimal_to_scaled_u128(
            t.discount_written_off_to_surplus.amount().normalize(),
            scale,
        ) else {
            return Ok(None);
        };
        kernel_tranches.push(KernelDebtDiscountTranche {
            face_value,
            net_proceeds,
            term_periods: t.term_periods,
            annual_nominal_coupon,
            reported_amortization_in_income,
            discount_written_off_to_surplus,
        });
    }

    let audit = match evaluate_debt_discount(ebit, ni, &kernel_tranches) {
        Ok(audit) => audit,
        Err(
            DebtDiscountKernelError::TooManyTranches
            | DebtDiscountKernelError::ZeroTermPeriods(_)
            | DebtDiscountKernelError::Overflow,
        ) => return Ok(None),
    };

    kernel_audit_to_scuro(&audit, scale, currency)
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
) -> Result<Decimal, InvalidDebtDiscountAudit> {
    let dec = ExactRational::new_reduced(value.clone(), pow10_bigint(scale))
        .to_exact_decimal(currency)?;
    Ok(if dec.is_zero() { Decimal::ZERO } else { dec })
}

fn evaluate_audit_bigint(
    input: &DebtDiscountAuditInput,
    currency: Currency,
) -> Result<DebtDiscountAudit, InvalidDebtDiscountAudit> {
    let scale = common_money_scale(input);
    let scale_den = pow10_bigint(scale);
    let zero = BigInt::from(0u8);

    let ebit = decimal_to_scaled_bigint(input.reported_ebit_before_interest.amount(), scale);
    let ni = decimal_to_scaled_bigint(input.reported_net_income.amount(), scale);

    let mut total_face = zero.clone();
    let mut total_proc = zero.clone();
    let mut total_coup = zero.clone();
    let mut total_rep_amort = zero.clone();
    let mut total_writeoffs = zero.clone();
    let mut total_true_amort = ExactRational::zero();

    for t in &input.tranches {
        let face = decimal_to_scaled_bigint(t.face_value.amount(), scale);
        let proc = decimal_to_scaled_bigint(t.net_proceeds.amount(), scale);
        let coup = decimal_to_scaled_bigint(t.annual_nominal_coupon.amount(), scale);
        let rep_am = decimal_to_scaled_bigint(t.reported_amortization_in_income.amount(), scale);
        let wo = decimal_to_scaled_bigint(t.discount_written_off_to_surplus.amount(), scale);

        let tranche_amort =
            ExactRational::new_reduced(&face - &proc, BigInt::from(t.term_periods) * &scale_den);
        total_true_amort = total_true_amort.add(&tranche_amort);

        total_face += face;
        total_proc += proc;
        total_coup += coup;
        total_rep_amort += rep_am;
        total_writeoffs += wo;
    }

    let net_discount = &total_face - &total_proc;
    let total_rep_interest = &total_coup + &total_rep_amort;

    let coup_rat = ExactRational::new_reduced(total_coup.clone(), scale_den.clone());
    let rep_amort_rat = ExactRational::new_reduced(total_rep_amort.clone(), scale_den.clone());
    let ni_rat = ExactRational::new_reduced(ni, scale_den.clone());
    let ebit_rat = ExactRational::new_reduced(ebit.clone(), scale_den.clone());

    let total_effective_interest = coup_rat.add(&total_true_amort);
    let annual_understatement = total_true_amort.sub(&rep_amort_rat);
    let restated_ni = ni_rat.sub(&annual_understatement);
    let surplus_writeoff_artifice = total_writeoffs > zero && annual_understatement.is_positive();

    let reported_coverage_ratio = if ebit >= zero && total_rep_interest > zero {
        Some(ExactRational::new_reduced(ebit, total_rep_interest.clone()))
    } else {
        None
    };
    let effective_coverage_ratio =
        if !ebit_rat.is_negative() && total_effective_interest.is_positive() {
            ebit_rat.div(&total_effective_interest)
        } else {
            None
        };

    Ok(DebtDiscountAudit {
        currency,
        tranche_count: input.tranches.len(),
        total_face_value: canonical_non_negative_money(
            bigint_to_decimal(&total_face, scale, currency)?,
            currency,
        )?,
        total_net_proceeds: canonical_non_negative_money(
            bigint_to_decimal(&total_proc, scale, currency)?,
            currency,
        )?,
        net_issuance_discount: canonical_money(
            bigint_to_decimal(&net_discount, scale, currency)?,
            currency,
        ),
        total_nominal_coupon: canonical_non_negative_money(
            bigint_to_decimal(&total_coup, scale, currency)?,
            currency,
        )?,
        total_reported_amortization: canonical_money(
            bigint_to_decimal(&total_rep_amort, scale, currency)?,
            currency,
        ),
        total_reported_interest_expense: canonical_money(
            bigint_to_decimal(&total_rep_interest, scale, currency)?,
            currency,
        ),
        total_surplus_discount_writeoffs: canonical_non_negative_money(
            bigint_to_decimal(&total_writeoffs, scale, currency)?,
            currency,
        )?,
        total_true_annual_amortization: total_true_amort,
        total_effective_interest_cost: total_effective_interest,
        annual_interest_understatement: annual_understatement,
        restated_net_income: restated_ni,
        surplus_writeoff_artifice,
        reported_coverage_ratio,
        effective_coverage_ratio,
    })
}

#[cfg(test)]
pub(crate) fn try_debt_discount_via_kernel_for_test(
    input: &DebtDiscountAuditInput,
) -> Result<Option<DebtDiscountAudit>, InvalidDebtDiscountAudit> {
    let currency = validate_input(input)?;
    try_audit_via_kernel(input, currency)
}

#[cfg(test)]
pub(crate) fn evaluate_debt_discount_fallback_for_test(
    input: &DebtDiscountAuditInput,
) -> Result<DebtDiscountAudit, InvalidDebtDiscountAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
