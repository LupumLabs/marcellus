//! Indenture protective covenants and exact dividend-distribution ceiling
//! audit (Graham and Dodd, *Security Analysis*, Ch. 19, pp. 242-248:
//! B. F. Goodrich First 4 1/4s, Fairbanks Morse Debenture 4s, Wheeling Steel
//! First 4 1/2s, Republic Steel General 4 1/2s, New York Edison First Lien,
//! American Machine & Foundry 6s, and U.S. Radiator 5s).

use std::fmt;

use num_bigint::BigInt;
use num_traits::{Signed, Zero};
use rust_decimal::Decimal;
use scuro_kernel::covenants::{
    KernelCovenantBalanceSheet, KernelCovenantClause, KernelCovenantKind, KernelCovenantRemedy,
    MAX_COVENANT_CLAUSES as KERNEL_MAX_COVENANT_CLAUSES, evaluate_indenture_covenants,
};
use serde::de::{Error as _, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::gannon_quality::deserialize_exact_decimal;
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, non_negative_decimal_to_u128_rational,
    scaled_u128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Maximum number of covenant clauses admitted in one [`IndentureCovenantAudit`].
pub const MAX_COVENANT_CLAUSES: usize = KERNEL_MAX_COVENANT_CLAUSES;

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

/// Contractual remedy attached to a protective covenant clause.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum CovenantRemedy {
    /// Breach prohibits common dividends until compliance is restored.
    DividendStopper,
    /// Breach constitutes an event of default and blocks common dividends.
    EventOfDefault,
    /// Breach bars issuance of additional parity or senior debt only.
    NewDebtIssuanceBar,
}

impl From<CovenantRemedy> for KernelCovenantRemedy {
    fn from(value: CovenantRemedy) -> Self {
        match value {
            CovenantRemedy::DividendStopper => Self::DividendStopper,
            CovenantRemedy::EventOfDefault => Self::EventOfDefault,
            CovenantRemedy::NewDebtIssuanceBar => Self::NewDebtIssuanceBar,
        }
    }
}

/// Protective balance-sheet or earnings-coverage test specified by an indenture.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum IndentureCovenantKind {
    /// `current_assets / current_liabilities >= minimum_ratio`.
    CurrentRatioMinimum,
    /// `(current_assets - current_liabilities) / funded_debt >= minimum_ratio`.
    NetCurrentAssetsToFundedDebt,
    /// `current_assets / total_liabilities >= minimum_ratio`.
    CurrentAssetsToTotalLiabilities,
    /// `earnings_before_charges / total_interest_charges >= minimum_ratio`
    /// with `earnings_before_charges >= 0`.
    EarningsCoverageMinimum,
}

impl From<IndentureCovenantKind> for KernelCovenantKind {
    fn from(value: IndentureCovenantKind) -> Self {
        match value {
            IndentureCovenantKind::CurrentRatioMinimum => Self::CurrentRatioMinimum,
            IndentureCovenantKind::NetCurrentAssetsToFundedDebt => {
                Self::NetCurrentAssetsToFundedDebt
            }
            IndentureCovenantKind::CurrentAssetsToTotalLiabilities => {
                Self::CurrentAssetsToTotalLiabilities
            }
            IndentureCovenantKind::EarningsCoverageMinimum => Self::EarningsCoverageMinimum,
        }
    }
}

/// Single indenture protective covenant with an explicit caller-supplied
/// minimum threshold (never defaulted).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IndentureCovenantClause {
    pub kind: IndentureCovenantKind,
    pub remedy: CovenantRemedy,
    #[serde(deserialize_with = "deserialize_exact_decimal")]
    pub minimum_ratio: Decimal,
}

fn deserialize_bounded_clauses<'de, D>(
    deserializer: D,
) -> Result<Vec<IndentureCovenantClause>, D::Error>
where
    D: Deserializer<'de>,
{
    struct ClausesVisitor;

    impl<'de> Visitor<'de> for ClausesVisitor {
        type Value = Vec<IndentureCovenantClause>;

        fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            write!(
                f,
                "a non-empty sequence of at most {MAX_COVENANT_CLAUSES} indenture covenant clauses"
            )
        }

        fn visit_seq<A>(self, mut seq: A) -> Result<Self::Value, A::Error>
        where
            A: SeqAccess<'de>,
        {
            let mut clauses = Vec::new();
            while let Some(clause) = seq.next_element::<IndentureCovenantClause>()? {
                if clauses.len() >= MAX_COVENANT_CLAUSES {
                    return Err(A::Error::custom(format!(
                        "covenant audit exceeds maximum of {MAX_COVENANT_CLAUSES} clauses"
                    )));
                }
                clauses.push(clause);
            }
            Ok(clauses)
        }
    }

    deserializer.deserialize_seq(ClausesVisitor)
}

/// Caller-supplied snapshot and covenant clauses for [`IndentureCovenantAudit::try_new`].
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct IndentureCovenantAuditInput {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_assets: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub current_assets: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub current_liabilities: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub total_liabilities: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub funded_debt: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub earnings_before_charges: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub total_interest_charges: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_bounded_clauses")]
    pub clauses: Vec<IndentureCovenantClause>,
}

/// Per-clause compliance verdict and exact dividend headroom.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct CovenantClauseEvaluation {
    kind: IndentureCovenantKind,
    remedy: CovenantRemedy,
    minimum_ratio: Decimal,
    satisfied: bool,
    clause_max_dividend: NonNegativeMoney,
}

impl CovenantClauseEvaluation {
    #[must_use]
    pub const fn kind(self) -> IndentureCovenantKind {
        self.kind
    }

    #[must_use]
    pub const fn remedy(self) -> CovenantRemedy {
        self.remedy
    }

    #[must_use]
    pub const fn minimum_ratio(self) -> Decimal {
        self.minimum_ratio
    }

    #[must_use]
    pub const fn is_satisfied(self) -> bool {
        self.satisfied
    }

    #[must_use]
    pub const fn clause_max_dividend(self) -> NonNegativeMoney {
        self.clause_max_dividend
    }
}

/// Multi-clause indenture protective covenant audit with exact dividend ceiling.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct IndentureCovenantAudit {
    currency: Currency,
    clauses: Box<[CovenantClauseEvaluation]>,
    breached_clause_count: usize,
    dividend_blocked: bool,
    event_of_default: bool,
    new_debt_barred: bool,
    max_compliant_dividend: NonNegativeMoney,
}

/// Why an [`IndentureCovenantAudit`] could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidIndentureCovenantAudit {
    #[error("covenant audit requires at least one clause")]
    EmptyClauses,
    #[error("covenant audit exceeds maximum of {limit} clauses")]
    TooManyClauses { limit: usize },
    #[error("covenant clause at index {index} has negative minimum ratio")]
    NegativeMinimumRatio { index: usize },
    #[error("cash assets must not exceed current assets")]
    CashExceedsCurrentAssets,
    #[error("current liabilities must not exceed total liabilities")]
    CurrentLiabilitiesExceedTotal,
    #[error("covenant audit monetary inputs must share one currency")]
    CurrencyMismatch(#[from] MoneyError),
    #[error("covenant dividend ceiling exceeded exact Decimal range")]
    ArithmeticOverflow,
}

impl IndentureCovenantAudit {
    /// Audit an indenture balance-sheet snapshot against explicit protective
    /// covenant clauses.
    ///
    /// Delegates common-scale evaluations to `scuro_kernel::covenants` and
    /// falls back to exact `BigInt` slack arithmetic at the same common monetary
    /// scale when `u128`/`i128` scaling overflows.
    ///
    /// # Errors
    /// Returns [`InvalidIndentureCovenantAudit`] on empty/excess clauses,
    /// negative threshold ratios, inconsistent balance-sheet containment,
    /// mismatched currencies, or decimal representation overflow.
    pub fn try_new(
        input: &IndentureCovenantAuditInput,
    ) -> Result<Self, InvalidIndentureCovenantAudit> {
        validate_input(input)?;
        if let Some(via_kernel) = try_audit_via_kernel(input) {
            return Ok(via_kernel);
        }
        evaluate_audit_bigint(input)
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub fn clauses(&self) -> &[CovenantClauseEvaluation] {
        &self.clauses
    }

    #[must_use]
    pub const fn breached_clause_count(&self) -> usize {
        self.breached_clause_count
    }

    #[must_use]
    pub const fn is_all_satisfied(&self) -> bool {
        self.breached_clause_count == 0
    }

    #[must_use]
    pub const fn is_dividend_blocked(&self) -> bool {
        self.dividend_blocked
    }

    #[must_use]
    pub const fn is_event_of_default(&self) -> bool {
        self.event_of_default
    }

    #[must_use]
    pub const fn is_new_debt_barred(&self) -> bool {
        self.new_debt_barred
    }

    #[must_use]
    pub const fn max_compliant_dividend(&self) -> NonNegativeMoney {
        self.max_compliant_dividend
    }
}

fn validate_input(
    input: &IndentureCovenantAuditInput,
) -> Result<(), InvalidIndentureCovenantAudit> {
    if input.clauses.is_empty() {
        return Err(InvalidIndentureCovenantAudit::EmptyClauses);
    }
    if input.clauses.len() > MAX_COVENANT_CLAUSES {
        return Err(InvalidIndentureCovenantAudit::TooManyClauses {
            limit: MAX_COVENANT_CLAUSES,
        });
    }
    let currency = input.cash_assets.currency();
    let check_ccy = |other: Currency| -> Result<(), InvalidIndentureCovenantAudit> {
        Money::zero(currency).checked_add(Money::zero(other))?;
        Ok(())
    };
    check_ccy(input.current_assets.currency())?;
    check_ccy(input.current_liabilities.currency())?;
    check_ccy(input.total_liabilities.currency())?;
    check_ccy(input.funded_debt.currency())?;
    check_ccy(input.earnings_before_charges.currency())?;
    check_ccy(input.total_interest_charges.currency())?;

    if input.cash_assets.amount() > input.current_assets.amount() {
        return Err(InvalidIndentureCovenantAudit::CashExceedsCurrentAssets);
    }
    if input.current_liabilities.amount() > input.total_liabilities.amount() {
        return Err(InvalidIndentureCovenantAudit::CurrentLiabilitiesExceedTotal);
    }
    for (index, clause) in input.clauses.iter().enumerate() {
        if clause.minimum_ratio < Decimal::ZERO {
            return Err(InvalidIndentureCovenantAudit::NegativeMinimumRatio { index });
        }
    }
    Ok(())
}

fn normalize_decimal(value: Decimal) -> Decimal {
    if value.is_zero() {
        Decimal::ZERO
    } else {
        value.normalize()
    }
}

fn clause_exact_slack_scale(
    input: &IndentureCovenantAuditInput,
    clause: IndentureCovenantClause,
) -> Option<u32> {
    let ratio_scale = normalize_decimal(clause.minimum_ratio).scale();
    let cash_scale = normalize_decimal(input.cash_assets.amount()).scale();
    let curr_assets_scale = normalize_decimal(input.current_assets.amount()).scale();
    match clause.kind {
        IndentureCovenantKind::CurrentRatioMinimum => {
            let prod = normalize_decimal(input.current_liabilities.amount())
                .scale()
                .checked_add(ratio_scale)?;
            Some(cash_scale.max(curr_assets_scale).max(prod))
        }
        IndentureCovenantKind::CurrentAssetsToTotalLiabilities => {
            let prod = normalize_decimal(input.total_liabilities.amount())
                .scale()
                .checked_add(ratio_scale)?;
            Some(cash_scale.max(curr_assets_scale).max(prod))
        }
        IndentureCovenantKind::NetCurrentAssetsToFundedDebt => {
            let curr_liab_scale = normalize_decimal(input.current_liabilities.amount()).scale();
            let prod = normalize_decimal(input.funded_debt.amount())
                .scale()
                .checked_add(ratio_scale)?;
            Some(
                cash_scale
                    .max(curr_assets_scale)
                    .max(curr_liab_scale)
                    .max(prod),
            )
        }
        IndentureCovenantKind::EarningsCoverageMinimum => Some(cash_scale),
    }
}

fn kernel_exact_monetary_scale(input: &IndentureCovenantAuditInput) -> Option<u32> {
    let mut scale = normalize_decimal(input.cash_assets.amount())
        .scale()
        .max(normalize_decimal(input.current_assets.amount()).scale())
        .max(normalize_decimal(input.current_liabilities.amount()).scale())
        .max(normalize_decimal(input.total_liabilities.amount()).scale())
        .max(normalize_decimal(input.funded_debt.amount()).scale())
        .max(normalize_decimal(input.earnings_before_charges.amount()).scale())
        .max(normalize_decimal(input.total_interest_charges.amount()).scale());
    for &clause in &input.clauses {
        scale = scale.max(clause_exact_slack_scale(input, clause)?);
    }
    Some(scale)
}

pub(crate) fn try_audit_via_kernel(
    input: &IndentureCovenantAuditInput,
) -> Option<IndentureCovenantAudit> {
    let scale = kernel_exact_monetary_scale(input)?;
    let bs = KernelCovenantBalanceSheet {
        cash_assets: decimal_to_scaled_u128(normalize_decimal(input.cash_assets.amount()), scale)?,
        current_assets: decimal_to_scaled_u128(
            normalize_decimal(input.current_assets.amount()),
            scale,
        )?,
        current_liabilities: decimal_to_scaled_u128(
            normalize_decimal(input.current_liabilities.amount()),
            scale,
        )?,
        total_liabilities: decimal_to_scaled_u128(
            normalize_decimal(input.total_liabilities.amount()),
            scale,
        )?,
        funded_debt: decimal_to_scaled_u128(normalize_decimal(input.funded_debt.amount()), scale)?,
        earnings_before_charges: decimal_to_scaled_i128(
            normalize_decimal(input.earnings_before_charges.amount()),
            scale,
        )?,
        total_interest_charges: decimal_to_scaled_u128(
            normalize_decimal(input.total_interest_charges.amount()),
            scale,
        )?,
    };

    let mut kernel_clauses = Vec::with_capacity(input.clauses.len());
    for clause in &input.clauses {
        let (min_num, min_den) =
            non_negative_decimal_to_u128_rational(normalize_decimal(clause.minimum_ratio))?;
        kernel_clauses.push(KernelCovenantClause {
            kind: clause.kind.into(),
            remedy: clause.remedy.into(),
            min_num,
            min_den,
        });
    }

    let audit = evaluate_indenture_covenants(bs, &kernel_clauses).ok()?;
    let currency = input.cash_assets.currency();
    let mut evaluations = Vec::with_capacity(audit.clauses.len());
    for (orig, eval) in input.clauses.iter().zip(audit.clauses.iter()) {
        let cap_dec = scaled_u128_to_normalized_decimal(eval.clause_max_dividend, scale)?;
        let cap_money = NonNegativeMoney::new(cap_dec, currency).ok()?;
        evaluations.push(CovenantClauseEvaluation {
            kind: orig.kind,
            remedy: orig.remedy,
            minimum_ratio: orig.minimum_ratio,
            satisfied: eval.satisfied,
            clause_max_dividend: cap_money,
        });
    }
    let max_dec = scaled_u128_to_normalized_decimal(audit.max_compliant_dividend, scale)?;
    let max_compliant_dividend = NonNegativeMoney::new(max_dec, currency).ok()?;

    Some(IndentureCovenantAudit {
        currency,
        clauses: evaluations.into_boxed_slice(),
        breached_clause_count: audit.breached_clause_count,
        dividend_blocked: audit.dividend_blocked,
        event_of_default: audit.event_of_default,
        new_debt_barred: audit.new_debt_barred,
        max_compliant_dividend,
    })
}

fn decimal_to_scaled_bigint(value: Decimal, target_scale: u32) -> BigInt {
    let norm = value.normalize();
    let shift = target_scale - norm.scale();
    BigInt::from(norm.mantissa()) * BigInt::from(10u8).pow(shift)
}

fn bigint_to_normalized_non_negative_money(
    mut value: BigInt,
    mut scale: u32,
    currency: Currency,
) -> Result<NonNegativeMoney, InvalidIndentureCovenantAudit> {
    let ten = BigInt::from(10u8);
    while scale > 0 && (&value % &ten).is_zero() {
        value /= &ten;
        scale -= 1;
    }
    let signed =
        i128::try_from(&value).map_err(|_| InvalidIndentureCovenantAudit::ArithmeticOverflow)?;
    let dec = Decimal::try_from_i128_with_scale(signed, scale)
        .map_err(|_| InvalidIndentureCovenantAudit::ArithmeticOverflow)?;
    NonNegativeMoney::new(dec, currency)
        .map_err(|_| InvalidIndentureCovenantAudit::ArithmeticOverflow)
}

fn exact_asset_clause_bigint(
    cash: Decimal,
    available_dec: Decimal,
    sub_dec: Option<Decimal>,
    rhs_dec: Decimal,
    ratio_dec: Decimal,
    currency: Currency,
) -> Result<(bool, NonNegativeMoney), InvalidIndentureCovenantAudit> {
    let cash_n = cash.normalize();
    let avail_n = available_dec.normalize();
    let rhs_n = rhs_dec.normalize();
    let ratio_n = ratio_dec.normalize();

    let prod_scale = rhs_n
        .scale()
        .checked_add(ratio_n.scale())
        .ok_or(InvalidIndentureCovenantAudit::ArithmeticOverflow)?;
    let mut slack_scale = cash_n.scale().max(avail_n.scale()).max(prod_scale);
    if let Some(sub) = sub_dec {
        slack_scale = slack_scale.max(sub.normalize().scale());
    }

    let cash_s = decimal_to_scaled_bigint(cash_n, slack_scale);
    let mut avail_s = decimal_to_scaled_bigint(avail_n, slack_scale);
    if let Some(sub) = sub_dec {
        avail_s -= decimal_to_scaled_bigint(sub, slack_scale);
    }
    let rhs_prod = BigInt::from(rhs_n.mantissa())
        * BigInt::from(ratio_n.mantissa())
        * BigInt::from(10u8).pow(slack_scale - prod_scale);

    if avail_s.is_negative() || avail_s < rhs_prod {
        return Ok((false, NonNegativeMoney::zero(currency)));
    }
    let exact_slack = (avail_s - rhs_prod).min(cash_s);
    let cap_money = bigint_to_normalized_non_negative_money(exact_slack, slack_scale, currency)?;
    Ok((true, cap_money))
}

pub(crate) fn evaluate_audit_bigint(
    input: &IndentureCovenantAuditInput,
) -> Result<IndentureCovenantAudit, InvalidIndentureCovenantAudit> {
    let currency = input.cash_assets.currency();
    let cash_norm = NonNegativeMoney::new(input.cash_assets.amount().normalize(), currency)
        .map_err(|_| InvalidIndentureCovenantAudit::ArithmeticOverflow)?;

    let mut evals = Vec::with_capacity(input.clauses.len());
    let mut breached_clause_count = 0usize;
    let mut dividend_blocked = false;
    let mut event_of_default = false;
    let mut new_debt_barred = false;
    let mut max_div = cash_norm;

    for clause in &input.clauses {
        let (satisfied, cap_money) = match clause.kind {
            IndentureCovenantKind::CurrentRatioMinimum => exact_asset_clause_bigint(
                input.cash_assets.amount(),
                input.current_assets.amount(),
                None,
                input.current_liabilities.amount(),
                clause.minimum_ratio,
                currency,
            )?,
            IndentureCovenantKind::CurrentAssetsToTotalLiabilities => exact_asset_clause_bigint(
                input.cash_assets.amount(),
                input.current_assets.amount(),
                None,
                input.total_liabilities.amount(),
                clause.minimum_ratio,
                currency,
            )?,
            IndentureCovenantKind::NetCurrentAssetsToFundedDebt => exact_asset_clause_bigint(
                input.cash_assets.amount(),
                input.current_assets.amount(),
                Some(input.current_liabilities.amount()),
                input.funded_debt.amount(),
                clause.minimum_ratio,
                currency,
            )?,
            IndentureCovenantKind::EarningsCoverageMinimum => {
                let ebit_n = input.earnings_before_charges.amount().normalize();
                let int_n = input.total_interest_charges.amount().normalize();
                let ratio_n = clause.minimum_ratio.normalize();
                let prod_scale = int_n
                    .scale()
                    .checked_add(ratio_n.scale())
                    .ok_or(InvalidIndentureCovenantAudit::ArithmeticOverflow)?;
                let cmp_scale = ebit_n.scale().max(prod_scale);
                let ebit_s = decimal_to_scaled_bigint(ebit_n, cmp_scale);
                let req_s = BigInt::from(int_n.mantissa())
                    * BigInt::from(ratio_n.mantissa())
                    * BigInt::from(10u8).pow(cmp_scale - prod_scale);
                let ok = !ebit_s.is_negative() && ebit_s >= req_s;
                let cap = if ok {
                    cash_norm
                } else {
                    NonNegativeMoney::zero(currency)
                };
                (ok, cap)
            }
        };

        if !satisfied {
            breached_clause_count += 1;
            match clause.remedy {
                CovenantRemedy::DividendStopper => dividend_blocked = true,
                CovenantRemedy::EventOfDefault => {
                    dividend_blocked = true;
                    event_of_default = true;
                }
                CovenantRemedy::NewDebtIssuanceBar => new_debt_barred = true,
            }
        }
        if matches!(
            clause.remedy,
            CovenantRemedy::DividendStopper | CovenantRemedy::EventOfDefault
        ) && cap_money.amount() < max_div.amount()
        {
            max_div = cap_money;
        }
        evals.push(CovenantClauseEvaluation {
            kind: clause.kind,
            remedy: clause.remedy,
            minimum_ratio: clause.minimum_ratio,
            satisfied,
            clause_max_dividend: cap_money,
        });
    }

    Ok(IndentureCovenantAudit {
        currency,
        clauses: evals.into_boxed_slice(),
        breached_clause_count,
        dividend_blocked,
        event_of_default,
        new_debt_barred,
        max_compliant_dividend: max_div,
    })
}
