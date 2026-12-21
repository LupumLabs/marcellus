//! Multi-period working-capital conversion, inventory-liquidation paradox,
//! and liquidating-value vs. reported-earnings cross-check (Graham and Dodd,
//! *Security Analysis*, Ch. 45, pp. 598-607: Manhattan Shirt 1929-1932,
//! Plymouth Cordage vs. H. R. Mallinson 1929-1932, and U.S. Rubber 1919-1920).

use num_bigint::BigInt;
use rust_decimal::Decimal;
use scuro_kernel::subsidiary_earnings::RationalI128;
use scuro_kernel::wc_conversion::{
    KernelBalanceSheetSnapshot, KernelWcConversionInput, WcConversionKernelError,
    evaluate_wc_conversion,
};
use serde::{Deserialize, Deserializer, Serialize, Serializer};

use super::asset_floors::RealizationFactor;
use super::gannon_quality::{
    ExactRational, deserialize_bounded_realization_factor, deserialize_exact_decimal,
};
use super::kernel_bridge::{
    decimal_to_scaled_i128, decimal_to_scaled_u128, scaled_i128_to_normalized_decimal,
};
use crate::{Currency, Money, MoneyError, NonNegativeMoney};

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
    NonNegativeMoney::try_from(money).map_err(serde::de::Error::custom)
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

/// Single-date balance-sheet composition for a Ch. 45 working-capital
/// conversion audit.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct BalanceSheetConversionSnapshot {
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_and_marketable: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub receivables: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub inventory: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub fixed_and_other_assets: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub current_liabilities: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub long_term_debt_and_prior_claims: NonNegativeMoney,
}

/// Input bundle for [`WorkingCapitalConversionAudit::try_new`].
///
/// Conservative realization weights (`receivables_realization`,
/// `inventory_realization`, `fixed_realization`) are explicit caller-supplied
/// [`RealizationFactor`] parameters in `[0, 1]`, never ambient defaults.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct WorkingCapitalConversionInput {
    pub opening: BalanceSheetConversionSnapshot,
    pub ending: BalanceSheetConversionSnapshot,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub cumulative_reported_net_income: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub cash_dividends_paid: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub net_equity_issuance: Money,
    #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
    pub receivables_realization: RealizationFactor,
    #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
    pub inventory_realization: RealizationFactor,
    #[serde(deserialize_with = "deserialize_bounded_realization_factor")]
    pub fixed_realization: RealizationFactor,
}

/// Exact Ch. 45 working-capital conversion, quick-liquidity trajectory,
/// clean-surplus book discrepancy, and liquidating-value conversion audit.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct WorkingCapitalConversionAudit {
    currency: Currency,
    opening_net_working_capital: Money,
    ending_net_working_capital: Money,
    delta_net_working_capital: Money,
    opening_quick_net_assets: Money,
    ending_quick_net_assets: Money,
    delta_quick_net_assets: Money,
    opening_net_cash_position: Money,
    ending_net_cash_position: Money,
    delta_net_cash_position: Money,
    delta_receivables: Money,
    delta_inventory: Money,
    delta_fixed_and_other: Money,
    delta_current_liabilities: Money,
    delta_total_debt_and_prior_claims: Money,
    opening_common_book_value: Money,
    ending_common_book_value: Money,
    delta_common_book_value: Money,
    indicated_book_change_from_income: Money,
    surplus_and_reserve_discrepancy: Money,
    #[serde(serialize_with = "serialize_exact_rational")]
    opening_liquidating_value: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    ending_liquidating_value: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    delta_liquidating_value: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    total_liquidating_gain_including_dividends: ExactRational,
    #[serde(serialize_with = "serialize_exact_rational")]
    liquidation_conversion_advantage: ExactRational,
    manhattan_shirt_paradox: bool,
    us_rubber_liquidity_deterioration: bool,
    us_rubber_liquidating_erosion: bool,
}

/// Validation or arithmetic failure when constructing [`WorkingCapitalConversionAudit`].
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidWorkingCapitalConversionAudit {
    #[error("monetary error in working-capital conversion audit: {0}")]
    Monetary(#[from] MoneyError),
}

fn check_currency(
    expected: Currency,
    actual: Currency,
) -> Result<(), InvalidWorkingCapitalConversionAudit> {
    let _ = Money::zero(expected).checked_add(Money::zero(actual))?;
    Ok(())
}

fn check_snapshot_currency(
    expected: Currency,
    s: &BalanceSheetConversionSnapshot,
) -> Result<(), InvalidWorkingCapitalConversionAudit> {
    check_currency(expected, s.cash_and_marketable.currency())?;
    check_currency(expected, s.receivables.currency())?;
    check_currency(expected, s.inventory.currency())?;
    check_currency(expected, s.fixed_and_other_assets.currency())?;
    check_currency(expected, s.current_liabilities.currency())?;
    check_currency(expected, s.long_term_debt_and_prior_claims.currency())?;
    Ok(())
}

fn validate_input(
    input: &WorkingCapitalConversionInput,
) -> Result<Currency, InvalidWorkingCapitalConversionAudit> {
    let currency = input.opening.cash_and_marketable.currency();
    check_snapshot_currency(currency, &input.opening)?;
    check_snapshot_currency(currency, &input.ending)?;
    check_currency(currency, input.cumulative_reported_net_income.currency())?;
    check_currency(currency, input.cash_dividends_paid.currency())?;
    check_currency(currency, input.net_equity_issuance.currency())?;
    Ok(currency)
}

impl WorkingCapitalConversionAudit {
    /// Evaluate Ch. 45 working-capital conversion, quick-liquidity trajectory,
    /// clean-surplus discrepancy, and conservative liquidating-value
    /// conversion.
    ///
    /// Delegates common-scale inputs to `scuro_kernel::wc_conversion` and
    /// transparently falls back to exact arbitrary-precision `BigInt` rational
    /// arithmetic when fixed-width `u128`/`i128` intermediates overflow.
    ///
    /// # Errors
    /// Returns [`InvalidWorkingCapitalConversionAudit`] on currency mismatch
    /// or `MoneyError::Inexact` / `MoneyError::Overflow` in a returned monetary
    /// summary field.
    pub fn try_new(
        input: &WorkingCapitalConversionInput,
    ) -> Result<Self, InvalidWorkingCapitalConversionAudit> {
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
    pub const fn opening_net_working_capital(&self) -> Money {
        self.opening_net_working_capital
    }

    #[must_use]
    pub const fn ending_net_working_capital(&self) -> Money {
        self.ending_net_working_capital
    }

    #[must_use]
    pub const fn delta_net_working_capital(&self) -> Money {
        self.delta_net_working_capital
    }

    #[must_use]
    pub const fn opening_quick_net_assets(&self) -> Money {
        self.opening_quick_net_assets
    }

    #[must_use]
    pub const fn ending_quick_net_assets(&self) -> Money {
        self.ending_quick_net_assets
    }

    #[must_use]
    pub const fn delta_quick_net_assets(&self) -> Money {
        self.delta_quick_net_assets
    }

    #[must_use]
    pub const fn opening_net_cash_position(&self) -> Money {
        self.opening_net_cash_position
    }

    #[must_use]
    pub const fn ending_net_cash_position(&self) -> Money {
        self.ending_net_cash_position
    }

    #[must_use]
    pub const fn delta_net_cash_position(&self) -> Money {
        self.delta_net_cash_position
    }

    #[must_use]
    pub const fn delta_receivables(&self) -> Money {
        self.delta_receivables
    }

    #[must_use]
    pub const fn delta_inventory(&self) -> Money {
        self.delta_inventory
    }

    #[must_use]
    pub const fn delta_fixed_and_other(&self) -> Money {
        self.delta_fixed_and_other
    }

    #[must_use]
    pub const fn delta_current_liabilities(&self) -> Money {
        self.delta_current_liabilities
    }

    #[must_use]
    pub const fn delta_total_debt_and_prior_claims(&self) -> Money {
        self.delta_total_debt_and_prior_claims
    }

    #[must_use]
    pub const fn opening_common_book_value(&self) -> Money {
        self.opening_common_book_value
    }

    #[must_use]
    pub const fn ending_common_book_value(&self) -> Money {
        self.ending_common_book_value
    }

    #[must_use]
    pub const fn delta_common_book_value(&self) -> Money {
        self.delta_common_book_value
    }

    #[must_use]
    pub const fn indicated_book_change_from_income(&self) -> Money {
        self.indicated_book_change_from_income
    }

    #[must_use]
    pub const fn surplus_and_reserve_discrepancy(&self) -> Money {
        self.surplus_and_reserve_discrepancy
    }

    #[must_use]
    pub fn opening_liquidating_value_ratio_string(&self) -> String {
        self.opening_liquidating_value.to_ratio_string()
    }

    #[must_use]
    pub fn ending_liquidating_value_ratio_string(&self) -> String {
        self.ending_liquidating_value.to_ratio_string()
    }

    #[must_use]
    pub fn delta_liquidating_value_ratio_string(&self) -> String {
        self.delta_liquidating_value.to_ratio_string()
    }

    #[must_use]
    pub fn total_liquidating_gain_including_dividends_ratio_string(&self) -> String {
        self.total_liquidating_gain_including_dividends
            .to_ratio_string()
    }

    #[must_use]
    pub fn liquidation_conversion_advantage_ratio_string(&self) -> String {
        self.liquidation_conversion_advantage.to_ratio_string()
    }

    #[must_use]
    pub const fn manhattan_shirt_paradox(&self) -> bool {
        self.manhattan_shirt_paradox
    }

    #[must_use]
    pub const fn us_rubber_liquidity_deterioration(&self) -> bool {
        self.us_rubber_liquidity_deterioration
    }

    #[must_use]
    pub const fn us_rubber_liquidating_erosion(&self) -> bool {
        self.us_rubber_liquidating_erosion
    }
}

fn snapshot_max_scale(s: &BalanceSheetConversionSnapshot) -> u32 {
    canonical_decimal(s.cash_and_marketable.amount())
        .scale()
        .max(canonical_decimal(s.receivables.amount()).scale())
        .max(canonical_decimal(s.inventory.amount()).scale())
        .max(canonical_decimal(s.fixed_and_other_assets.amount()).scale())
        .max(canonical_decimal(s.current_liabilities.amount()).scale())
        .max(canonical_decimal(s.long_term_debt_and_prior_claims.amount()).scale())
}

fn scale_snapshot(
    s: &BalanceSheetConversionSnapshot,
    scale: u32,
) -> Option<KernelBalanceSheetSnapshot> {
    Some(KernelBalanceSheetSnapshot {
        cash_and_marketable: decimal_to_scaled_u128(
            canonical_decimal(s.cash_and_marketable.amount()),
            scale,
        )?,
        receivables: decimal_to_scaled_u128(canonical_decimal(s.receivables.amount()), scale)?,
        inventory: decimal_to_scaled_u128(canonical_decimal(s.inventory.amount()), scale)?,
        fixed_and_other_assets: decimal_to_scaled_u128(
            canonical_decimal(s.fixed_and_other_assets.amount()),
            scale,
        )?,
        current_liabilities: decimal_to_scaled_u128(
            canonical_decimal(s.current_liabilities.amount()),
            scale,
        )?,
        long_term_debt_and_prior_claims: decimal_to_scaled_u128(
            canonical_decimal(s.long_term_debt_and_prior_claims.amount()),
            scale,
        )?,
    })
}

fn build_kernel_input(
    input: &WorkingCapitalConversionInput,
) -> Option<(u32, KernelWcConversionInput)> {
    let money_scale = snapshot_max_scale(&input.opening)
        .max(snapshot_max_scale(&input.ending))
        .max(canonical_decimal(input.cumulative_reported_net_income.amount()).scale())
        .max(canonical_decimal(input.cash_dividends_paid.amount()).scale())
        .max(canonical_decimal(input.net_equity_issuance.amount()).scale());
    let weight_scale = canonical_decimal(input.receivables_realization.get())
        .scale()
        .max(canonical_decimal(input.inventory_realization.get()).scale())
        .max(canonical_decimal(input.fixed_realization.get()).scale());
    let weight_den = 10_u128.checked_pow(weight_scale)?;
    let opening = scale_snapshot(&input.opening, money_scale)?;
    let ending = scale_snapshot(&input.ending, money_scale)?;
    let cumulative_reported_net_income = decimal_to_scaled_i128(
        canonical_decimal(input.cumulative_reported_net_income.amount()),
        money_scale,
    )?;
    let cash_dividends_paid = decimal_to_scaled_u128(
        canonical_decimal(input.cash_dividends_paid.amount()),
        money_scale,
    )?;
    let net_equity_issuance = decimal_to_scaled_i128(
        canonical_decimal(input.net_equity_issuance.amount()),
        money_scale,
    )?;
    let receivables_weight_num = decimal_to_scaled_u128(
        canonical_decimal(input.receivables_realization.get()),
        weight_scale,
    )?;
    let inventory_weight_num = decimal_to_scaled_u128(
        canonical_decimal(input.inventory_realization.get()),
        weight_scale,
    )?;
    let fixed_weight_num = decimal_to_scaled_u128(
        canonical_decimal(input.fixed_realization.get()),
        weight_scale,
    )?;
    Some((
        money_scale,
        KernelWcConversionInput {
            opening,
            ending,
            cumulative_reported_net_income,
            cash_dividends_paid,
            net_equity_issuance,
            receivables_weight_num,
            inventory_weight_num,
            fixed_weight_num,
            weight_den,
        },
    ))
}

fn try_audit_via_kernel(
    input: &WorkingCapitalConversionInput,
    currency: Currency,
) -> Option<WorkingCapitalConversionAudit> {
    let (money_scale, kernel_input) = build_kernel_input(input)?;
    let k = match evaluate_wc_conversion(kernel_input) {
        Ok(audit) => audit,
        Err(
            WcConversionKernelError::Overflow
            | WcConversionKernelError::ZeroWeightDenominator
            | WcConversionKernelError::WeightExceedsOne,
        ) => return None,
    };

    let to_money = |scaled: i128| -> Option<Money> {
        let dec = scaled_i128_to_normalized_decimal(scaled, money_scale)?;
        Some(canonical_money(dec, currency))
    };

    Some(WorkingCapitalConversionAudit {
        currency,
        opening_net_working_capital: to_money(k.opening_net_working_capital)?,
        ending_net_working_capital: to_money(k.ending_net_working_capital)?,
        delta_net_working_capital: to_money(k.delta_net_working_capital)?,
        opening_quick_net_assets: to_money(k.opening_quick_net_assets)?,
        ending_quick_net_assets: to_money(k.ending_quick_net_assets)?,
        delta_quick_net_assets: to_money(k.delta_quick_net_assets)?,
        opening_net_cash_position: to_money(k.opening_net_cash_position)?,
        ending_net_cash_position: to_money(k.ending_net_cash_position)?,
        delta_net_cash_position: to_money(k.delta_net_cash_position)?,
        delta_receivables: to_money(k.delta_receivables)?,
        delta_inventory: to_money(k.delta_inventory)?,
        delta_fixed_and_other: to_money(k.delta_fixed_and_other)?,
        delta_current_liabilities: to_money(k.delta_current_liabilities)?,
        delta_total_debt_and_prior_claims: to_money(k.delta_total_debt_and_prior_claims)?,
        opening_common_book_value: to_money(k.opening_common_book_value)?,
        ending_common_book_value: to_money(k.ending_common_book_value)?,
        delta_common_book_value: to_money(k.delta_common_book_value)?,
        indicated_book_change_from_income: to_money(k.indicated_book_change_from_income)?,
        surplus_and_reserve_discrepancy: to_money(k.surplus_and_reserve_discrepancy)?,
        opening_liquidating_value: kernel_scaled_i128_ratio_to_exact(
            k.opening_liquidating_value,
            money_scale,
        ),
        ending_liquidating_value: kernel_scaled_i128_ratio_to_exact(
            k.ending_liquidating_value,
            money_scale,
        ),
        delta_liquidating_value: kernel_scaled_i128_ratio_to_exact(
            k.delta_liquidating_value,
            money_scale,
        ),
        total_liquidating_gain_including_dividends: kernel_scaled_i128_ratio_to_exact(
            k.total_liquidating_gain_including_dividends,
            money_scale,
        ),
        liquidation_conversion_advantage: kernel_scaled_i128_ratio_to_exact(
            k.liquidation_conversion_advantage,
            money_scale,
        ),
        manhattan_shirt_paradox: k.manhattan_shirt_paradox,
        us_rubber_liquidity_deterioration: k.us_rubber_liquidity_deterioration,
        us_rubber_liquidating_erosion: k.us_rubber_liquidating_erosion,
    })
}

struct SnapshotExact {
    cash: ExactRational,
    rec: ExactRational,
    inv: ExactRational,
    fixed: ExactRational,
    cl: ExactRational,
    lt: ExactRational,
}

impl SnapshotExact {
    fn from_snapshot(s: &BalanceSheetConversionSnapshot) -> Self {
        Self {
            cash: ExactRational::from_decimal(canonical_decimal(s.cash_and_marketable.amount())),
            rec: ExactRational::from_decimal(canonical_decimal(s.receivables.amount())),
            inv: ExactRational::from_decimal(canonical_decimal(s.inventory.amount())),
            fixed: ExactRational::from_decimal(canonical_decimal(
                s.fixed_and_other_assets.amount(),
            )),
            cl: ExactRational::from_decimal(canonical_decimal(s.current_liabilities.amount())),
            lt: ExactRational::from_decimal(canonical_decimal(
                s.long_term_debt_and_prior_claims.amount(),
            )),
        }
    }

    fn nwc(&self) -> ExactRational {
        self.cash.add(&self.rec).add(&self.inv).sub(&self.cl)
    }

    fn quick(&self) -> ExactRational {
        self.cash.add(&self.rec).sub(&self.cl)
    }

    fn debt(&self) -> ExactRational {
        self.cl.add(&self.lt)
    }

    fn net_cash(&self) -> ExactRational {
        self.cash.sub(&self.debt())
    }

    fn book(&self) -> ExactRational {
        self.cash
            .add(&self.rec)
            .add(&self.inv)
            .add(&self.fixed)
            .sub(&self.debt())
    }

    fn liquidating(
        &self,
        w_rec: &ExactRational,
        w_inv: &ExactRational,
        w_fixed: &ExactRational,
    ) -> ExactRational {
        self.cash
            .add(&self.rec.mul(w_rec))
            .add(&self.inv.mul(w_inv))
            .add(&self.fixed.mul(w_fixed))
            .sub(&self.debt())
    }
}

fn evaluate_audit_bigint(
    input: &WorkingCapitalConversionInput,
    currency: Currency,
) -> Result<WorkingCapitalConversionAudit, InvalidWorkingCapitalConversionAudit> {
    let o = SnapshotExact::from_snapshot(&input.opening);
    let e = SnapshotExact::from_snapshot(&input.ending);
    let ni = ExactRational::from_decimal(canonical_decimal(
        input.cumulative_reported_net_income.amount(),
    ));
    let div = ExactRational::from_decimal(canonical_decimal(input.cash_dividends_paid.amount()));
    let iss = ExactRational::from_decimal(canonical_decimal(input.net_equity_issuance.amount()));
    let w_rec = ExactRational::from_decimal(canonical_decimal(input.receivables_realization.get()));
    let w_inv = ExactRational::from_decimal(canonical_decimal(input.inventory_realization.get()));
    let w_fixed = ExactRational::from_decimal(canonical_decimal(input.fixed_realization.get()));

    let o_nwc = o.nwc();
    let e_nwc = e.nwc();
    let d_nwc = e_nwc.sub(&o_nwc);
    let o_quick = o.quick();
    let e_quick = e.quick();
    let d_quick = e_quick.sub(&o_quick);
    let o_net_cash = o.net_cash();
    let e_net_cash = e.net_cash();
    let d_net_cash = e_net_cash.sub(&o_net_cash);
    let d_rec = e.rec.sub(&o.rec);
    let d_inv = e.inv.sub(&o.inv);
    let d_fix = e.fixed.sub(&o.fixed);
    let d_cl = e.cl.sub(&o.cl);
    let d_debt = e.debt().sub(&o.debt());
    let o_book = o.book();
    let e_book = e.book();
    let d_book = e_book.sub(&o_book);
    let indicated = ni.sub(&div).add(&iss);
    let discrepancy = d_book.sub(&indicated);

    let o_liq = o.liquidating(&w_rec, &w_inv, &w_fixed);
    let e_liq = e.liquidating(&w_rec, &w_inv, &w_fixed);
    let d_liq = e_liq.sub(&o_liq);
    let total_liq_gain = d_liq.add(&div).sub(&iss);
    let liq_advantage = d_liq.sub(&d_book);

    let to_money = |r: &ExactRational| -> Result<Money, InvalidWorkingCapitalConversionAudit> {
        Ok(canonical_money(r.to_exact_decimal(currency)?, currency))
    };

    Ok(WorkingCapitalConversionAudit {
        currency,
        opening_net_working_capital: to_money(&o_nwc)?,
        ending_net_working_capital: to_money(&e_nwc)?,
        delta_net_working_capital: to_money(&d_nwc)?,
        opening_quick_net_assets: to_money(&o_quick)?,
        ending_quick_net_assets: to_money(&e_quick)?,
        delta_quick_net_assets: to_money(&d_quick)?,
        opening_net_cash_position: to_money(&o_net_cash)?,
        ending_net_cash_position: to_money(&e_net_cash)?,
        delta_net_cash_position: to_money(&d_net_cash)?,
        delta_receivables: to_money(&d_rec)?,
        delta_inventory: to_money(&d_inv)?,
        delta_fixed_and_other: to_money(&d_fix)?,
        delta_current_liabilities: to_money(&d_cl)?,
        delta_total_debt_and_prior_claims: to_money(&d_debt)?,
        opening_common_book_value: to_money(&o_book)?,
        ending_common_book_value: to_money(&e_book)?,
        delta_common_book_value: to_money(&d_book)?,
        indicated_book_change_from_income: to_money(&indicated)?,
        surplus_and_reserve_discrepancy: to_money(&discrepancy)?,
        opening_liquidating_value: o_liq,
        ending_liquidating_value: e_liq,
        delta_liquidating_value: d_liq.clone(),
        total_liquidating_gain_including_dividends: total_liq_gain,
        liquidation_conversion_advantage: liq_advantage,
        manhattan_shirt_paradox: ni.is_negative() && d_liq.is_positive(),
        us_rubber_liquidity_deterioration: ni.is_positive() && d_quick.is_negative(),
        us_rubber_liquidating_erosion: ni.is_positive() && d_liq.is_negative(),
    })
}

#[cfg(test)]
pub(super) fn try_wc_conversion_via_kernel_for_test(
    input: &WorkingCapitalConversionInput,
) -> Result<Option<WorkingCapitalConversionAudit>, InvalidWorkingCapitalConversionAudit> {
    let currency = validate_input(input)?;
    Ok(try_audit_via_kernel(input, currency))
}

#[cfg(test)]
pub(super) fn evaluate_wc_conversion_fallback_for_test(
    input: &WorkingCapitalConversionInput,
) -> Result<WorkingCapitalConversionAudit, InvalidWorkingCapitalConversionAudit> {
    let currency = validate_input(input)?;
    evaluate_audit_bigint(input, currency)
}
