use std::borrow::Cow;

use num_bigint::BigInt;
use rust_decimal::Decimal;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use crate::{Currency, Money, MoneyError, NonNegativeMoney};

const MAX_RATE_TEXT_BYTES: usize = 64;

/// Inputs for decomposing recurring operating income into gross profit,
/// overhead, depreciation, amortization, and stock-based compensation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GrossProfitDecompositionInput {
    pub revenue: NonNegativeMoney,
    pub cost_of_goods_sold: NonNegativeMoney,
    pub operating_overhead_expenses: NonNegativeMoney,
    pub depreciation_ppe: NonNegativeMoney,
    pub intangible_amortization: NonNegativeMoney,
    pub stock_based_compensation: NonNegativeMoney,
}

/// Qualitative-safe operating-leverage classification (`GrossProfit / EBIT`).
///
/// Prevents sign-flipped operating-leverage ratios when recurring EBIT is zero
/// or negative (Graham and Dodd, Ch. 37 & Ch. 41; Geoff Gannon).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum OperatingLeverageOutcome {
    Covered {
        gross_profit: Money,
        recurring_ebit: NonNegativeMoney,
        #[serde(with = "rust_decimal::serde::str")]
        gross_profit_to_ebit: Decimal,
    },
    OperatingDeficit {
        gross_profit: Money,
        recurring_ebit: Money,
    },
}

/// Exact single-currency gross-profit and cost-structure decomposition.
///
/// Establishes by construction:
/// * `gross_profit == revenue - cost_of_goods_sold`
/// * `recurring_ebit == gross_profit - operating_overhead_expenses - depreciation_ppe - intangible_amortization - stock_based_compensation`
/// * `recurring_ebitda == recurring_ebit + depreciation_ppe + intangible_amortization`
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct GrossProfitDecomposition {
    currency: Currency,
    revenue: NonNegativeMoney,
    cost_of_goods_sold: NonNegativeMoney,
    operating_overhead_expenses: NonNegativeMoney,
    depreciation_ppe: NonNegativeMoney,
    intangible_amortization: NonNegativeMoney,
    stock_based_compensation: NonNegativeMoney,
    gross_profit: Money,
    recurring_ebit: Money,
    recurring_ebit_before_sbc: Money,
    recurring_ebitda: Money,
    operating_leverage: OperatingLeverageOutcome,
}

impl GrossProfitDecomposition {
    /// Validate currency coherence and derive exact gross profit, recurring
    /// EBIT, EBITDA, and qualitative-safe operating leverage.
    ///
    /// # Errors
    /// Returns [`MoneyError`] on currency mismatch or arithmetic overflow.
    pub fn try_new(input: GrossProfitDecompositionInput) -> Result<Self, MoneyError> {
        let currency = input.revenue.currency();
        let gross_profit = input
            .revenue
            .money()
            .checked_sub(input.cost_of_goods_sold.money())?;
        let ebit_before_sbc = Money::checked_sum(
            input.revenue.money(),
            [
                -input.cost_of_goods_sold.money(),
                -input.operating_overhead_expenses.money(),
                -input.depreciation_ppe.money(),
                -input.intangible_amortization.money(),
            ],
        )?;
        let recurring_ebit = Money::checked_sum(
            input.revenue.money(),
            [
                -input.cost_of_goods_sold.money(),
                -input.operating_overhead_expenses.money(),
                -input.depreciation_ppe.money(),
                -input.intangible_amortization.money(),
                -input.stock_based_compensation.money(),
            ],
        )?;
        let recurring_ebitda = Money::checked_sum(
            input.revenue.money(),
            [
                -input.cost_of_goods_sold.money(),
                -input.operating_overhead_expenses.money(),
                -input.stock_based_compensation.money(),
            ],
        )?;

        let operating_leverage = if recurring_ebit.amount() > Decimal::ZERO {
            let ebit_nn = NonNegativeMoney::try_from(recurring_ebit)
                .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
            let multiple = gross_profit
                .amount()
                .checked_div(ebit_nn.amount())
                .ok_or(MoneyError::Overflow { currency })?
                .normalize();
            OperatingLeverageOutcome::Covered {
                gross_profit,
                recurring_ebit: ebit_nn,
                gross_profit_to_ebit: multiple,
            }
        } else {
            OperatingLeverageOutcome::OperatingDeficit {
                gross_profit,
                recurring_ebit,
            }
        };

        Ok(Self {
            currency,
            revenue: input.revenue,
            cost_of_goods_sold: input.cost_of_goods_sold,
            operating_overhead_expenses: input.operating_overhead_expenses,
            depreciation_ppe: input.depreciation_ppe,
            intangible_amortization: input.intangible_amortization,
            stock_based_compensation: input.stock_based_compensation,
            gross_profit,
            recurring_ebit,
            recurring_ebit_before_sbc: ebit_before_sbc,
            recurring_ebitda,
            operating_leverage,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn revenue(&self) -> NonNegativeMoney {
        self.revenue
    }

    #[must_use]
    pub const fn cost_of_goods_sold(&self) -> NonNegativeMoney {
        self.cost_of_goods_sold
    }

    #[must_use]
    pub const fn operating_overhead_expenses(&self) -> NonNegativeMoney {
        self.operating_overhead_expenses
    }

    #[must_use]
    pub const fn depreciation_ppe(&self) -> NonNegativeMoney {
        self.depreciation_ppe
    }

    #[must_use]
    pub const fn intangible_amortization(&self) -> NonNegativeMoney {
        self.intangible_amortization
    }

    #[must_use]
    pub const fn stock_based_compensation(&self) -> NonNegativeMoney {
        self.stock_based_compensation
    }

    #[must_use]
    pub const fn gross_profit(&self) -> Money {
        self.gross_profit
    }

    #[must_use]
    pub const fn recurring_ebit(&self) -> Money {
        self.recurring_ebit
    }

    #[must_use]
    pub const fn recurring_ebit_before_sbc(&self) -> Money {
        self.recurring_ebit_before_sbc
    }

    #[must_use]
    pub const fn recurring_ebitda(&self) -> Money {
        self.recurring_ebitda
    }

    #[must_use]
    pub const fn operating_leverage(&self) -> OperatingLeverageOutcome {
        self.operating_leverage
    }

    #[must_use]
    pub fn gross_margin(&self) -> Option<Decimal> {
        if self.revenue.amount().is_zero() {
            return None;
        }
        self.gross_profit
            .amount()
            .checked_div(self.revenue.amount())
            .map(|d| d.normalize())
    }

    #[must_use]
    pub fn operating_margin(&self) -> Option<Decimal> {
        if self.revenue.amount().is_zero() {
            return None;
        }
        self.recurring_ebit
            .amount()
            .checked_div(self.revenue.amount())
            .map(|d| d.normalize())
    }

    #[must_use]
    pub fn sbc_to_revenue(&self) -> Option<Decimal> {
        if self.revenue.amount().is_zero() {
            return None;
        }
        self.stock_based_compensation
            .amount()
            .checked_div(self.revenue.amount())
            .map(|d| d.normalize())
    }

    /// Novy-Marx gross profitability (`gross_profit / total_tangible_assets`).
    ///
    /// # Errors
    /// Returns [`MoneyError`] on currency mismatch.
    pub fn novy_marx_gross_profitability(
        &self,
        total_tangible_assets: NonNegativeMoney,
    ) -> Result<Option<Decimal>, MoneyError> {
        let _ = total_tangible_assets
            .money()
            .checked_cmp(self.gross_profit)?;
        if total_tangible_assets.amount().is_zero() {
            return Ok(None);
        }
        Ok(self
            .gross_profit
            .amount()
            .checked_div(total_tangible_assets.amount())
            .map(|d| d.normalize()))
    }
}

/// Validated explicit statutory tax rate in `(0, 1]`.
///
/// Revalidates exact base-10 text on deserialization without silent rounding.
#[derive(Debug, Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct StatutoryTaxRate(#[serde(with = "rust_decimal::serde::str")] Decimal);

impl StatutoryTaxRate {
    /// Construct a validated statutory tax rate strictly above 0 and at most 1.
    ///
    /// # Errors
    /// Returns [`InvalidStatutoryTaxRate`] when `rate <= 0` or `rate > 1`.
    pub fn try_new(rate: Decimal) -> Result<Self, InvalidStatutoryTaxRate> {
        if rate <= Decimal::ZERO || rate > Decimal::ONE {
            Err(InvalidStatutoryTaxRate)
        } else {
            Ok(Self(rate.normalize()))
        }
    }

    #[must_use]
    pub const fn get(self) -> Decimal {
        self.0
    }
}

impl<'de> Deserialize<'de> for StatutoryTaxRate {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let text = Cow::<'de, str>::deserialize(deserializer)?;
        if text.len() > MAX_RATE_TEXT_BYTES {
            return Err(D::Error::custom("statutory tax rate text exceeds bound"));
        }
        let value = Decimal::from_str_exact(text.as_ref())
            .map_err(|_| D::Error::custom("statutory tax rate must be an exact base-10 decimal"))?;
        Self::try_new(value).map_err(D::Error::custom)
    }
}

/// A [`StatutoryTaxRate`] fell outside `(0, 1]`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
#[error("statutory tax rate must lie in (0, 1]")]
pub struct InvalidStatutoryTaxRate;

/// Inputs for book-vs-tax income reconciliation (Graham and Dodd, Ch. 33-34).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TaxReconciliationInput {
    pub pre_tax_income: Money,
    pub current_income_tax_expense: Money,
    pub deferred_income_tax_expense: Money,
    pub deferred_tax_assets: NonNegativeMoney,
    pub deferred_tax_liabilities: NonNegativeMoney,
    pub nol_carryforward: NonNegativeMoney,
}

/// Exact single-currency book-vs-tax income and tax-shield reconciliation.
///
/// Separates current cash-tax accruals from deferred tax accruals so persistent
/// capitalization or depreciation divergences between shareholder books and
/// tax returns remain observable.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct TaxReconciliation {
    currency: Currency,
    pre_tax_income: Money,
    current_income_tax_expense: Money,
    deferred_income_tax_expense: Money,
    total_income_tax_expense: Money,
    deferred_tax_assets: NonNegativeMoney,
    deferred_tax_liabilities: NonNegativeMoney,
    net_deferred_tax_position: Money,
    nol_carryforward: NonNegativeMoney,
}

impl TaxReconciliation {
    /// Validate currency coherence and reconcile current + deferred income tax.
    ///
    /// # Errors
    /// Returns [`MoneyError`] on currency mismatch or arithmetic overflow.
    pub fn try_new(input: TaxReconciliationInput) -> Result<Self, MoneyError> {
        let currency = input.pre_tax_income.currency();
        let total_income_tax_expense = input
            .current_income_tax_expense
            .checked_add(input.deferred_income_tax_expense)?;
        let _ = input.pre_tax_income.checked_cmp(total_income_tax_expense)?;
        let net_deferred_tax_position = input
            .deferred_tax_assets
            .money()
            .checked_sub(input.deferred_tax_liabilities.money())?;
        let _ = input
            .pre_tax_income
            .checked_cmp(net_deferred_tax_position)?;
        let _ = input
            .pre_tax_income
            .checked_cmp(input.nol_carryforward.money())?;

        Ok(Self {
            currency,
            pre_tax_income: input.pre_tax_income,
            current_income_tax_expense: input.current_income_tax_expense,
            deferred_income_tax_expense: input.deferred_income_tax_expense,
            total_income_tax_expense,
            deferred_tax_assets: input.deferred_tax_assets,
            deferred_tax_liabilities: input.deferred_tax_liabilities,
            net_deferred_tax_position,
            nol_carryforward: input.nol_carryforward,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn pre_tax_income(&self) -> Money {
        self.pre_tax_income
    }

    #[must_use]
    pub const fn current_income_tax_expense(&self) -> Money {
        self.current_income_tax_expense
    }

    #[must_use]
    pub const fn deferred_income_tax_expense(&self) -> Money {
        self.deferred_income_tax_expense
    }

    #[must_use]
    pub const fn total_income_tax_expense(&self) -> Money {
        self.total_income_tax_expense
    }

    #[must_use]
    pub const fn deferred_tax_assets(&self) -> NonNegativeMoney {
        self.deferred_tax_assets
    }

    #[must_use]
    pub const fn deferred_tax_liabilities(&self) -> NonNegativeMoney {
        self.deferred_tax_liabilities
    }

    /// Net deferred tax asset (`DTA - DTL`; negative indicates a net deferred
    /// tax liability).
    #[must_use]
    pub const fn net_deferred_tax_position(&self) -> Money {
        self.net_deferred_tax_position
    }

    #[must_use]
    pub const fn nol_carryforward(&self) -> NonNegativeMoney {
        self.nol_carryforward
    }

    /// Exact taxable income implied by `current_income_tax_expense / statutory_rate`.
    ///
    /// Returns [`MoneyError::Inexact`] when the base-10 quotient does not
    /// terminate within `Decimal`'s 28-digit precision (verified via exact
    /// arbitrary-precision cross-multiplication without `Decimal` rounding),
    /// preserving `Money`'s exact-or-error contract.
    ///
    /// # Errors
    /// Returns [`MoneyError::Overflow`] if the quotient overflows `Decimal`, or
    /// [`MoneyError::Inexact`] if division would silently round.
    pub fn implied_taxable_income(&self, rate: StatutoryTaxRate) -> Result<Money, MoneyError> {
        let num = self.current_income_tax_expense.amount();
        let den = rate.get();
        let amt = num.checked_div(den).ok_or(MoneyError::Overflow {
            currency: self.currency,
        })?;
        // Verify exact identity amt * den == num in arbitrary-precision BigInt
        // so Decimal::checked_mul rounding cannot mask repeating quotients.
        let lhs = BigInt::from(amt.mantissa())
            * BigInt::from(den.mantissa())
            * BigInt::from(10_u8).pow(num.scale());
        let rhs = BigInt::from(num.mantissa()) * BigInt::from(10_u8).pow(amt.scale() + den.scale());
        if lhs != rhs {
            return Err(MoneyError::Inexact {
                currency: self.currency,
            });
        }
        Ok(Money::new(amt.normalize(), self.currency))
    }

    /// Excess of reported book pre-tax income over implied taxable income
    /// (`pre_tax_income - current_income_tax_expense / statutory_rate`).
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact arithmetic overflows.
    pub fn book_vs_tax_income_divergence(
        &self,
        rate: StatutoryTaxRate,
    ) -> Result<Money, MoneyError> {
        let implied = self.implied_taxable_income(rate)?;
        self.pre_tax_income.checked_sub(implied)
    }

    /// Effective total GAAP/IFRS tax rate (`total_tax / pre_tax_income`) when
    /// `pre_tax_income > 0`; `None` on pre-tax deficits.
    #[must_use]
    pub fn effective_total_tax_rate(&self) -> Option<Decimal> {
        if self.pre_tax_income.amount() <= Decimal::ZERO {
            return None;
        }
        self.total_income_tax_expense
            .amount()
            .checked_div(self.pre_tax_income.amount())
            .map(|d| d.normalize())
    }

    /// Effective current cash-tax rate (`current_tax / pre_tax_income`) when
    /// `pre_tax_income > 0`; `None` on pre-tax deficits.
    #[must_use]
    pub fn effective_current_tax_rate(&self) -> Option<Decimal> {
        if self.pre_tax_income.amount() <= Decimal::ZERO {
            return None;
        }
        self.current_income_tax_expense
            .amount()
            .checked_div(self.pre_tax_income.amount())
            .map(|d| d.normalize())
    }
}
