use rust_decimal::Decimal;
use serde::de::Error as _;
use serde::{Deserialize, Deserializer, Serialize};

use super::gannon_quality::{ExactRational, deserialize_exact_decimal};
use super::{BalanceSheetEquation, CashBridge, EquityBridge, FixedAssetRollForward};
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
    NonNegativeMoney::try_from(money).map_err(D::Error::custom)
}

/// Exact roll-forward of goodwill and finite-lived intangible assets across one
/// reporting period.
///
/// Mirrors [`FixedAssetRollForward`] so acquisition-driven additions,
/// recurring intangible amortization, write-downs/impairments, and divestitures
/// leave a complete, non-negative balance-sheet trail.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct IntangibleRollForward {
    beginning_intangibles: NonNegativeMoney,
    additions: NonNegativeMoney,
    amortization: NonNegativeMoney,
    impairments: NonNegativeMoney,
    disposals_and_other: Money,
    ending_intangibles: NonNegativeMoney,
}

impl IntangibleRollForward {
    /// Derive ending intangible assets as
    /// `beginning + additions - amortization - impairments + disposals_and_other`.
    ///
    /// # Errors
    /// Returns [`InvalidIntangibleRollForward::Arithmetic`] on currency
    /// mismatch or unrepresentable totals, or
    /// [`InvalidIntangibleRollForward::NegativeEndingIntangibles`] when the
    /// derived ending balance crosses below zero.
    pub fn try_new(
        beginning_intangibles: NonNegativeMoney,
        additions: NonNegativeMoney,
        amortization: NonNegativeMoney,
        impairments: NonNegativeMoney,
        disposals_and_other: Money,
    ) -> Result<Self, InvalidIntangibleRollForward> {
        let ending = Money::checked_sum(
            beginning_intangibles.money(),
            [
                additions.money(),
                -amortization.money(),
                -impairments.money(),
                disposals_and_other,
            ],
        )?;
        let ending_intangibles = NonNegativeMoney::try_from(ending).map_err(|_| {
            InvalidIntangibleRollForward::NegativeEndingIntangibles {
                currency: beginning_intangibles.currency(),
            }
        })?;
        Ok(Self {
            beginning_intangibles,
            additions,
            amortization,
            impairments,
            disposals_and_other,
            ending_intangibles,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.beginning_intangibles.currency()
    }

    #[must_use]
    pub const fn beginning_intangibles(self) -> NonNegativeMoney {
        self.beginning_intangibles
    }

    #[must_use]
    pub const fn additions(self) -> NonNegativeMoney {
        self.additions
    }

    #[must_use]
    pub const fn amortization(self) -> NonNegativeMoney {
        self.amortization
    }

    #[must_use]
    pub const fn impairments(self) -> NonNegativeMoney {
        self.impairments
    }

    #[must_use]
    pub const fn disposals_and_other(self) -> Money {
        self.disposals_and_other
    }

    #[must_use]
    pub const fn ending_intangibles(self) -> NonNegativeMoney {
        self.ending_intangibles
    }

    /// Net organic and acquisition intangible change excluding disposals/FX
    /// (`additions - amortization - impairments`).
    ///
    /// # Errors
    /// Returns [`MoneyError`] if the exact total cannot be represented.
    pub fn net_additions_after_charges(self) -> Result<Money, MoneyError> {
        Money::checked_sum(
            self.additions.money(),
            [-self.amortization.money(), -self.impairments.money()],
        )
    }
}

/// Why an intangible-asset roll-forward could not produce an admissible stock.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidIntangibleRollForward {
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
    #[error("ending intangible assets cannot be negative in {currency}")]
    NegativeEndingIntangibles { currency: Currency },
}

/// Exact roll-forward of total financial debt across one reporting period,
/// separating cash financing flows from non-cash additions (such as newly
/// capitalized leases, PIK accretion, assumed M&A debt, or FX translation).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct DebtRollForward {
    beginning_debt: NonNegativeMoney,
    cash_debt_issuance: NonNegativeMoney,
    cash_debt_repayment: NonNegativeMoney,
    non_cash_debt_adjustments: Money,
    ending_debt: NonNegativeMoney,
}

impl DebtRollForward {
    /// Derive ending financial debt as
    /// `beginning + cash_debt_issuance - cash_debt_repayment + non_cash_debt_adjustments`.
    ///
    /// # Errors
    /// Returns [`InvalidDebtRollForward::Arithmetic`] on currency mismatch or
    /// unrepresentable totals, or [`InvalidDebtRollForward::NegativeEndingDebt`]
    /// when ending debt would cross below zero.
    pub fn try_new(
        beginning_debt: NonNegativeMoney,
        cash_debt_issuance: NonNegativeMoney,
        cash_debt_repayment: NonNegativeMoney,
        non_cash_debt_adjustments: Money,
    ) -> Result<Self, InvalidDebtRollForward> {
        let ending = Money::checked_sum(
            beginning_debt.money(),
            [
                cash_debt_issuance.money(),
                -cash_debt_repayment.money(),
                non_cash_debt_adjustments,
            ],
        )?;
        let ending_debt = NonNegativeMoney::try_from(ending).map_err(|_| {
            InvalidDebtRollForward::NegativeEndingDebt {
                currency: beginning_debt.currency(),
            }
        })?;
        Ok(Self {
            beginning_debt,
            cash_debt_issuance,
            cash_debt_repayment,
            non_cash_debt_adjustments,
            ending_debt,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.beginning_debt.currency()
    }

    #[must_use]
    pub const fn beginning_debt(self) -> NonNegativeMoney {
        self.beginning_debt
    }

    #[must_use]
    pub const fn cash_debt_issuance(self) -> NonNegativeMoney {
        self.cash_debt_issuance
    }

    #[must_use]
    pub const fn cash_debt_repayment(self) -> NonNegativeMoney {
        self.cash_debt_repayment
    }

    #[must_use]
    pub const fn non_cash_debt_adjustments(self) -> Money {
        self.non_cash_debt_adjustments
    }

    #[must_use]
    pub const fn ending_debt(self) -> NonNegativeMoney {
        self.ending_debt
    }

    /// Net cash financing flow from debt (`cash_debt_issuance - cash_debt_repayment`).
    ///
    /// # Errors
    /// Returns [`MoneyError`] if the exact difference cannot be represented.
    pub fn net_cash_debt_flow(self) -> Result<Money, MoneyError> {
        self.cash_debt_issuance
            .money()
            .checked_sub(self.cash_debt_repayment.money())
    }
}

/// Why a financial-debt roll-forward could not produce an admissible stock.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidDebtRollForward {
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
    #[error("ending financial debt cannot be negative in {currency}")]
    NegativeEndingDebt { currency: Currency },
}

/// Inputs for indirect-method operating cash flow articulation, Sloan accrual
/// quality, and stock-based-compensation cash adjustment.
///
/// Working-capital `delta_*` inputs follow balance-sheet sign convention
/// (`ending - beginning`): positive asset deltas absorb cash; positive
/// liability and deferred-revenue deltas provide cash.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OperatingCashFlowArticulationInput {
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub net_income: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub depreciation_ppe: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub intangible_amortization: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub intangible_and_ppe_impairments: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub stock_based_compensation: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub deferred_income_tax_expense: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub undistributed_affiliate_income: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub delta_receivables: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub delta_inventories: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub delta_other_current_assets: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub delta_trade_payables_and_accruals: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub delta_deferred_revenue: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub delta_other_operating_liabilities: Money,
    #[serde(deserialize_with = "deserialize_exact_money")]
    pub other_non_cash_operating_adjustments: Money,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub beginning_total_assets: NonNegativeMoney,
    #[serde(deserialize_with = "deserialize_exact_non_negative_money")]
    pub ending_total_assets: NonNegativeMoney,
}

/// Qualitative-safe classification of whether GAAP net income is backed by
/// operating cash flow.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum EarningsCashBacking {
    /// Positive GAAP net income fully matched or exceeded by operating cash flow.
    CashBacked,
    /// Positive GAAP net income exceeding operating cash flow (positive accruals).
    AccrualHeavy,
    /// Zero or negative GAAP net income; cash-conversion ratio is undefined.
    NonPositiveNetIncome,
}

/// Exact indirect-method operating cash flow bridge and Sloan (1996) earnings-
/// quality reconciliation.
///
/// Derives operating cash flow directly from GAAP net income, non-cash
/// income-statement items, and balance-sheet working-capital deltas without
/// plugs, and computes `sbc_adjusted_operating_cash_flow`, total accruals,
/// Sloan accrual ratio (`total_accruals / average_total_assets`), and
/// cash-conversion ratios using exact rational arithmetic with a single
/// nearest-even rounding at `Decimal` precision.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct OperatingCashFlowArticulation {
    currency: Currency,
    net_income: Money,
    depreciation_ppe: NonNegativeMoney,
    intangible_amortization: NonNegativeMoney,
    stock_based_compensation: NonNegativeMoney,
    beginning_total_assets: NonNegativeMoney,
    ending_total_assets: NonNegativeMoney,
    delta_working_capital_assets: Money,
    delta_working_capital_liabilities: Money,
    working_capital_cash_absorption: Money,
    non_cash_income_adjustments: Money,
    derived_operating_cash_flow: Money,
    sbc_adjusted_operating_cash_flow: Money,
    total_accruals: Money,
    sloan_accrual_ratio: Option<Decimal>,
    cash_conversion_ratio: Option<Decimal>,
    sbc_adjusted_cash_conversion_ratio: Option<Decimal>,
    sbc_share_of_operating_cash_flow: Option<Decimal>,
    earnings_cash_backing: EarningsCashBacking,
}

impl OperatingCashFlowArticulation {
    /// Validate currency coherence and derive exact indirect-method operating
    /// cash flow, working-capital absorption, accruals, and cash-conversion
    /// ratios.
    ///
    /// # Errors
    /// Returns [`MoneyError`] on currency mismatch, magnitude overflow, or
    /// unrepresentable exact monetary totals.
    pub fn try_new(input: OperatingCashFlowArticulationInput) -> Result<Self, MoneyError> {
        let currency = input.net_income.currency();
        let reference = Money::zero(currency);
        let _ = input
            .beginning_total_assets
            .money()
            .checked_cmp(reference)?;
        let _ = input.ending_total_assets.money().checked_cmp(reference)?;

        let delta_working_capital_assets = Money::checked_sum(
            input.delta_receivables,
            [input.delta_inventories, input.delta_other_current_assets],
        )?;
        let delta_working_capital_liabilities = Money::checked_sum(
            input.delta_trade_payables_and_accruals,
            [
                input.delta_deferred_revenue,
                input.delta_other_operating_liabilities,
            ],
        )?;
        let working_capital_cash_absorption = Money::checked_sum(
            input.delta_receivables,
            [
                input.delta_inventories,
                input.delta_other_current_assets,
                -input.delta_trade_payables_and_accruals,
                -input.delta_deferred_revenue,
                -input.delta_other_operating_liabilities,
            ],
        )?;
        let non_cash_income_adjustments = Money::checked_sum(
            input.depreciation_ppe.money(),
            [
                input.intangible_amortization.money(),
                input.intangible_and_ppe_impairments.money(),
                input.stock_based_compensation.money(),
                input.deferred_income_tax_expense,
                -input.undistributed_affiliate_income,
                input.other_non_cash_operating_adjustments,
            ],
        )?;

        // Derive OCF directly from all primitive terms so mixed-scale canceling
        // subtotals never fail spuriously.
        let derived_operating_cash_flow = Money::checked_sum(
            input.net_income,
            [
                input.depreciation_ppe.money(),
                input.intangible_amortization.money(),
                input.intangible_and_ppe_impairments.money(),
                input.stock_based_compensation.money(),
                input.deferred_income_tax_expense,
                -input.undistributed_affiliate_income,
                input.other_non_cash_operating_adjustments,
                -input.delta_receivables,
                -input.delta_inventories,
                -input.delta_other_current_assets,
                input.delta_trade_payables_and_accruals,
                input.delta_deferred_revenue,
                input.delta_other_operating_liabilities,
            ],
        )?;
        let sbc_adjusted_operating_cash_flow =
            derived_operating_cash_flow.checked_sub(input.stock_based_compensation.money())?;
        let total_accruals = input.net_income.checked_sub(derived_operating_cash_flow)?;

        let (
            sloan_accrual_ratio,
            cash_conversion_ratio,
            sbc_adjusted_cash_conversion_ratio,
            sbc_share_of_operating_cash_flow,
            earnings_cash_backing,
        ) = compute_ocf_ratios(
            &input,
            derived_operating_cash_flow,
            sbc_adjusted_operating_cash_flow,
            total_accruals,
            currency,
        )?;

        Ok(Self {
            currency,
            net_income: input.net_income,
            depreciation_ppe: input.depreciation_ppe,
            intangible_amortization: input.intangible_amortization,
            stock_based_compensation: input.stock_based_compensation,
            beginning_total_assets: input.beginning_total_assets,
            ending_total_assets: input.ending_total_assets,
            delta_working_capital_assets,
            delta_working_capital_liabilities,
            working_capital_cash_absorption,
            non_cash_income_adjustments,
            derived_operating_cash_flow,
            sbc_adjusted_operating_cash_flow,
            total_accruals,
            sloan_accrual_ratio,
            cash_conversion_ratio,
            sbc_adjusted_cash_conversion_ratio,
            sbc_share_of_operating_cash_flow,
            earnings_cash_backing,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn net_income(self) -> Money {
        self.net_income
    }

    #[must_use]
    pub const fn depreciation_ppe(self) -> NonNegativeMoney {
        self.depreciation_ppe
    }

    #[must_use]
    pub const fn intangible_amortization(self) -> NonNegativeMoney {
        self.intangible_amortization
    }

    #[must_use]
    pub const fn stock_based_compensation(self) -> NonNegativeMoney {
        self.stock_based_compensation
    }

    #[must_use]
    pub const fn beginning_total_assets(self) -> NonNegativeMoney {
        self.beginning_total_assets
    }

    #[must_use]
    pub const fn ending_total_assets(self) -> NonNegativeMoney {
        self.ending_total_assets
    }

    /// `delta_receivables + delta_inventories + delta_other_current_assets`.
    #[must_use]
    pub const fn delta_working_capital_assets(self) -> Money {
        self.delta_working_capital_assets
    }

    /// `delta_trade_payables_and_accruals + delta_deferred_revenue + delta_other_operating_liabilities`.
    #[must_use]
    pub const fn delta_working_capital_liabilities(self) -> Money {
        self.delta_working_capital_liabilities
    }

    /// Net cash absorbed by operating working capital (`delta_assets - delta_liabilities`).
    #[must_use]
    pub const fn working_capital_cash_absorption(self) -> Money {
        self.working_capital_cash_absorption
    }

    #[must_use]
    pub const fn non_cash_income_adjustments(self) -> Money {
        self.non_cash_income_adjustments
    }

    #[must_use]
    pub const fn derived_operating_cash_flow(self) -> Money {
        self.derived_operating_cash_flow
    }

    /// Operating cash flow after deducting stock-based compensation as a real
    /// economic cash-equivalent expense (`derived_operating_cash_flow - sbc`).
    #[must_use]
    pub const fn sbc_adjusted_operating_cash_flow(self) -> Money {
        self.sbc_adjusted_operating_cash_flow
    }

    /// Sloan total accruals (`net_income - derived_operating_cash_flow`).
    #[must_use]
    pub const fn total_accruals(self) -> Money {
        self.total_accruals
    }

    /// `total_accruals / average_total_assets`, or `None` when average assets
    /// are zero.
    #[must_use]
    pub const fn sloan_accrual_ratio(self) -> Option<Decimal> {
        self.sloan_accrual_ratio
    }

    /// `derived_operating_cash_flow / net_income` when `net_income > 0`.
    #[must_use]
    pub const fn cash_conversion_ratio(self) -> Option<Decimal> {
        self.cash_conversion_ratio
    }

    /// `sbc_adjusted_operating_cash_flow / net_income` when `net_income > 0`.
    #[must_use]
    pub const fn sbc_adjusted_cash_conversion_ratio(self) -> Option<Decimal> {
        self.sbc_adjusted_cash_conversion_ratio
    }

    /// `stock_based_compensation / derived_operating_cash_flow` when
    /// `derived_operating_cash_flow > 0`.
    #[must_use]
    pub const fn sbc_share_of_operating_cash_flow(self) -> Option<Decimal> {
        self.sbc_share_of_operating_cash_flow
    }

    #[must_use]
    pub const fn earnings_cash_backing(self) -> EarningsCashBacking {
        self.earnings_cash_backing
    }
}

/// Inputs assembling a full zero-plug three-statement articulation proof across
/// one reporting period.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct ThreeStatementArticulationInput {
    pub beginning_balance_sheet: BalanceSheetEquation,
    pub ending_balance_sheet: BalanceSheetEquation,
    pub cash_bridge: CashBridge,
    pub equity_bridge: EquityBridge,
    pub fixed_asset_roll_forward: FixedAssetRollForward,
    pub intangible_roll_forward: IntangibleRollForward,
    pub debt_roll_forward: DebtRollForward,
    pub ocf_articulation: OperatingCashFlowArticulation,
    /// Net change in non-cash, non-working-capital, non-PP&E, non-intangible
    /// assets (for example equity-method investments or deferred tax assets).
    pub other_non_cash_asset_change: Money,
    /// Net change in non-debt, non-working-capital liabilities (for example
    /// deferred tax liabilities or pension obligations).
    pub other_non_debt_liability_change: Money,
}

/// Why a proposed three-statement package failed exact zero-plug articulation.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidThreeStatementArticulation {
    #[error(transparent)]
    Money(#[from] MoneyError),
    #[error("cash bridge operating cash flow disagrees with indirect-method articulation")]
    OperatingCashFlowMismatch { cash_bridge: Money, derived: Money },
    #[error("equity bridge net income disagrees with OCF articulation net income")]
    NetIncomeMismatch {
        equity_bridge: Money,
        ocf_articulation: Money,
    },
    #[error("equity bridge boundary equity disagrees with balance sheet equity")]
    EquityBoundaryMismatch {
        bridge_equity: Money,
        balance_sheet_equity: Money,
    },
    #[error("OCF articulation boundary assets disagrees with balance sheet assets")]
    AssetBoundaryMismatch {
        ocf_assets: Money,
        balance_sheet_assets: Money,
    },
    #[error("OCF depreciation disagrees with fixed-asset roll-forward depreciation")]
    DepreciationMismatch {
        ocf_depreciation: NonNegativeMoney,
        roll_forward_depreciation: NonNegativeMoney,
    },
    #[error("OCF intangible amortization disagrees with intangible roll-forward amortization")]
    IntangibleAmortizationMismatch {
        ocf_amortization: NonNegativeMoney,
        roll_forward_amortization: NonNegativeMoney,
    },
    #[error(
        "component asset stocks (cash + net PP&E + intangibles) exceed balance-sheet total assets"
    )]
    AssetStockExceedsTotalAssets,
    #[error("financial debt stock exceeds balance-sheet total liabilities")]
    DebtExceedsTotalLiabilities,
    #[error("asset articulation failed with a non-zero residual")]
    AssetArticulationResidual { residual: Money },
    #[error("liability articulation failed with a non-zero residual")]
    LiabilityArticulationResidual { residual: Money },
}

/// Proved zero-plug three-statement accounting articulation across one
/// reporting period.
///
/// Guarantees by construction:
/// * Beginning and ending balance sheets balance (`A = L + E`) and contain
///   their component stocks (`cash + net_ppe + intangibles <= total_assets` and
///   `debt <= total_liabilities` at both boundaries).
/// * `CashBridge::operating` equals `OperatingCashFlowArticulation::derived_operating_cash_flow`.
/// * `OperatingCashFlowArticulation` depreciation and intangible amortization
///   match `FixedAssetRollForward` and `IntangibleRollForward` exactly.
/// * `EquityBridge::net_income` equals `OperatingCashFlowArticulation::net_income` and
///   reconciles beginning to ending balance-sheet equity.
/// * Exact implied asset change (`delta_cash + delta_wc_assets + delta_ppe + delta_intangibles + other_non_cash_asset_change`)
///   equals `ending_assets - beginning_assets` with zero residual.
/// * Exact implied liability change (`delta_wc_liabilities + delta_debt + other_non_debt_liability_change`)
///   equals `ending_liabilities - beginning_liabilities` with zero residual.
///
/// Scope note: investing and financing line-item classification inside
/// `CashBridge` (for example mapping `CapEx` into `investing` and cash debt
/// movements into `financing`) is validated through aggregate cash and balance
/// sheet conservation rather than independent sub-section decomposition.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct ThreeStatementArticulation {
    currency: Currency,
    beginning_balance_sheet: BalanceSheetEquation,
    ending_balance_sheet: BalanceSheetEquation,
    cash_bridge: CashBridge,
    equity_bridge: EquityBridge,
    fixed_asset_roll_forward: FixedAssetRollForward,
    intangible_roll_forward: IntangibleRollForward,
    debt_roll_forward: DebtRollForward,
    ocf_articulation: OperatingCashFlowArticulation,
    other_non_cash_asset_change: Money,
    other_non_debt_liability_change: Money,
    free_cash_flow: Money,
    sbc_adjusted_free_cash_flow: Money,
    net_debt_change: Money,
}

impl ThreeStatementArticulation {
    /// Prove exact zero-plug articulation across all three statements and
    /// derive free cash flow, SBC-adjusted free cash flow, and net debt change.
    ///
    /// # Errors
    /// Returns [`InvalidThreeStatementArticulation`] if currencies mismatch,
    /// cross-statement joints disagree, implied asset or liability changes
    /// leave a non-zero plug residual, or exact monetary totals cannot be
    /// represented.
    pub fn try_new(
        input: ThreeStatementArticulationInput,
    ) -> Result<Self, InvalidThreeStatementArticulation> {
        let currency = validate_articulation_boundaries(&input)?;

        // Verify exact asset articulation via ExactRational so mixed-scale cancellations
        // never fail spuriously and any non-zero residual is detected without rounding.
        let implied_asset_delta = rational_sum([
            input.cash_bridge.ending_cash().amount(),
            -input.cash_bridge.beginning_cash().amount(),
            input
                .ocf_articulation
                .delta_working_capital_assets()
                .amount(),
            input.fixed_asset_roll_forward.ending_net_ppe().amount(),
            -input.fixed_asset_roll_forward.beginning_net_ppe().amount(),
            input.intangible_roll_forward.ending_intangibles().amount(),
            -input
                .intangible_roll_forward
                .beginning_intangibles()
                .amount(),
            input.other_non_cash_asset_change.amount(),
        ]);
        let reported_asset_delta = rational_sum([
            input.ending_balance_sheet.assets().amount(),
            -input.beginning_balance_sheet.assets().amount(),
        ]);
        let asset_residual = implied_asset_delta.sub(&reported_asset_delta);
        if !asset_residual.is_zero() {
            let residual_dec = asset_residual.to_exact_decimal(currency)?;
            return Err(
                InvalidThreeStatementArticulation::AssetArticulationResidual {
                    residual: Money::new(residual_dec, currency),
                },
            );
        }

        // Verify exact liability articulation via ExactRational.
        let implied_liab_delta = rational_sum([
            input
                .ocf_articulation
                .delta_working_capital_liabilities()
                .amount(),
            input.debt_roll_forward.ending_debt().amount(),
            -input.debt_roll_forward.beginning_debt().amount(),
            input.other_non_debt_liability_change.amount(),
        ]);
        let reported_liab_delta = rational_sum([
            input.ending_balance_sheet.liabilities().amount(),
            -input.beginning_balance_sheet.liabilities().amount(),
        ]);
        let liab_residual = implied_liab_delta.sub(&reported_liab_delta);
        if !liab_residual.is_zero() {
            let residual_dec = liab_residual.to_exact_decimal(currency)?;
            return Err(
                InvalidThreeStatementArticulation::LiabilityArticulationResidual {
                    residual: Money::new(residual_dec, currency),
                },
            );
        }

        let free_cash_flow = input.cash_bridge.operating().checked_sub(
            input
                .fixed_asset_roll_forward
                .capital_expenditures()
                .money(),
        )?;
        let sbc_adjusted_free_cash_flow = input
            .ocf_articulation
            .sbc_adjusted_operating_cash_flow()
            .checked_sub(
                input
                    .fixed_asset_roll_forward
                    .capital_expenditures()
                    .money(),
            )?;
        let net_debt_change = Money::checked_sum(
            input.debt_roll_forward.ending_debt().money(),
            [
                -input.debt_roll_forward.beginning_debt().money(),
                -input.cash_bridge.ending_cash().money(),
                input.cash_bridge.beginning_cash().money(),
            ],
        )?;

        Ok(Self {
            currency,
            beginning_balance_sheet: input.beginning_balance_sheet,
            ending_balance_sheet: input.ending_balance_sheet,
            cash_bridge: input.cash_bridge,
            equity_bridge: input.equity_bridge,
            fixed_asset_roll_forward: input.fixed_asset_roll_forward,
            intangible_roll_forward: input.intangible_roll_forward,
            debt_roll_forward: input.debt_roll_forward,
            ocf_articulation: input.ocf_articulation,
            other_non_cash_asset_change: input.other_non_cash_asset_change,
            other_non_debt_liability_change: input.other_non_debt_liability_change,
            free_cash_flow,
            sbc_adjusted_free_cash_flow,
            net_debt_change,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn beginning_balance_sheet(self) -> BalanceSheetEquation {
        self.beginning_balance_sheet
    }

    #[must_use]
    pub const fn ending_balance_sheet(self) -> BalanceSheetEquation {
        self.ending_balance_sheet
    }

    #[must_use]
    pub const fn cash_bridge(self) -> CashBridge {
        self.cash_bridge
    }

    #[must_use]
    pub const fn equity_bridge(self) -> EquityBridge {
        self.equity_bridge
    }

    #[must_use]
    pub const fn fixed_asset_roll_forward(self) -> FixedAssetRollForward {
        self.fixed_asset_roll_forward
    }

    #[must_use]
    pub const fn intangible_roll_forward(self) -> IntangibleRollForward {
        self.intangible_roll_forward
    }

    #[must_use]
    pub const fn debt_roll_forward(self) -> DebtRollForward {
        self.debt_roll_forward
    }

    #[must_use]
    pub const fn ocf_articulation(self) -> OperatingCashFlowArticulation {
        self.ocf_articulation
    }

    #[must_use]
    pub const fn other_non_cash_asset_change(self) -> Money {
        self.other_non_cash_asset_change
    }

    #[must_use]
    pub const fn other_non_debt_liability_change(self) -> Money {
        self.other_non_debt_liability_change
    }

    /// `operating_cash_flow - capital_expenditures`.
    #[must_use]
    pub const fn free_cash_flow(self) -> Money {
        self.free_cash_flow
    }

    /// `operating_cash_flow - stock_based_compensation - capital_expenditures`.
    #[must_use]
    pub const fn sbc_adjusted_free_cash_flow(self) -> Money {
        self.sbc_adjusted_free_cash_flow
    }

    /// `(ending_debt - ending_cash) - (beginning_debt - beginning_cash)`.
    /// Negative values indicate net deleveraging.
    #[must_use]
    pub const fn net_debt_change(self) -> Money {
        self.net_debt_change
    }
}

#[allow(clippy::type_complexity)]
fn compute_ocf_ratios(
    input: &OperatingCashFlowArticulationInput,
    derived_operating_cash_flow: Money,
    sbc_adjusted_operating_cash_flow: Money,
    total_accruals: Money,
    currency: Currency,
) -> Result<
    (
        Option<Decimal>,
        Option<Decimal>,
        Option<Decimal>,
        Option<Decimal>,
        EarningsCashBacking,
    ),
    MoneyError,
> {
    let ni_rat = ExactRational::from_decimal(input.net_income.amount());
    let ocf_rat = ExactRational::from_decimal(derived_operating_cash_flow.amount());
    let sbc_rat = ExactRational::from_decimal(input.stock_based_compensation.amount());
    let sbc_ocf_rat = ExactRational::from_decimal(sbc_adjusted_operating_cash_flow.amount());
    let accruals_rat = ExactRational::from_decimal(total_accruals.amount());

    let avg_assets_rat = ExactRational::from_decimal(input.beginning_total_assets.amount())
        .average(&ExactRational::from_decimal(
            input.ending_total_assets.amount(),
        ));
    let sloan_accrual_ratio = div_if_positive(&accruals_rat, &avg_assets_rat, currency)?;

    let (cash_conversion_ratio, sbc_adjusted_cash_conversion_ratio, earnings_cash_backing) =
        if ni_rat.is_positive() {
            let cc = div_if_positive(&ocf_rat, &ni_rat, currency)?;
            let sbc_cc = div_if_positive(&sbc_ocf_rat, &ni_rat, currency)?;
            let backing = if ocf_rat >= ni_rat {
                EarningsCashBacking::CashBacked
            } else {
                EarningsCashBacking::AccrualHeavy
            };
            (cc, sbc_cc, backing)
        } else {
            (None, None, EarningsCashBacking::NonPositiveNetIncome)
        };

    let sbc_share_of_operating_cash_flow = div_if_positive(&sbc_rat, &ocf_rat, currency)?;
    Ok((
        sloan_accrual_ratio,
        cash_conversion_ratio,
        sbc_adjusted_cash_conversion_ratio,
        sbc_share_of_operating_cash_flow,
        earnings_cash_backing,
    ))
}

fn validate_articulation_boundaries(
    input: &ThreeStatementArticulationInput,
) -> Result<Currency, InvalidThreeStatementArticulation> {
    let currency = input.beginning_balance_sheet.assets().currency();
    let reference = Money::zero(currency);
    for check in [
        input.ending_balance_sheet.assets(),
        input.cash_bridge.beginning_cash().money(),
        input.equity_bridge.beginning_equity(),
        input.fixed_asset_roll_forward.beginning_net_ppe().money(),
        input
            .intangible_roll_forward
            .beginning_intangibles()
            .money(),
        input.debt_roll_forward.beginning_debt().money(),
        input.ocf_articulation.net_income(),
        input.other_non_cash_asset_change,
        input.other_non_debt_liability_change,
    ] {
        let _ = check.checked_cmp(reference).map_err(MoneyError::from)?;
    }

    if input.cash_bridge.operating() != input.ocf_articulation.derived_operating_cash_flow() {
        return Err(
            InvalidThreeStatementArticulation::OperatingCashFlowMismatch {
                cash_bridge: input.cash_bridge.operating(),
                derived: input.ocf_articulation.derived_operating_cash_flow(),
            },
        );
    }
    if input.equity_bridge.net_income() != input.ocf_articulation.net_income() {
        return Err(InvalidThreeStatementArticulation::NetIncomeMismatch {
            equity_bridge: input.equity_bridge.net_income(),
            ocf_articulation: input.ocf_articulation.net_income(),
        });
    }
    if input.equity_bridge.beginning_equity() != input.beginning_balance_sheet.equity() {
        return Err(InvalidThreeStatementArticulation::EquityBoundaryMismatch {
            bridge_equity: input.equity_bridge.beginning_equity(),
            balance_sheet_equity: input.beginning_balance_sheet.equity(),
        });
    }
    if input.equity_bridge.ending_equity() != input.ending_balance_sheet.equity() {
        return Err(InvalidThreeStatementArticulation::EquityBoundaryMismatch {
            bridge_equity: input.equity_bridge.ending_equity(),
            balance_sheet_equity: input.ending_balance_sheet.equity(),
        });
    }
    if input.ocf_articulation.beginning_total_assets().money()
        != input.beginning_balance_sheet.assets()
    {
        return Err(InvalidThreeStatementArticulation::AssetBoundaryMismatch {
            ocf_assets: input.ocf_articulation.beginning_total_assets().money(),
            balance_sheet_assets: input.beginning_balance_sheet.assets(),
        });
    }
    if input.ocf_articulation.ending_total_assets().money() != input.ending_balance_sheet.assets() {
        return Err(InvalidThreeStatementArticulation::AssetBoundaryMismatch {
            ocf_assets: input.ocf_articulation.ending_total_assets().money(),
            balance_sheet_assets: input.ending_balance_sheet.assets(),
        });
    }
    if input.ocf_articulation.depreciation_ppe()
        != input
            .fixed_asset_roll_forward
            .depreciation_and_amortization()
    {
        return Err(InvalidThreeStatementArticulation::DepreciationMismatch {
            ocf_depreciation: input.ocf_articulation.depreciation_ppe(),
            roll_forward_depreciation: input
                .fixed_asset_roll_forward
                .depreciation_and_amortization(),
        });
    }
    if input.ocf_articulation.intangible_amortization()
        != input.intangible_roll_forward.amortization()
    {
        return Err(
            InvalidThreeStatementArticulation::IntangibleAmortizationMismatch {
                ocf_amortization: input.ocf_articulation.intangible_amortization(),
                roll_forward_amortization: input.intangible_roll_forward.amortization(),
            },
        );
    }

    validate_stock_containment(input)?;
    Ok(currency)
}

fn validate_stock_containment(
    input: &ThreeStatementArticulationInput,
) -> Result<(), InvalidThreeStatementArticulation> {
    // Verify component stocks fit within balance-sheet totals at both boundaries.
    let beg_component_assets = rational_sum([
        input.cash_bridge.beginning_cash().amount(),
        input.fixed_asset_roll_forward.beginning_net_ppe().amount(),
        input
            .intangible_roll_forward
            .beginning_intangibles()
            .amount(),
    ]);
    let end_component_assets = rational_sum([
        input.cash_bridge.ending_cash().amount(),
        input.fixed_asset_roll_forward.ending_net_ppe().amount(),
        input.intangible_roll_forward.ending_intangibles().amount(),
    ]);
    if beg_component_assets
        > ExactRational::from_decimal(input.beginning_balance_sheet.assets().amount())
        || end_component_assets
            > ExactRational::from_decimal(input.ending_balance_sheet.assets().amount())
    {
        return Err(InvalidThreeStatementArticulation::AssetStockExceedsTotalAssets);
    }
    if ExactRational::from_decimal(input.debt_roll_forward.beginning_debt().amount())
        > ExactRational::from_decimal(input.beginning_balance_sheet.liabilities().amount())
        || ExactRational::from_decimal(input.debt_roll_forward.ending_debt().amount())
            > ExactRational::from_decimal(input.ending_balance_sheet.liabilities().amount())
    {
        return Err(InvalidThreeStatementArticulation::DebtExceedsTotalLiabilities);
    }
    Ok(())
}

fn rational_sum(values: impl IntoIterator<Item = Decimal>) -> ExactRational {
    values.into_iter().fold(ExactRational::zero(), |acc, v| {
        acc.add(&ExactRational::from_decimal(v))
    })
}

fn div_if_positive(
    numerator: &ExactRational,
    denominator: &ExactRational,
    currency: Currency,
) -> Result<Option<Decimal>, MoneyError> {
    if !denominator.is_positive() {
        return Ok(None);
    }
    let ratio = numerator
        .div(denominator)
        .and_then(|r| r.to_rounded_decimal())
        .ok_or(MoneyError::Overflow { currency })?;
    Ok(Some(ratio))
}
