use scuro::{
    CashBridge, Currency, Decimal, EquityBridge, FiscalPeriod, FixedAssetRollForward,
    InvalidCashBridge, InvalidFixedAssetRollForward, InvalidSeniorClaimWaterfall, KnowledgeTime,
    Money, MoneyError, NonNegativeMoney, OutstandingShares, SeniorClaimKind, SeniorClaimTier,
    SeniorClaimWaterfall, ShareQuantity, ShareQuantityArithmeticError,
};
use serde::{Deserialize, Serialize};

use crate::{FirmFundamentalState, FirmFundamentalStateInput, InvalidFirmFundamentalState};

/// Free economic variables proposed for one reporting period transition.
///
/// Every dependent balance-sheet stock, cash bridge, equity bridge, fixed-asset
/// roll-forward, and senior-claim coverage waterfall is derived from these
/// variables by exact double-entry articulation. No plug variable exists.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct PeriodFlowProposal {
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub revenue: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub cash_operating_expenses: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub depreciation_and_amortization_ppe: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub intangible_amortization: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub fixed_interest_expense: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub lease_equivalent_charges: NonNegativeMoney,
    /// Signed income tax expense (positive reduces net income; negative is a
    /// tax benefit).
    #[serde(with = "crate::exact_decimal::money")]
    pub income_tax_expense: Money,
    /// Realized cash non-operating or nonrecurrent profit/loss (segregated from
    /// recurring EBIT for coverage analysis per Graham and Dodd, Ch. 31).
    #[serde(with = "crate::exact_decimal::money")]
    pub non_operating_cash_items: Money,
    /// Signed working-capital and operating-liability movements.
    #[serde(with = "crate::exact_decimal::money")]
    pub delta_receivables: Money,
    #[serde(with = "crate::exact_decimal::money")]
    pub delta_inventories: Money,
    #[serde(with = "crate::exact_decimal::money")]
    pub delta_other_current_assets: Money,
    #[serde(with = "crate::exact_decimal::money")]
    pub delta_trade_and_accrued_current_liabilities: Money,
    #[serde(with = "crate::exact_decimal::money")]
    pub delta_other_non_current_liabilities: Money,
    /// Investing flows.
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub capital_expenditures: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub ppe_disposals_book_value: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub intangible_additions: NonNegativeMoney,
    /// Non-cash direct-to-surplus / OCI valuation changes (Graham and Dodd,
    /// Ch. 34 & Ch. 45).
    #[serde(with = "crate::exact_decimal::money")]
    pub ppe_revaluations_and_impairments: Money,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub intangible_impairments: NonNegativeMoney,
    /// Financing flows.
    #[serde(with = "crate::exact_decimal::money")]
    pub net_short_term_debt_change: Money,
    #[serde(with = "crate::exact_decimal::money")]
    pub net_long_term_debt_change: Money,
    #[serde(with = "crate::exact_decimal::money")]
    pub net_prior_equity_change: Money,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub preferred_dividends_paid: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub common_dividends_paid: NonNegativeMoney,
    /// Positive for common equity issuance, negative for share repurchases.
    #[serde(with = "crate::exact_decimal::money")]
    pub net_common_equity_issuance: Money,
    /// Foreign-currency translation adjustment on cash (flows symmetrically to
    /// OCI).
    #[serde(with = "crate::exact_decimal::money")]
    pub fx_cash_translation: Money,
    /// Signed change in common shares outstanding (positive issuance, negative
    /// retirement).
    #[serde(with = "crate::exact_decimal")]
    pub net_share_count_change: Decimal,
}

/// Exact double-entry owner-earnings and cash-discipline reconciliation for one
/// admissible reporting period (Graham and Dodd Ch. 31, Geoff Gannon / Buffett
/// 1986 owner earnings, and Verdad Capital `EBITDA - CapEx` and net-debt
/// paydown).
///
/// Every figure is derived by exact 512-bit signed base-10 accumulation from
/// the period's [`PeriodFlowProposal`] and reconciled balance sheets.
/// `pre_tax_owner_earnings`, `ebitda_less_capex`, and
/// `after_tax_owner_earnings` exclude one-off `non_operating_cash_items`.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct OwnerEarningsReconciliation {
    recurring_ebit: Money,
    ebitda: Money,
    ebitda_less_capex: Money,
    working_capital_investment: Money,
    pre_tax_owner_earnings: Money,
    after_tax_owner_earnings: Money,
    net_debt_paydown: Money,
}

impl OwnerEarningsReconciliation {
    #[must_use]
    pub const fn recurring_ebit(self) -> Money {
        self.recurring_ebit
    }

    #[must_use]
    pub const fn ebitda(self) -> Money {
        self.ebitda
    }

    #[must_use]
    pub const fn ebitda_less_capex(self) -> Money {
        self.ebitda_less_capex
    }

    /// Net cash absorbed by operating working capital and operating liabilities
    /// (`delta_receivables + delta_inventories + delta_other_current_assets -
    /// delta_trade_and_accrued_current_liabilities -
    /// delta_other_non_current_liabilities`). Negative values represent
    /// customer-funded float inflows.
    #[must_use]
    pub const fn working_capital_investment(self) -> Money {
        self.working_capital_investment
    }

    /// Capital-structure- and tax-neutral pre-tax owner earnings
    /// (`ebitda - capital_expenditures - working_capital_investment`).
    #[must_use]
    pub const fn pre_tax_owner_earnings(self) -> Money {
        self.pre_tax_owner_earnings
    }

    /// Equity-level recurring after-tax owner earnings excluding one-off
    /// `non_operating_cash_items`
    /// (`operating_cash_flow - capital_expenditures - preferred_dividends_paid - non_operating_cash_items`).
    #[must_use]
    pub const fn after_tax_owner_earnings(self) -> Money {
        self.after_tax_owner_earnings
    }

    /// Exact reduction in net financial debt over the period
    /// (`beginning_net_debt - ending_net_debt`, where net debt is
    /// `short_term_debt + long_term_debt - cash_assets`). Positive values
    /// indicate net deleveraging.
    #[must_use]
    pub const fn net_debt_paydown(self) -> Money {
        self.net_debt_paydown
    }
}

/// An accounting-admissible reporting-period transition proved by construction.
///
/// Guarantees:
/// * `beginning` and `ending` satisfy exact double-entry articulation
///   (`ending.balance_sheet()` balances without any plug).
/// * `cash_bridge` reconciles `beginning.cash_assets()` to
///   `ending.cash_assets()` with non-negative ending cash.
/// * `equity_bridge` reconciles `beginning.total_equity()` to
///   `ending.total_equity()`.
/// * `fixed_asset_roll_forward` reconciles `beginning.net_fixed_assets()` to
///   `ending.net_fixed_assets()` with non-negative ending net PP&E.
/// * `senior_waterfall` evaluates overall-basis coverage of interest,
///   lease-equivalent charges, and preferred dividends against recurring EBIT.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct AdmissiblePeriodTransition {
    period: FiscalPeriod,
    proposal: PeriodFlowProposal,
    beginning: FirmFundamentalState,
    ending: FirmFundamentalState,
    recurring_ebit: Money,
    net_income: Money,
    balance_for_common: Money,
    net_common_cash_distribution: Money,
    cash_bridge: CashBridge,
    equity_bridge: EquityBridge,
    fixed_asset_roll_forward: FixedAssetRollForward,
    senior_waterfall: SeniorClaimWaterfall,
}

/// Outcome of attempting to apply one period flow proposal.
pub(crate) enum StepOutcome {
    Admissible(Box<AdmissiblePeriodTransition>),
    LiquidityInsolvency {
        currency: Currency,
        cash_shortfall: NonNegativeMoney,
        settlement_state: Box<FirmFundamentalState>,
        net_common_cash_distribution: Money,
    },
}

impl AdmissiblePeriodTransition {
    /// Apply `proposal` over `period` starting from `beginning`, deriving all
    /// dependent ending stocks and reconciling bridges exactly.
    ///
    /// All independent proposal currencies, non-cash stock floors, fixed-asset
    /// roll-forwards, share changes, equity bridges, and senior-claim
    /// waterfalls are validated before classifying a negative ending cash
    /// balance as [`InadmissibleTransition::LiquidityInsolvency`].
    ///
    /// # Errors
    /// Returns [`InadmissibleTransition`] if period chronology is invalid, any
    /// non-negative stock would fall below zero (including
    /// [`InadmissibleTransition::LiquidityInsolvency`] for negative ending
    /// cash), currencies mismatch, or exact arithmetic overflows or rounds.
    pub fn try_apply(
        beginning: &FirmFundamentalState,
        period: FiscalPeriod,
        proposal: PeriodFlowProposal,
    ) -> Result<Self, InadmissibleTransition> {
        match Self::try_apply_or_settle(beginning, beginning.known_at(), period, &proposal)? {
            StepOutcome::Admissible(transition) => Ok(*transition),
            StepOutcome::LiquidityInsolvency {
                currency,
                cash_shortfall,
                ..
            } => Err(InadmissibleTransition::LiquidityInsolvency {
                currency,
                cash_shortfall,
            }),
        }
    }

    /// Validate all non-cash accounting invariants first, then either produce
    /// an [`AdmissiblePeriodTransition`] or a double-entry insolvency
    /// `settlement_state` with cash exhausted to zero and the unpaid cash
    /// deficiency booked as an unpaid current liability. Both ending and
    /// settlement states are tagged with `known_at` so downstream consumers
    /// preserve the trajectory's causal provenance cutoff.
    pub(crate) fn try_apply_or_settle(
        beginning: &FirmFundamentalState,
        known_at: KnowledgeTime,
        period: FiscalPeriod,
        proposal: &PeriodFlowProposal,
    ) -> Result<StepOutcome, InadmissibleTransition> {
        if period.start() <= beginning.as_of() {
            return Err(InadmissibleTransition::NonAdvancingPeriod {
                beginning_as_of: beginning.as_of(),
                period_start: period.start(),
            });
        }

        let currency = beginning.currency();
        let zero = Money::zero(currency);
        let flows = derive_period_flows(proposal)?;
        let fixed_asset_roll_forward = FixedAssetRollForward::try_new(
            beginning.net_fixed_assets(),
            proposal.capital_expenditures,
            proposal.depreciation_and_amortization_ppe,
            proposal.ppe_disposals_book_value,
            proposal.ppe_revaluations_and_impairments,
        )?;
        let non_cash = derive_non_cash_ending_stocks(beginning, proposal)?;

        let other_comprehensive_income = proposal
            .fx_cash_translation
            .checked_add(proposal.ppe_revaluations_and_impairments)?;
        let corrections = -proposal.intangible_impairments.money();
        let equity_bridge = EquityBridge::try_new(
            beginning.total_equity(),
            flows.net_income,
            other_comprehensive_income,
            flows.owner_transactions,
            zero,
            corrections,
        )?;
        let senior_waterfall = build_senior_waterfall(flows.recurring_ebit, proposal)?;

        match derive_cash_bridge(beginning.cash_assets(), proposal, &flows, zero) {
            Ok(cash_bridge) => {
                let ending = build_ending_state(
                    beginning,
                    known_at,
                    period,
                    cash_bridge.ending_cash(),
                    fixed_asset_roll_forward.ending_net_ppe(),
                    non_cash,
                )?;
                debug_assert_eq!(ending.total_equity(), equity_bridge.ending_equity());

                Ok(StepOutcome::Admissible(Box::new(Self {
                    period,
                    proposal: *proposal,
                    beginning: beginning.clone(),
                    ending,
                    recurring_ebit: flows.recurring_ebit,
                    net_income: flows.net_income,
                    balance_for_common: flows.balance_for_common,
                    net_common_cash_distribution: flows.net_common_cash_distribution,
                    cash_bridge,
                    equity_bridge,
                    fixed_asset_roll_forward,
                    senior_waterfall,
                })))
            }
            Err(InadmissibleTransition::LiquidityInsolvency {
                currency,
                cash_shortfall,
            }) => {
                let settlement_state = build_insolvency_settlement(
                    beginning,
                    known_at,
                    period,
                    fixed_asset_roll_forward.ending_net_ppe(),
                    non_cash,
                    cash_shortfall,
                )?;
                debug_assert_eq!(
                    settlement_state.total_equity(),
                    equity_bridge.ending_equity()
                );
                Ok(StepOutcome::LiquidityInsolvency {
                    currency,
                    cash_shortfall,
                    settlement_state: Box::new(settlement_state),
                    net_common_cash_distribution: flows.net_common_cash_distribution,
                })
            }
            Err(error) => Err(error),
        }
    }

    #[must_use]
    pub const fn period(&self) -> FiscalPeriod {
        self.period
    }

    #[must_use]
    pub const fn proposal(&self) -> &PeriodFlowProposal {
        &self.proposal
    }

    #[must_use]
    pub const fn beginning(&self) -> &FirmFundamentalState {
        &self.beginning
    }

    #[must_use]
    pub const fn ending(&self) -> &FirmFundamentalState {
        &self.ending
    }

    #[must_use]
    pub const fn recurring_ebit(&self) -> Money {
        self.recurring_ebit
    }

    #[must_use]
    pub const fn net_income(&self) -> Money {
        self.net_income
    }

    #[must_use]
    pub const fn balance_for_common(&self) -> Money {
        self.balance_for_common
    }

    /// Balance available for common excluding gross one-off
    /// `non_operating_cash_items` (`balance_for_common - non_operating_cash_items`).
    ///
    /// Computed on demand so diagnostic representability limits never reject
    /// an otherwise accounting-admissible transition. Because
    /// [`PeriodFlowProposal`] carries one aggregate `income_tax_expense`,
    /// callers requiring tax-neutral operating power should use
    /// [`Self::recurring_ebit`] or [`OwnerEarningsReconciliation::pre_tax_owner_earnings`].
    ///
    /// # Errors
    /// Returns [`MoneyError`] if exact arithmetic overflows or exceeds `Decimal` precision.
    pub fn recurring_balance_for_common(&self) -> Result<Money, MoneyError> {
        checked_sum(
            self.recurring_ebit,
            [
                -self.proposal.fixed_interest_expense.money(),
                -self.proposal.lease_equivalent_charges.money(),
                -self.proposal.income_tax_expense,
                -self.proposal.preferred_dividends_paid.money(),
            ],
        )
    }

    /// Reconcile recurring EBIT, EBITDA, `EBITDA - CapEx`, working-capital
    /// investment, pre-tax/after-tax owner earnings, and net-debt paydown.
    ///
    /// Computed on demand so diagnostic representability limits never reject
    /// an otherwise accounting-admissible transition.
    ///
    /// # Errors
    /// Returns [`MoneyError`] if any exact diagnostic subtotal overflows or
    /// exceeds `Decimal` precision.
    pub fn owner_earnings(&self) -> Result<OwnerEarningsReconciliation, MoneyError> {
        build_owner_earnings_reconciliation(
            &self.beginning,
            &self.ending,
            &self.proposal,
            self.recurring_ebit,
        )
    }

    pub(crate) fn ebitda_less_capex(&self) -> Result<Money, MoneyError> {
        compute_ebitda_less_capex(&self.proposal)
    }

    pub(crate) fn pre_tax_owner_earnings(&self) -> Result<Money, MoneyError> {
        compute_pre_tax_owner_earnings(&self.proposal)
    }

    pub(crate) fn net_debt_paydown(&self) -> Result<Money, MoneyError> {
        compute_net_debt_paydown(&self.beginning, &self.ending)
    }

    #[must_use]
    pub const fn net_common_cash_distribution(&self) -> Money {
        self.net_common_cash_distribution
    }

    #[must_use]
    pub const fn cash_bridge(&self) -> CashBridge {
        self.cash_bridge
    }

    #[must_use]
    pub const fn equity_bridge(&self) -> EquityBridge {
        self.equity_bridge
    }

    #[must_use]
    pub const fn fixed_asset_roll_forward(&self) -> FixedAssetRollForward {
        self.fixed_asset_roll_forward
    }

    #[must_use]
    pub const fn senior_waterfall(&self) -> &SeniorClaimWaterfall {
        &self.senior_waterfall
    }
}

/// Which non-negative balance-sheet stock violated its zero floor.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
pub enum StockFloorKind {
    Receivables,
    Inventories,
    OtherCurrentAssets,
    IntangibleAssets,
    TradeAndAccruedCurrentLiabilities,
    ShortTermDebt,
    LongTermDebt,
    OtherNonCurrentLiabilities,
    PriorEquityClaims,
}

/// Why a proposed reporting-period transition is accounting-inadmissible.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InadmissibleTransition {
    #[error("period start {period_start} does not advance past beginning state {beginning_as_of}")]
    NonAdvancingPeriod {
        beginning_as_of: scuro::CivilDate,
        period_start: scuro::CivilDate,
    },
    #[error("liquidity insolvency in {currency}: cash shortfall of {}", cash_shortfall.amount())]
    LiquidityInsolvency {
        currency: Currency,
        cash_shortfall: NonNegativeMoney,
    },
    #[error("ending stock {stock:?} cannot be negative in {currency}")]
    NegativeEndingStock {
        stock: StockFloorKind,
        currency: Currency,
    },
    #[error(transparent)]
    FixedAssets(#[from] InvalidFixedAssetRollForward),
    #[error(transparent)]
    SeniorWaterfall(#[from] InvalidSeniorClaimWaterfall),
    #[error(transparent)]
    Shares(#[from] ShareQuantityArithmeticError),
    #[error(transparent)]
    State(#[from] InvalidFirmFundamentalState),
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

#[derive(Clone, Copy)]
struct DerivedPeriodFlows {
    recurring_ebit: Money,
    net_income: Money,
    balance_for_common: Money,
    operating_cash_flow: Money,
    investing_cash_flow: Money,
    owner_transactions: Money,
    financing_cash_flow: Money,
    net_common_cash_distribution: Money,
}

struct DerivedOwnerFlows {
    ebitda: Money,
    ebitda_less_capex: Money,
    working_capital_investment: Money,
    pre_tax_owner_earnings: Money,
    after_tax_owner_earnings: Money,
}

fn compute_ebitda_less_capex(proposal: &PeriodFlowProposal) -> Result<Money, MoneyError> {
    checked_sum(
        proposal.revenue.money(),
        [
            -proposal.cash_operating_expenses.money(),
            -proposal.capital_expenditures.money(),
        ],
    )
}

fn compute_pre_tax_owner_earnings(proposal: &PeriodFlowProposal) -> Result<Money, MoneyError> {
    checked_sum(
        proposal.revenue.money(),
        [
            -proposal.cash_operating_expenses.money(),
            -proposal.capital_expenditures.money(),
            -proposal.delta_receivables,
            -proposal.delta_inventories,
            -proposal.delta_other_current_assets,
            proposal.delta_trade_and_accrued_current_liabilities,
            proposal.delta_other_non_current_liabilities,
        ],
    )
}

fn derive_owner_earnings_flows(
    proposal: &PeriodFlowProposal,
) -> Result<DerivedOwnerFlows, MoneyError> {
    let ebitda = checked_sum(
        proposal.revenue.money(),
        [-proposal.cash_operating_expenses.money()],
    )?;
    let ebitda_less_capex = compute_ebitda_less_capex(proposal)?;
    let working_capital_investment = checked_sum(
        proposal.delta_receivables,
        [
            proposal.delta_inventories,
            proposal.delta_other_current_assets,
            -proposal.delta_trade_and_accrued_current_liabilities,
            -proposal.delta_other_non_current_liabilities,
        ],
    )?;
    let pre_tax_owner_earnings = compute_pre_tax_owner_earnings(proposal)?;
    let after_tax_owner_earnings = checked_sum(
        proposal.revenue.money(),
        [
            -proposal.cash_operating_expenses.money(),
            -proposal.fixed_interest_expense.money(),
            -proposal.lease_equivalent_charges.money(),
            -proposal.income_tax_expense,
            -proposal.preferred_dividends_paid.money(),
            -proposal.capital_expenditures.money(),
            -proposal.delta_receivables,
            -proposal.delta_inventories,
            -proposal.delta_other_current_assets,
            proposal.delta_trade_and_accrued_current_liabilities,
            proposal.delta_other_non_current_liabilities,
        ],
    )?;
    Ok(DerivedOwnerFlows {
        ebitda,
        ebitda_less_capex,
        working_capital_investment,
        pre_tax_owner_earnings,
        after_tax_owner_earnings,
    })
}

fn derive_period_flows(proposal: &PeriodFlowProposal) -> Result<DerivedPeriodFlows, MoneyError> {
    let recurring_ebit = checked_sum(
        proposal.revenue.money(),
        [
            -proposal.cash_operating_expenses.money(),
            -proposal.depreciation_and_amortization_ppe.money(),
            -proposal.intangible_amortization.money(),
        ],
    )?;
    let total_interest_and_lease = proposal
        .fixed_interest_expense
        .money()
        .checked_add(proposal.lease_equivalent_charges.money())?;
    let pre_tax_income = checked_sum(
        recurring_ebit,
        [-total_interest_and_lease, proposal.non_operating_cash_items],
    )?;
    let net_income = pre_tax_income.checked_sub(proposal.income_tax_expense)?;
    let balance_for_common = net_income.checked_sub(proposal.preferred_dividends_paid.money())?;

    // Indirect operating cash flow reconciles accruals to cash exactly.
    let operating_cash_flow = checked_sum(
        net_income,
        [
            proposal.depreciation_and_amortization_ppe.money(),
            proposal.intangible_amortization.money(),
            -proposal.delta_receivables,
            -proposal.delta_inventories,
            -proposal.delta_other_current_assets,
            proposal.delta_trade_and_accrued_current_liabilities,
            proposal.delta_other_non_current_liabilities,
        ],
    )?;
    let investing_cash_flow = checked_sum(
        -proposal.capital_expenditures.money(),
        [
            proposal.ppe_disposals_book_value.money(),
            -proposal.intangible_additions.money(),
        ],
    )?;
    let owner_transactions = checked_sum(
        proposal.net_prior_equity_change,
        [
            -proposal.preferred_dividends_paid.money(),
            -proposal.common_dividends_paid.money(),
            proposal.net_common_equity_issuance,
        ],
    )?;
    let financing_cash_flow = checked_sum(
        proposal.net_short_term_debt_change,
        [proposal.net_long_term_debt_change, owner_transactions],
    )?;
    let net_common_cash_distribution = proposal
        .common_dividends_paid
        .money()
        .checked_sub(proposal.net_common_equity_issuance)?;

    Ok(DerivedPeriodFlows {
        recurring_ebit,
        net_income,
        balance_for_common,
        operating_cash_flow,
        investing_cash_flow,
        owner_transactions,
        financing_cash_flow,
        net_common_cash_distribution,
    })
}

fn compute_net_debt_paydown(
    beginning: &FirmFundamentalState,
    ending: &FirmFundamentalState,
) -> Result<Money, MoneyError> {
    checked_sum(
        beginning.short_term_debt().money(),
        [
            beginning.long_term_debt().money(),
            -beginning.cash_assets().money(),
            -ending.short_term_debt().money(),
            -ending.long_term_debt().money(),
            ending.cash_assets().money(),
        ],
    )
}

fn build_owner_earnings_reconciliation(
    beginning: &FirmFundamentalState,
    ending: &FirmFundamentalState,
    proposal: &PeriodFlowProposal,
    recurring_ebit: Money,
) -> Result<OwnerEarningsReconciliation, MoneyError> {
    let owner = derive_owner_earnings_flows(proposal)?;
    let net_debt_paydown = compute_net_debt_paydown(beginning, ending)?;
    Ok(OwnerEarningsReconciliation {
        recurring_ebit,
        ebitda: owner.ebitda,
        ebitda_less_capex: owner.ebitda_less_capex,
        working_capital_investment: owner.working_capital_investment,
        pre_tax_owner_earnings: owner.pre_tax_owner_earnings,
        after_tax_owner_earnings: owner.after_tax_owner_earnings,
        net_debt_paydown,
    })
}

fn derive_cash_bridge(
    beginning_cash: NonNegativeMoney,
    proposal: &PeriodFlowProposal,
    flows: &DerivedPeriodFlows,
    zero: Money,
) -> Result<CashBridge, InadmissibleTransition> {
    match CashBridge::try_new(
        beginning_cash,
        flows.operating_cash_flow,
        flows.investing_cash_flow,
        flows.financing_cash_flow,
        proposal.fx_cash_translation,
        zero,
    ) {
        Ok(bridge) => Ok(bridge),
        Err(InvalidCashBridge::NegativeEndingCash { currency }) => {
            // Use exact wide accumulation matching CashBridge so canceling
            // terms with overflowing intermediate partial sums still produce
            // their exact representable shortfall.
            let raw_ending_cash_amt = crate::exact_decimal::exact_sum_decimals(&[
                beginning_cash.amount(),
                flows.operating_cash_flow.amount(),
                flows.investing_cash_flow.amount(),
                flows.financing_cash_flow.amount(),
                proposal.fx_cash_translation.amount(),
            ])
            .ok_or(MoneyError::Overflow { currency })?;
            let shortfall = NonNegativeMoney::try_from(Money::new(-raw_ending_cash_amt, currency))
                .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
            Err(InadmissibleTransition::LiquidityInsolvency {
                currency,
                cash_shortfall: shortfall,
            })
        }
        Err(InvalidCashBridge::Arithmetic(error)) => Err(InadmissibleTransition::Arithmetic(error)),
    }
}

#[derive(Clone, Copy)]
struct NonCashEndingStocks {
    receivables: NonNegativeMoney,
    inventories: NonNegativeMoney,
    other_current_assets: NonNegativeMoney,
    intangible_assets: NonNegativeMoney,
    trade_and_accrued_current_liabilities: NonNegativeMoney,
    short_term_debt: NonNegativeMoney,
    long_term_debt: NonNegativeMoney,
    other_non_current_liabilities: NonNegativeMoney,
    prior_equity_claims: NonNegativeMoney,
    outstanding_shares: OutstandingShares,
}

fn derive_non_cash_ending_stocks(
    beginning: &FirmFundamentalState,
    proposal: &PeriodFlowProposal,
) -> Result<NonCashEndingStocks, InadmissibleTransition> {
    let intangible_delta = checked_sum(
        proposal.intangible_additions.money(),
        [
            -proposal.intangible_amortization.money(),
            -proposal.intangible_impairments.money(),
        ],
    )?;
    Ok(NonCashEndingStocks {
        receivables: roll_non_negative_stock(
            beginning.receivables(),
            proposal.delta_receivables,
            StockFloorKind::Receivables,
        )?,
        inventories: roll_non_negative_stock(
            beginning.inventories(),
            proposal.delta_inventories,
            StockFloorKind::Inventories,
        )?,
        other_current_assets: roll_non_negative_stock(
            beginning.other_current_assets(),
            proposal.delta_other_current_assets,
            StockFloorKind::OtherCurrentAssets,
        )?,
        intangible_assets: roll_non_negative_stock(
            beginning.intangible_assets(),
            intangible_delta,
            StockFloorKind::IntangibleAssets,
        )?,
        trade_and_accrued_current_liabilities: roll_non_negative_stock(
            beginning.trade_and_accrued_current_liabilities(),
            proposal.delta_trade_and_accrued_current_liabilities,
            StockFloorKind::TradeAndAccruedCurrentLiabilities,
        )?,
        short_term_debt: roll_non_negative_stock(
            beginning.short_term_debt(),
            proposal.net_short_term_debt_change,
            StockFloorKind::ShortTermDebt,
        )?,
        long_term_debt: roll_non_negative_stock(
            beginning.long_term_debt(),
            proposal.net_long_term_debt_change,
            StockFloorKind::LongTermDebt,
        )?,
        other_non_current_liabilities: roll_non_negative_stock(
            beginning.other_non_current_liabilities(),
            proposal.delta_other_non_current_liabilities,
            StockFloorKind::OtherNonCurrentLiabilities,
        )?,
        prior_equity_claims: roll_non_negative_stock(
            beginning.prior_equity_claims(),
            proposal.net_prior_equity_change,
            StockFloorKind::PriorEquityClaims,
        )?,
        outstanding_shares: roll_shares(
            beginning.outstanding_shares(),
            proposal.net_share_count_change,
        )?,
    })
}

fn build_senior_waterfall(
    recurring_ebit: Money,
    proposal: &PeriodFlowProposal,
) -> Result<SeniorClaimWaterfall, InvalidSeniorClaimWaterfall> {
    SeniorClaimWaterfall::try_new(
        recurring_ebit,
        [
            SeniorClaimTier {
                kind: SeniorClaimKind::FixedInterest,
                periodic_charge: proposal.fixed_interest_expense,
            },
            SeniorClaimTier {
                kind: SeniorClaimKind::LeaseEquivalent,
                periodic_charge: proposal.lease_equivalent_charges,
            },
            SeniorClaimTier {
                kind: SeniorClaimKind::PriorPreferredDividend,
                periodic_charge: proposal.preferred_dividends_paid,
            },
        ],
    )
}

fn build_insolvency_settlement(
    beginning: &FirmFundamentalState,
    known_at: KnowledgeTime,
    period: FiscalPeriod,
    ending_net_ppe: NonNegativeMoney,
    non_cash: NonCashEndingStocks,
    cash_shortfall: NonNegativeMoney,
) -> Result<FirmFundamentalState, InadmissibleTransition> {
    let currency = beginning.currency();
    let settled_short_term_debt = non_cash
        .short_term_debt
        .money()
        .checked_add(cash_shortfall.money())?;
    let settled_short_term_debt = NonNegativeMoney::try_from(settled_short_term_debt)
        .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
    let mut settled_non_cash = non_cash;
    settled_non_cash.short_term_debt = settled_short_term_debt;
    build_ending_state(
        beginning,
        known_at,
        period,
        NonNegativeMoney::zero(currency),
        ending_net_ppe,
        settled_non_cash,
    )
}

fn build_ending_state(
    beginning: &FirmFundamentalState,
    known_at: KnowledgeTime,
    period: FiscalPeriod,
    ending_cash: NonNegativeMoney,
    ending_net_ppe: NonNegativeMoney,
    non_cash: NonCashEndingStocks,
) -> Result<FirmFundamentalState, InadmissibleTransition> {
    let ending = FirmFundamentalState::try_new_projected(FirmFundamentalStateInput {
        firm: beginning.firm().clone(),
        as_of: period.end(),
        known_at,
        basis: beginning.basis(),
        cash_assets: ending_cash,
        receivables: non_cash.receivables,
        inventories: non_cash.inventories,
        other_current_assets: non_cash.other_current_assets,
        net_fixed_assets: ending_net_ppe,
        intangible_assets: non_cash.intangible_assets,
        trade_and_accrued_current_liabilities: non_cash.trade_and_accrued_current_liabilities,
        short_term_debt: non_cash.short_term_debt,
        long_term_debt: non_cash.long_term_debt,
        other_non_current_liabilities: non_cash.other_non_current_liabilities,
        prior_equity_claims: non_cash.prior_equity_claims,
        outstanding_shares: non_cash.outstanding_shares,
    })?;
    Ok(ending)
}

pub(crate) fn checked_sum(
    first: Money,
    rest: impl IntoIterator<Item = Money>,
) -> Result<Money, MoneyError> {
    let currency = first.currency();
    let mut currency_err: Option<MoneyError> = None;
    let iter = std::iter::once(first.amount()).chain(rest.into_iter().filter_map(|value| {
        if value.currency() != currency {
            if currency_err.is_none() {
                currency_err = Money::zero(currency)
                    .checked_add(Money::zero(value.currency()))
                    .err();
            }
            return None;
        }
        Some(value.amount())
    }));
    let result = crate::exact_decimal::exact_sum_decimals_iter(iter);
    if let Some(err) = currency_err {
        return Err(err);
    }
    let total = result.map_err(|err| match err {
        crate::exact_decimal::WideSumError::Overflow => MoneyError::Overflow { currency },
        crate::exact_decimal::WideSumError::Inexact => MoneyError::Inexact { currency },
    })?;
    Ok(Money::new(total, currency))
}

fn roll_non_negative_stock(
    beginning: NonNegativeMoney,
    delta: Money,
    stock: StockFloorKind,
) -> Result<NonNegativeMoney, InadmissibleTransition> {
    let ending = beginning.money().checked_add(delta)?;
    NonNegativeMoney::try_from(ending).map_err(|_| InadmissibleTransition::NegativeEndingStock {
        stock,
        currency: beginning.currency(),
    })
}

fn roll_shares(
    beginning: OutstandingShares,
    delta: Decimal,
) -> Result<OutstandingShares, ShareQuantityArithmeticError> {
    if delta.is_sign_negative() {
        let reduction =
            ShareQuantity::new(-delta).map_err(|_| ShareQuantityArithmeticError::Negative)?;
        beginning
            .quantity()
            .checked_sub(reduction)
            .map(OutstandingShares::new)
    } else {
        let addition =
            ShareQuantity::new(delta).map_err(|_| ShareQuantityArithmeticError::Negative)?;
        beginning
            .quantity()
            .checked_add(addition)
            .map(OutstandingShares::new)
    }
}
