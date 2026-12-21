use scuro::{
    BalanceSheetEquation, Basis, CivilDate, Currency, FirmId, KnowledgeTime, Money, MoneyError,
    NonNegativeMoney, OutstandingShares, TangibleAssetFloors, TangibleAssetFloorsInput,
};
use serde::{Deserialize, Serialize};

/// Balance-sheet and capital-structure inputs for constructing an admissible
/// [`FirmFundamentalState`] at one economic instant and knowledge cutoff.
///
/// Every stock is non-negative and shares one reporting currency. Common book
/// equity and total equity are derived so the balance-sheet identity holds by
/// construction. For externally observed states constructed via
/// [`FirmFundamentalState::try_new`], `as_of` must not exceed `known_at`'s UTC
/// calendar date.
#[derive(Debug, Clone, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FirmFundamentalStateInput {
    pub firm: FirmId,
    pub as_of: CivilDate,
    pub known_at: KnowledgeTime,
    pub basis: Basis,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub cash_assets: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub receivables: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub inventories: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub other_current_assets: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub net_fixed_assets: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub intangible_assets: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub trade_and_accrued_current_liabilities: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub short_term_debt: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub long_term_debt: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub other_non_current_liabilities: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::non_negative_money")]
    pub prior_equity_claims: NonNegativeMoney,
    #[serde(with = "crate::exact_decimal::outstanding_shares")]
    pub outstanding_shares: OutstandingShares,
}

/// An accounting-admissible balance-sheet and capital-structure state at one
/// economic instant, bound to its causal [`KnowledgeTime`] cutoff.
///
/// Invariants enforced at construction:
/// * All asset, liability, and prior-equity stocks are non-negative and share
///   one [`Currency`].
/// * `BalanceSheetEquation` (`assets == liabilities + total_equity`) holds
///   exactly by construction.
/// * `TangibleAssetFloors` (cash-asset value, NCAV, net tangible assets,
///   common book equity, net and quick working capital) reconcile to the same
///   underlying stocks.
/// * Externally observed initial states satisfy `as_of <= known_at.utc_date()`,
///   preventing look-ahead from future economic dates.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
pub struct FirmFundamentalState {
    firm: FirmId,
    as_of: CivilDate,
    known_at: KnowledgeTime,
    basis: Basis,
    long_term_debt: NonNegativeMoney,
    other_non_current_liabilities: NonNegativeMoney,
    outstanding_shares: OutstandingShares,
    asset_floors: TangibleAssetFloors,
    balance_sheet: BalanceSheetEquation,
}

impl FirmFundamentalState {
    /// Validate causal chronology and currency coherence and construct an
    /// observed accounting-admissible fundamental state.
    ///
    /// # Errors
    /// Returns [`InvalidFirmFundamentalState`] when `as_of` falls after
    /// `known_at`'s UTC date, monetary stocks mix currencies, or exact totals
    /// cannot be represented.
    pub fn try_new(input: FirmFundamentalStateInput) -> Result<Self, InvalidFirmFundamentalState> {
        if input.as_of > input.known_at.utc_date() {
            return Err(
                InvalidFirmFundamentalState::EconomicDateAfterKnowledgeTime {
                    as_of: input.as_of,
                    known_at: input.known_at,
                },
            );
        }
        Self::try_new_unchecked_horizon(input)
    }

    /// Construct a projected future state during an admissible transition or
    /// insolvency settlement, where `as_of` intentionally advances past the
    /// causal `known_at` cutoff.
    pub(crate) fn try_new_projected(
        input: FirmFundamentalStateInput,
    ) -> Result<Self, InvalidFirmFundamentalState> {
        Self::try_new_unchecked_horizon(input)
    }

    fn try_new_unchecked_horizon(
        input: FirmFundamentalStateInput,
    ) -> Result<Self, InvalidFirmFundamentalState> {
        let non_current_liabilities = input
            .long_term_debt
            .money()
            .checked_add(input.other_non_current_liabilities.money())?;
        let non_current_liabilities = NonNegativeMoney::try_from(non_current_liabilities)
            .unwrap_or_else(|_| NonNegativeMoney::zero(input.long_term_debt.currency()));

        let asset_floors = TangibleAssetFloors::try_new(TangibleAssetFloorsInput {
            cash_assets: input.cash_assets,
            receivables: input.receivables,
            inventories: input.inventories,
            other_current_assets: input.other_current_assets,
            net_fixed_and_misc_tangible_assets: input.net_fixed_assets,
            intangible_assets: input.intangible_assets,
            trade_and_accrued_current_liabilities: input.trade_and_accrued_current_liabilities,
            short_term_debt: input.short_term_debt,
            non_current_liabilities,
            prior_equity_claims: input.prior_equity_claims,
        })?;
        let balance_sheet = asset_floors.balance_sheet_equation()?;

        Ok(Self {
            firm: input.firm,
            as_of: input.as_of,
            known_at: input.known_at,
            basis: input.basis,
            long_term_debt: input.long_term_debt,
            other_non_current_liabilities: input.other_non_current_liabilities,
            outstanding_shares: input.outstanding_shares,
            asset_floors,
            balance_sheet,
        })
    }

    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn as_of(&self) -> CivilDate {
        self.as_of
    }

    #[must_use]
    pub const fn known_at(&self) -> KnowledgeTime {
        self.known_at
    }

    #[must_use]
    pub const fn basis(&self) -> Basis {
        self.basis
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.asset_floors.currency()
    }

    #[must_use]
    pub const fn cash_assets(&self) -> NonNegativeMoney {
        self.asset_floors.cash_assets()
    }

    #[must_use]
    pub const fn receivables(&self) -> NonNegativeMoney {
        self.asset_floors.receivables()
    }

    #[must_use]
    pub const fn inventories(&self) -> NonNegativeMoney {
        self.asset_floors.inventories()
    }

    #[must_use]
    pub const fn other_current_assets(&self) -> NonNegativeMoney {
        self.asset_floors.other_current_assets()
    }

    #[must_use]
    pub const fn net_fixed_assets(&self) -> NonNegativeMoney {
        self.asset_floors.net_fixed_and_misc_tangible_assets()
    }

    #[must_use]
    pub const fn intangible_assets(&self) -> NonNegativeMoney {
        self.asset_floors.intangible_assets()
    }

    #[must_use]
    pub const fn trade_and_accrued_current_liabilities(&self) -> NonNegativeMoney {
        self.asset_floors.trade_and_accrued_current_liabilities()
    }

    #[must_use]
    pub const fn short_term_debt(&self) -> NonNegativeMoney {
        self.asset_floors.short_term_debt()
    }

    #[must_use]
    pub const fn long_term_debt(&self) -> NonNegativeMoney {
        self.long_term_debt
    }

    #[must_use]
    pub const fn other_non_current_liabilities(&self) -> NonNegativeMoney {
        self.other_non_current_liabilities
    }

    #[must_use]
    pub const fn prior_equity_claims(&self) -> NonNegativeMoney {
        self.asset_floors.prior_equity_claims()
    }

    #[must_use]
    pub const fn outstanding_shares(&self) -> OutstandingShares {
        self.outstanding_shares
    }

    #[must_use]
    pub const fn asset_floors(&self) -> &TangibleAssetFloors {
        &self.asset_floors
    }

    #[must_use]
    pub const fn balance_sheet(&self) -> BalanceSheetEquation {
        self.balance_sheet
    }

    #[must_use]
    pub const fn total_equity(&self) -> Money {
        self.balance_sheet.equity()
    }

    #[must_use]
    pub const fn common_book_equity(&self) -> Money {
        self.asset_floors.common_book_equity()
    }
}

/// Why a proposed fundamental state could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFirmFundamentalState {
    #[error("economic instant {as_of} cannot fall after state knowledge cutoff {known_at}")]
    EconomicDateAfterKnowledgeTime {
        as_of: CivilDate,
        known_at: KnowledgeTime,
    },
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}
