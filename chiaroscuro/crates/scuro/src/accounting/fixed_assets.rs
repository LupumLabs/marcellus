use serde::Serialize;

use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Exact roll-forward of net fixed property (PP&E) across one reporting period.
///
/// Separates capital expenditures, recurring depreciation and amortization,
/// carrying-value disposals, and non-recurring revaluations or impairments so
/// write-downs cannot silently suppress future depreciation without leaving a
/// typed balance-sheet trail (Graham and Dodd, Ch. 34).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct FixedAssetRollForward {
    beginning_net_ppe: NonNegativeMoney,
    capital_expenditures: NonNegativeMoney,
    depreciation_and_amortization: NonNegativeMoney,
    disposals_net_book_value: NonNegativeMoney,
    revaluations_and_impairments: Money,
    ending_net_ppe: NonNegativeMoney,
}

impl FixedAssetRollForward {
    /// Derive ending net PP&E as
    /// `beginning + capex - depreciation - disposals + revaluations_and_impairments`.
    ///
    /// # Errors
    /// Returns [`InvalidFixedAssetRollForward::Arithmetic`] when currencies
    /// differ or the exact balance cannot be represented, or
    /// [`InvalidFixedAssetRollForward::NegativeEndingFixedAssets`] when ending
    /// net PP&E would cross below zero.
    pub fn try_new(
        beginning_net_ppe: NonNegativeMoney,
        capital_expenditures: NonNegativeMoney,
        depreciation_and_amortization: NonNegativeMoney,
        disposals_net_book_value: NonNegativeMoney,
        revaluations_and_impairments: Money,
    ) -> Result<Self, InvalidFixedAssetRollForward> {
        let ending = Money::checked_sum(
            beginning_net_ppe.money(),
            [
                capital_expenditures.money(),
                -depreciation_and_amortization.money(),
                -disposals_net_book_value.money(),
                revaluations_and_impairments,
            ],
        )?;
        let ending_net_ppe = NonNegativeMoney::try_from(ending).map_err(|_| {
            InvalidFixedAssetRollForward::NegativeEndingFixedAssets {
                currency: beginning_net_ppe.currency(),
            }
        })?;
        Ok(Self {
            beginning_net_ppe,
            capital_expenditures,
            depreciation_and_amortization,
            disposals_net_book_value,
            revaluations_and_impairments,
            ending_net_ppe,
        })
    }

    #[must_use]
    pub const fn currency(self) -> Currency {
        self.beginning_net_ppe.currency()
    }

    #[must_use]
    pub const fn beginning_net_ppe(self) -> NonNegativeMoney {
        self.beginning_net_ppe
    }

    #[must_use]
    pub const fn capital_expenditures(self) -> NonNegativeMoney {
        self.capital_expenditures
    }

    #[must_use]
    pub const fn depreciation_and_amortization(self) -> NonNegativeMoney {
        self.depreciation_and_amortization
    }

    #[must_use]
    pub const fn disposals_net_book_value(self) -> NonNegativeMoney {
        self.disposals_net_book_value
    }

    #[must_use]
    pub const fn revaluations_and_impairments(self) -> Money {
        self.revaluations_and_impairments
    }

    #[must_use]
    pub const fn ending_net_ppe(self) -> NonNegativeMoney {
        self.ending_net_ppe
    }

    /// Net organic reinvestment (`capital_expenditures - depreciation_and_amortization`).
    ///
    /// # Errors
    /// Returns [`MoneyError`] if the exact difference cannot be represented.
    pub fn net_reinvestment(self) -> Result<Money, MoneyError> {
        self.capital_expenditures
            .money()
            .checked_sub(self.depreciation_and_amortization.money())
    }
}

/// Why a fixed-asset roll-forward could not produce an admissible ending stock.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFixedAssetRollForward {
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
    #[error("ending net fixed assets cannot be negative in {currency}")]
    NegativeEndingFixedAssets { currency: Currency },
}
