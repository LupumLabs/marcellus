use rust_decimal::Decimal;
use serde::{Deserialize, Serialize};

use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// Inputs for deriving Geoff Gannon's Return on Net Tangible Operating Assets
/// (RONTA) and customer-funded float classification.
///
/// Explicitly excludes cash, marketable securities, and goodwill/intangibles
/// so idle cash hoards and acquisition goodwill do not mask the marginal
/// operating capital required to run or grow the core business.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct OperatingCapitalInput {
    pub receivables: NonNegativeMoney,
    pub inventories: NonNegativeMoney,
    pub net_operating_ppe: NonNegativeMoney,
    pub trade_payables_and_accruals: NonNegativeMoney,
    pub deferred_revenue: NonNegativeMoney,
    pub revenue: NonNegativeMoney,
    pub recurring_ebit: Money,
}

/// Qualitative-safe operating-capital productivity regime.
///
/// When customer prepayments (`deferred_revenue`) and trade payables exceed
/// receivables, inventories, and net operating PP&E, net tangible operating
/// assets are non-positive (`NTA <= 0`). Representing that state as
/// [`Self::CustomerFundedFloat`] prevents a sign-flipped negative RONTA ratio
/// from masquerading as an unprofitable business.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub enum OperatingCapitalRegime {
    PositiveOperatingCapital {
        net_tangible_operating_assets: NonNegativeMoney,
        #[serde(with = "rust_decimal::serde::str")]
        pre_tax_ronta: Decimal,
    },
    CustomerFundedFloat {
        net_float_surplus: NonNegativeMoney,
        deferred_revenue: NonNegativeMoney,
        recurring_ebit: Money,
    },
}

/// Validated operating-capital and float-efficiency snapshot.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct OperatingCapitalEfficiency {
    currency: Currency,
    revenue: NonNegativeMoney,
    recurring_ebit: Money,
    deferred_revenue: NonNegativeMoney,
    operating_working_capital: Money,
    net_tangible_operating_assets: Money,
    regime: OperatingCapitalRegime,
}

impl OperatingCapitalEfficiency {
    /// Validate currency coherence and derive net tangible operating assets,
    /// working capital, and the typed [`OperatingCapitalRegime`].
    ///
    /// # Errors
    /// Returns [`MoneyError`] on currency mismatch or arithmetic overflow.
    pub fn try_new(input: OperatingCapitalInput) -> Result<Self, MoneyError> {
        let currency = input.receivables.currency();
        let operating_working_capital = Money::checked_sum(
            input.receivables.money(),
            [
                input.inventories.money(),
                -input.trade_payables_and_accruals.money(),
                -input.deferred_revenue.money(),
            ],
        )?;
        let net_tangible_operating_assets = Money::checked_sum(
            input.receivables.money(),
            [
                input.inventories.money(),
                input.net_operating_ppe.money(),
                -input.trade_payables_and_accruals.money(),
                -input.deferred_revenue.money(),
            ],
        )?;

        // Enforce single currency across revenue and recurring EBIT as well.
        let _ = input
            .revenue
            .money()
            .checked_cmp(net_tangible_operating_assets)?;
        let _ = input
            .recurring_ebit
            .checked_cmp(net_tangible_operating_assets)?;

        let regime = if net_tangible_operating_assets.amount() > Decimal::ZERO {
            let nta_nn = NonNegativeMoney::try_from(net_tangible_operating_assets)
                .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
            let pre_tax_ronta = input
                .recurring_ebit
                .amount()
                .checked_div(nta_nn.amount())
                .ok_or(MoneyError::Overflow { currency })?
                .normalize();
            OperatingCapitalRegime::PositiveOperatingCapital {
                net_tangible_operating_assets: nta_nn,
                pre_tax_ronta,
            }
        } else {
            let surplus = Money::zero(currency).checked_sub(net_tangible_operating_assets)?;
            let net_float_surplus = NonNegativeMoney::try_from(surplus)
                .unwrap_or_else(|_| NonNegativeMoney::zero(currency));
            OperatingCapitalRegime::CustomerFundedFloat {
                net_float_surplus,
                deferred_revenue: input.deferred_revenue,
                recurring_ebit: input.recurring_ebit,
            }
        };

        Ok(Self {
            currency,
            revenue: input.revenue,
            recurring_ebit: input.recurring_ebit,
            deferred_revenue: input.deferred_revenue,
            operating_working_capital,
            net_tangible_operating_assets,
            regime,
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
    pub const fn recurring_ebit(&self) -> Money {
        self.recurring_ebit
    }

    #[must_use]
    pub const fn deferred_revenue(&self) -> NonNegativeMoney {
        self.deferred_revenue
    }

    #[must_use]
    pub const fn operating_working_capital(&self) -> Money {
        self.operating_working_capital
    }

    #[must_use]
    pub const fn net_tangible_operating_assets(&self) -> Money {
        self.net_tangible_operating_assets
    }

    #[must_use]
    pub const fn regime(&self) -> OperatingCapitalRegime {
        self.regime
    }

    #[must_use]
    pub const fn is_customer_funded_float(&self) -> bool {
        matches!(
            self.regime,
            OperatingCapitalRegime::CustomerFundedFloat { .. }
        )
    }

    #[must_use]
    pub const fn pre_tax_ronta(&self) -> Option<Decimal> {
        match self.regime {
            OperatingCapitalRegime::PositiveOperatingCapital { pre_tax_ronta, .. } => {
                Some(pre_tax_ronta)
            }
            OperatingCapitalRegime::CustomerFundedFloat { .. } => None,
        }
    }

    /// Ratio of net tangible operating assets to revenue (`NTA / Revenue`),
    /// capturing tangible capital intensity per unit of sales.
    #[must_use]
    pub fn operating_capital_to_revenue(&self) -> Option<Decimal> {
        if self.revenue.amount().is_zero() {
            return None;
        }
        self.net_tangible_operating_assets
            .amount()
            .checked_div(self.revenue.amount())
            .map(|d| d.normalize())
    }
}

/// Two-period self-funded growth check quantifying Geoff Gannon's "growth fuel"
/// principle: whether retained cash earnings exceed the incremental net
/// tangible operating assets absorbed by revenue growth.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct SelfFundedGrowthCheck {
    currency: Currency,
    delta_revenue: Money,
    delta_net_tangible_operating_assets: Money,
    retained_cash_earnings: Money,
    organic_self_funding_surplus: Money,
    incremental_capital_intensity: Option<Decimal>,
}

impl SelfFundedGrowthCheck {
    /// Compare beginning and ending operating capital against
    /// `retained_cash_earnings` retained during the interval.
    ///
    /// # Errors
    /// Returns [`MoneyError`] on currency mismatch or arithmetic overflow.
    pub fn try_new(
        beginning: &OperatingCapitalEfficiency,
        ending: &OperatingCapitalEfficiency,
        retained_cash_earnings: Money,
    ) -> Result<Self, MoneyError> {
        let delta_revenue = ending
            .revenue
            .money()
            .checked_sub(beginning.revenue.money())?;
        let delta_nta = ending
            .net_tangible_operating_assets
            .checked_sub(beginning.net_tangible_operating_assets)?;
        let organic_self_funding_surplus = retained_cash_earnings.checked_sub(delta_nta)?;
        let incremental_capital_intensity = if delta_revenue.amount() > Decimal::ZERO {
            let ratio = delta_nta
                .amount()
                .checked_div(delta_revenue.amount())
                .ok_or(MoneyError::Overflow {
                    currency: ending.currency,
                })?
                .normalize();
            Some(ratio)
        } else {
            None
        };

        Ok(Self {
            currency: ending.currency,
            delta_revenue,
            delta_net_tangible_operating_assets: delta_nta,
            retained_cash_earnings,
            organic_self_funding_surplus,
            incremental_capital_intensity,
        })
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.currency
    }

    #[must_use]
    pub const fn delta_revenue(&self) -> Money {
        self.delta_revenue
    }

    #[must_use]
    pub const fn delta_net_tangible_operating_assets(&self) -> Money {
        self.delta_net_tangible_operating_assets
    }

    #[must_use]
    pub const fn retained_cash_earnings(&self) -> Money {
        self.retained_cash_earnings
    }

    /// Retained cash earnings minus incremental operating-capital absorption
    /// (`retained_cash_earnings - ΔNTA`). Positive values indicate organic
    /// growth was fully self-funded without external debt or equity.
    #[must_use]
    pub const fn organic_self_funding_surplus(&self) -> Money {
        self.organic_self_funding_surplus
    }

    #[must_use]
    pub fn is_self_funded(&self) -> bool {
        self.organic_self_funding_surplus.amount() >= Decimal::ZERO
    }

    /// Incremental operating capital absorbed per unit of positive sales growth
    /// (`ΔNTA / ΔRevenue`). Negative values denote float-funded growth.
    #[must_use]
    pub const fn incremental_capital_intensity(&self) -> Option<Decimal> {
        self.incremental_capital_intensity
    }
}
