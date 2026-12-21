use scuro_kernel::clean_surplus::{
    KernelCleanSurplusPeriod, MAX_CLEAN_SURPLUS_PERIODS as KERNEL_MAX_CLEAN_SURPLUS_PERIODS,
    evaluate_clean_surplus as kernel_evaluate_clean_surplus,
};
use serde::Serialize;

use super::kernel_bridge::{
    decimal_add_sub_scale, decimal_to_scaled_i128, scaled_i128_to_decimal_at_scale,
    scaled_i128_to_normalized_decimal,
};
use crate::{Currency, EquityBridge, Money, MoneyError};

/// Maximum number of articulated periods admitted in one clean-surplus check.
pub const MAX_CLEAN_SURPLUS_PERIODS: usize = KERNEL_MAX_CLEAN_SURPLUS_PERIODS;

/// Multi-period balance-sheet reconciliation of reported earnings.
///
/// Implements Graham and Dodd's balance-sheet check on reported income
/// (Ch. 45): compares cumulative `reported_net_income + owner_transactions`
/// against the observed change in book equity across an articulated sequence of
/// [`EquityBridge`] periods. Any difference equals the exact sum of surplus
/// bypass items (OCI, reclassifications, and direct-to-surplus corrections).
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct CleanSurplusCheck {
    period_count: usize,
    beginning_equity: Money,
    ending_equity: Money,
    actual_equity_change: Money,
    cumulative_reported_net_income: Money,
    cumulative_owner_transactions: Money,
    indicated_surplus_change: Money,
    cumulative_other_comprehensive_income: Money,
    cumulative_reclassifications: Money,
    cumulative_corrections: Money,
    bypass_surplus_discrepancy: Money,
    balance_sheet_adjusted_earnings: Money,
}

impl CleanSurplusCheck {
    /// Reconcile a non-empty, articulated sequence of [`EquityBridge`] periods.
    ///
    /// # Errors
    /// Returns [`InvalidCleanSurplusCheck::Empty`] if no periods are supplied,
    /// [`InvalidCleanSurplusCheck::TooManyPeriods`] beyond
    /// [`MAX_CLEAN_SURPLUS_PERIODS`],
    /// [`InvalidCleanSurplusCheck::DiscontinuousEquity`] when consecutive
    /// periods do not articulate (`ending_equity != next.beginning_equity`), or
    /// [`InvalidCleanSurplusCheck::Arithmetic`] on currency mismatch, overflow,
    /// or inexactness.
    pub fn try_new(
        periods: impl IntoIterator<Item = EquityBridge>,
    ) -> Result<Self, InvalidCleanSurplusCheck> {
        let mut iter = periods.into_iter();
        let Some(first) = iter.next() else {
            return Err(InvalidCleanSurplusCheck::Empty);
        };

        let mut previous_ending = first.ending_equity();
        let mut bridges = vec![first];

        for (offset, bridge) in iter.enumerate() {
            let period_index = offset + 1;
            if period_index >= MAX_CLEAN_SURPLUS_PERIODS {
                return Err(InvalidCleanSurplusCheck::TooManyPeriods {
                    limit: MAX_CLEAN_SURPLUS_PERIODS,
                });
            }
            if bridge.beginning_equity().currency() != previous_ending.currency() {
                // Trigger typed currency mismatch via checked_sub.
                let _ = bridge.beginning_equity().checked_sub(previous_ending)?;
            }
            if bridge.beginning_equity() != previous_ending {
                return Err(InvalidCleanSurplusCheck::DiscontinuousEquity {
                    period_index,
                    expected_beginning: previous_ending,
                    actual_beginning: bridge.beginning_equity(),
                });
            }
            previous_ending = bridge.ending_equity();
            bridges.push(bridge);
        }

        // Fast path: delegate directly to the Charon/Aeneas-verified kernel
        // when all monetary inputs share a common i128 scale and exact decimal
        // scales match the fallback path bit-for-bit.
        if let Some(check) = try_clean_surplus_via_kernel(&bridges) {
            return Ok(check);
        }

        evaluate_clean_surplus_money(&bridges)
    }

    #[must_use]
    pub const fn currency(&self) -> Currency {
        self.beginning_equity.currency()
    }

    #[must_use]
    pub const fn period_count(&self) -> usize {
        self.period_count
    }

    #[must_use]
    pub const fn beginning_equity(&self) -> Money {
        self.beginning_equity
    }

    #[must_use]
    pub const fn ending_equity(&self) -> Money {
        self.ending_equity
    }

    #[must_use]
    pub const fn actual_equity_change(&self) -> Money {
        self.actual_equity_change
    }

    #[must_use]
    pub const fn cumulative_reported_net_income(&self) -> Money {
        self.cumulative_reported_net_income
    }

    #[must_use]
    pub const fn cumulative_owner_transactions(&self) -> Money {
        self.cumulative_owner_transactions
    }

    #[must_use]
    pub const fn indicated_surplus_change(&self) -> Money {
        self.indicated_surplus_change
    }

    #[must_use]
    pub const fn cumulative_other_comprehensive_income(&self) -> Money {
        self.cumulative_other_comprehensive_income
    }

    #[must_use]
    pub const fn cumulative_reclassifications(&self) -> Money {
        self.cumulative_reclassifications
    }

    #[must_use]
    pub const fn cumulative_corrections(&self) -> Money {
        self.cumulative_corrections
    }

    #[must_use]
    pub const fn bypass_surplus_discrepancy(&self) -> Money {
        self.bypass_surplus_discrepancy
    }

    #[must_use]
    pub const fn balance_sheet_adjusted_earnings(&self) -> Money {
        self.balance_sheet_adjusted_earnings
    }
}

/// Why a multi-period clean-surplus check could not be constructed.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCleanSurplusCheck {
    #[error("clean-surplus check requires at least one equity bridge period")]
    Empty,
    #[error("clean-surplus check exceeds the limit of {limit} periods")]
    TooManyPeriods { limit: usize },
    #[error(
        "equity bridge discontinuity at period {period_index}: expected beginning {expected_beginning:?}, got {actual_beginning:?}"
    )]
    DiscontinuousEquity {
        period_index: usize,
        expected_beginning: Money,
        actual_beginning: Money,
    },
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
}

pub(crate) fn try_clean_surplus_via_kernel(bridges: &[EquityBridge]) -> Option<CleanSurplusCheck> {
    let first = *bridges.first()?;
    let last = *bridges.last()?;
    let currency = first.beginning_equity().currency();

    let mut scale = 0_u32;
    for b in bridges {
        scale = scale
            .max(b.beginning_equity().amount().scale())
            .max(b.ending_equity().amount().scale())
            .max(b.net_income().amount().scale())
            .max(b.owner_transactions().amount().scale())
            .max(b.other_comprehensive_income().amount().scale())
            .max(b.reclassifications().amount().scale())
            .max(b.corrections().amount().scale());
    }

    let mut kernel_periods = Vec::with_capacity(bridges.len());
    for b in bridges {
        kernel_periods.push(KernelCleanSurplusPeriod {
            beginning_equity: decimal_to_scaled_i128(b.beginning_equity().amount(), scale)?,
            ending_equity: decimal_to_scaled_i128(b.ending_equity().amount(), scale)?,
            net_income: decimal_to_scaled_i128(b.net_income().amount(), scale)?,
            owner_transactions: decimal_to_scaled_i128(b.owner_transactions().amount(), scale)?,
            other_comprehensive_income: decimal_to_scaled_i128(
                b.other_comprehensive_income().amount(),
                scale,
            )?,
            reclassifications: decimal_to_scaled_i128(b.reclassifications().amount(), scale)?,
            corrections: decimal_to_scaled_i128(b.corrections().amount(), scale)?,
        });
    }

    let summary = kernel_evaluate_clean_surplus(&kernel_periods).ok()?;

    let beginning_equity = first.beginning_equity();
    let ending_equity = last.ending_equity();

    let eq_change_scale = decimal_add_sub_scale(ending_equity.amount(), beginning_equity.amount());
    let actual_equity_change = Money::new(
        scaled_i128_to_decimal_at_scale(summary.actual_equity_change, scale, eq_change_scale)?,
        currency,
    );
    let cumulative_reported_net_income = Money::new(
        scaled_i128_to_normalized_decimal(summary.cumulative_reported_net_income, scale)?,
        currency,
    );
    let cumulative_owner_transactions = Money::new(
        scaled_i128_to_normalized_decimal(summary.cumulative_owner_transactions, scale)?,
        currency,
    );
    let indicated_scale = decimal_add_sub_scale(
        cumulative_reported_net_income.amount(),
        cumulative_owner_transactions.amount(),
    );
    let indicated_surplus_change = Money::new(
        scaled_i128_to_decimal_at_scale(summary.indicated_surplus_change, scale, indicated_scale)?,
        currency,
    );
    let cumulative_other_comprehensive_income = Money::new(
        scaled_i128_to_normalized_decimal(summary.cumulative_other_comprehensive_income, scale)?,
        currency,
    );
    let cumulative_reclassifications = Money::new(
        scaled_i128_to_normalized_decimal(summary.cumulative_reclassifications, scale)?,
        currency,
    );
    let cumulative_corrections = Money::new(
        scaled_i128_to_normalized_decimal(summary.cumulative_corrections, scale)?,
        currency,
    );
    let bypass_scale = decimal_add_sub_scale(
        actual_equity_change.amount(),
        indicated_surplus_change.amount(),
    );
    let bypass_surplus_discrepancy = Money::new(
        scaled_i128_to_decimal_at_scale(summary.bypass_surplus_discrepancy, scale, bypass_scale)?,
        currency,
    );
    let adj_scale = decimal_add_sub_scale(
        actual_equity_change.amount(),
        cumulative_owner_transactions.amount(),
    );
    let balance_sheet_adjusted_earnings = Money::new(
        scaled_i128_to_decimal_at_scale(summary.balance_sheet_adjusted_earnings, scale, adj_scale)?,
        currency,
    );

    Some(CleanSurplusCheck {
        period_count: summary.period_count,
        beginning_equity,
        ending_equity,
        actual_equity_change,
        cumulative_reported_net_income,
        cumulative_owner_transactions,
        indicated_surplus_change,
        cumulative_other_comprehensive_income,
        cumulative_reclassifications,
        cumulative_corrections,
        bypass_surplus_discrepancy,
        balance_sheet_adjusted_earnings,
    })
}

pub(crate) fn evaluate_clean_surplus_money(
    bridges: &[EquityBridge],
) -> Result<CleanSurplusCheck, InvalidCleanSurplusCheck> {
    let Some(&first) = bridges.first() else {
        return Err(InvalidCleanSurplusCheck::Empty);
    };
    let Some(&last) = bridges.last() else {
        return Err(InvalidCleanSurplusCheck::Empty);
    };

    let period_count = bridges.len();
    let beginning_equity = first.beginning_equity();
    let ending_equity = last.ending_equity();
    let actual_equity_change = ending_equity.checked_sub(beginning_equity)?;
    let cumulative_reported_net_income = Money::checked_sum(
        first.net_income(),
        bridges
            .iter()
            .skip(1)
            .copied()
            .map(EquityBridge::net_income),
    )?;
    let cumulative_owner_transactions = Money::checked_sum(
        first.owner_transactions(),
        bridges
            .iter()
            .skip(1)
            .copied()
            .map(EquityBridge::owner_transactions),
    )?;
    let indicated_surplus_change =
        cumulative_reported_net_income.checked_add(cumulative_owner_transactions)?;
    let cumulative_other_comprehensive_income = Money::checked_sum(
        first.other_comprehensive_income(),
        bridges
            .iter()
            .skip(1)
            .copied()
            .map(EquityBridge::other_comprehensive_income),
    )?;
    let cumulative_reclassifications = Money::checked_sum(
        first.reclassifications(),
        bridges
            .iter()
            .skip(1)
            .copied()
            .map(EquityBridge::reclassifications),
    )?;
    let cumulative_corrections = Money::checked_sum(
        first.corrections(),
        bridges
            .iter()
            .skip(1)
            .copied()
            .map(EquityBridge::corrections),
    )?;
    let bypass_surplus_discrepancy = actual_equity_change.checked_sub(indicated_surplus_change)?;
    let balance_sheet_adjusted_earnings =
        actual_equity_change.checked_sub(cumulative_owner_transactions)?;

    Ok(CleanSurplusCheck {
        period_count,
        beginning_equity,
        ending_equity,
        actual_equity_change,
        cumulative_reported_net_income,
        cumulative_owner_transactions,
        indicated_surplus_change,
        cumulative_other_comprehensive_income,
        cumulative_reclassifications,
        cumulative_corrections,
        bypass_surplus_discrepancy,
        balance_sheet_adjusted_earnings,
    })
}
