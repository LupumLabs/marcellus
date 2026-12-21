use serde::Serialize;

use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// A balance-sheet equation whose assets are derived from liabilities and equity.
///
/// This is a generated-law value, not a claim that a reported statement is
/// complete. Observed statements use the three-valued reconciliation API.
/// Liabilities and equity are algebraic inputs: positive values increase
/// derived assets and negative values reduce them.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct BalanceSheetEquation {
    liabilities: Money,
    equity: Money,
    assets: Money,
}

impl BalanceSheetEquation {
    /// Derive assets exactly as `liabilities + equity`.
    ///
    /// # Errors
    /// Returns [`MoneyError`] when the inputs use different currencies or the
    /// exact total is not representable.
    pub fn try_new(liabilities: Money, equity: Money) -> Result<Self, MoneyError> {
        let assets = Money::checked_sum(liabilities, [equity])?;
        Ok(Self {
            liabilities,
            equity,
            assets,
        })
    }

    #[must_use]
    pub const fn liabilities(self) -> Money {
        self.liabilities
    }

    #[must_use]
    pub const fn equity(self) -> Money {
        self.equity
    }

    #[must_use]
    pub const fn assets(self) -> Money {
        self.assets
    }
}

/// A cash reconciliation whose ending balance is derived from typed movements.
///
/// Positive movements increase cash and negative movements reduce it. In
/// particular, investing or financing outflows are negative rather than being
/// paired with a separate direction flag.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct CashBridge {
    beginning_cash: NonNegativeMoney,
    operating: Money,
    investing: Money,
    financing: Money,
    translation: Money,
    other: Money,
    ending_cash: NonNegativeMoney,
}

impl CashBridge {
    /// Derive ending cash from beginning cash and the five movement classes.
    ///
    /// # Errors
    /// Returns [`InvalidCashBridge::Arithmetic`] when currencies differ or the
    /// exact result is not representable. Returns
    /// [`InvalidCashBridge::NegativeEndingCash`] when the derived cash stock is
    /// negative.
    pub fn try_new(
        beginning_cash: NonNegativeMoney,
        operating: Money,
        investing: Money,
        financing: Money,
        translation: Money,
        other: Money,
    ) -> Result<Self, InvalidCashBridge> {
        let ending_cash = Money::checked_sum(
            beginning_cash.money(),
            [operating, investing, financing, translation, other],
        )?;
        let ending_cash = NonNegativeMoney::try_from(ending_cash).map_err(|_| {
            InvalidCashBridge::NegativeEndingCash {
                currency: beginning_cash.currency(),
            }
        })?;
        Ok(Self {
            beginning_cash,
            operating,
            investing,
            financing,
            translation,
            other,
            ending_cash,
        })
    }

    #[must_use]
    pub const fn beginning_cash(self) -> NonNegativeMoney {
        self.beginning_cash
    }

    #[must_use]
    pub const fn operating(self) -> Money {
        self.operating
    }

    #[must_use]
    pub const fn investing(self) -> Money {
        self.investing
    }

    #[must_use]
    pub const fn financing(self) -> Money {
        self.financing
    }

    #[must_use]
    pub const fn translation(self) -> Money {
        self.translation
    }

    #[must_use]
    pub const fn other(self) -> Money {
        self.other
    }

    #[must_use]
    pub const fn ending_cash(self) -> NonNegativeMoney {
        self.ending_cash
    }
}

/// Why free cash-bridge variables could not produce an admissible bridge.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidCashBridge {
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
    #[error("ending cash cannot be negative in {currency}")]
    NegativeEndingCash { currency: Currency },
}

/// An equity reconciliation whose ending balance is derived from typed movements.
///
/// Positive movements increase equity and negative movements reduce it. Owner
/// transactions therefore represent issuance as positive and repurchases or
/// distributions as negative.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
pub struct EquityBridge {
    beginning_equity: Money,
    net_income: Money,
    other_comprehensive_income: Money,
    owner_transactions: Money,
    reclassifications: Money,
    corrections: Money,
    ending_equity: Money,
}

impl EquityBridge {
    /// Derive ending equity from beginning equity and the five movement classes.
    ///
    /// # Errors
    /// Returns [`MoneyError`] when currencies differ or the exact result is not
    /// representable.
    pub fn try_new(
        beginning_equity: Money,
        net_income: Money,
        other_comprehensive_income: Money,
        owner_transactions: Money,
        reclassifications: Money,
        corrections: Money,
    ) -> Result<Self, MoneyError> {
        let ending_equity = Money::checked_sum(
            beginning_equity,
            [
                net_income,
                other_comprehensive_income,
                owner_transactions,
                reclassifications,
                corrections,
            ],
        )?;
        Ok(Self {
            beginning_equity,
            net_income,
            other_comprehensive_income,
            owner_transactions,
            reclassifications,
            corrections,
            ending_equity,
        })
    }

    #[must_use]
    pub const fn beginning_equity(self) -> Money {
        self.beginning_equity
    }

    #[must_use]
    pub const fn net_income(self) -> Money {
        self.net_income
    }

    #[must_use]
    pub const fn other_comprehensive_income(self) -> Money {
        self.other_comprehensive_income
    }

    #[must_use]
    pub const fn owner_transactions(self) -> Money {
        self.owner_transactions
    }

    #[must_use]
    pub const fn reclassifications(self) -> Money {
        self.reclassifications
    }

    #[must_use]
    pub const fn corrections(self) -> Money {
        self.corrections
    }

    #[must_use]
    pub const fn ending_equity(self) -> Money {
        self.ending_equity
    }
}
