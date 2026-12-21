use std::fmt;
use std::marker::PhantomData;

use serde::Serialize;

use crate::{Currency, Money, MoneyError, NonNegativeMoney};

/// A non-negative monetary stock tagged with its economic series.
///
/// The marker `K` is compile-time identity only and is not serialized. Callers
/// should use one uninhabited marker type per stock series.
#[derive(Serialize)]
#[serde(transparent, bound(serialize = ""))]
pub struct NonNegativeMonetaryStock<K> {
    value: NonNegativeMoney,
    #[serde(skip)]
    kind: PhantomData<fn(K) -> K>,
}

impl<K> NonNegativeMonetaryStock<K> {
    #[must_use]
    pub const fn new(value: NonNegativeMoney) -> Self {
        Self {
            value,
            kind: PhantomData,
        }
    }

    #[must_use]
    pub const fn value(self) -> NonNegativeMoney {
        self.value
    }
}

impl<K> Copy for NonNegativeMonetaryStock<K> {}

impl<K> Clone for NonNegativeMonetaryStock<K> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K> PartialEq for NonNegativeMonetaryStock<K> {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl<K> Eq for NonNegativeMonetaryStock<K> {}

impl<K> fmt::Debug for NonNegativeMonetaryStock<K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("NonNegativeMonetaryStock")
            .field(&self.value)
            .finish()
    }
}

/// A signed net movement tagged with the monetary stock it changes.
#[derive(Serialize)]
#[serde(transparent, bound(serialize = ""))]
pub struct NetMonetaryStockMovement<K> {
    value: Money,
    #[serde(skip)]
    kind: PhantomData<fn(K) -> K>,
}

impl<K> NetMonetaryStockMovement<K> {
    #[must_use]
    pub const fn new(value: Money) -> Self {
        Self {
            value,
            kind: PhantomData,
        }
    }

    #[must_use]
    pub const fn value(self) -> Money {
        self.value
    }
}

impl<K> Copy for NetMonetaryStockMovement<K> {}

impl<K> Clone for NetMonetaryStockMovement<K> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K> PartialEq for NetMonetaryStockMovement<K> {
    fn eq(&self, other: &Self) -> bool {
        self.value == other.value
    }
}

impl<K> Eq for NetMonetaryStockMovement<K> {}

impl<K> fmt::Debug for NetMonetaryStockMovement<K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("NetMonetaryStockMovement")
            .field(&self.value)
            .finish()
    }
}

/// A monetary stock roll-forward whose ending stock is derived exactly.
///
/// The shared marker `K` prevents a movement for one stock series from being
/// applied to another. This aggregate models one already classified net
/// movement; laws with distinct movement classes use dedicated payloads.
///
/// ```compile_fail
/// use scuro::{
///     Currency, Money, MonetaryStockRollForward, NetMonetaryStockMovement,
///     NonNegativeMonetaryStock, NonNegativeMoney,
/// };
/// use scuro::Decimal;
///
/// enum Inventory {}
/// enum Receivables {}
///
/// let opening = NonNegativeMonetaryStock::<Inventory>::new(
///     NonNegativeMoney::try_from(Money::new(Decimal::ONE, Currency::USD)).unwrap(),
/// );
/// let movement = NetMonetaryStockMovement::<Receivables>::new(Money::zero(Currency::USD));
/// let _ = MonetaryStockRollForward::try_new(opening, movement);
/// ```
#[derive(Serialize)]
#[serde(bound(serialize = ""))]
pub struct MonetaryStockRollForward<K> {
    beginning: NonNegativeMonetaryStock<K>,
    net_movement: NetMonetaryStockMovement<K>,
    ending: NonNegativeMonetaryStock<K>,
}

impl<K> MonetaryStockRollForward<K> {
    /// Derive the ending stock as `beginning + net_movement`.
    ///
    /// # Errors
    /// Returns [`InvalidMonetaryStockRollForward::Arithmetic`] when currencies
    /// differ or the exact ending value is not representable. Returns
    /// [`InvalidMonetaryStockRollForward::NegativeEndingStock`] when the
    /// movement would cross the stock's zero floor.
    pub fn try_new(
        beginning: NonNegativeMonetaryStock<K>,
        net_movement: NetMonetaryStockMovement<K>,
    ) -> Result<Self, InvalidMonetaryStockRollForward> {
        let ending = beginning
            .value()
            .money()
            .checked_add(net_movement.value())?;
        let ending = NonNegativeMoney::try_from(ending).map_err(|_| {
            InvalidMonetaryStockRollForward::NegativeEndingStock {
                currency: beginning.value().currency(),
            }
        })?;
        Ok(Self {
            beginning,
            net_movement,
            ending: NonNegativeMonetaryStock::new(ending),
        })
    }

    #[must_use]
    pub const fn beginning(&self) -> NonNegativeMonetaryStock<K> {
        self.beginning
    }

    #[must_use]
    pub const fn net_movement(&self) -> NetMonetaryStockMovement<K> {
        self.net_movement
    }

    #[must_use]
    pub const fn ending(&self) -> NonNegativeMonetaryStock<K> {
        self.ending
    }
}

impl<K> Clone for MonetaryStockRollForward<K> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<K> Copy for MonetaryStockRollForward<K> {}

impl<K> PartialEq for MonetaryStockRollForward<K> {
    fn eq(&self, other: &Self) -> bool {
        self.beginning == other.beginning
            && self.net_movement == other.net_movement
            && self.ending == other.ending
    }
}

impl<K> Eq for MonetaryStockRollForward<K> {}

impl<K> fmt::Debug for MonetaryStockRollForward<K> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("MonetaryStockRollForward")
            .field("beginning", &self.beginning)
            .field("net_movement", &self.net_movement)
            .field("ending", &self.ending)
            .finish()
    }
}

/// Why a nominal monetary stock could not be rolled forward.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidMonetaryStockRollForward {
    #[error(transparent)]
    Arithmetic(#[from] MoneyError),
    #[error("ending stock cannot be negative in {currency}")]
    NegativeEndingStock { currency: Currency },
}
