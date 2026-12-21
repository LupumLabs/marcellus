use std::borrow::Cow;

use rust_decimal::Decimal;
use serde::{Deserialize, Deserializer, Serialize};

/// Positive exact target-per-source exchange rate.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct FxRate(#[serde(with = "rust_decimal::serde::str")] Decimal);

impl FxRate {
    pub const MAX_TEXT_BYTES: usize = 64;

    /// Construct a positive exact exchange rate.
    ///
    /// # Errors
    /// Returns [`InvalidFxRate`] when `value` is zero or negative.
    pub fn new(value: Decimal) -> Result<Self, InvalidFxRate> {
        if value <= Decimal::ZERO {
            return Err(InvalidFxRate::NonPositive { value });
        }
        Ok(Self(value))
    }

    #[must_use]
    pub const fn value(self) -> Decimal {
        self.0
    }
}

impl<'de> Deserialize<'de> for FxRate {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let text = Cow::<'de, str>::deserialize(deserializer)?;
        if text.len() > Self::MAX_TEXT_BYTES {
            return Err(serde::de::Error::custom(format_args!(
                "FX rate text is {} bytes; maximum is {}",
                text.len(),
                Self::MAX_TEXT_BYTES,
            )));
        }
        let value = Decimal::from_str_exact(text.as_ref()).map_err(|_| {
            serde::de::Error::custom(
                "FX rate must be an exact base-10 decimal representable without rounding",
            )
        })?;
        Self::new(value).map_err(serde::de::Error::custom)
    }
}

/// Why an FX rate could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFxRate {
    #[error("FX rate must be positive, got {value}")]
    NonPositive { value: Decimal },
}
