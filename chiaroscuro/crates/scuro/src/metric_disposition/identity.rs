use std::borrow::Cow;

use serde::{Deserialize, Deserializer, Serialize};

/// Opaque identity of one canonical analytical metric.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct AnalyticalMetricId(Box<str>);

impl AnalyticalMetricId {
    /// Maximum retained identity length in bytes.
    pub const MAX_BYTES: usize = 256;

    /// Construct a bounded, non-blank analytical metric identity.
    ///
    /// # Errors
    /// Returns [`InvalidAnalyticalMetricId`] when `value` is blank or oversized.
    pub fn new(value: &str) -> Result<Self, InvalidAnalyticalMetricId> {
        if value.trim().is_empty() {
            return Err(InvalidAnalyticalMetricId::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidAnalyticalMetricId::TooLong {
                length: value.len(),
                maximum: Self::MAX_BYTES,
            });
        }
        Ok(Self(value.into()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl<'de> Deserialize<'de> for AnalyticalMetricId {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why an analytical metric identity could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidAnalyticalMetricId {
    #[error("analytical metric identity must not be blank")]
    Empty,
    #[error("analytical metric identity is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
}

/// Opaque identity of one deterministic period-rate aggregation policy.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize)]
#[serde(transparent)]
pub struct PeriodRatePolicyId(Box<str>);

impl PeriodRatePolicyId {
    /// Maximum retained identity length in bytes.
    pub const MAX_BYTES: usize = 256;

    /// Construct a bounded, non-blank rate-policy identity.
    ///
    /// # Errors
    /// Returns [`InvalidPeriodRatePolicyId`] when `value` is blank or oversized.
    pub fn new(value: &str) -> Result<Self, InvalidPeriodRatePolicyId> {
        if value.trim().is_empty() {
            return Err(InvalidPeriodRatePolicyId::Empty);
        }
        if value.len() > Self::MAX_BYTES {
            return Err(InvalidPeriodRatePolicyId::TooLong {
                length: value.len(),
                maximum: Self::MAX_BYTES,
            });
        }
        Ok(Self(value.into()))
    }

    #[must_use]
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl<'de> Deserialize<'de> for PeriodRatePolicyId {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let value = Cow::<'de, str>::deserialize(deserializer)?;
        Self::new(&value).map_err(serde::de::Error::custom)
    }
}

/// Why a period-rate policy identity could not be represented.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidPeriodRatePolicyId {
    #[error("period-rate policy identity must not be blank")]
    Empty,
    #[error("period-rate policy identity is {length} bytes; maximum is {maximum}")]
    TooLong { length: usize, maximum: usize },
}
