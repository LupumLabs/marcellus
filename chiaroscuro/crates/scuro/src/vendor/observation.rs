use serde::{Deserialize, Deserializer, Serialize};

use super::{InvalidVendorText, VendorDecimal, VendorMetricId, VendorPeriodId, VendorRawValue};

/// One metric-period observation with an explicit value state.
#[derive(Debug, Clone, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum VendorObservation {
    Missing {
        metric: VendorMetricId,
        period: VendorPeriodId,
        raw_value: VendorRawValue,
    },
    Numeric {
        metric: VendorMetricId,
        period: VendorPeriodId,
        decimal: VendorDecimal,
    },
    Text {
        metric: VendorMetricId,
        period: VendorPeriodId,
        raw_value: VendorRawValue,
    },
}

impl VendorObservation {
    /// Construct an explicit missing observation.
    ///
    /// # Errors
    /// Returns [`InvalidVendorText`] when `raw_value` is oversized.
    pub fn missing(
        metric: VendorMetricId,
        period: VendorPeriodId,
        raw_value: &str,
    ) -> Result<Self, InvalidVendorText> {
        Ok(Self::Missing {
            metric,
            period,
            raw_value: VendorRawValue::new(raw_value)?,
        })
    }

    /// Construct a numeric observation.
    ///
    #[must_use]
    pub fn numeric(metric: VendorMetricId, period: VendorPeriodId, decimal: VendorDecimal) -> Self {
        Self::Numeric {
            metric,
            period,
            decimal,
        }
    }

    /// Construct a retained non-numeric observation.
    ///
    /// # Errors
    /// Returns [`InvalidVendorText`] when `raw_value` is oversized.
    pub fn text(
        metric: VendorMetricId,
        period: VendorPeriodId,
        raw_value: &str,
    ) -> Result<Self, InvalidVendorText> {
        Ok(Self::Text {
            metric,
            period,
            raw_value: VendorRawValue::new(raw_value)?,
        })
    }

    #[must_use]
    pub const fn metric(&self) -> &VendorMetricId {
        match self {
            Self::Missing { metric, .. }
            | Self::Numeric { metric, .. }
            | Self::Text { metric, .. } => metric,
        }
    }

    #[must_use]
    pub const fn period(&self) -> &VendorPeriodId {
        match self {
            Self::Missing { period, .. }
            | Self::Numeric { period, .. }
            | Self::Text { period, .. } => period,
        }
    }

    #[must_use]
    pub fn raw_value(&self) -> &str {
        match self {
            Self::Missing { raw_value, .. } | Self::Text { raw_value, .. } => raw_value.as_str(),
            Self::Numeric { decimal, .. } => decimal.raw_value(),
        }
    }

    #[must_use]
    pub const fn numeric_value(&self) -> Option<&VendorDecimal> {
        match self {
            Self::Numeric { decimal, .. } => Some(decimal),
            Self::Missing { .. } | Self::Text { .. } => None,
        }
    }
}

impl<'de> Deserialize<'de> for VendorObservation {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = VendorObservationRepr::deserialize(deserializer)?;
        match repr {
            VendorObservationRepr::Missing {
                metric,
                period,
                raw_value,
            } => Ok(Self::Missing {
                metric,
                period,
                raw_value,
            }),
            VendorObservationRepr::Numeric {
                metric,
                period,
                decimal,
            } => Ok(Self::Numeric {
                metric,
                period,
                decimal,
            }),
            VendorObservationRepr::Text {
                metric,
                period,
                raw_value,
            } => Ok(Self::Text {
                metric,
                period,
                raw_value,
            }),
        }
    }
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
enum VendorObservationRepr {
    Missing {
        metric: VendorMetricId,
        period: VendorPeriodId,
        raw_value: VendorRawValue,
    },
    Numeric {
        metric: VendorMetricId,
        period: VendorPeriodId,
        decimal: VendorDecimal,
    },
    Text {
        metric: VendorMetricId,
        period: VendorPeriodId,
        raw_value: VendorRawValue,
    },
}
