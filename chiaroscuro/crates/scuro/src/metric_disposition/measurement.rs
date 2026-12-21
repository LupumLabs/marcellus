use serde::{Deserialize, Serialize};

use super::PeriodRatePolicyId;
use crate::VendorValueKind;

/// The source economic-time shape required by a metric rule.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MetricTemporalShape {
    Instant,
    Duration,
}

/// How a source sign enters the analytical convention.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum AnalyticalPolarity {
    Preserve,
    Negate,
}

/// A canonical non-monetary unit family.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum NonMonetaryUnitFamily {
    Count,
    Days,
    Multiple,
    Ratio,
    Shares,
}

impl NonMonetaryUnitFamily {
    const fn expected_value_kind(self) -> VendorValueKind {
        match self {
            Self::Count => VendorValueKind::Count,
            Self::Days => VendorValueKind::DurationDays,
            Self::Multiple => VendorValueKind::Multiple,
            Self::Ratio => VendorValueKind::Percentage,
            Self::Shares => VendorValueKind::ShareCount,
        }
    }
}

/// A canonical monetary unit family.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MonetaryUnitFamily {
    Amount,
    PerShare,
    Price,
}

impl MonetaryUnitFamily {
    const fn expected_value_kind(self) -> VendorValueKind {
        match self {
            Self::Amount => VendorValueKind::Amount,
            Self::PerShare => VendorValueKind::PerShare,
            Self::Price => VendorValueKind::Price,
        }
    }
}

/// A canonical unit family independent of source display syntax.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash)]
pub enum CanonicalUnitFamily {
    Monetary(MonetaryUnitFamily),
    NonMonetary(NonMonetaryUnitFamily),
}

/// FX translation coupled to the required source temporal shape.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "temporal_shape", rename_all = "snake_case", deny_unknown_fields)]
pub enum MonetaryTranslation {
    InstantClosing,
    Duration { rate_policy: PeriodRatePolicyId },
}

impl MonetaryTranslation {
    #[must_use]
    pub const fn temporal_shape(&self) -> MetricTemporalShape {
        match self {
            Self::InstantClosing => MetricTemporalShape::Instant,
            Self::Duration { .. } => MetricTemporalShape::Duration,
        }
    }

    #[must_use]
    pub const fn rate_policy(&self) -> Option<&PeriodRatePolicyId> {
        match self {
            Self::InstantClosing => None,
            Self::Duration { rate_policy } => Some(rate_policy),
        }
    }
}

/// Canonical unit and temporal interpretation of one source metric.
///
/// Monetary variants carry their FX basis. Consequently an instant metric
/// cannot name a period-rate policy and a duration metric cannot use a closing
/// rate.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum MetricMeasurement {
    NonMonetary {
        unit: NonMonetaryUnitFamily,
        temporal_shape: MetricTemporalShape,
    },
    Monetary {
        unit: MonetaryUnitFamily,
        translation: MonetaryTranslation,
    },
}

impl MetricMeasurement {
    #[must_use]
    pub const fn unit_family(&self) -> CanonicalUnitFamily {
        match self {
            Self::NonMonetary { unit, .. } => CanonicalUnitFamily::NonMonetary(*unit),
            Self::Monetary { unit, .. } => CanonicalUnitFamily::Monetary(*unit),
        }
    }

    #[must_use]
    pub const fn temporal_shape(&self) -> MetricTemporalShape {
        match self {
            Self::NonMonetary { temporal_shape, .. } => *temporal_shape,
            Self::Monetary { translation, .. } => translation.temporal_shape(),
        }
    }

    #[must_use]
    pub const fn expected_value_kind(&self) -> VendorValueKind {
        match self {
            Self::NonMonetary { unit, .. } => unit.expected_value_kind(),
            Self::Monetary { unit, .. } => unit.expected_value_kind(),
        }
    }

    pub(super) fn retained_bytes(&self) -> usize {
        match self {
            Self::NonMonetary { .. }
            | Self::Monetary {
                translation: MonetaryTranslation::InstantClosing,
                ..
            } => 0,
            Self::Monetary {
                translation: MonetaryTranslation::Duration { rate_policy },
                ..
            } => rate_policy.as_str().len(),
        }
    }
}
