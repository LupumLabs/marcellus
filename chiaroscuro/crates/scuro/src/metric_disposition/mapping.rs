use std::fmt;

use serde::{Deserialize, Deserializer, Serialize};

use crate::{
    VendorCurrencyMarker, VendorCurrencyScale, VendorDecimal, VendorDisplayedUnit, VendorMetric,
    VendorMetricId, VendorMetricRole, VendorStatementObservation, VendorValueKind,
};

use super::{
    AnalyticalMetricId, AnalyticalPolarity, CanonicalUnitFamily, MetricExclusionReason,
    MetricMeasurement, MonetaryTranslation,
};

/// A complete mapping from one source metric to an analytical metric.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct MetricMapping {
    analytical_metric: AnalyticalMetricId,
    expected_role: VendorMetricRole,
    measurement: MetricMeasurement,
    polarity: AnalyticalPolarity,
}

impl MetricMapping {
    /// Construct a mapping whose source role and canonical unit agree.
    ///
    /// `expected_role` retains derived ownership when a profile intentionally
    /// maps a derived row. This prevents a derived source metric from silently
    /// standing in for a primary observation.
    ///
    /// # Errors
    /// Returns [`InvalidMetricMapping`] when the role's value kind and
    /// canonical unit family disagree.
    pub fn try_new(
        analytical_metric: AnalyticalMetricId,
        expected_role: VendorMetricRole,
        measurement: MetricMeasurement,
        polarity: AnalyticalPolarity,
    ) -> Result<Self, InvalidMetricMapping> {
        let expected_value_kind = expected_role.value_kind();
        if expected_value_kind != measurement.expected_value_kind() {
            return Err(InvalidMetricMapping::ValueKindMismatch {
                expected: expected_value_kind,
                unit: measurement.unit_family(),
            });
        }
        Ok(Self {
            analytical_metric,
            expected_role,
            measurement,
            polarity,
        })
    }

    #[must_use]
    pub const fn analytical_metric(&self) -> &AnalyticalMetricId {
        &self.analytical_metric
    }

    #[must_use]
    pub const fn expected_role(&self) -> &VendorMetricRole {
        &self.expected_role
    }

    #[must_use]
    pub const fn expected_value_kind(&self) -> VendorValueKind {
        self.expected_role.value_kind()
    }

    #[must_use]
    pub const fn measurement(&self) -> &MetricMeasurement {
        &self.measurement
    }

    #[must_use]
    pub const fn polarity(&self) -> AnalyticalPolarity {
        self.polarity
    }

    /// Check that a source metric still has the role certified by the profile.
    ///
    /// # Errors
    /// Returns [`MetricSourceMismatch`] when source schema metadata disagrees.
    pub fn validate_source(&self, metric: &VendorMetric) -> Result<(), MetricSourceMismatch> {
        if metric.role() != &self.expected_role {
            return Err(MetricSourceMismatch {
                expected: self.expected_role.clone(),
                actual: metric.role().clone(),
            });
        }
        Ok(())
    }

    pub(crate) fn retained_bytes(&self) -> usize {
        self.analytical_metric.as_str().len()
            + match &self.expected_role {
                VendorMetricRole::Primary { .. } => 0,
                VendorMetricRole::Derived { owner_metric, .. } => owner_metric.as_str().len(),
            }
            + self.measurement.retained_bytes()
    }
}

impl<'de> Deserialize<'de> for MetricMapping {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = MetricMappingRepr::deserialize(deserializer)?;
        Self::try_new(
            repr.analytical_metric,
            repr.expected_role,
            repr.measurement,
            repr.polarity,
        )
        .map_err(serde::de::Error::custom)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MetricMappingRepr {
    analytical_metric: AnalyticalMetricId,
    expected_role: VendorMetricRole,
    measurement: MetricMeasurement,
    polarity: AnalyticalPolarity,
}

/// Why a source expectation and canonical measurement could not form a map.
#[derive(Debug, Clone, Copy, PartialEq, Eq, thiserror::Error)]
pub enum InvalidMetricMapping {
    #[error("expected source value kind {expected:?} is incompatible with unit family {unit:?}")]
    ValueKindMismatch {
        expected: VendorValueKind,
        unit: CanonicalUnitFamily,
    },
}

/// A source metric disagreed with the role certified by its mapping.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
#[error("source metric role {actual:?} disagrees with expected role {expected:?}")]
pub struct MetricSourceMismatch {
    expected: VendorMetricRole,
    actual: VendorMetricRole,
}

impl MetricSourceMismatch {
    #[must_use]
    pub const fn expected(&self) -> &VendorMetricRole {
        &self.expected
    }

    #[must_use]
    pub const fn actual(&self) -> &VendorMetricRole {
        &self.actual
    }
}

/// Selected disposition bound to the exact source observation it governs.
#[derive(Clone, Copy)]
pub enum ObservationDisposition<'profile, 'observation> {
    Mapped(MappedObservation<'profile, 'observation>),
    Excluded(ExcludedObservation<'profile, 'observation>),
}

impl fmt::Debug for ObservationDisposition<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Mapped(mapped) => formatter.debug_tuple("Mapped").field(mapped).finish(),
            Self::Excluded(excluded) => formatter.debug_tuple("Excluded").field(excluded).finish(),
        }
    }
}

/// One source observation bound to its validated canonical mapping.
#[derive(Clone, Copy)]
pub struct MappedObservation<'profile, 'observation> {
    observation: VendorStatementObservation<'observation>,
    mapping: &'profile MetricMapping,
}

impl fmt::Debug for MappedObservation<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("MappedObservation")
            .field("analytical_metric", &self.mapping.analytical_metric())
            .field("source_metric", &self.observation.observation().metric())
            .finish_non_exhaustive()
    }
}

impl<'profile, 'observation> MappedObservation<'profile, 'observation> {
    pub(super) const fn new(
        observation: VendorStatementObservation<'observation>,
        mapping: &'profile MetricMapping,
    ) -> Self {
        Self {
            observation,
            mapping,
        }
    }

    #[must_use]
    pub const fn observation(self) -> VendorStatementObservation<'observation> {
        self.observation
    }

    #[must_use]
    pub const fn mapping(self) -> &'profile MetricMapping {
        self.mapping
    }

    /// Require a monetary mapping over a currency-valued numeric observation.
    ///
    /// # Errors
    /// Returns [`MappedMonetaryObservationError`] when the mapping is
    /// non-monetary or the source cell is not a currency-valued decimal.
    pub fn into_monetary(
        self,
    ) -> Result<MappedMonetaryObservation<'profile, 'observation>, MappedMonetaryObservationError>
    {
        let MetricMeasurement::Monetary { translation, .. } = self.mapping.measurement() else {
            return Err(MappedMonetaryObservationError::NonMonetaryMapping {
                analytical_metric: self.mapping.analytical_metric().clone(),
            });
        };
        let source = self.observation.observation();
        let decimal =
            source
                .numeric_value()
                .ok_or_else(|| MappedMonetaryObservationError::NonNumeric {
                    metric: source.metric().clone(),
                })?;
        let VendorDisplayedUnit::Currency { marker, scale } = decimal.unit() else {
            return Err(MappedMonetaryObservationError::NonCurrencyUnit {
                metric: source.metric().clone(),
                unit: decimal.unit(),
            });
        };
        Ok(MappedMonetaryObservation {
            observation: self.observation,
            mapping: self.mapping,
            translation,
            decimal,
            currency_marker: marker,
            display_scale: scale,
        })
    }
}

/// One mapped monetary observation with source and policy evidence coupled.
#[derive(Clone, Copy)]
pub struct MappedMonetaryObservation<'profile, 'observation> {
    observation: VendorStatementObservation<'observation>,
    mapping: &'profile MetricMapping,
    translation: &'profile MonetaryTranslation,
    decimal: &'observation VendorDecimal,
    currency_marker: VendorCurrencyMarker,
    display_scale: VendorCurrencyScale,
}

impl fmt::Debug for MappedMonetaryObservation<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("MappedMonetaryObservation")
            .field("analytical_metric", &self.mapping.analytical_metric())
            .field("source_metric", &self.observation.observation().metric())
            .field("currency_marker", &self.currency_marker)
            .field("display_scale", &self.display_scale)
            .finish_non_exhaustive()
    }
}

impl<'profile, 'observation> MappedMonetaryObservation<'profile, 'observation> {
    #[must_use]
    pub const fn observation(self) -> VendorStatementObservation<'observation> {
        self.observation
    }

    #[must_use]
    pub const fn mapping(self) -> &'profile MetricMapping {
        self.mapping
    }

    #[must_use]
    pub const fn translation(self) -> &'profile MonetaryTranslation {
        self.translation
    }

    #[must_use]
    pub const fn decimal(self) -> &'observation VendorDecimal {
        self.decimal
    }

    #[must_use]
    pub const fn currency_marker(self) -> VendorCurrencyMarker {
        self.currency_marker
    }

    #[must_use]
    pub const fn display_scale(self) -> VendorCurrencyScale {
        self.display_scale
    }
}

/// One source observation explicitly excluded by profile policy.
#[derive(Clone, Copy)]
pub struct ExcludedObservation<'profile, 'observation> {
    observation: VendorStatementObservation<'observation>,
    reason: &'profile MetricExclusionReason,
}

impl fmt::Debug for ExcludedObservation<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("ExcludedObservation")
            .field("source_metric", &self.observation.observation().metric())
            .field("reason", &self.reason)
            .finish()
    }
}

impl<'profile, 'observation> ExcludedObservation<'profile, 'observation> {
    pub(super) const fn new(
        observation: VendorStatementObservation<'observation>,
        reason: &'profile MetricExclusionReason,
    ) -> Self {
        Self {
            observation,
            reason,
        }
    }

    #[must_use]
    pub const fn observation(self) -> VendorStatementObservation<'observation> {
        self.observation
    }

    #[must_use]
    pub const fn reason(self) -> &'profile MetricExclusionReason {
        self.reason
    }
}

/// Why a mapped source observation could not enter the monetary path.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum MappedMonetaryObservationError {
    #[error("mapping for {analytical_metric:?} is non-monetary")]
    NonMonetaryMapping {
        analytical_metric: AnalyticalMetricId,
    },
    #[error("mapped source metric {metric:?} is not numeric")]
    NonNumeric { metric: VendorMetricId },
    #[error("mapped source metric {metric:?} has non-currency unit {unit:?}")]
    NonCurrencyUnit {
        metric: VendorMetricId,
        unit: VendorDisplayedUnit,
    },
}
