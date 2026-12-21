use std::cmp::Ordering;
use std::mem;

use serde::{Deserialize, Serialize};

use crate::{
    MappedMonetaryObservation, VendorCurrencyMarker, VendorDatasetId, VendorDisplayedUnit,
    VendorEntityKey, VendorId, VendorMetricId, VendorMetricSchemaId, VendorPeriodId,
    VendorStatementKind, VendorStatementObservation,
};

/// The complete policy key for one source observation's currency resolution.
///
/// Serialized coordinates identify profile entries. They do not prove that a
/// matching observation exists. Resolution derives its lookup coordinate from
/// a validated [`VendorStatementObservation`] at the application boundary.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct CurrencyResolutionCoordinate {
    vendor: VendorId,
    entity: VendorEntityKey,
    dataset: VendorDatasetId,
    metric_schema: VendorMetricSchemaId,
    statement: VendorStatementKind,
    metric: VendorMetricId,
    period: VendorPeriodId,
    marker: VendorCurrencyMarker,
}

impl CurrencyResolutionCoordinate {
    /// Derive the exact policy key of one currency-valued statement observation.
    ///
    /// The marker comes from the validated decimal. Display text and caller
    /// input cannot substitute a different marker. Source observation time is
    /// deliberately omitted because it is not resolution identity.
    ///
    /// # Errors
    /// Returns [`CurrencyResolutionCoordinateError`] when the observation is
    /// not a currency-valued number.
    pub fn for_observation(
        member: VendorStatementObservation<'_>,
    ) -> Result<Self, CurrencyResolutionCoordinateError> {
        CurrencyResolutionCoordinateRef::for_observation(member).map(Self::from_ref)
    }

    pub(super) fn from_ref(value: CurrencyResolutionCoordinateRef<'_>) -> Self {
        Self {
            vendor: value.vendor.clone(),
            entity: value.entity.clone(),
            dataset: value.dataset.clone(),
            metric_schema: value.metric_schema.clone(),
            statement: value.statement,
            metric: value.metric.clone(),
            period: value.period.clone(),
            marker: value.marker,
        }
    }

    pub(super) fn cmp_ref(&self, other: CurrencyResolutionCoordinateRef<'_>) -> Ordering {
        (
            &self.vendor,
            &self.entity,
            &self.dataset,
            &self.metric_schema,
            self.statement,
            &self.metric,
            &self.period,
            self.marker,
        )
            .cmp(&(
                other.vendor,
                other.entity,
                other.dataset,
                other.metric_schema,
                other.statement,
                other.metric,
                other.period,
                other.marker,
            ))
    }

    #[must_use]
    pub const fn vendor(&self) -> &VendorId {
        &self.vendor
    }

    #[must_use]
    pub const fn entity(&self) -> &VendorEntityKey {
        &self.entity
    }

    #[must_use]
    pub const fn dataset(&self) -> &VendorDatasetId {
        &self.dataset
    }

    #[must_use]
    pub const fn metric_schema(&self) -> &VendorMetricSchemaId {
        &self.metric_schema
    }

    #[must_use]
    pub const fn statement(&self) -> VendorStatementKind {
        self.statement
    }

    #[must_use]
    pub const fn metric(&self) -> &VendorMetricId {
        &self.metric
    }

    #[must_use]
    pub const fn period(&self) -> &VendorPeriodId {
        &self.period
    }

    #[must_use]
    pub const fn marker(&self) -> VendorCurrencyMarker {
        self.marker
    }

    pub(crate) fn retained_bytes(&self) -> usize {
        mem::size_of::<Self>()
            + self.vendor.as_str().len()
            + self.entity.as_str().len()
            + self.dataset.as_str().len()
            + self.metric_schema.as_str().len()
            + self.metric.as_str().len()
            + self.period.as_str().len()
    }
}

#[derive(Clone, Copy)]
pub(super) struct CurrencyResolutionCoordinateRef<'observation> {
    vendor: &'observation VendorId,
    entity: &'observation VendorEntityKey,
    dataset: &'observation VendorDatasetId,
    metric_schema: &'observation VendorMetricSchemaId,
    statement: VendorStatementKind,
    metric: &'observation VendorMetricId,
    period: &'observation VendorPeriodId,
    marker: VendorCurrencyMarker,
}

impl<'observation> CurrencyResolutionCoordinateRef<'observation> {
    fn for_observation(
        member: VendorStatementObservation<'observation>,
    ) -> Result<Self, CurrencyResolutionCoordinateError> {
        let statement = member.statement();
        let observation = member.observation();
        let metric = observation.metric();
        let period = observation.period();
        let decimal = observation.numeric_value().ok_or_else(|| {
            CurrencyResolutionCoordinateError::NonNumeric {
                metric: metric.clone(),
                period: period.clone(),
            }
        })?;
        let unit = decimal.unit();
        let VendorDisplayedUnit::Currency { marker, .. } = unit else {
            return Err(CurrencyResolutionCoordinateError::NonCurrencyUnit {
                metric: metric.clone(),
                period: period.clone(),
                unit,
            });
        };

        Ok(Self {
            vendor: statement.source().vendor(),
            entity: statement.source().entity(),
            dataset: statement.source().dataset(),
            metric_schema: statement.metric_schema(),
            statement: statement.kind(),
            metric,
            period,
            marker,
        })
    }

    pub(super) fn for_mapped<'profile>(
        mapped: MappedMonetaryObservation<'profile, 'observation>,
    ) -> Self {
        let member = mapped.observation();
        let statement = member.statement();
        let observation = member.observation();
        Self {
            vendor: statement.source().vendor(),
            entity: statement.source().entity(),
            dataset: statement.source().dataset(),
            metric_schema: statement.metric_schema(),
            statement: statement.kind(),
            metric: observation.metric(),
            period: observation.period(),
            marker: mapped.currency_marker(),
        }
    }
}

/// Why a statement observation could not identify currency-resolution policy.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum CurrencyResolutionCoordinateError {
    #[error("vendor observation at metric {metric:?}, period {period:?} is not numeric")]
    NonNumeric {
        metric: VendorMetricId,
        period: VendorPeriodId,
    },
    #[error(
        "vendor observation at metric {metric:?}, period {period:?} has non-currency unit {unit:?}"
    )]
    NonCurrencyUnit {
        metric: VendorMetricId,
        period: VendorPeriodId,
        unit: VendorDisplayedUnit,
    },
}
