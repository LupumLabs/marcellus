use std::cmp::Ordering;
use std::mem;

use serde::{Deserialize, Serialize};

use crate::{
    VendorDatasetId, VendorEntityKey, VendorId, VendorMetricId, VendorMetricSchemaId,
    VendorPeriodId, VendorStatementKind, VendorStatementObservation,
};

/// Complete profile key for one source observation's economic time.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EconomicTimeCoordinate {
    vendor: VendorId,
    entity: VendorEntityKey,
    dataset: VendorDatasetId,
    metric_schema: VendorMetricSchemaId,
    statement: VendorStatementKind,
    metric: VendorMetricId,
    period: VendorPeriodId,
}

impl EconomicTimeCoordinate {
    #[must_use]
    pub fn for_observation(observation: VendorStatementObservation<'_>) -> Self {
        Self::from_ref(EconomicTimeCoordinateRef::for_observation(observation))
    }

    pub(super) fn from_ref(value: EconomicTimeCoordinateRef<'_>) -> Self {
        Self {
            vendor: value.vendor.clone(),
            entity: value.entity.clone(),
            dataset: value.dataset.clone(),
            metric_schema: value.metric_schema.clone(),
            statement: value.statement,
            metric: value.metric.clone(),
            period: value.period.clone(),
        }
    }

    pub(super) fn cmp_ref(&self, other: EconomicTimeCoordinateRef<'_>) -> Ordering {
        (
            &self.vendor,
            &self.entity,
            &self.dataset,
            &self.metric_schema,
            self.statement,
            &self.metric,
            &self.period,
        )
            .cmp(&(
                other.vendor,
                other.entity,
                other.dataset,
                other.metric_schema,
                other.statement,
                other.metric,
                other.period,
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
pub(super) struct EconomicTimeCoordinateRef<'observation> {
    vendor: &'observation VendorId,
    entity: &'observation VendorEntityKey,
    dataset: &'observation VendorDatasetId,
    metric_schema: &'observation VendorMetricSchemaId,
    statement: VendorStatementKind,
    metric: &'observation VendorMetricId,
    period: &'observation VendorPeriodId,
}

impl<'observation> EconomicTimeCoordinateRef<'observation> {
    pub(super) fn for_observation(observation: VendorStatementObservation<'observation>) -> Self {
        let statement = observation.statement();
        let value = observation.observation();
        Self {
            vendor: statement.source().vendor(),
            entity: statement.source().entity(),
            dataset: statement.source().dataset(),
            metric_schema: statement.metric_schema(),
            statement: statement.kind(),
            metric: value.metric(),
            period: value.period(),
        }
    }
}
