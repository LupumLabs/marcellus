use std::cmp::Ordering;
use std::fmt;
use std::mem;

use serde::de::{SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use super::{
    ExcludedObservation, MappedObservation, MetricMapping, MetricSourceMismatch,
    ObservationDisposition,
};
use crate::{
    VendorId, VendorMetricId, VendorMetricSchemaId, VendorStatementKind, VendorStatementObservation,
};

/// Why an entire source-schema metric is excluded from normalization.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(rename_all = "snake_case")]
pub enum MetricExclusionReason {
    NotInCanonicalVocabulary,
    DerivedSourceMetric,
    AmbiguousSourceSemantics,
    UnsupportedValueKind,
    UnsupportedUnit,
    UnsupportedTemporalShape,
    InsufficientEconomicCoordinates,
    AmbiguousCurrency,
}

/// Explicit normalization policy for one source-schema metric.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(
    tag = "kind",
    content = "value",
    rename_all = "snake_case",
    deny_unknown_fields
)]
pub enum MetricDisposition {
    Map(MetricMapping),
    Exclude(MetricExclusionReason),
}

/// The complete source coordinate of one metric disposition.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MetricDispositionKey {
    vendor: VendorId,
    metric_schema: VendorMetricSchemaId,
    statement: VendorStatementKind,
    metric: VendorMetricId,
}

impl MetricDispositionKey {
    #[must_use]
    pub const fn new(
        vendor: VendorId,
        metric_schema: VendorMetricSchemaId,
        statement: VendorStatementKind,
        metric: VendorMetricId,
    ) -> Self {
        Self {
            vendor,
            metric_schema,
            statement,
            metric,
        }
    }

    #[must_use]
    pub const fn vendor(&self) -> &VendorId {
        &self.vendor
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

    fn retained_bytes(&self) -> usize {
        self.vendor.as_str().len() + self.metric_schema.as_str().len() + self.metric.as_str().len()
    }
}

/// One source coordinate and its explicit normalization disposition.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct MetricDispositionEntry {
    key: MetricDispositionKey,
    disposition: MetricDisposition,
}

impl MetricDispositionEntry {
    #[must_use]
    pub const fn new(key: MetricDispositionKey, disposition: MetricDisposition) -> Self {
        Self { key, disposition }
    }

    #[must_use]
    pub const fn key(&self) -> &MetricDispositionKey {
        &self.key
    }

    #[must_use]
    pub const fn disposition(&self) -> &MetricDisposition {
        &self.disposition
    }

    fn retained_bytes(&self) -> usize {
        mem::size_of::<Self>()
            + self.key.retained_bytes()
            + match &self.disposition {
                MetricDisposition::Map(mapping) => mapping.retained_bytes(),
                MetricDisposition::Exclude(_) => 0,
            }
    }
}

/// Canonical bounded metric dispositions for one normalization profile.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(transparent)]
pub struct MetricDispositions {
    entries: Box<[MetricDispositionEntry]>,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for MetricDispositions {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("MetricDispositions")
            .field("entries", &self.entries.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl MetricDispositions {
    pub const MAX_ENTRIES: usize = 65_536;
    pub const MAX_RETAINED_BYTES: usize = 128 * 1_024 * 1_024;

    /// Validate and canonicalize source metric dispositions.
    ///
    /// # Errors
    /// Returns [`InvalidMetricDispositions`] for empty, oversized, or duplicate
    /// source coordinates.
    pub fn try_new(
        entries: impl IntoIterator<Item = MetricDispositionEntry>,
    ) -> Result<Self, InvalidMetricDispositions> {
        Self::try_new_with_limits(entries, Self::MAX_ENTRIES, Self::MAX_RETAINED_BYTES)
    }

    pub(super) fn try_new_with_limits(
        entries: impl IntoIterator<Item = MetricDispositionEntry>,
        maximum_entries: usize,
        maximum_retained_bytes: usize,
    ) -> Result<Self, InvalidMetricDispositions> {
        let entries = entries.into_iter();
        let mut retained_bytes = mem::size_of::<Self>();
        let mut collected = Vec::with_capacity(entries.size_hint().0.min(maximum_entries));
        for entry in entries {
            if collected.len() == maximum_entries {
                return Err(InvalidMetricDispositions::TooManyEntries {
                    maximum: maximum_entries,
                });
            }
            retained_bytes = retained_bytes
                .checked_add(entry.retained_bytes())
                .filter(|bytes| *bytes <= maximum_retained_bytes)
                .ok_or(InvalidMetricDispositions::TooManyBytes {
                    maximum: maximum_retained_bytes,
                })?;
            collected.push(entry);
        }
        if collected.is_empty() {
            return Err(InvalidMetricDispositions::Empty);
        }
        collected.sort_unstable_by(|left, right| left.key.cmp(&right.key));
        if let Some(duplicate) = collected.windows(2).find(|pair| pair[0].key == pair[1].key) {
            return Err(InvalidMetricDispositions::DuplicateKey {
                key: duplicate[0].key.clone(),
            });
        }

        Ok(Self {
            entries: collected.into_boxed_slice(),
            retained_bytes,
        })
    }

    pub fn entries(&self) -> std::slice::Iter<'_, MetricDispositionEntry> {
        self.entries.iter()
    }

    /// Resolve and validate the policy for one exact statement observation.
    ///
    /// # Errors
    /// Returns [`MetricDispositionError`] when the complete source coordinate
    /// is absent or a mapped metric's role disagrees with the profile.
    pub fn disposition_for<'profile, 'observation>(
        &'profile self,
        observation: VendorStatementObservation<'observation>,
    ) -> Result<ObservationDisposition<'profile, 'observation>, MetricDispositionError> {
        let statement = observation.statement();
        let metric_id = observation.observation().metric();
        let Some(metric) = statement
            .metrics()
            .find(|statement_metric| statement_metric.id() == metric_id)
        else {
            return Err(MetricDispositionError::UnknownStatementMetric {
                metric: metric_id.clone(),
            });
        };
        let vendor = statement.source().vendor();
        let metric_schema = statement.metric_schema();
        let statement_kind = statement.kind();
        let search = self.entries.binary_search_by(|entry| {
            compare_key_parts(
                &entry.key,
                vendor,
                metric_schema,
                statement_kind,
                metric.id(),
            )
        });
        let entry = match search {
            Ok(index) => &self.entries[index],
            Err(_) => {
                return Err(MetricDispositionError::Missing {
                    key: MetricDispositionKey::new(
                        vendor.clone(),
                        metric_schema.clone(),
                        statement_kind,
                        metric.id().clone(),
                    ),
                });
            }
        };
        match &entry.disposition {
            MetricDisposition::Map(mapping) => {
                mapping.validate_source(metric).map_err(|mismatch| {
                    MetricDispositionError::SourceMismatch {
                        key: entry.key.clone(),
                        mismatch,
                    }
                })?;
                Ok(ObservationDisposition::Mapped(MappedObservation::new(
                    observation,
                    mapping,
                )))
            }
            MetricDisposition::Exclude(reason) => Ok(ObservationDisposition::Excluded(
                ExcludedObservation::new(observation, reason),
            )),
        }
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

impl<'de> Deserialize<'de> for MetricDispositions {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let entries = BoundedDispositionEntries::deserialize(deserializer)?;
        Self::try_new(entries.0).map_err(serde::de::Error::custom)
    }
}

struct BoundedDispositionEntries(Vec<MetricDispositionEntry>);

impl<'de> Deserialize<'de> for BoundedDispositionEntries {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_seq(BoundedDispositionEntriesVisitor)
    }
}

struct BoundedDispositionEntriesVisitor;

impl<'de> Visitor<'de> for BoundedDispositionEntriesVisitor {
    type Value = BoundedDispositionEntries;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "at most {} metric dispositions retaining at most {} bytes",
            MetricDispositions::MAX_ENTRIES,
            MetricDispositions::MAX_RETAINED_BYTES,
        )
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let mut entries = Vec::with_capacity(
            sequence
                .size_hint()
                .unwrap_or(0)
                .min(MetricDispositions::MAX_ENTRIES),
        );
        let mut retained_bytes = 0usize;
        while let Some(entry) = sequence.next_element::<MetricDispositionEntry>()? {
            if entries.len() == MetricDispositions::MAX_ENTRIES {
                return Err(serde::de::Error::custom(format_args!(
                    "metric disposition sequence exceeds its {}-entry capacity",
                    MetricDispositions::MAX_ENTRIES,
                )));
            }
            retained_bytes = retained_bytes
                .checked_add(entry.retained_bytes())
                .filter(|bytes| *bytes <= MetricDispositions::MAX_RETAINED_BYTES)
                .ok_or_else(|| {
                    serde::de::Error::custom(format_args!(
                        "metric disposition sequence exceeds its {}-byte capacity",
                        MetricDispositions::MAX_RETAINED_BYTES,
                    ))
                })?;
            entries.push(entry);
        }
        Ok(BoundedDispositionEntries(entries))
    }
}

fn compare_key_parts(
    key: &MetricDispositionKey,
    vendor: &VendorId,
    metric_schema: &VendorMetricSchemaId,
    statement: VendorStatementKind,
    metric: &VendorMetricId,
) -> Ordering {
    key.vendor
        .cmp(vendor)
        .then_with(|| key.metric_schema.cmp(metric_schema))
        .then_with(|| key.statement.cmp(&statement))
        .then_with(|| key.metric.cmp(metric))
}

/// Why metric disposition lookup or source certification failed.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum MetricDispositionError {
    #[error("vendor statement does not contain metric {metric:?}")]
    UnknownStatementMetric { metric: VendorMetricId },
    #[error("normalization profile has no disposition for {key:?}")]
    Missing { key: MetricDispositionKey },
    #[error("normalization profile mapping for {key:?} no longer matches its source: {mismatch}")]
    SourceMismatch {
        key: MetricDispositionKey,
        mismatch: MetricSourceMismatch,
    },
}

/// Why entries could not form a bounded canonical disposition registry.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidMetricDispositions {
    #[error("metric dispositions require at least one entry")]
    Empty,
    #[error("metric dispositions exceed their {maximum}-entry capacity")]
    TooManyEntries { maximum: usize },
    #[error("metric dispositions exceed their {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("metric dispositions contain duplicate source coordinate {key:?}")]
    DuplicateKey { key: MetricDispositionKey },
}
