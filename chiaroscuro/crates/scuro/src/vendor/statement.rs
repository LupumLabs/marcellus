use std::collections::{HashMap, HashSet};
use std::fmt;
use std::marker::PhantomData;
use std::mem;

use serde::de::{Error as _, IgnoredAny, SeqAccess, Visitor};
use serde::{Deserialize, Deserializer, Serialize};

use crate::CivilDate;

use super::{
    InvalidVendorText, MAX_TEXT_BYTES, NonEmptyText, VendorDisplayedUnit, VendorMetric,
    VendorMetricId, VendorMetricRole, VendorMetricSchemaId, VendorObservation, VendorPeriod,
    VendorPeriodId, VendorPeriodKind, VendorPeriodicity, VendorSource, VendorStatementKind,
    VendorValueKind, deserialize_statement_title,
};

/// A complete, deterministic vendor statement before cross-vendor normalization.
///
/// This type does not claim XBRL taxonomy or filing provenance. Construction
/// proves closed statement semantics, derived ownership, chronology, unit
/// compatibility, and exactly one observation for every metric-period pair.
#[derive(Clone, PartialEq, Serialize)]
pub struct VendorStatement {
    source: VendorSource,
    metric_schema: VendorMetricSchemaId,
    title: NonEmptyText<MAX_TEXT_BYTES>,
    kind: VendorStatementKind,
    periodicity: VendorPeriodicity,
    metrics: Box<[VendorMetric]>,
    periods: Box<[VendorPeriod]>,
    observations: Box<[VendorObservation]>,
    #[serde(skip)]
    retained_bytes: usize,
}

/// One observation bound to the validated statement that owns it.
///
/// The private pairing prevents source metadata from one statement being
/// combined with an observation from another.
#[derive(Clone, Copy)]
pub struct VendorStatementObservation<'statement> {
    statement: &'statement VendorStatement,
    period: &'statement VendorPeriod,
    observation: &'statement VendorObservation,
}

impl<'statement> VendorStatementObservation<'statement> {
    #[must_use]
    pub const fn statement(self) -> &'statement VendorStatement {
        self.statement
    }

    #[must_use]
    pub const fn observation(self) -> &'statement VendorObservation {
        self.observation
    }

    #[must_use]
    pub const fn period(self) -> &'statement VendorPeriod {
        self.period
    }
}

impl fmt::Debug for VendorStatement {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("VendorStatement")
            .field("source", &self.source)
            .field("metric_schema", &self.metric_schema)
            .field("title", &self.title.as_str())
            .field("kind", &self.kind)
            .field("periodicity", &self.periodicity)
            .field("metrics", &self.metrics.len())
            .field("periods", &self.periods.len())
            .field("observations", &self.observations.len())
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl VendorStatement {
    pub const MAX_METRICS: usize = 1_000;
    pub const MAX_PERIODS: usize = 1_000;
    pub const MAX_OBSERVATIONS: usize = 250_000;
    pub const MAX_RETAINED_BYTES: usize = 64 * 1_024 * 1_024;

    /// Validate and canonicalize a complete vendor statement.
    ///
    /// Observations are stored in metric-major, period-minor order regardless
    /// of input order.
    ///
    /// # Errors
    /// Returns [`InvalidVendorStatement`] for resource, section, ownership,
    /// chronology, coordinate, grid, or unit violations.
    pub fn try_new(
        source: VendorSource,
        metric_schema: VendorMetricSchemaId,
        title: &str,
        periodicity: VendorPeriodicity,
        metrics: impl IntoIterator<Item = VendorMetric>,
        periods: impl IntoIterator<Item = VendorPeriod>,
        observations: impl IntoIterator<Item = VendorObservation>,
    ) -> Result<Self, InvalidVendorStatement> {
        Self::try_new_with_retained_limit(
            source,
            metric_schema,
            title,
            periodicity,
            (metrics, periods, observations),
            Self::MAX_RETAINED_BYTES,
        )
    }

    pub(super) fn try_new_with_retained_limit(
        source: VendorSource,
        metric_schema: VendorMetricSchemaId,
        title: &str,
        periodicity: VendorPeriodicity,
        members: (
            impl IntoIterator<Item = VendorMetric>,
            impl IntoIterator<Item = VendorPeriod>,
            impl IntoIterator<Item = VendorObservation>,
        ),
        maximum_retained_bytes: usize,
    ) -> Result<Self, InvalidVendorStatement> {
        let (metrics, periods, observations) = members;
        let title = NonEmptyText::new("statement title", title)?;
        let mut retained_bytes = initial_retained_bytes(&source, &metric_schema, &title);
        if retained_bytes > maximum_retained_bytes {
            return Err(InvalidVendorStatement::TooManyBytes {
                maximum: maximum_retained_bytes,
            });
        }
        let metrics = collect_bounded(
            metrics,
            Self::MAX_METRICS,
            maximum_retained_bytes,
            &mut retained_bytes,
            |maximum| InvalidVendorStatement::TooManyMetrics { maximum },
        )?;
        if metrics.is_empty() {
            return Err(InvalidVendorStatement::EmptyMetrics);
        }
        let periods = collect_bounded(
            periods,
            Self::MAX_PERIODS,
            maximum_retained_bytes,
            &mut retained_bytes,
            |maximum| InvalidVendorStatement::TooManyPeriods { maximum },
        )?;
        if periods.is_empty() {
            return Err(InvalidVendorStatement::EmptyPeriods);
        }

        let kind = validate_metrics(&metrics)?;
        validate_periods(periodicity, &periods)?;
        let mut observations = collect_bounded(
            observations,
            Self::MAX_OBSERVATIONS,
            maximum_retained_bytes,
            &mut retained_bytes,
            |maximum| InvalidVendorStatement::TooManyObservations { maximum },
        )?;
        validate_and_order_observations(&metrics, &periods, &mut observations)?;

        Ok(Self {
            source,
            metric_schema,
            title,
            kind,
            periodicity,
            metrics: metrics.into_boxed_slice(),
            periods: periods.into_boxed_slice(),
            observations: observations.into_boxed_slice(),
            retained_bytes,
        })
    }

    #[must_use]
    pub const fn source(&self) -> &VendorSource {
        &self.source
    }

    #[must_use]
    pub const fn metric_schema(&self) -> &VendorMetricSchemaId {
        &self.metric_schema
    }

    #[must_use]
    pub fn title(&self) -> &str {
        self.title.as_str()
    }

    #[must_use]
    pub const fn kind(&self) -> VendorStatementKind {
        self.kind
    }

    #[must_use]
    pub const fn periodicity(&self) -> VendorPeriodicity {
        self.periodicity
    }

    pub fn metrics(&self) -> std::slice::Iter<'_, VendorMetric> {
        self.metrics.iter()
    }

    pub fn periods(&self) -> std::slice::Iter<'_, VendorPeriod> {
        self.periods.iter()
    }

    pub fn observations(&self) -> std::slice::Iter<'_, VendorObservation> {
        self.observations.iter()
    }

    /// Iterate observations with their owning statement in grid order.
    ///
    /// This is the normalization boundary for logic that needs both source
    /// metadata and cell contents. Iteration is linear in the grid size.
    #[must_use = "iterators are lazy and do nothing unless consumed"]
    pub fn bound_observations(
        &self,
    ) -> impl ExactSizeIterator<Item = VendorStatementObservation<'_>> + DoubleEndedIterator {
        self.observations
            .iter()
            .enumerate()
            .map(|(index, observation)| VendorStatementObservation {
                statement: self,
                period: &self.periods[index % self.periods.len()],
                observation,
            })
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }
}

impl<'de> Deserialize<'de> for VendorStatement {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        let repr = VendorStatementRepr::deserialize(deserializer)?;
        let statement = Self::try_new(
            repr.source,
            repr.metric_schema,
            repr.title.as_str(),
            repr.periodicity,
            repr.metrics.0,
            repr.periods.0,
            repr.observations.0,
        )
        .map_err(serde::de::Error::custom)?;
        if statement.kind != repr.kind {
            return Err(serde::de::Error::custom(
                "serialized vendor statement kind disagrees with its metric sections",
            ));
        }
        Ok(statement)
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct VendorStatementRepr {
    source: VendorSource,
    metric_schema: VendorMetricSchemaId,
    #[serde(deserialize_with = "deserialize_statement_title")]
    title: NonEmptyText<MAX_TEXT_BYTES>,
    kind: VendorStatementKind,
    periodicity: VendorPeriodicity,
    metrics: BoundedVec<
        VendorMetric,
        { VendorStatement::MAX_METRICS },
        { VendorStatement::MAX_RETAINED_BYTES },
    >,
    periods: BoundedVec<
        VendorPeriod,
        { VendorStatement::MAX_PERIODS },
        { VendorStatement::MAX_RETAINED_BYTES },
    >,
    observations: BoundedVec<
        VendorObservation,
        { VendorStatement::MAX_OBSERVATIONS },
        { VendorStatement::MAX_RETAINED_BYTES },
    >,
}

pub(super) trait RetainedPayload {
    fn retained_payload_bytes(&self) -> usize;
}

impl RetainedPayload for VendorMetric {
    fn retained_payload_bytes(&self) -> usize {
        mem::size_of::<Self>()
            + self.id().as_str().len()
            + self.label().len()
            + self.source_section().len()
            + match self.role() {
                VendorMetricRole::Primary { .. } => 0,
                VendorMetricRole::Derived { owner_metric, .. } => owner_metric.as_str().len(),
            }
    }
}

impl RetainedPayload for VendorPeriod {
    fn retained_payload_bytes(&self) -> usize {
        mem::size_of::<Self>() + self.id().as_str().len()
    }
}

impl RetainedPayload for VendorObservation {
    fn retained_payload_bytes(&self) -> usize {
        mem::size_of::<Self>()
            + self.metric().as_str().len()
            + self.period().as_str().len()
            + self.raw_value().len()
    }
}

pub(super) struct BoundedVec<T, const MAX: usize, const MAX_BYTES: usize>(Vec<T>);

impl<'de, T, const MAX: usize, const MAX_BYTES: usize> Deserialize<'de>
    for BoundedVec<T, MAX, MAX_BYTES>
where
    T: Deserialize<'de> + RetainedPayload,
{
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        deserializer.deserialize_seq(BoundedVecVisitor(PhantomData))
    }
}

struct BoundedVecVisitor<T, const MAX: usize, const MAX_BYTES: usize>(PhantomData<T>);

impl<'de, T, const MAX: usize, const MAX_BYTES: usize> Visitor<'de>
    for BoundedVecVisitor<T, MAX, MAX_BYTES>
where
    T: Deserialize<'de> + RetainedPayload,
{
    type Value = BoundedVec<T, MAX, MAX_BYTES>;

    fn expecting(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            formatter,
            "a sequence with at most {MAX} elements and {MAX_BYTES} retained bytes"
        )
    }

    fn visit_seq<A>(self, mut sequence: A) -> Result<Self::Value, A::Error>
    where
        A: SeqAccess<'de>,
    {
        let size_hint = sequence.size_hint().unwrap_or_default();
        if size_hint > MAX {
            return Err(A::Error::custom(format_args!(
                "sequence exceeds its {MAX}-element capacity"
            )));
        }
        let mut values = Vec::with_capacity(size_hint.min(MAX));
        let mut retained_bytes = 0usize;
        while values.len() < MAX {
            let Some(value) = sequence.next_element::<T>()? else {
                return Ok(BoundedVec(values));
            };
            retained_bytes = retained_bytes
                .checked_add(value.retained_payload_bytes())
                .filter(|bytes| *bytes <= MAX_BYTES)
                .ok_or_else(|| {
                    A::Error::custom(format_args!(
                        "sequence exceeds its {MAX_BYTES}-byte retained payload capacity"
                    ))
                })?;
            values.push(value);
        }
        if sequence.next_element::<IgnoredAny>()?.is_some() {
            return Err(A::Error::custom(format_args!(
                "sequence exceeds its {MAX}-element capacity"
            )));
        }
        Ok(BoundedVec(values))
    }
}

fn collect_bounded<T>(
    values: impl IntoIterator<Item = T>,
    maximum: usize,
    maximum_retained_bytes: usize,
    retained_bytes: &mut usize,
    too_many: impl FnOnce(usize) -> InvalidVendorStatement + Copy,
) -> Result<Vec<T>, InvalidVendorStatement>
where
    T: RetainedPayload,
{
    let values = values.into_iter();
    let mut collected = Vec::with_capacity(values.size_hint().0.min(maximum));
    for value in values {
        if collected.len() == maximum {
            return Err(too_many(maximum));
        }
        *retained_bytes = retained_bytes
            .checked_add(value.retained_payload_bytes())
            .filter(|bytes| *bytes <= maximum_retained_bytes)
            .ok_or(InvalidVendorStatement::TooManyBytes {
                maximum: maximum_retained_bytes,
            })?;
        collected.push(value);
    }
    Ok(collected)
}

fn validate_metrics(
    metrics: &[VendorMetric],
) -> Result<VendorStatementKind, InvalidVendorStatement> {
    let kind = metrics[0].statement_section().statement_kind();
    let mut ids = HashMap::with_capacity(metrics.len());
    for (index, metric) in metrics.iter().enumerate() {
        if metric.statement_section().statement_kind() != kind {
            return Err(InvalidVendorStatement::MixedStatementKinds {
                metric: metric.id().clone(),
            });
        }
        if ids.insert(metric.id().clone(), index).is_some() {
            return Err(InvalidVendorStatement::DuplicateMetric {
                metric: metric.id().clone(),
            });
        }
        if let VendorMetricRole::Derived { owner_metric, .. } = metric.role() {
            let Some(owner_index) = ids.get(owner_metric).copied() else {
                return Err(InvalidVendorStatement::InvalidDerivedOwner {
                    metric: metric.id().clone(),
                });
            };
            let owner = &metrics[owner_index];
            if !matches!(owner.role(), VendorMetricRole::Primary { .. })
                || owner.statement_section() != metric.statement_section()
                || owner.source_section() != metric.source_section()
            {
                return Err(InvalidVendorStatement::InvalidDerivedOwner {
                    metric: metric.id().clone(),
                });
            }
        }
    }
    Ok(kind)
}

fn validate_periods(
    periodicity: VendorPeriodicity,
    periods: &[VendorPeriod],
) -> Result<(), InvalidVendorStatement> {
    let mut ids = HashSet::with_capacity(periods.len());
    let mut previous_end = None;
    let mut saw_ltm = false;
    let mut dated = 0usize;
    for period in periods {
        if !ids.insert(period.id().clone()) {
            return Err(InvalidVendorStatement::DuplicatePeriod {
                period: period.id().clone(),
            });
        }
        match period.kind() {
            VendorPeriodKind::Annual { period_end } if periodicity == VendorPeriodicity::Annual => {
                validate_period_order(&mut previous_end, period_end, period.id())?;
                dated += 1;
            }
            VendorPeriodKind::Quarterly { period_end }
                if periodicity == VendorPeriodicity::Quarterly =>
            {
                validate_period_order(&mut previous_end, period_end, period.id())?;
                dated += 1;
            }
            VendorPeriodKind::Ltm if !saw_ltm => saw_ltm = true,
            VendorPeriodKind::Ltm => return Err(InvalidVendorStatement::DuplicateLtmPeriod),
            VendorPeriodKind::Annual { .. } | VendorPeriodKind::Quarterly { .. } => {
                return Err(InvalidVendorStatement::PeriodicityMismatch {
                    period: period.id().clone(),
                });
            }
        }
        if saw_ltm && !matches!(period.kind(), VendorPeriodKind::Ltm) {
            return Err(InvalidVendorStatement::LtmMustBeLast);
        }
    }
    if dated == 0 {
        return Err(InvalidVendorStatement::NoDatedPeriods);
    }
    Ok(())
}

fn validate_period_order(
    previous_end: &mut Option<CivilDate>,
    period_end: CivilDate,
    period: &VendorPeriodId,
) -> Result<(), InvalidVendorStatement> {
    if previous_end.is_some_and(|previous| previous >= period_end) {
        return Err(InvalidVendorStatement::PeriodsNotChronological {
            period: period.clone(),
        });
    }
    *previous_end = Some(period_end);
    Ok(())
}

fn validate_and_order_observations(
    metrics: &[VendorMetric],
    periods: &[VendorPeriod],
    observations: &mut [VendorObservation],
) -> Result<(), InvalidVendorStatement> {
    let expected = metrics
        .len()
        .checked_mul(periods.len())
        .filter(|count| *count <= VendorStatement::MAX_OBSERVATIONS)
        .ok_or(InvalidVendorStatement::GridTooLarge {
            maximum: VendorStatement::MAX_OBSERVATIONS,
        })?;
    if observations.len() != expected {
        return Err(InvalidVendorStatement::IncompleteGrid {
            expected,
            actual: observations.len(),
        });
    }

    let metric_indices = metrics
        .iter()
        .enumerate()
        .map(|(index, metric)| (metric.id().clone(), index))
        .collect::<HashMap<_, _>>();
    let period_indices = periods
        .iter()
        .enumerate()
        .map(|(index, period)| (period.id().clone(), index))
        .collect::<HashMap<_, _>>();
    let mut coordinates = HashSet::with_capacity(observations.len());
    for observation in observations.iter() {
        let Some(metric_index) = metric_indices.get(observation.metric()).copied() else {
            return Err(InvalidVendorStatement::UnknownObservationMetric {
                metric: observation.metric().clone(),
            });
        };
        let Some(period_index) = period_indices.get(observation.period()).copied() else {
            return Err(InvalidVendorStatement::UnknownObservationPeriod {
                period: observation.period().clone(),
            });
        };
        if !coordinates.insert((metric_index, period_index)) {
            return Err(InvalidVendorStatement::DuplicateObservation {
                metric: observation.metric().clone(),
                period: observation.period().clone(),
            });
        }
        if let Some(value) = observation.numeric_value()
            && !unit_matches(metrics[metric_index].value_kind(), value.unit())
        {
            return Err(InvalidVendorStatement::IncompatibleUnit {
                metric: observation.metric().clone(),
            });
        }
    }

    observations.sort_unstable_by_key(|observation| {
        (
            metric_indices[observation.metric()],
            period_indices[observation.period()],
        )
    });
    Ok(())
}

const fn unit_matches(value_kind: VendorValueKind, unit: VendorDisplayedUnit) -> bool {
    match value_kind {
        VendorValueKind::Percentage => matches!(
            unit,
            VendorDisplayedUnit::Percent | VendorDisplayedUnit::BasisPoints
        ),
        VendorValueKind::Multiple => matches!(unit, VendorDisplayedUnit::Multiple),
        VendorValueKind::Count | VendorValueKind::DurationDays | VendorValueKind::ShareCount => {
            matches!(unit, VendorDisplayedUnit::Number)
        }
        VendorValueKind::Amount | VendorValueKind::PerShare | VendorValueKind::Price => matches!(
            unit,
            VendorDisplayedUnit::Number | VendorDisplayedUnit::Currency { .. }
        ),
    }
}

pub(super) fn initial_retained_bytes(
    source: &VendorSource,
    metric_schema: &VendorMetricSchemaId,
    title: &NonEmptyText<MAX_TEXT_BYTES>,
) -> usize {
    let source_bytes = source.vendor().as_str().len()
        + source.entity().as_str().len()
        + source.dataset().as_str().len()
        + metric_schema.as_str().len();
    mem::size_of::<VendorStatement>() + source_bytes + title.as_str().len()
}

/// Why a vendor statement could not cross the normalized source boundary.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidVendorStatement {
    #[error(transparent)]
    InvalidText(#[from] InvalidVendorText),
    #[error("vendor statement requires at least one metric")]
    EmptyMetrics,
    #[error("vendor statement exceeds its {maximum}-metric capacity")]
    TooManyMetrics { maximum: usize },
    #[error("vendor statement requires at least one period")]
    EmptyPeriods,
    #[error("vendor statement exceeds its {maximum}-period capacity")]
    TooManyPeriods { maximum: usize },
    #[error("vendor statement exceeds its {maximum}-observation capacity")]
    TooManyObservations { maximum: usize },
    #[error("vendor statement grid exceeds its {maximum}-observation capacity")]
    GridTooLarge { maximum: usize },
    #[error("vendor statement exceeds its {maximum}-byte retained payload capacity")]
    TooManyBytes { maximum: usize },
    #[error("vendor statement repeats metric {metric:?}")]
    DuplicateMetric { metric: VendorMetricId },
    #[error("vendor statement metric {metric:?} belongs to another statement family")]
    MixedStatementKinds { metric: VendorMetricId },
    #[error("vendor statement metric {metric:?} has no compatible earlier primary owner")]
    InvalidDerivedOwner { metric: VendorMetricId },
    #[error("vendor statement repeats period {period:?}")]
    DuplicatePeriod { period: VendorPeriodId },
    #[error("vendor statement has more than one LTM period")]
    DuplicateLtmPeriod,
    #[error("vendor statement LTM period must be last")]
    LtmMustBeLast,
    #[error("vendor statement requires at least one dated period")]
    NoDatedPeriods,
    #[error("vendor statement period {period:?} contradicts its periodicity")]
    PeriodicityMismatch { period: VendorPeriodId },
    #[error("vendor statement period {period:?} is not strictly chronological")]
    PeriodsNotChronological { period: VendorPeriodId },
    #[error("vendor statement observation grid has {actual} cells; expected {expected}")]
    IncompleteGrid { expected: usize, actual: usize },
    #[error("vendor observation names unknown metric {metric:?}")]
    UnknownObservationMetric { metric: VendorMetricId },
    #[error("vendor observation names unknown period {period:?}")]
    UnknownObservationPeriod { period: VendorPeriodId },
    #[error("vendor observation repeats coordinate {metric:?}/{period:?}")]
    DuplicateObservation {
        metric: VendorMetricId,
        period: VendorPeriodId,
    },
    #[error("vendor numeric observation unit is incompatible with metric {metric:?}")]
    IncompatibleUnit { metric: VendorMetricId },
}
