use std::cmp::Ordering;
use std::fmt;
use std::mem;

use serde::Serialize;

use crate::{
    Basis, ConceptId, DimensionValue, FactOccurrenceId, FactPeriod, FactTime, FactTimeBasis,
    FilingFactId, ReportedDimensions, ReportedEntityId, SourceSpan, UnitExpr, ValidatedRecord,
};

use super::{FactKnowledgeTimes, ReportedFactValue};

/// The context-independent aspects common to one reported fact occurrence.
///
/// The filing package supplies complete DTS provenance through the enclosing
/// [`ReportedFact`]. Reporting basis remains explicit so cross-framework facts
/// do not enter one restatement history merely because names coincide.
#[derive(Debug, Clone, PartialEq, Eq, Hash, Serialize)]
pub struct FactAspects {
    concept: ConceptId,
    entity: ReportedEntityId,
    basis: Basis,
    period: FactPeriod,
    dimensions: ReportedDimensions,
}

impl FactAspects {
    #[must_use]
    pub const fn new(
        concept: ConceptId,
        entity: ReportedEntityId,
        basis: Basis,
        period: FactPeriod,
        dimensions: ReportedDimensions,
    ) -> Self {
        Self {
            concept,
            entity,
            basis,
            period,
            dimensions,
        }
    }

    #[must_use]
    pub const fn concept(&self) -> &ConceptId {
        &self.concept
    }

    #[must_use]
    pub const fn entity(&self) -> &ReportedEntityId {
        &self.entity
    }

    #[must_use]
    pub const fn basis(&self) -> Basis {
        self.basis
    }

    #[must_use]
    pub const fn period(&self) -> FactPeriod {
        self.period
    }

    #[must_use]
    pub const fn dimensions(&self) -> &ReportedDimensions {
        &self.dimensions
    }
}

/// A parsed fact candidate whose DTS-dependent claims are not yet trusted.
///
/// The reporting basis is deliberately absent. It is derived from the
/// package-bound [`crate::TaxonomySet`] when this candidate crosses the
/// validation joint. A [`crate::RawRecord`] supplies the independently verified
/// source span.
#[derive(Clone, PartialEq, Eq, Serialize)]
pub struct FactCandidate {
    occurrence: FactOccurrenceId,
    concept: ConceptId,
    entity: ReportedEntityId,
    period: FactPeriod,
    dimensions: ReportedDimensions,
    value: ReportedFactValue,
    knowledge_times: FactKnowledgeTimes,
}

impl fmt::Debug for FactCandidate {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("FactCandidate")
            .field("occurrence", &self.occurrence)
            .field("concept", &self.concept)
            .field("entity", &self.entity)
            .field("period", &self.period)
            .field("dimensions", &self.dimensions.len())
            .field("nil", &self.value.is_nil())
            .finish_non_exhaustive()
    }
}

impl FactCandidate {
    #[must_use]
    pub const fn new(
        occurrence: FactOccurrenceId,
        concept: ConceptId,
        entity: ReportedEntityId,
        period: FactPeriod,
        dimensions: ReportedDimensions,
        value: ReportedFactValue,
        knowledge_times: FactKnowledgeTimes,
    ) -> Self {
        Self {
            occurrence,
            concept,
            entity,
            period,
            dimensions,
            value,
            knowledge_times,
        }
    }

    #[must_use]
    pub const fn occurrence(&self) -> &FactOccurrenceId {
        &self.occurrence
    }

    #[must_use]
    pub const fn concept(&self) -> &ConceptId {
        &self.concept
    }

    #[must_use]
    pub const fn entity(&self) -> &ReportedEntityId {
        &self.entity
    }

    #[must_use]
    pub const fn period(&self) -> FactPeriod {
        self.period
    }

    #[must_use]
    pub const fn dimensions(&self) -> &ReportedDimensions {
        &self.dimensions
    }

    #[must_use]
    pub const fn value(&self) -> &ReportedFactValue {
        &self.value
    }

    #[must_use]
    pub const fn knowledge_times(&self) -> FactKnowledgeTimes {
        self.knowledge_times
    }

    pub(crate) fn heap_bytes(&self) -> usize {
        self.occurrence.as_str().len()
            + expanded_name_bytes(&self.concept)
            + self.entity.scheme().len()
            + self.entity.identifier().len()
            + dimensions_bytes(&self.dimensions)
            + value_bytes(&self.value)
    }
}

/// One validated semantic fact occurrence bound to immutable filing bytes.
///
/// The durable ID is derived from `source` and cannot claim another package.
/// Values remain independently owned so one occurrence may participate in any
/// number of statement or reconciliation views. Only package-bound DTS
/// validation can mint this type.
#[derive(Clone, PartialEq, Eq, Hash, Serialize)]
pub struct ReportedFact {
    id: FilingFactId,
    source: SourceSpan,
    aspects: FactAspects,
    value: ReportedFactValue,
    knowledge_times: FactKnowledgeTimes,
}

impl fmt::Debug for ReportedFact {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("ReportedFact")
            .field("id", &self.id)
            .field("source", &self.source)
            .field("concept", self.aspects.concept())
            .field("entity", self.aspects.entity())
            .field("period", &self.aspects.period())
            .field("nil", &self.value.is_nil())
            .finish_non_exhaustive()
    }
}

impl ReportedFact {
    #[must_use]
    pub(super) fn new(
        source: SourceSpan,
        occurrence: FactOccurrenceId,
        aspects: FactAspects,
        value: ReportedFactValue,
        knowledge_times: FactKnowledgeTimes,
    ) -> Self {
        let id = FilingFactId::new(source.document().package(), occurrence);
        Self {
            id,
            source,
            aspects,
            value,
            knowledge_times,
        }
    }

    #[must_use]
    pub const fn id(&self) -> &FilingFactId {
        &self.id
    }

    #[must_use]
    pub const fn source(&self) -> SourceSpan {
        self.source
    }

    #[must_use]
    pub const fn aspects(&self) -> &FactAspects {
        &self.aspects
    }

    #[must_use]
    pub const fn value(&self) -> &ReportedFactValue {
        &self.value
    }

    #[must_use]
    pub const fn knowledge_times(&self) -> FactKnowledgeTimes {
        self.knowledge_times
    }

    pub(crate) fn restatement_cmp(&self, other: &Self) -> Ordering {
        self.aspects
            .concept
            .cmp(&other.aspects.concept)
            .then_with(|| self.aspects.entity.cmp(&other.aspects.entity))
            .then_with(|| {
                self.aspects
                    .basis
                    .as_str()
                    .cmp(other.aspects.basis.as_str())
            })
            .then_with(|| period_cmp(self.aspects.period, other.aspects.period))
            .then_with(|| dimensions_cmp(&self.aspects.dimensions, &other.aspects.dimensions))
            .then_with(|| value_aspects_cmp(&self.value, &other.value))
    }

    pub(super) fn heap_bytes(&self) -> usize {
        self.id.occurrence().as_str().len()
            + expanded_name_bytes(self.aspects.concept())
            + self.aspects.entity().scheme().len()
            + self.aspects.entity().identifier().len()
            + dimensions_bytes(self.aspects.dimensions())
            + value_bytes(&self.value)
    }
}

/// A semantic fact together with the source-faithful candidate that produced it.
pub type ValidatedFact = ValidatedRecord<FactCandidate, ReportedFact>;

fn expanded_name_bytes(concept: &ConceptId) -> usize {
    concept.namespace_uri().len() + concept.local_name().len()
}

fn dimensions_bytes(dimensions: &ReportedDimensions) -> usize {
    dimensions
        .iter()
        .map(|aspect| {
            let dimension = aspect.dimension();
            let value = match aspect.value() {
                DimensionValue::Explicit(member) => expanded_name_bytes(member),
                DimensionValue::Typed { domain, value } => {
                    expanded_name_bytes(domain) + value.value().map_or(0, str::len)
                }
            };
            mem::size_of_val(aspect)
                + dimension.namespace_uri().len()
                + dimension.local_name().len()
                + value
        })
        .sum()
}

fn value_bytes(value: &ReportedFactValue) -> usize {
    match value {
        ReportedFactValue::Numeric { unit, .. } => unit_bytes(unit),
        ReportedFactValue::NonNumeric { language, value } => {
            language.as_ref().map_or(0, |tag| tag.as_str().len())
                + value.as_ref().map_or(0, |value| value.as_str().len())
        }
    }
}

fn unit_bytes(unit: &UnitExpr) -> usize {
    unit.numerators()
        .chain(unit.denominators())
        .map(|measure| {
            mem::size_of_val(measure) + measure.namespace_uri().len() + measure.local_name().len()
        })
        .sum()
}

fn dimensions_cmp(left: &ReportedDimensions, right: &ReportedDimensions) -> Ordering {
    left.iter().cmp(right.iter())
}

fn value_aspects_cmp(left: &ReportedFactValue, right: &ReportedFactValue) -> Ordering {
    match (left, right) {
        (
            ReportedFactValue::Numeric {
                unit: left_unit, ..
            },
            ReportedFactValue::Numeric {
                unit: right_unit, ..
            },
        ) => unit_cmp(left_unit, right_unit),
        (ReportedFactValue::Numeric { .. }, ReportedFactValue::NonNumeric { .. }) => Ordering::Less,
        (ReportedFactValue::NonNumeric { .. }, ReportedFactValue::Numeric { .. }) => {
            Ordering::Greater
        }
        (
            ReportedFactValue::NonNumeric {
                language: left_language,
                ..
            },
            ReportedFactValue::NonNumeric {
                language: right_language,
                ..
            },
        ) => left_language.cmp(right_language),
    }
}

fn unit_cmp(left: &UnitExpr, right: &UnitExpr) -> Ordering {
    left.numerators()
        .cmp(right.numerators())
        .then_with(|| left.denominators().cmp(right.denominators()))
}

fn period_cmp(left: FactPeriod, right: FactPeriod) -> Ordering {
    let kind_order = fact_period_rank(left).cmp(&fact_period_rank(right));
    if !kind_order.is_eq() {
        return kind_order;
    }
    match (left, right) {
        (FactPeriod::Instant(left), FactPeriod::Instant(right)) => fact_time_cmp(left, right),
        (FactPeriod::Duration(left), FactPeriod::Duration(right)) => {
            fact_time_cmp(left.start(), right.start())
                .then_with(|| fact_time_cmp(left.end(), right.end()))
        }
        (FactPeriod::Forever, FactPeriod::Forever) => Ordering::Equal,
        _ => unreachable!("equal fact-period ranks have the same variant"),
    }
}

const fn fact_period_rank(period: FactPeriod) -> u8 {
    match period {
        FactPeriod::Instant(_) => 0,
        FactPeriod::Duration(_) => 1,
        FactPeriod::Forever => 2,
    }
}

fn fact_time_cmp(left: FactTime, right: FactTime) -> Ordering {
    fact_time_basis_rank(left.basis())
        .cmp(&fact_time_basis_rank(right.basis()))
        .then_with(|| left.date().cmp(&right.date()))
        .then_with(|| left.hour().cmp(&right.hour()))
        .then_with(|| left.minute().cmp(&right.minute()))
        .then_with(|| left.second().cmp(&right.second()))
        .then_with(|| left.nanosecond().cmp(&right.nanosecond()))
}

const fn fact_time_basis_rank(basis: FactTimeBasis) -> u8 {
    match basis {
        FactTimeBasis::Local => 0,
        FactTimeBasis::Utc => 1,
    }
}
