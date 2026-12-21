use std::collections::HashSet;
use std::fmt;
use std::mem;

use serde::{Deserialize, Serialize};

use crate::{
    AnalyticalMetricId, Currency, CurrencyResolutionCoordinate, CurrencyResolutionRevision,
    EconomicTime, EconomicTimeCoordinate, EconomicTimeRevision, EntityBindingId,
    EntityBindingRevision, FirmId, FxNormalizationProfileAt, FxNormalizedObservationError,
    FxRateCoordinate, FxRateRevision, InitialUsdNormalizationProfileAt, InitialUsdObservationError,
    KnowledgeTime, MetricMapping, Money, MoneyError, NormalizationProfileDispositionError,
    NormalizationProfileId, VendorEntityKey, VendorFundamentalsAt, VendorId, VendorPeriodKind,
    VendorPeriodicity,
};

mod assembly;
mod collision_policy;

#[cfg(test)]
use collision_policy::BoundedCollisionPoliciesVisitor;
pub use collision_policy::{
    InvalidPanelCollisionPolicies, InvalidPanelCollisionPolicy, PanelCollisionKind,
    PanelCollisionPolicies, PanelCollisionPolicy,
};

/// Canonical currency-free coordinate of one normalized panel observation.
///
/// Currency is a panel invariant. Exact economic time and cadence remain
/// separate so annual, quarterly, and LTM-shaped source views cannot alias.
#[derive(Debug, Clone, PartialEq, Eq, PartialOrd, Ord, Hash, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NormalizedObservationCoordinate {
    firm: FirmId,
    metric: AnalyticalMetricId,
    cadence: VendorPeriodicity,
    economic_time: EconomicTime,
}

impl NormalizedObservationCoordinate {
    #[must_use]
    pub const fn new(
        firm: FirmId,
        metric: AnalyticalMetricId,
        cadence: VendorPeriodicity,
        economic_time: EconomicTime,
    ) -> Self {
        Self {
            firm,
            metric,
            cadence,
            economic_time,
        }
    }

    #[must_use]
    pub const fn firm(&self) -> &FirmId {
        &self.firm
    }

    #[must_use]
    pub const fn metric(&self) -> &AnalyticalMetricId {
        &self.metric
    }

    #[must_use]
    pub const fn cadence(&self) -> VendorPeriodicity {
        self.cadence
    }

    #[must_use]
    pub const fn economic_time(&self) -> EconomicTime {
        self.economic_time
    }

    fn retained_bytes(&self) -> usize {
        mem::size_of::<Self>() + self.firm.as_str().len() + self.metric.as_str().len()
    }
}

/// Exact directional FX translation provenance retained when a source
/// observation was converted from a non-canonical currency.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NormalizedFxProvenance {
    coordinate: FxRateCoordinate,
    revision: FxRateRevision,
    source_amount: Money,
}

impl fmt::Debug for NormalizedFxProvenance {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("NormalizedFxProvenance")
            .field("coordinate", &self.coordinate)
            .field("revision", &self.revision)
            .field("source_currency", &self.source_amount.currency())
            .finish_non_exhaustive()
    }
}

impl NormalizedFxProvenance {
    #[must_use]
    pub const fn coordinate(&self) -> &FxRateCoordinate {
        &self.coordinate
    }

    #[must_use]
    pub const fn revision(&self) -> &FxRateRevision {
        &self.revision
    }

    #[must_use]
    pub const fn source_amount(&self) -> Money {
        self.source_amount
    }

    fn retained_bytes(&self) -> usize {
        // Count the boxed FX struct once plus the heap buffers owned by its coordinate and revision.
        mem::size_of::<Self>() + self.coordinate.heap_bytes() + self.revision.heap_bytes()
    }
}

/// Exact pre-FX field layout of [`NormalizedObservationProvenance`].
///
/// Preserves the identity-only USD admission accounting baseline so USD-only
/// panels are not charged optional FX storage when `fx_conversion` is `None`.
#[allow(dead_code)]
struct IdentityProvenanceLayout {
    source: EconomicTimeCoordinate,
    observed_at: KnowledgeTime,
    period_kind: VendorPeriodKind,
    mapping: MetricMapping,
    economic_time_revision: EconomicTimeRevision,
    entity_binding_id: EntityBindingId,
    entity_binding_revision: EntityBindingRevision,
    currency_coordinate: CurrencyResolutionCoordinate,
    currency_revision: CurrencyResolutionRevision,
}

/// Provenance retained for one source considered by panel collision policy.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NormalizedObservationProvenance {
    source: EconomicTimeCoordinate,
    observed_at: KnowledgeTime,
    period_kind: VendorPeriodKind,
    mapping: MetricMapping,
    economic_time_revision: EconomicTimeRevision,
    entity_binding_id: EntityBindingId,
    entity_binding_revision: EntityBindingRevision,
    currency_coordinate: CurrencyResolutionCoordinate,
    currency_revision: CurrencyResolutionRevision,
    #[serde(skip_serializing_if = "Option::is_none")]
    fx_conversion: Option<Box<NormalizedFxProvenance>>,
}

impl NormalizedObservationProvenance {
    #[must_use]
    pub const fn source(&self) -> &EconomicTimeCoordinate {
        &self.source
    }

    #[must_use]
    pub const fn observed_at(&self) -> KnowledgeTime {
        self.observed_at
    }

    #[must_use]
    pub const fn period_kind(&self) -> VendorPeriodKind {
        self.period_kind
    }

    #[must_use]
    pub const fn mapping(&self) -> &MetricMapping {
        &self.mapping
    }

    #[must_use]
    pub const fn economic_time_revision(&self) -> &EconomicTimeRevision {
        &self.economic_time_revision
    }

    #[must_use]
    pub const fn entity_binding_id(&self) -> &EntityBindingId {
        &self.entity_binding_id
    }

    #[must_use]
    pub const fn entity_binding_revision(&self) -> &EntityBindingRevision {
        &self.entity_binding_revision
    }

    #[must_use]
    pub const fn currency_coordinate(&self) -> &CurrencyResolutionCoordinate {
        &self.currency_coordinate
    }

    #[must_use]
    pub const fn currency_revision(&self) -> &CurrencyResolutionRevision {
        &self.currency_revision
    }

    #[must_use]
    pub fn fx_conversion(&self) -> Option<&NormalizedFxProvenance> {
        self.fx_conversion.as_deref()
    }

    fn retained_bytes(&self) -> usize {
        let field_bytes = self.source.retained_bytes()
            + self.mapping.retained_bytes()
            + self.economic_time_revision.retained_bytes()
            + self.entity_binding_id.as_str().len()
            + self.entity_binding_revision.retained_bytes()
            + self.currency_coordinate.retained_bytes()
            + self.currency_revision.retained_bytes();
        match self.fx_conversion.as_deref() {
            None => mem::size_of::<IdentityProvenanceLayout>() + field_bytes,
            Some(fx) => mem::size_of::<Self>() + field_bytes + fx.retained_bytes(),
        }
    }
}

/// How a normalized observation's source set produced its canonical value.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Hash, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum AppliedPanelCollision {
    Unique,
    Precedence,
    Sum,
}

/// One owned canonical-currency panel observation.
#[derive(Debug, Clone, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NormalizedObservation {
    coordinate: NormalizedObservationCoordinate,
    value: Money,
    resolution: AppliedPanelCollision,
    selected_source: Option<usize>,
    provenance: Box<[NormalizedObservationProvenance]>,
}

impl NormalizedObservation {
    #[must_use]
    pub const fn coordinate(&self) -> &NormalizedObservationCoordinate {
        &self.coordinate
    }

    #[must_use]
    pub const fn value(&self) -> Money {
        self.value
    }

    #[must_use]
    pub const fn resolution(&self) -> AppliedPanelCollision {
        self.resolution
    }

    pub fn provenance(&self) -> std::slice::Iter<'_, NormalizedObservationProvenance> {
        self.provenance.iter()
    }

    #[must_use]
    pub fn selected_provenance(&self) -> Option<&NormalizedObservationProvenance> {
        self.selected_source.map(|index| &self.provenance[index])
    }
}

/// Owned, canonical, cutoff-selected normalized encoder input.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct NormalizedPanel {
    as_of: KnowledgeTime,
    profile_id: NormalizationProfileId,
    canonical_currency: Currency,
    observations: Box<[NormalizedObservation]>,
    #[serde(skip)]
    retained_provenance_bytes: usize,
}

impl fmt::Debug for NormalizedPanel {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("NormalizedPanel")
            .field("as_of", &self.as_of)
            .field("profile_id", &self.profile_id)
            .field("canonical_currency", &self.canonical_currency)
            .field("observations", &self.observations.len())
            .field("retained_provenance_bytes", &self.retained_provenance_bytes)
            .finish_non_exhaustive()
    }
}

impl NormalizedPanel {
    pub const MAX_INPUTS: usize = 4_096;
    pub const MAX_SOURCE_OBSERVATIONS: usize = 1_000_000;
    pub const MAX_FIRMS: usize = 65_536;
    pub const MAX_METRICS: usize = 16_384;
    pub const MAX_PERIODS: usize = 65_536;
    pub const MAX_OBSERVATIONS: usize = 1_000_000;
    pub const MAX_RETAINED_PROVENANCE_BYTES: usize = 512 * 1_024 * 1_024;

    /// Normalize latest-known vendor views under one selected profile and cutoff.
    ///
    /// Inputs are canonicalized by vendor-scoped source identity. Explicitly
    /// excluded cells do not enter the panel. Every mapped cell must complete
    /// the selected profile's USD path, and every collision must match one
    /// exact-source policy.
    ///
    /// # Errors
    /// Returns [`NormalizedPanelError`] for cutoff, source, normalization,
    /// resource, or collision-policy failures.
    pub fn try_new<'view, 'history: 'view>(
        as_of: KnowledgeTime,
        profile: InitialUsdNormalizationProfileAt<'_>,
        inputs: impl IntoIterator<Item = &'view VendorFundamentalsAt<'history>>,
    ) -> Result<Self, NormalizedPanelError> {
        Self::try_new_with_provenance_limit(
            as_of,
            profile,
            inputs,
            Self::MAX_RETAINED_PROVENANCE_BYTES,
        )
    }

    fn try_new_with_provenance_limit<'view, 'history: 'view>(
        as_of: KnowledgeTime,
        profile: InitialUsdNormalizationProfileAt<'_>,
        inputs: impl IntoIterator<Item = &'view VendorFundamentalsAt<'history>>,
        maximum_provenance_bytes: usize,
    ) -> Result<Self, NormalizedPanelError> {
        if profile.as_of() != as_of {
            return Err(NormalizedPanelError::ProfileCutoffMismatch {
                expected: as_of,
                actual: profile.as_of(),
            });
        }
        let selected = canonical_inputs(as_of, inputs)?;
        let (observations, retained_provenance_bytes) =
            assembly::assemble(profile, &selected, maximum_provenance_bytes)?;
        validate_dimensions(&observations)?;
        Ok(Self {
            as_of,
            profile_id: profile.id(),
            canonical_currency: profile.canonical_currency(),
            observations: observations.into_boxed_slice(),
            retained_provenance_bytes,
        })
    }

    /// Normalize latest-known vendor views under one selected multi-currency
    /// FX profile and cutoff into the profile's canonical [`Currency`].
    ///
    /// Native-currency observations pass through without consulting FX rates;
    /// foreign-currency observations require exact directional, basis-matched,
    /// cutoff-available rates and retain [`NormalizedFxProvenance`].
    ///
    /// # Errors
    /// Returns [`NormalizedPanelError`] for cutoff, source, normalization, FX
    /// selection/conversion, resource, or collision-policy failures.
    pub fn try_new_fx<'view, 'history: 'view>(
        as_of: KnowledgeTime,
        profile: FxNormalizationProfileAt<'_>,
        inputs: impl IntoIterator<Item = &'view VendorFundamentalsAt<'history>>,
    ) -> Result<Self, NormalizedPanelError> {
        Self::try_new_fx_with_provenance_limit(
            as_of,
            profile,
            inputs,
            Self::MAX_RETAINED_PROVENANCE_BYTES,
        )
    }

    fn try_new_fx_with_provenance_limit<'view, 'history: 'view>(
        as_of: KnowledgeTime,
        profile: FxNormalizationProfileAt<'_>,
        inputs: impl IntoIterator<Item = &'view VendorFundamentalsAt<'history>>,
        maximum_provenance_bytes: usize,
    ) -> Result<Self, NormalizedPanelError> {
        if profile.as_of() != as_of {
            return Err(NormalizedPanelError::ProfileCutoffMismatch {
                expected: as_of,
                actual: profile.as_of(),
            });
        }
        let selected = canonical_inputs(as_of, inputs)?;
        let (observations, retained_provenance_bytes) =
            assembly::assemble_fx(profile, &selected, maximum_provenance_bytes)?;
        validate_dimensions(&observations)?;
        Ok(Self {
            as_of,
            profile_id: profile.id(),
            canonical_currency: profile.canonical_currency(),
            observations: observations.into_boxed_slice(),
            retained_provenance_bytes,
        })
    }

    #[must_use]
    pub const fn as_of(&self) -> KnowledgeTime {
        self.as_of
    }

    #[must_use]
    pub const fn profile_id(&self) -> NormalizationProfileId {
        self.profile_id
    }

    #[must_use]
    pub const fn canonical_currency(&self) -> Currency {
        self.canonical_currency
    }

    pub fn observations(&self) -> std::slice::Iter<'_, NormalizedObservation> {
        self.observations.iter()
    }

    #[must_use]
    pub const fn retained_provenance_bytes(&self) -> usize {
        self.retained_provenance_bytes
    }
}

fn canonical_inputs<'view, 'history: 'view>(
    as_of: KnowledgeTime,
    inputs: impl IntoIterator<Item = &'view VendorFundamentalsAt<'history>>,
) -> Result<Vec<&'view VendorFundamentalsAt<'history>>, NormalizedPanelError> {
    let inputs = inputs.into_iter();
    let mut selected = Vec::with_capacity(inputs.size_hint().0.min(NormalizedPanel::MAX_INPUTS));
    for input in inputs {
        if selected.len() == NormalizedPanel::MAX_INPUTS {
            return Err(NormalizedPanelError::TooManyInputs {
                maximum: NormalizedPanel::MAX_INPUTS,
            });
        }
        if input.as_of() != as_of {
            return Err(NormalizedPanelError::InputCutoffMismatch {
                vendor: input.vendor().clone(),
                entity: input.entity().clone(),
                expected: as_of,
                actual: input.as_of(),
            });
        }
        selected.push(input);
    }
    if selected.is_empty() {
        return Err(NormalizedPanelError::EmptyInputs);
    }
    selected.sort_unstable_by(|left, right| {
        (left.vendor(), left.entity()).cmp(&(right.vendor(), right.entity()))
    });
    if let Some(duplicate) = selected
        .windows(2)
        .find(|pair| pair[0].vendor() == pair[1].vendor() && pair[0].entity() == pair[1].entity())
    {
        return Err(NormalizedPanelError::DuplicateInputSource {
            vendor: duplicate[0].vendor().clone(),
            entity: duplicate[0].entity().clone(),
        });
    }
    Ok(selected)
}

fn validate_dimensions(observations: &[NormalizedObservation]) -> Result<(), NormalizedPanelError> {
    let mut firms = HashSet::new();
    let mut metrics = HashSet::new();
    let mut periods = HashSet::new();
    for observation in observations {
        firms.insert(observation.coordinate.firm.clone());
        metrics.insert(observation.coordinate.metric.clone());
        periods.insert(observation.coordinate.economic_time);
        if firms.len() > NormalizedPanel::MAX_FIRMS {
            return Err(NormalizedPanelError::TooManyFirms {
                maximum: NormalizedPanel::MAX_FIRMS,
            });
        }
        if metrics.len() > NormalizedPanel::MAX_METRICS {
            return Err(NormalizedPanelError::TooManyMetrics {
                maximum: NormalizedPanel::MAX_METRICS,
            });
        }
        if periods.len() > NormalizedPanel::MAX_PERIODS {
            return Err(NormalizedPanelError::TooManyPeriods {
                maximum: NormalizedPanel::MAX_PERIODS,
            });
        }
    }
    Ok(())
}

/// Layered failure for one source observation entering a panel.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum PanelObservationError {
    #[error(transparent)]
    Disposition(Box<NormalizationProfileDispositionError>),
    #[error(transparent)]
    Normalization(Box<InitialUsdObservationError>),
    #[error(transparent)]
    FxNormalization(Box<FxNormalizedObservationError>),
}

/// Why selected vendor views could not form one normalized panel.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum NormalizedPanelError {
    #[error("normalized panel requires at least one selected vendor input")]
    EmptyInputs,
    #[error("normalized panel exceeds its {maximum}-input capacity")]
    TooManyInputs { maximum: usize },
    #[error("selected profile cutoff is {actual}, not requested cutoff {expected}")]
    ProfileCutoffMismatch {
        expected: KnowledgeTime,
        actual: KnowledgeTime,
    },
    #[error("input {vendor:?}/{entity:?} cutoff is {actual}, not requested cutoff {expected}")]
    InputCutoffMismatch {
        vendor: VendorId,
        entity: VendorEntityKey,
        expected: KnowledgeTime,
        actual: KnowledgeTime,
    },
    #[error("normalized panel repeats input source {vendor:?}/{entity:?}")]
    DuplicateInputSource {
        vendor: VendorId,
        entity: VendorEntityKey,
    },
    #[error("normalized panel exceeds its {maximum}-source-observation capacity")]
    TooManySourceObservations { maximum: usize },
    #[error("source observation {source_coordinate:?} failed normalization: {error}")]
    Observation {
        source_coordinate: Box<EconomicTimeCoordinate>,
        #[source]
        error: Box<PanelObservationError>,
    },
    #[error("normalized panel exceeds its {maximum}-observation capacity")]
    TooManyObservations { maximum: usize },
    #[error("normalized panel exceeds its {maximum}-firm capacity")]
    TooManyFirms { maximum: usize },
    #[error("normalized panel exceeds its {maximum}-metric capacity")]
    TooManyMetrics { maximum: usize },
    #[error("normalized panel exceeds its {maximum}-period capacity")]
    TooManyPeriods { maximum: usize },
    #[error("normalized panel exceeds its {maximum}-byte retained provenance capacity")]
    TooManyProvenanceBytes { maximum: usize },
    #[error("normalized coordinate {coordinate:?} repeats exact source {exact_source:?}")]
    DuplicateNormalizedSource {
        coordinate: Box<NormalizedObservationCoordinate>,
        exact_source: Box<EconomicTimeCoordinate>,
    },
    #[error("normalized coordinate {coordinate:?} has {sources} sources and no collision policy")]
    UnresolvedCollision {
        coordinate: Box<NormalizedObservationCoordinate>,
        sources: usize,
    },
    #[error("collision policy for {coordinate:?} does not authorize source {exact_source:?}")]
    CollisionSourceNotAuthorized {
        coordinate: Box<NormalizedObservationCoordinate>,
        exact_source: Box<EconomicTimeCoordinate>,
    },
    #[error("collision policy for {coordinate:?} is missing required source {exact_source:?}")]
    CollisionSourceMissing {
        coordinate: Box<NormalizedObservationCoordinate>,
        exact_source: Box<EconomicTimeCoordinate>,
    },
    #[error("sum policy for {coordinate:?} failed exact canonical-currency addition: {error}")]
    Aggregation {
        coordinate: Box<NormalizedObservationCoordinate>,
        #[source]
        error: MoneyError,
    },
}

#[cfg(test)]
mod tests;
