use std::fmt;
use std::mem;

use rust_decimal::Decimal;
use serde::{Deserialize, Deserializer, Serialize};
use sha2::{Digest as _, Sha256};

use crate::{
    AppliedFxConversion, Currency, CurrencyConversion, CurrencyResolutionError,
    CurrencyResolutions, CurrencyScaleError, EconomicTimeResolutionError, EconomicTimes,
    EntityBindingResolutionError, EntityBindingSelection, EntityBindings, ExcludedObservation,
    FxConversionError, FxRateError, FxRateEvidence, FxRatePayload, FxRateRevision, FxRateSelection,
    FxRates, FxSeriesId, KnowledgeTime, MappedMonetaryObservationError, MappedObservation,
    MetricDispositions, Money, NormalizationProfileDispositionError, NormalizationProfileId,
    NormalizationProfileSelectionError, NormalizationProfileVersion,
    NormalizedObservationCoordinate, ObservationDisposition, PanelCollisionPolicies,
    PanelCollisionPolicy, ResolvedEntityBinding, ResolvedMonetaryAmount,
    VendorStatementObservation,
};

use super::hash_serialized;

/// Named-field specification for constructing an [`FxNormalizationProfile`].
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct FxNormalizationProfileSpec {
    pub version: NormalizationProfileVersion,
    pub canonical_currency: Currency,
    pub fx_series: FxSeriesId,
    pub entity_bindings: EntityBindings,
    pub metric_dispositions: MetricDispositions,
    pub economic_times: EconomicTimes,
    pub currency_resolutions: CurrencyResolutions,
    pub fx_rates: FxRates,
    pub collision_policies: PanelCollisionPolicies,
}

/// Immutable multi-currency normalization policy dataset translating source
/// monetary observations into one canonical [`Currency`] via exact directional
/// bitemporal FX rates.
///
/// Observations already denominated in `canonical_currency` pass through the
/// identity path without consulting `fx_rates`. Non-canonical observations
/// require an exact directional, basis-matched, cutoff-available rate in
/// `fx_series`; reciprocal rates and silent rounding are never fabricated.
#[derive(Clone, PartialEq, Eq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct FxNormalizationProfile {
    version: NormalizationProfileVersion,
    canonical_currency: Currency,
    fx_series: FxSeriesId,
    entity_bindings: EntityBindings,
    metric_dispositions: MetricDispositions,
    economic_times: EconomicTimes,
    currency_resolutions: CurrencyResolutions,
    fx_rates: FxRates,
    collision_policies: PanelCollisionPolicies,
    #[serde(skip)]
    retained_bytes: usize,
}

impl fmt::Debug for FxNormalizationProfile {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FxNormalizationProfile")
            .field("version", &self.version)
            .field("canonical_currency", &self.canonical_currency)
            .field("fx_series", &self.fx_series)
            .field("retained_bytes", &self.retained_bytes)
            .finish_non_exhaustive()
    }
}

impl FxNormalizationProfile {
    pub const MAX_RETAINED_BYTES: usize = 256 * 1_024 * 1_024;

    /// Construct one bounded multi-currency FX normalization policy dataset.
    ///
    /// # Errors
    /// Returns [`InvalidFxNormalizationProfile::TooManyBytes`] when aggregate
    /// retained policy data exceeds [`Self::MAX_RETAINED_BYTES`].
    pub fn try_new(
        spec: FxNormalizationProfileSpec,
    ) -> Result<Self, InvalidFxNormalizationProfile> {
        Self::try_new_with_limit(spec, Self::MAX_RETAINED_BYTES)
    }

    pub(super) fn try_new_with_limit(
        spec: FxNormalizationProfileSpec,
        maximum_retained_bytes: usize,
    ) -> Result<Self, InvalidFxNormalizationProfile> {
        let retained_bytes = mem::size_of::<Self>()
            .checked_add(spec.version.as_str().len())
            .and_then(|bytes| bytes.checked_add(spec.fx_series.as_str().len()))
            .and_then(|bytes| bytes.checked_add(spec.entity_bindings.retained_bytes()))
            .and_then(|bytes| bytes.checked_add(spec.metric_dispositions.retained_bytes()))
            .and_then(|bytes| bytes.checked_add(spec.economic_times.retained_bytes()))
            .and_then(|bytes| bytes.checked_add(spec.currency_resolutions.retained_bytes()))
            .and_then(|bytes| bytes.checked_add(spec.fx_rates.retained_bytes()))
            .and_then(|bytes| bytes.checked_add(spec.collision_policies.retained_bytes()))
            .filter(|bytes| *bytes <= maximum_retained_bytes)
            .ok_or(InvalidFxNormalizationProfile::TooManyBytes {
                maximum: maximum_retained_bytes,
            })?;
        Ok(Self {
            version: spec.version,
            canonical_currency: spec.canonical_currency,
            fx_series: spec.fx_series,
            entity_bindings: spec.entity_bindings,
            metric_dispositions: spec.metric_dispositions,
            economic_times: spec.economic_times,
            currency_resolutions: spec.currency_resolutions,
            fx_rates: spec.fx_rates,
            collision_policies: spec.collision_policies,
            retained_bytes,
        })
    }

    #[must_use]
    pub const fn version(&self) -> &NormalizationProfileVersion {
        &self.version
    }

    #[must_use]
    pub const fn canonical_currency(&self) -> Currency {
        self.canonical_currency
    }

    #[must_use]
    pub const fn fx_series(&self) -> &FxSeriesId {
        &self.fx_series
    }

    #[must_use]
    pub const fn retained_bytes(&self) -> usize {
        self.retained_bytes
    }

    /// Select the immutable causal multi-currency profile view at `as_of`.
    ///
    /// Its content-derived [`NormalizationProfileId`] hashes only policy state
    /// knowable at or before `as_of` (including cutoff-selected FX revisions),
    /// excluding future revisions.
    ///
    /// # Errors
    /// Returns [`NormalizationProfileSelectionError`] if valid policy state
    /// cannot be encoded into its canonical selected identity.
    pub fn at(
        &self,
        as_of: KnowledgeTime,
    ) -> Result<FxNormalizationProfileAt<'_>, NormalizationProfileSelectionError> {
        let id = selected_fx_profile_id(self, as_of)?;
        Ok(FxNormalizationProfileAt {
            profile: self,
            as_of,
            id,
        })
    }
}

impl<'de> Deserialize<'de> for FxNormalizationProfile {
    fn deserialize<D>(deserializer: D) -> Result<Self, D::Error>
    where
        D: Deserializer<'de>,
    {
        #[derive(Deserialize)]
        #[serde(deny_unknown_fields)]
        struct RawFxProfile {
            version: NormalizationProfileVersion,
            canonical_currency: Currency,
            fx_series: FxSeriesId,
            entity_bindings: EntityBindings,
            metric_dispositions: MetricDispositions,
            economic_times: EconomicTimes,
            currency_resolutions: CurrencyResolutions,
            fx_rates: FxRates,
            collision_policies: PanelCollisionPolicies,
        }
        let raw = RawFxProfile::deserialize(deserializer)?;
        Self::try_new(FxNormalizationProfileSpec {
            version: raw.version,
            canonical_currency: raw.canonical_currency,
            fx_series: raw.fx_series,
            entity_bindings: raw.entity_bindings,
            metric_dispositions: raw.metric_dispositions,
            economic_times: raw.economic_times,
            currency_resolutions: raw.currency_resolutions,
            fx_rates: raw.fx_rates,
            collision_policies: raw.collision_policies,
        })
        .map_err(serde::de::Error::custom)
    }
}

/// Why an [`FxNormalizationProfile`] was invalid.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum InvalidFxNormalizationProfile {
    #[error("FX normalization profile exceeds its {maximum}-byte retained policy capacity")]
    TooManyBytes { maximum: usize },
}

/// Borrowed cutoff-selected capability for an [`FxNormalizationProfile`].
#[derive(Clone, Copy)]
pub struct FxNormalizationProfileAt<'profile> {
    profile: &'profile FxNormalizationProfile,
    as_of: KnowledgeTime,
    id: NormalizationProfileId,
}

impl fmt::Debug for FxNormalizationProfileAt<'_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FxNormalizationProfileAt")
            .field("version", &self.profile.version)
            .field("id", &self.id)
            .field("as_of", &self.as_of)
            .field("canonical_currency", &self.profile.canonical_currency)
            .field("fx_series", &self.profile.fx_series)
            .finish()
    }
}

impl<'profile> FxNormalizationProfileAt<'profile> {
    #[must_use]
    pub const fn version(self) -> &'profile NormalizationProfileVersion {
        &self.profile.version
    }

    #[must_use]
    pub const fn id(self) -> NormalizationProfileId {
        self.id
    }

    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        self.as_of
    }

    #[must_use]
    pub const fn canonical_currency(self) -> Currency {
        self.profile.canonical_currency
    }

    #[must_use]
    pub const fn fx_series(self) -> &'profile FxSeriesId {
        &self.profile.fx_series
    }

    pub(crate) fn collision_policy(
        self,
        coordinate: &NormalizedObservationCoordinate,
    ) -> Option<&'profile PanelCollisionPolicy> {
        self.profile.collision_policies.policy_for(coordinate)
    }

    /// Bind this selected multi-currency profile to one exact source
    /// observation.
    ///
    /// # Errors
    /// Returns [`NormalizationProfileDispositionError`] when the observation
    /// was unavailable at the selected cutoff or metric policy cannot classify
    /// it.
    pub fn disposition_for<'observation>(
        self,
        observation: VendorStatementObservation<'observation>,
    ) -> Result<
        FxProfileObservationDisposition<'profile, 'observation>,
        NormalizationProfileDispositionError,
    > {
        let observed_at = observation.statement().source().observed_at();
        if observed_at > self.as_of {
            return Err(NormalizationProfileDispositionError::SourceAfterCutoff {
                observed_at,
                as_of: self.as_of,
            });
        }
        match self
            .profile
            .metric_dispositions
            .disposition_for(observation)?
        {
            ObservationDisposition::Mapped(mapped) => Ok(FxProfileObservationDisposition::Mapped(
                FxProfileMappedObservation {
                    selected: self,
                    mapped,
                },
            )),
            ObservationDisposition::Excluded(excluded) => Ok(
                FxProfileObservationDisposition::Excluded(FxProfileExcludedObservation {
                    selected: self,
                    excluded,
                }),
            ),
        }
    }
}

/// Selected multi-currency profile disposition bound to one source observation.
#[derive(Clone, Copy)]
pub enum FxProfileObservationDisposition<'profile, 'observation> {
    Mapped(FxProfileMappedObservation<'profile, 'observation>),
    Excluded(FxProfileExcludedObservation<'profile, 'observation>),
}

impl fmt::Debug for FxProfileObservationDisposition<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Mapped(mapped) => formatter.debug_tuple("Mapped").field(mapped).finish(),
            Self::Excluded(excluded) => formatter.debug_tuple("Excluded").field(excluded).finish(),
        }
    }
}

/// Mapped source observation bound to a selected [`FxNormalizationProfileAt`].
#[derive(Clone, Copy)]
pub struct FxProfileMappedObservation<'profile, 'observation> {
    selected: FxNormalizationProfileAt<'profile>,
    mapped: MappedObservation<'profile, 'observation>,
}

impl fmt::Debug for FxProfileMappedObservation<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FxProfileMappedObservation")
            .field("profile_id", &self.selected.id)
            .field("mapped", &self.mapped)
            .finish()
    }
}

impl<'profile, 'observation> FxProfileMappedObservation<'profile, 'observation> {
    #[must_use]
    pub const fn profile_id(self) -> NormalizationProfileId {
        self.selected.id
    }

    /// Resolve the complete multi-currency normalization path into the
    /// profile's canonical currency.
    ///
    /// # Errors
    /// Returns [`FxNormalizedObservationError`] at the first failed policy,
    /// FX rate selection, or exact arithmetic boundary. No fallback currency,
    /// reciprocal rate, or silent rounding is consulted.
    pub fn resolve_canonical(
        self,
    ) -> Result<FxNormalizedObservation<'profile, 'observation>, FxNormalizedObservationError> {
        let profile = self.selected.profile;
        let as_of = self.selected.as_of;
        let resolved_time = profile.economic_times.resolve(self.mapped, as_of)?;
        let binding = profile.entity_bindings.resolve(resolved_time)?;
        let monetary = resolved_time.into_monetary()?;
        let currency = profile.currency_resolutions.resolve(monetary)?;
        let source = currency.normalize_source_amount()?;
        let amount = match CurrencyConversion::new(source, profile.canonical_currency) {
            CurrencyConversion::Identity(src) => CanonicalMonetaryAmount::Identity(src),
            CurrencyConversion::RequiresRate(required) => {
                let fx_coord = required.coordinate(profile.fx_series.clone());
                let selected_rate = profile.fx_rates.rate_at(&fx_coord, as_of)?;
                let applied = required.apply(selected_rate)?;
                CanonicalMonetaryAmount::Converted(applied)
            }
        };
        Ok(FxNormalizedObservation {
            selected: self.selected,
            binding,
            amount,
        })
    }
}

/// Explicit exclusion bound to a selected [`FxNormalizationProfileAt`].
#[derive(Clone, Copy)]
pub struct FxProfileExcludedObservation<'profile, 'observation> {
    selected: FxNormalizationProfileAt<'profile>,
    excluded: ExcludedObservation<'profile, 'observation>,
}

impl fmt::Debug for FxProfileExcludedObservation<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FxProfileExcludedObservation")
            .field("profile_id", &self.selected.id)
            .field("excluded", &self.excluded)
            .finish()
    }
}

impl<'profile, 'observation> FxProfileExcludedObservation<'profile, 'observation> {
    #[must_use]
    pub const fn profile_id(self) -> NormalizationProfileId {
        self.selected.id
    }

    #[must_use]
    pub const fn excluded(self) -> ExcludedObservation<'profile, 'observation> {
        self.excluded
    }
}

/// Canonical-currency monetary outcome produced by [`FxNormalizationProfileAt`],
/// keeping identity-currency observations distinct from FX-translated ones.
#[derive(Clone, Copy)]
pub enum CanonicalMonetaryAmount<'profile, 'observation> {
    /// Source observation was already in the profile's canonical currency.
    Identity(ResolvedMonetaryAmount<'profile, 'profile, 'observation>),
    /// Source observation was translated via one exact directional FX rate.
    Converted(AppliedFxConversion<'profile, 'profile, 'observation, 'profile>),
}

impl fmt::Debug for CanonicalMonetaryAmount<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Identity(src) => formatter.debug_tuple("Identity").field(src).finish(),
            Self::Converted(conv) => formatter.debug_tuple("Converted").field(conv).finish(),
        }
    }
}

impl<'profile, 'observation> CanonicalMonetaryAmount<'profile, 'observation> {
    #[must_use]
    pub const fn money(self) -> Money {
        match self {
            Self::Identity(src) => src.money(),
            Self::Converted(conv) => conv.target(),
        }
    }

    #[must_use]
    pub const fn source(self) -> ResolvedMonetaryAmount<'profile, 'profile, 'observation> {
        match self {
            Self::Identity(src) => src,
            Self::Converted(conv) => conv.source(),
        }
    }

    #[must_use]
    pub const fn applied_fx(
        self,
    ) -> Option<AppliedFxConversion<'profile, 'profile, 'observation, 'profile>> {
        match self {
            Self::Identity(_) => None,
            Self::Converted(conv) => Some(conv),
        }
    }
}

/// Fully resolved multi-currency observation in the profile's canonical
/// currency.
#[derive(Clone, Copy)]
pub struct FxNormalizedObservation<'profile, 'observation> {
    selected: FxNormalizationProfileAt<'profile>,
    binding: ResolvedEntityBinding<'profile, 'profile, 'observation>,
    amount: CanonicalMonetaryAmount<'profile, 'observation>,
}

impl fmt::Debug for FxNormalizedObservation<'_, '_> {
    fn fmt(&self, formatter: &mut fmt::Formatter<'_>) -> fmt::Result {
        formatter
            .debug_struct("FxNormalizedObservation")
            .field("profile_id", &self.selected.id)
            .field("binding", &self.binding)
            .field("amount", &self.amount)
            .finish()
    }
}

impl<'profile, 'observation> FxNormalizedObservation<'profile, 'observation> {
    #[must_use]
    pub const fn profile_id(self) -> NormalizationProfileId {
        self.selected.id
    }

    #[must_use]
    pub const fn as_of(self) -> KnowledgeTime {
        self.selected.as_of
    }

    #[must_use]
    pub const fn binding(self) -> ResolvedEntityBinding<'profile, 'profile, 'observation> {
        self.binding
    }

    #[must_use]
    pub const fn amount(self) -> CanonicalMonetaryAmount<'profile, 'observation> {
        self.amount
    }
}

/// Layered failure from the multi-currency FX observation normalization path.
#[derive(Debug, Clone, PartialEq, Eq, thiserror::Error)]
pub enum FxNormalizedObservationError {
    #[error(transparent)]
    EconomicTime(#[from] EconomicTimeResolutionError),
    #[error(transparent)]
    EntityBinding(#[from] EntityBindingResolutionError),
    #[error(transparent)]
    Monetary(#[from] MappedMonetaryObservationError),
    #[error(transparent)]
    CurrencyResolution(#[from] CurrencyResolutionError),
    #[error(transparent)]
    CurrencyScale(#[from] CurrencyScaleError),
    #[error(transparent)]
    FxRate(#[from] FxRateError),
    #[error(transparent)]
    FxConversion(#[from] FxConversionError),
}

fn selected_fx_profile_id(
    profile: &FxNormalizationProfile,
    as_of: KnowledgeTime,
) -> Result<NormalizationProfileId, NormalizationProfileSelectionError> {
    let mut digest = Sha256::new();
    digest.update(b"chiaroscuro-fx-normalization-profile-v1\0");
    hash_serialized(&mut digest, b"version", &profile.version)?;
    hash_serialized(
        &mut digest,
        b"canonical-currency",
        &profile.canonical_currency,
    )?;
    hash_serialized(&mut digest, b"fx-series", &profile.fx_series)?;
    for entry in profile.metric_dispositions.entries() {
        hash_serialized(&mut digest, b"metric-disposition", entry)?;
    }
    for entry in profile.collision_policies.entries() {
        hash_serialized(&mut digest, b"panel-collision-policy", entry)?;
    }
    for stream in profile.entity_bindings.streams() {
        let EntityBindingSelection::Available(selected) = stream.latest_known_at(as_of) else {
            continue;
        };
        hash_serialized(&mut digest, b"entity-vendor", selected.vendor())?;
        hash_serialized(&mut digest, b"entity-key", selected.entity())?;
        hash_serialized(&mut digest, b"entity-binding-id", selected.id())?;
        hash_serialized(&mut digest, b"entity-revision", selected.revision())?;
    }
    for stream in profile.economic_times.streams() {
        let crate::EconomicTimeSelection::Available(selected) = stream.latest_known_at(as_of)
        else {
            continue;
        };
        hash_serialized(&mut digest, b"economic-coordinate", selected.coordinate())?;
        hash_serialized(&mut digest, b"economic-revision", selected.revision())?;
    }
    for stream in profile.currency_resolutions.streams() {
        let crate::CurrencyResolutionSelection::Available(selected) = stream.latest_known_at(as_of)
        else {
            continue;
        };
        hash_serialized(&mut digest, b"currency-coordinate", selected.coordinate())?;
        hash_serialized(&mut digest, b"currency-revision", selected.revision())?;
    }
    for stream in profile.fx_rates.streams() {
        let FxRateSelection::Available(selected) = stream.latest_known_at(as_of) else {
            continue;
        };
        hash_serialized(&mut digest, b"fx-coordinate", selected.coordinate())?;
        hash_serialized(
            &mut digest,
            b"fx-revision",
            &CanonicalFxRevision::from_revision(selected.revision()),
        )?;
    }
    Ok(NormalizationProfileId::from_bytes(digest.finalize().into()))
}

#[derive(Serialize)]
struct CanonicalFxRevision<'revision> {
    known_at: KnowledgeTime,
    evidence: &'revision FxRateEvidence,
    payload: CanonicalFxPayload,
}

impl<'revision> CanonicalFxRevision<'revision> {
    fn from_revision(revision: &'revision FxRateRevision) -> Self {
        let payload = match revision.payload() {
            FxRatePayload::Set { rate } => CanonicalFxPayload::Set {
                rate: rate.value().normalize(),
            },
            FxRatePayload::Withdraw => CanonicalFxPayload::Withdraw,
        };
        Self {
            known_at: revision.known_at(),
            evidence: revision.evidence(),
            payload,
        }
    }
}

#[derive(Serialize)]
#[serde(tag = "kind", rename_all = "snake_case")]
enum CanonicalFxPayload {
    Set {
        #[serde(with = "rust_decimal::serde::str")]
        rate: Decimal,
    },
    Withdraw,
}
